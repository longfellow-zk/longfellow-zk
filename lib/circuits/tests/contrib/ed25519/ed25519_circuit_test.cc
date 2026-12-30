// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

#include "circuits/tests/contrib/ed25519/ed25519_circuit.h"

#include <openssl/evp.h>
#include <openssl/sha.h>
#include <stddef.h>
#include <stdint.h>

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <string>
#include <vector>

#include "algebra/crt.h"
#include "algebra/crt_convolution.h"
#include "algebra/reed_solomon.h"
#include "arrays/dense.h"
#include "benchmark/benchmark.h"
#include "circuits/compiler/circuit_dump.h"
#include "circuits/compiler/compiler.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/evaluation_backend.h"
#include "circuits/logic/logic.h"
#include "circuits/tests/contrib/ed25519/ed25519_witness.h"
#include "circuits/tests/contrib/ed25519/edwards25519.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "util/log.h"
#include "util/panic.h"
#include "util/readbuffer.h"
#include "zk/zk_proof.h"
#include "zk/zk_prover.h"
#include "zk/zk_testing.h"
#include "zk/zk_verifier.h"

namespace proofs {
namespace {

using Field = Fp25519;
using Elt = Field::Elt;
using Bytes32 = Ed25519Witness::Bytes32;
using Point = Edwards25519::Point;

Bytes32 of_hex(const std::string& s) {
  Bytes32 b;
  for (size_t i = 0; i < b.size(); ++i) {
    b[i] = std::stoul(s.substr(2 * i, 2), nullptr, 16);
  }
  return b;
}

Bytes32 half_hash(const Bytes32& private_key) {
  uint8_t digest[64];
  SHA512(private_key.data(), private_key.size(), digest);
  Bytes32 h;
  std::copy(digest, digest + 32, h.begin());
  return h;
}

// Some 32 bytes that depend on i.
Bytes32 sample(uint64_t i) {
  Bytes32 b = {};
  for (size_t j = 0; j < 8; ++j) {
    b[j] = i >> (8 * j);
  }
  return half_hash(b);
}

Bytes32 openssl_public_key(const Bytes32& private_key) {
  std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> key(
      EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, nullptr,
                                   private_key.data(), private_key.size()),
      EVP_PKEY_free);
  check(key != nullptr, "EVP_PKEY_new_raw_private_key");
  Bytes32 pk;
  size_t len = pk.size();
  check(EVP_PKEY_get_raw_public_key(key.get(), pk.data(), &len) == 1,
        "EVP_PKEY_get_raw_public_key");
  return pk;
}

bool bit(const Bytes32& b, size_t i) { return (b[i / 8] >> (i % 8)) & 1; }

// The order of the base point, little-endian.
const Bytes32 kOrder =
    of_hex("edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010");

class Ed25519Test : public testing::Test {
 protected:
  using Backend = EvaluationBackend<Field>;
  using LogicT = Logic<Field, Backend>;
  using CircuitT = Ed25519Circuit<LogicT>;
  using WireWitness = CircuitT::Witness;
  using Tamper = std::function<void(WireWitness&)>;

  Ed25519Test()
      : ec_(F_),
        bk_(F_, /*panic_on_assertion_failure=*/false),
        l_(&bk_, F_),
        circuit_(l_, ec_) {}

  LogicT::v256 wires(const Bytes32& b) const {
    LogicT::v256 v;
    for (size_t i = 0; i < 256; ++i) {
      v[i] = l_.bit(bit(b, i));
    }
    return v;
  }

  WireWitness wires(const Ed25519Witness& w) const {
    WireWitness r;
    for (size_t i = 1; i + 1 < w.sums.size(); ++i) {
      r.x[i - 1] = l_.konst(w.sums[i].x);
      r.y[i - 1] = l_.konst(w.sums[i].y);
    }
    auto x = F_.from_montgomery(w.sums.back().x);
    for (size_t i = 0; i < 255; ++i) {
      r.pk_x[i] = l_.bit(x.bit(i));
    }
    return r;
  }

  // Whether the circuit accepts pk for the hash h, given an honest witness
  // that may then be tampered with.
  bool accepts(const Bytes32& h, const Bytes32& pk,
               const Tamper& tamper = {}) const {
    Ed25519Witness w;
    w.compute(Ed25519Witness::clamp(h), ec_);
    WireWitness ww = wires(w);
    if (tamper) {
      tamper(ww);
    }
    circuit_.assert_public_key(wires(h), wires(pk), ww);
    return !bk_.assertion_failed();
  }

  // The same for an arbitrary scalar.
  bool accepts_multiple(const Bytes32& s, const Bytes32& pk,
                        const Tamper& tamper = {}) const {
    Ed25519Witness w;
    w.compute(s, ec_);
    WireWitness ww = wires(w);
    if (tamper) {
      tamper(ww);
    }
    circuit_.assert_base_multiple(wires(s), wires(pk), ww);
    return !bk_.assertion_failed();
  }

  Point multiple(const Bytes32& s) const {
    Ed25519Witness w;
    w.compute(s, ec_);
    return w.sums.back();
  }

  const Field F_;
  const Edwards25519 ec_;
  const Backend bk_;
  const LogicT l_;
  const CircuitT circuit_;
};

TEST_F(Ed25519Test, CurveConstants) {
  // d = -121665 / 121666, B.y = 4/5.
  EXPECT_EQ(F_.mulf(ec_.d_, F_.of_scalar(121666)),
            F_.negf(F_.of_scalar(121665)));
  EXPECT_EQ(F_.mulf(ec_.base().y, F_.of_scalar(5)), F_.of_scalar(4));
  EXPECT_EQ(F_.from_montgomery(ec_.base().x).bit(0), 0);
  for (size_t w = 0; w < Edwards25519::kWindows; ++w) {
    for (size_t i = 0; i < Edwards25519::kWindowSize; ++i) {
      EXPECT_TRUE(ec_.is_on_curve(ec_.base_multiple(w, i)));
    }
  }
  EXPECT_EQ(multiple(kOrder), ec_.identity());

  // The addition law has no exceptional cases only if d is not a square,
  // i.e., d^((p-1)/2) = -1, and if -1 is a square.
  auto legendre = [&](const Elt& a) {
    Elt r = F_.one();
    for (size_t i = 255; i-- > 1;) {
      r = F_.mulf(r, r);
      if (F_.m_.bit(i)) {
        r = F_.mulf(r, a);
      }
    }
    return r;
  };
  EXPECT_EQ(legendre(ec_.d_), F_.mone());
  EXPECT_EQ(legendre(F_.mone()), F_.one());
}

// RFC 8032, section 7.1.
TEST_F(Ed25519Test, KnownAnswers) {
  const struct {
    const char *private_key, *public_key;
  } kTests[] = {
      {"9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
       "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"},
      {"4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
       "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"},
      {"c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
       "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"},
  };
  for (const auto& t : kTests) {
    Bytes32 h = half_hash(of_hex(t.private_key));
    Ed25519Witness w;
    w.compute(Ed25519Witness::clamp(h), ec_);
    EXPECT_EQ(w.encoded(F_), of_hex(t.public_key));
    EXPECT_TRUE(accepts(h, of_hex(t.public_key)));
  }
}

TEST_F(Ed25519Test, MatchesOpenSSL) {
  for (size_t i = 0; i < 200; ++i) {
    Bytes32 private_key = sample(i);
    EXPECT_TRUE(
        accepts(half_hash(private_key), openssl_public_key(private_key)))
        << "i=" << i;
  }
}

TEST_F(Ed25519Test, ArbitraryScalars) {
  auto encoded = [&](const Bytes32& s) {
    Ed25519Witness w;
    w.compute(s, ec_);
    return w.encoded(F_);
  };
  Bytes32 zero = {}, one = {1}, ones, minus_one = kOrder;
  ones.fill(0xff);
  minus_one[0] -= 1;
  for (const Bytes32& s : {zero, one, ones, minus_one, kOrder}) {
    EXPECT_TRUE(accepts_multiple(s, encoded(s)));
  }
  EXPECT_EQ(multiple(one), ec_.base());
  EXPECT_EQ(ec_.add(multiple(minus_one), ec_.base()), ec_.identity());
  EXPECT_FALSE(accepts_multiple(one, encoded(minus_one)));
}

TEST_F(Ed25519Test, RejectsWrongKeys) {
  const Bytes32 h = sample(1);
  Ed25519Witness w;
  w.compute(Ed25519Witness::clamp(h), ec_);
  const Bytes32 pk = w.encoded(F_);
  ASSERT_TRUE(accepts(h, pk));

  for (size_t i = 0; i < 256; ++i) {
    Bytes32 other = pk;
    other[i / 8] ^= 1 << (i % 8);
    EXPECT_FALSE(accepts(h, other)) << "i=" << i;

    // Clamping ignores five bits of the hash.
    other = h;
    other[i / 8] ^= 1 << (i % 8);
    EXPECT_EQ(accepts(other, pk), i < 3 || i >= 254) << "i=" << i;
  }
}

TEST_F(Ed25519Test, RejectsWrongWitnesses) {
  const Bytes32 h = sample(2);
  Ed25519Witness w;
  w.compute(Ed25519Witness::clamp(h), ec_);
  const Bytes32 pk = w.encoded(F_);
  ASSERT_TRUE(accepts(h, pk));

  for (size_t i = 0; i < Edwards25519::kWindows - 2; ++i) {
    const Point& p = w.sums[i + 1];
    EXPECT_FALSE(accepts(
        h, pk, [&](auto& ww) { ww.x[i] = l_.konst(F_.addf(p.x, F_.one())); }));
    EXPECT_FALSE(accepts(
        h, pk, [&](auto& ww) { ww.y[i] = l_.konst(F_.addf(p.y, F_.one())); }));
    // Other points of the curve: -p, and p plus a point of order two.
    EXPECT_FALSE(
        accepts(h, pk, [&](auto& ww) { ww.x[i] = l_.konst(F_.negf(p.x)); }));
    EXPECT_FALSE(accepts(h, pk, [&](auto& ww) {
      ww.x[i] = l_.konst(F_.negf(p.x));
      ww.y[i] = l_.konst(F_.negf(p.y));
    }));
  }
  for (size_t i = 0; i < 255; ++i) {
    EXPECT_FALSE(
        accepts(h, pk, [&](auto& ww) { ww.pk_x[i] = l_.lnot(ww.pk_x[i]); }));
  }

  // The negated public key, with a consistent x coordinate and sign.
  Bytes32 negated = pk;
  negated[31] ^= 0x80;
  EXPECT_FALSE(accepts(h, negated, [&](auto& ww) {
    auto x = F_.from_montgomery(F_.negf(w.sums.back().x));
    for (size_t i = 0; i < 255; ++i) {
      ww.pk_x[i] = l_.bit(x.bit(i));
    }
  }));
}

// Adds a wrong point in one window.  All later sums and the public key are
// consistent with it, so that only the assertions about that window fail.
TEST_F(Ed25519Test, RejectsForgery) {
  const Bytes32 s = sample(4);
  Ed25519Witness good;
  good.compute(s, ec_);
  ASSERT_TRUE(accepts_multiple(s, good.encoded(F_)));
  for (size_t window = 1; window < Edwards25519::kWindows; ++window) {
    Ed25519Witness forged = good;
    for (size_t i = window; i < Edwards25519::kWindows; ++i) {
      forged.sums[i] = ec_.add(good.sums[i], ec_.base_multiple(9, 5));
    }
    EXPECT_FALSE(accepts_multiple(s, forged.encoded(F_),
                                  [&](auto& ww) { ww = wires(forged); }))
        << "window=" << window;
  }
}

// The identity (0, 1) is the only multiple of the base point that is known to
// have small coordinates, and thus more than one encoding below 2^255.
TEST_F(Ed25519Test, RejectsNonCanonicalEncodings) {
  const Bytes32 zero = {};
  Bytes32 identity = {1};
  ASSERT_TRUE(accepts_multiple(zero, identity));

  // x = 0 encoded as p, which is odd.
  Bytes32 wrong_sign = identity;
  wrong_sign[31] |= 0x80;
  EXPECT_FALSE(accepts_multiple(zero, wrong_sign, [&](auto& ww) {
    for (size_t i = 0; i < 255; ++i) {
      ww.pk_x[i] = l_.bit(F_.m_.bit(i));
    }
  }));

  // y = 1 encoded as p + 1 = 2^255 - 18.
  Bytes32 large_y;
  large_y.fill(0xff);
  large_y[0] = 0xee;
  large_y[31] = 0x7f;
  EXPECT_FALSE(accepts_multiple(zero, large_y));
}

// ===================== Zero-knowledge proofs ==================

using RSConvolution = CrtConvolutionFactory<CRT256<Field>, Field>;
using RSFactory = ReedSolomonFactory<Field, RSConvolution>;

// Public input: the public key.  Private input: the half hash.
std::unique_ptr<Circuit<Field>> make_circuit(const Edwards25519& ec) {
  using LogicT = Logic<Field, CompilerBackend<Field>>;
  QuadCircuit<Field> Q(ec.f_);
  const CompilerBackend<Field> cbk(&Q);
  const LogicT lc(&cbk, ec.f_);
  const Ed25519Circuit<LogicT> circuit(lc, ec);

  auto pk = lc.vinput<256>();
  Q.private_input();
  auto h = lc.vinput<256>();
  Ed25519Circuit<LogicT>::Witness w;
  w.input(lc);
  circuit.assert_public_key(h, pk, w);
  auto c = Q.mkcircuit(1);
  dump_info("ed25519 public key", Q);
  return c;
}

// Everything that a prover and a verifier need for one key.
struct Instance {
  const Field F;
  const Edwards25519 ec;
  const RSConvolution conv;
  const RSFactory rsf;
  const std::unique_ptr<Circuit<Field>> circuit;
  Bytes32 h, pk;

  Instance()
      : ec(F), conv(F), rsf(conv, F), circuit(make_circuit(ec)), h(sample(3)) {
    Ed25519Witness w;
    w.compute(Ed25519Witness::clamp(h), ec);
    pk = w.encoded(F);
  }

  void fill_public(DenseFiller<Field>& filler, const Bytes32& key) const {
    filler.push_back(F.one());
    for (size_t i = 0; i < 256; ++i) {
      filler.push_back(F.of_scalar(bit(key, i)));
    }
  }

  bool prove(ZkProof<Field>& proof, const Bytes32& key) const {
    Dense<Field> W(1, circuit->ninputs);
    DenseFiller<Field> filler(W);
    fill_public(filler, key);
    for (size_t i = 0; i < 256; ++i) {
      filler.push_back(F.of_scalar(bit(h, i)));
    }
    Ed25519Witness w;
    w.compute(Ed25519Witness::clamp(h), ec);
    w.fill(filler, F);
    check(filler.size() == circuit->ninputs, "filler.size() == ninputs");

    Transcript tp((uint8_t*)"ed25519", 7, kVersion);
    SecureRandomEngine rng;
    ZkProver<Field, RSFactory> prover(*circuit, F, rsf);
    prover.commit(proof, W, tp, rng);
    return prover.prove(proof, W, tp);
  }

  bool verify(const ZkProof<Field>& proof, const Bytes32& key) const {
    Dense<Field> pub(1, circuit->npub_in);
    DenseFiller<Field> filler(pub);
    fill_public(filler, key);
    ZkVerifier<Field, RSFactory> verifier(*circuit, rsf, kLigeroRate,
                                          kLigeroNreq, F);
    Transcript tv((uint8_t*)"ed25519", 7, kVersion);
    verifier.recv_commitment(proof, tv);
    return verifier.verify(proof, pub, tv);
  }
};

TEST(Ed25519Zk, ProverVerifier) {
  const Instance t;
  ZkProof<Field> zkpr(*t.circuit, kLigeroRate, kLigeroNreq);
  ASSERT_TRUE(t.prove(zkpr, t.pk));

  std::vector<uint8_t> bytes;
  zkpr.write(bytes, t.F);
  log(INFO, "ed25519 proof: %zu bytes", bytes.size());
  ZkProof<Field> zkpv(*t.circuit, kLigeroRate, kLigeroNreq);
  ReadBuffer rb(bytes);
  ASSERT_TRUE(zkpv.read(rb, t.F));
  EXPECT_TRUE(t.verify(zkpv, t.pk));

  Bytes32 other = t.pk;
  other[31] ^= 0x80;
  EXPECT_FALSE(t.verify(zkpv, other));
  ZkProof<Field> bad(*t.circuit, kLigeroRate, kLigeroNreq);
  EXPECT_FALSE(t.prove(bad, other));
}

// ===================== Benchmarks ==============================

void BM_Ed25519ZkProver(benchmark::State& state) {
  set_log_level(ERROR);
  const Instance t;
  for (auto _ : state) {
    ZkProof<Field> proof(*t.circuit, kLigeroRate, kLigeroNreq);
    check(t.prove(proof, t.pk), "prove");
    benchmark::DoNotOptimize(proof);
  }
}
BENCHMARK(BM_Ed25519ZkProver)->Unit(benchmark::kMillisecond);

void BM_Ed25519ZkVerifier(benchmark::State& state) {
  set_log_level(ERROR);
  const Instance t;
  ZkProof<Field> proof(*t.circuit, kLigeroRate, kLigeroNreq);
  check(t.prove(proof, t.pk), "prove");
  for (auto _ : state) {
    check(t.verify(proof, t.pk), "verify");
  }
}
BENCHMARK(BM_Ed25519ZkVerifier)->Unit(benchmark::kMillisecond);

}  // namespace
}  // namespace proofs
