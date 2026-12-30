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

#include "circuits/tests/contrib/sha512/flatsha512_circuit.h"

#include <openssl/sha.h>
#include <stddef.h>
#include <stdint.h>

#include <algorithm>
#include <array>
#include <functional>
#include <memory>
#include <string>
#include <vector>

#include "arrays/dense.h"
#include "benchmark/benchmark.h"
#include "circuits/compiler/circuit_dump.h"
#include "circuits/compiler/compiler.h"
#include "circuits/logic/compiler_backend.h"
#include "circuits/logic/evaluation_backend.h"
#include "circuits/logic/logic.h"
#include "circuits/tests/contrib/sha512/flatsha512_witness.h"
#include "circuits/tests/contrib/sha512/sha512_constants.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "gf2k/lch14_reed_solomon.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "util/log.h"
#include "util/readbuffer.h"
#include "zk/zk_proof.h"
#include "zk/zk_prover.h"
#include "zk/zk_testing.h"
#include "zk/zk_verifier.h"

namespace proofs {
namespace {

using Gf = GF2_128<>;
using Hash = std::array<uint8_t, 64>;
constexpr size_t kPluckerSize = 2;

Hash hash_of_hex(const std::string& s) {
  Hash h;
  for (size_t i = 0; i < h.size(); ++i) {
    h[i] = std::stoul(s.substr(2 * i, 2), nullptr, 16);
  }
  return h;
}

// Everything that the prover and the verifier feed to assert_message_hash().
struct Statement {
  uint8_t nb;
  std::vector<uint8_t> in;
  std::vector<FlatSHA512Witness::BlockWitness> bw;
  Hash target;

  Statement(const std::vector<uint8_t>& msg, size_t max)
      : in(128 * max), bw(max) {
    FlatSHA512Witness::transform_and_witness_message(
        msg.size(), msg.data(), max, nb, in.data(), bw.data());
    SHA512(msg.data(), msg.size(), target.data());
  }

  size_t max() const { return bw.size(); }

  // Bit of the target, in the bit order of the circuit.
  bool target_bit(size_t i) const {
    return (target[63 - i / 8] >> (i % 8)) & 1;
  }
};

std::vector<uint8_t> message(size_t n) {
  std::vector<uint8_t> m(n);
  for (size_t i = 0; i < n; ++i) {
    m[i] = static_cast<uint8_t>(i * 151 + n);
  }
  return m;
}

// Evaluates the circuit on concrete values and returns whether all
// assertions hold.
template <class Field>
class Evaluator {
  using Backend = EvaluationBackend<Field>;
  using LogicT = Logic<Field, Backend>;
  using Sha = FlatSHA512Circuit<LogicT, kPluckerSize>;
  using WireWitness = typename Sha::BlockWitness;

 public:
  explicit Evaluator(const Field& F)
      : F_(F),
        bk_(F, /*panic_on_assertion_failure=*/false),
        l_(&bk_, F),
        sha_(l_) {}

  bool accepts(
      const Statement& s,
      const std::function<void(std::vector<WireWitness>&)>& tamper = {}) const {
    std::vector<typename LogicT::v8> in(s.in.size());
    for (size_t i = 0; i < in.size(); ++i) {
      in[i] = l_.vbit8(s.in[i]);
    }
    typename Sha::v512 target;
    for (size_t i = 0; i < 512; ++i) {
      target[i] = l_.bit(s.target_bit(i));
    }
    std::vector<WireWitness> bw(s.max());
    for (size_t b = 0; b < s.max(); ++b) {
      for (size_t i = 0; i < 64; ++i) bw[b].outw[i] = pack(s.bw[b].outw[i]);
      for (size_t i = 0; i < 80; ++i) bw[b].oute[i] = pack(s.bw[b].oute[i]);
      for (size_t i = 0; i < 80; ++i) bw[b].outa[i] = pack(s.bw[b].outa[i]);
      for (size_t i = 0; i < 8; ++i) bw[b].h1[i] = pack(s.bw[b].h1[i]);
    }
    if (tamper) {
      tamper(bw);
    }
    sha_.assert_message_hash(s.max(), l_.vbit8(s.nb), in.data(), target,
                             bw.data());
    return !bk_.assertion_failed();
  }

 private:
  typename Sha::packed_v64 pack(uint64_t x) const {
    return l_.konst(FlatSHA512Witness::pack<Field, kPluckerSize>(x, F_));
  }

  const Field& F_;
  const Backend bk_;
  const LogicT l_;
  const Sha sha_;
};

TEST(FlatSHA512, WitnessMatchesOpenSSL) {
  for (size_t n = 0; n <= 520; ++n) {
    Statement s(message(n), 5);
    EXPECT_EQ(s.nb, (n + 17 + 127) / 128);
    for (size_t i = 0; i < 512; ++i) {
      bool bit = (s.bw[s.nb - 1].h1[7 - i / 64] >> (i % 64)) & 1;
      ASSERT_EQ(bit, s.target_bit(i)) << "n=" << n << " i=" << i;
    }
  }
}

// Examples from FIPS 180-2, appendix C, and the hash of the empty string.
TEST(FlatSHA512, KnownAnswers) {
  const struct {
    std::string msg, hash;
  } kTests[] = {
      {"",
       "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
       "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"},
      {"abc",
       "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
       "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"},
      {"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn"
       "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
       "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
       "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"},
  };
  const Gf gf;
  const Evaluator<Gf> eval_gf(gf);
  const Evaluator<Fp256Base> eval_p256(p256_base);
  for (const auto& t : kTests) {
    Statement s(std::vector<uint8_t>(t.msg.begin(), t.msg.end()), 2);
    s.target = hash_of_hex(t.hash);
    EXPECT_TRUE(eval_gf.accepts(s));
    EXPECT_TRUE(eval_p256.accepts(s));
  }
}

template <class Field>
void test_lengths(const Field& F) {
  const Evaluator<Field> eval(F);
  for (size_t n : {0, 1, 111, 112, 127, 128, 129, 239, 240, 256, 367}) {
    EXPECT_TRUE(eval.accepts(Statement(message(n), 3))) << "n=" << n;
  }
}

TEST(FlatSHA512, LengthsGF2_128) { test_lengths(Gf()); }
TEST(FlatSHA512, LengthsP256) { test_lengths(p256_base); }

template <class Field>
void test_rejects_tampering(const Field& F) {
  const Evaluator<Field> eval(F);
  const Statement good(message(20), 1);
  ASSERT_TRUE(eval.accepts(good));

  // Any single wrong intermediate word.
  auto flip = [&](const std::function<uint64_t&(Statement&)>& word, size_t i) {
    Statement s = good;
    word(s) ^= uint64_t{1} << (i * 29 % 64);
    EXPECT_FALSE(eval.accepts(s)) << "i=" << i;
  };
  for (size_t i = 0; i < 64; ++i) {
    flip([i](Statement& s) -> uint64_t& { return s.bw[0].outw[i]; }, i);
  }
  for (size_t i = 0; i < 80; ++i) {
    flip([i](Statement& s) -> uint64_t& { return s.bw[0].oute[i]; }, i);
    flip([i](Statement& s) -> uint64_t& { return s.bw[0].outa[i]; }, i);
  }
  for (size_t i = 0; i < 8; ++i) {
    flip([i](Statement& s) -> uint64_t& { return s.bw[0].h1[i]; }, i);
  }

  // Wrong message or hash.
  for (size_t i = 0; i < 128; ++i) {
    Statement s = good;
    s.in[i] ^= 1u << (i % 8);
    EXPECT_FALSE(eval.accepts(s)) << "i=" << i;
  }
  for (size_t i = 0; i < 64; ++i) {
    Statement s = good;
    s.target[i] ^= 1u << (i % 8);
    EXPECT_FALSE(eval.accepts(s)) << "i=" << i;
  }

  // A packed witness that encodes no bits at all.
  EXPECT_FALSE(eval.accepts(
      good, [&](auto& bw) { bw[0].oute[7][3].e = F.of_scalar(1000); }));
}

TEST(FlatSHA512, RejectsTamperingGF2_128) { test_rejects_tampering(Gf()); }
TEST(FlatSHA512, RejectsTamperingP256) { test_rejects_tampering(p256_base); }

// Computes one block like FlatSHA512Witness, except that the word number
// "fault" of the witness is wrong.  All words after it, including the hash,
// are consistent with the wrong word, so that exactly one assertion fails.
Statement forged_statement(const Statement& good, size_t fault) {
  auto rotr = [](uint64_t x, size_t b) { return (x >> b) | (x << (64 - b)); };
  Statement s = good;
  size_t pos = 0;
  auto word = [&](uint64_t x) {
    return pos++ == fault ? x ^ (uint64_t{1} << (fault * 29 % 64)) : x;
  };

  uint64_t w[80] = {};
  for (size_t i = 0; i < 128; ++i) {
    w[i / 8] = (w[i / 8] << 8) | s.in[i];
  }
  for (size_t i = 16; i < 80; ++i) {
    uint64_t x = w[i - 15], y = w[i - 2];
    s.bw[0].outw[i - 16] = w[i] =
        word(w[i - 16] + (rotr(x, 1) ^ rotr(x, 8) ^ (x >> 7)) + w[i - 7] +
             (rotr(y, 19) ^ rotr(y, 61) ^ (y >> 6)));
  }

  uint64_t v[8];
  std::copy(kSha512Initial, kSha512Initial + 8, v);
  for (size_t t = 0; t < 80; ++t) {
    uint64_t a = v[0], e = v[4];
    uint64_t t1 = v[7] + (rotr(e, 14) ^ rotr(e, 18) ^ rotr(e, 41)) +
                  ((e & v[5]) ^ (~e & v[6])) + kSha512Round[t] + w[t];
    uint64_t t2 = (rotr(a, 28) ^ rotr(a, 34) ^ rotr(a, 39)) +
                  ((a & v[1]) ^ (a & v[2]) ^ (v[1] & v[2]));
    std::copy_backward(v, v + 7, v + 8);
    s.bw[0].oute[t] = v[4] = word(v[4] + t1);
    s.bw[0].outa[t] = v[0] = word(t1 + t2);
  }

  for (size_t i = 0; i < 8; ++i) {
    uint64_t h = s.bw[0].h1[i] = word(kSha512Initial[i] + v[i]);
    for (size_t j = 0; j < 8; ++j) {
      s.target[8 * i + j] = h >> (56 - 8 * j);
    }
  }
  return s;
}

template <class Field>
void test_rejects_forgery(const Field& F) {
  constexpr size_t kWords = 64 + 2 * 80 + 8;
  const Evaluator<Field> eval(F);
  const Statement good(message(20), 1);
  EXPECT_TRUE(eval.accepts(forged_statement(good, kWords)));
  for (size_t fault = 0; fault < kWords; ++fault) {
    EXPECT_FALSE(eval.accepts(forged_statement(good, fault)))
        << "fault=" << fault;
  }
}

TEST(FlatSHA512, RejectsForgeryGF2_128) { test_rejects_forgery(Gf()); }
TEST(FlatSHA512, RejectsForgeryP256) { test_rejects_forgery(p256_base); }

template <class Field>
void test_rejects_block_count(const Field& F) {
  const Evaluator<Field> eval(F);
  const Statement good(message(150), 3);
  ASSERT_EQ(good.nb, 2);
  ASSERT_TRUE(eval.accepts(good));
  for (size_t nb = 0; nb < 256; ++nb) {
    Statement s = good;
    s.nb = nb;
    EXPECT_EQ(eval.accepts(s), nb == 2) << "nb=" << nb;
  }

  // Selecting no block at all must not prove an all-zero hash.
  Statement zero = good;
  std::fill(zero.in.begin(), zero.in.end(), 0);
  zero.target.fill(0);
  const uint64_t kZeroBlock[16] = {};
  const uint64_t* H = kSha512Initial;
  for (auto& bw : zero.bw) {
    FlatSHA512Witness::transform_and_witness_block(kZeroBlock, H, bw);
    H = bw.h1;
  }
  for (size_t nb : {0, 4, 255}) {
    zero.nb = nb;
    EXPECT_FALSE(eval.accepts(zero)) << "nb=" << nb;
  }

  // Data after the last block.
  Statement tail(message(20), 2);
  tail.in[200] = 1;
  uint64_t block[16] = {};
  block[(200 - 128) / 8] = uint64_t{1} << 56;
  FlatSHA512Witness::transform_and_witness_block(block, tail.bw[0].h1,
                                                 tail.bw[1]);
  EXPECT_FALSE(eval.accepts(tail));
}

TEST(FlatSHA512, RejectsBlockCountGF2_128) { test_rejects_block_count(Gf()); }
TEST(FlatSHA512, RejectsBlockCountP256) { test_rejects_block_count(p256_base); }

// BitAdder represents x as X^x, which is injective on sums of seven 64-bit
// words because X generates the multiplicative group of GF(2^128).
TEST(FlatSHA512, GF2_128GeneratorOrder) {
  const Gf F;
  auto pow = [&](std::array<uint64_t, 2> e) {
    auto r = F.one();
    for (size_t i = 128; i-- > 0;) {
      r = F.mulf(r, r);
      if ((e[i / 64] >> (i % 64)) & 1) {
        r = F.mulf(r, F.x());
      }
    }
    return r;
  };
  for (uint64_t q : {uint64_t{3}, uint64_t{5}, uint64_t{17}, uint64_t{257},
                     uint64_t{641}, uint64_t{65537}, uint64_t{274177},
                     uint64_t{6700417}, uint64_t{67280421310721}}) {
    // Long division of 2^128 - 1 by q.
    std::array<uint64_t, 2> e = {0, 0};
    uint64_t rem = 0;
    for (size_t i = 128; i-- > 0;) {
      rem = 2 * rem + 1;
      if (rem >= q) {
        rem -= q;
        e[i / 64] |= uint64_t{1} << (i % 64);
      }
    }
    ASSERT_EQ(rem, 0) << "q=" << q;
    EXPECT_NE(pow(e), F.one()) << "q=" << q;
  }
}

// ===================== Zero-knowledge proofs ==================

// Public inputs: the hash.  Private inputs: everything else.
template <class Field, size_t kPlucker>
std::unique_ptr<Circuit<Field>> make_circuit(size_t max, const Field& F) {
  using LogicT = Logic<Field, CompilerBackend<Field>>;
  using Sha = FlatSHA512Circuit<LogicT, kPlucker>;
  QuadCircuit<Field> Q(F);
  const CompilerBackend<Field> cbk(&Q);
  const LogicT lc(&cbk, F);
  const Sha sha(lc);

  auto target = lc.template vinput<512>();
  Q.private_input();
  auto nb = lc.template vinput<8>();
  std::vector<typename LogicT::v8> in(128 * max);
  for (auto& x : in) {
    x = lc.template vinput<8>();
  }
  std::vector<typename Sha::BlockWitness> bw(max);
  for (auto& x : bw) {
    x.input(lc);
  }
  // All inputs are in the subfield of GF(2^128), which shortens the proof.
  Q.begin_full_field();
  sha.assert_message_hash(max, nb, in.data(), target, bw.data());
  auto circuit = Q.mkcircuit(1);
  dump_info("sha512", max, Q);
  return circuit;
}

template <class Field>
std::unique_ptr<Dense<Field>> public_input(const Circuit<Field>& c,
                                           const Statement& s, const Field& F) {
  auto pub = std::make_unique<Dense<Field>>(1, c.npub_in);
  DenseFiller<Field> filler(*pub);
  filler.push_back(F.one());
  for (size_t i = 0; i < 512; ++i) {
    filler.push_back(s.target_bit(i), 1, F);
  }
  return pub;
}

template <class Field, size_t kPlucker>
std::unique_ptr<Dense<Field>> all_inputs(const Circuit<Field>& c,
                                         const Statement& s, const Field& F) {
  auto W = std::make_unique<Dense<Field>>(1, c.ninputs);
  DenseFiller<Field> filler(*W);
  filler.push_back(F.one());
  for (size_t i = 0; i < 512; ++i) {
    filler.push_back(s.target_bit(i), 1, F);
  }
  filler.push_back(s.nb, 8, F);
  for (uint8_t x : s.in) {
    filler.push_back(x, 8, F);
  }
  for (const auto& bw : s.bw) {
    bw.template fill<kPlucker>(filler, F);
  }
  check(filler.size() == c.ninputs, "filler.size() == c.ninputs");
  return W;
}

using GfRSFactory = LCH14ReedSolomonFactory<Gf>;

bool prove(ZkProof<Gf>& proof, const Circuit<Gf>& c, const Statement& s,
           const GfRSFactory& rsf, const Gf& F) {
  auto W = all_inputs<Gf, kPluckerSize>(c, s, F);
  Transcript tp((uint8_t*)"sha512", 6, kVersion);
  SecureRandomEngine rng;
  ZkProver<Gf, GfRSFactory> prover(c, F, rsf);
  prover.commit(proof, *W, tp, rng);
  return prover.prove(proof, *W, tp);
}

bool verify(const ZkProof<Gf>& proof, const Circuit<Gf>& c, const Statement& s,
            const GfRSFactory& rsf, const Gf& F) {
  auto pub = public_input<Gf>(c, s, F);
  ZkVerifier<Gf, GfRSFactory> verifier(c, rsf, kLigeroRate, kLigeroNreq, F);
  Transcript tv((uint8_t*)"sha512", 6, kVersion);
  verifier.recv_commitment(proof, tv);
  return verifier.verify(proof, *pub, tv);
}

TEST(FlatSHA512, ZkProverVerifier) {
  const Gf F;
  const GfRSFactory rsf(F);
  auto c = make_circuit<Gf, kPluckerSize>(2, F);
  const Statement s(message(150), 2);

  ZkProof<Gf> zkpr(*c, kLigeroRate, kLigeroNreq);
  ASSERT_TRUE(prove(zkpr, *c, s, rsf, F));

  std::vector<uint8_t> bytes;
  zkpr.write(bytes, F);
  log(INFO, "sha512 proof: %zu bytes", bytes.size());
  ZkProof<Gf> zkpv(*c, kLigeroRate, kLigeroNreq);
  ReadBuffer rb(bytes);
  ASSERT_TRUE(zkpv.read(rb, F));
  EXPECT_TRUE(verify(zkpv, *c, s, rsf, F));

  Statement other = s;
  other.target[0] ^= 1;
  EXPECT_FALSE(verify(zkpv, *c, other, rsf, F));

  ZkProof<Gf> bad(*c, kLigeroRate, kLigeroNreq);
  EXPECT_FALSE(prove(bad, *c, other, rsf, F));
}

TEST(FlatSHA512, CircuitSize) {
  const Gf F;
  make_circuit<Gf, 1>(1, F);
  make_circuit<Gf, 2>(1, F);
  make_circuit<Gf, 3>(1, F);
  make_circuit<Gf, 4>(1, F);
  make_circuit<Fp256Base, 2>(1, p256_base);
}

// ===================== Benchmarks ==============================

void BM_Sha512ZkProver(benchmark::State& state) {
  set_log_level(ERROR);
  const Gf F;
  const GfRSFactory rsf(F);
  const size_t max = state.range(0);
  auto c = make_circuit<Gf, kPluckerSize>(max, F);
  const Statement s(message(128 * max - 17), max);
  for (auto _ : state) {
    ZkProof<Gf> proof(*c, kLigeroRate, kLigeroNreq);
    check(prove(proof, *c, s, rsf, F), "prove");
    benchmark::DoNotOptimize(proof);
  }
}
BENCHMARK(BM_Sha512ZkProver)
    ->RangeMultiplier(2)
    ->Range(1, 32)
    ->Unit(benchmark::kMillisecond);

void BM_Sha512ZkVerifier(benchmark::State& state) {
  set_log_level(ERROR);
  const Gf F;
  const GfRSFactory rsf(F);
  const size_t max = state.range(0);
  auto c = make_circuit<Gf, kPluckerSize>(max, F);
  const Statement s(message(128 * max - 17), max);
  ZkProof<Gf> proof(*c, kLigeroRate, kLigeroNreq);
  check(prove(proof, *c, s, rsf, F), "prove");
  for (auto _ : state) {
    check(verify(proof, *c, s, rsf, F), "verify");
  }
}
BENCHMARK(BM_Sha512ZkVerifier)
    ->RangeMultiplier(2)
    ->Range(1, 32)
    ->Unit(benchmark::kMillisecond);

}  // namespace
}  // namespace proofs
