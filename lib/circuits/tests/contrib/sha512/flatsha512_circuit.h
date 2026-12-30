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

#ifndef PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_FLATSHA512_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_FLATSHA512_CIRCUIT_H_

#include <stddef.h>

#include <array>
#include <cstdint>
#include <vector>

#include "circuits/logic/bit_adder.h"
#include "circuits/logic/bit_plucker.h"
#include "circuits/tests/contrib/sha512/sha512_constants.h"

namespace proofs {

// SHA-512 (FIPS 180-4), in the style of FlatSHA256Circuit: the rounds are
// checked in parallel, and the prover supplies the intermediate round values
// as witnesses.  Witness words are packed kPluckerSize bits per field element.
//
// Additions modulo 2^64 use BitAdder<Logic, 64> on sums of at most seven
// words, so the field must either have a characteristic larger than 7 * 2^64,
// or be GF(2^128) with x of order larger than 7 * 2^64.
template <class Logic, size_t kPluckerSize>
class FlatSHA512Circuit {
  using Field = typename Logic::Field;
  static_assert(Field::kCharacteristicTwo || Field::kSubFieldBytes > 8,
                "sums of 64-bit words overflow the field");

 public:
  using v8 = typename Logic::v8;
  using v64 = typename Logic::v64;
  using v512 = typename Logic::template bitvec<512>;
  using EltW = typename Logic::EltW;
  using Plucker = BitPlucker<Logic, kPluckerSize>;

  static constexpr size_t kBlockBytes = 128;
  static constexpr size_t kNv64Elts = (64 + kPluckerSize - 1) / kPluckerSize;
  using packed_v64 = std::array<EltW, kNv64Elts>;

  struct BlockWitness {
    packed_v64 outw[64];
    packed_v64 oute[80];
    packed_v64 outa[80];
    packed_v64 h1[8];

    void input(const Logic& lc) {
      for (auto& x : outw) x = packed_input(lc);
      for (size_t t = 0; t < 80; ++t) {
        oute[t] = packed_input(lc);
        outa[t] = packed_input(lc);
      }
      for (auto& x : h1) x = packed_input(lc);
    }
  };

  explicit FlatSHA512Circuit(const Logic& l) : l_(l), bp_(l_) {}

  static packed_v64 packed_input(const Logic& lc) {
    return Plucker::template packed_input<packed_v64>(lc);
  }

  // Asserts that bw is the compression of the block in[] from the chaining
  // value H0[].  The output chaining value is bw.h1.
  void assert_transform_block(const v64 in[16], const v64 H0[8],
                              const BlockWitness& bw) const {
    const Logic& L = l_;  // shorthand
    const BitAdder<Logic, 64> BA(L);

    std::vector<v64> w(80);
    for (size_t i = 0; i < 16; ++i) {
      w[i] = in[i];
    }
    for (size_t i = 16; i < 80; ++i) {
      w[i] = unpack(bw.outw[i - 16]);
      BA.assert_eqmod(
          w[i],
          BA.add({sigma1(w[i - 2]), w[i - 7], sigma0(w[i - 15]), w[i - 16]}),
          4);
    }

    v64 a(H0[0]), b(H0[1]), c(H0[2]), d(H0[3]);
    v64 e(H0[4]), f(H0[5]), g(H0[6]), h(H0[7]);

    for (size_t t = 0; t < 80; ++t) {
      EltW t1 = BA.add({h, Sigma1(e), L.vCh(e, f, g),
                        L.template vbit<64>(kSha512Round[t]), w[t]});
      EltW t2 = BA.add(Sigma0(a), L.vMaj(a, b, c));

      h = g;
      g = f;
      f = e;
      e = unpack(bw.oute[t]);
      BA.assert_eqmod(e, BA.add(t1, BA.as_field_element(d)), 6);
      d = c;
      c = b;
      b = a;
      a = unpack(bw.outa[t]);
      BA.assert_eqmod(a, BA.add(t1, t2), 7);
    }

    const v64* s[8] = {&a, &b, &c, &d, &e, &f, &g, &h};
    for (size_t i = 0; i < 8; ++i) {
      BA.assert_eqmod(unpack(bw.h1[i]), BA.add(H0[i], *s[i]), 2);
    }
  }

  // Asserts that target is the SHA-512 hash of the first nb blocks of in[],
  // that 1 <= nb <= max, and that the blocks after them are zero.  As in
  // FlatSHA256Circuit, in[] is the message after padding, and the caller is
  // responsible for checking the padding.  target[0] is the least significant
  // bit of the last byte of the hash.
  void assert_message_hash(size_t max, const v8& nb, const v8 in[/* 128*max */],
                           const v512& target,
                           const BlockWitness bw[/*max*/]) const {
    std::vector<v64> H(8);
    for (size_t i = 0; i < 8; ++i) {
      H[i] = l_.template vbit<64>(kSha512Initial[i]);
    }
    for (size_t b = 0; b < max; ++b) {
      std::vector<v64> block(16);
      for (size_t i = 0; i < 16; ++i) {
        block[i] = word_of_be_bytes(&in[kBlockBytes * b + 8 * i]);
      }
      assert_transform_block(block.data(), H.data(), bw[b]);
      for (size_t i = 0; i < 8; ++i) {
        H[i] = unpack(bw[b].h1[i]);
      }
    }
    assert_zero_after(max, nb, in);
    assert_hash(max, nb, target, bw);
  }

  v64 unpack(const packed_v64& x) const { return bp_.template unpack<v64>(x); }

 private:
  const Logic& l_;
  const Plucker bp_;

  // vappend() takes the least significant part first.
  v64 word_of_be_bytes(const v8 b[8]) const {
    auto lo = l_.vappend(l_.vappend(b[7], b[6]), l_.vappend(b[5], b[4]));
    auto hi = l_.vappend(l_.vappend(b[3], b[2]), l_.vappend(b[1], b[0]));
    return l_.vappend(lo, hi);
  }

  void assert_hash(size_t max, const v8& nb, const v512& target,
                   const BlockWitness bw[/*max*/]) const {
    std::vector<EltW> is_last(max);
    for (size_t b = 0; b < max; ++b) {
      is_last[b] = l_.eval(l_.veq(nb, b + 1));
    }
    // Exactly one block is the last one, i.e., 1 <= nb <= max.  Otherwise the
    // soundness would rely on 0 not being a valid encoding of packed bits.
    l_.assert_eq(l_.add(0, max, [&](size_t b) { return is_last[b]; }),
                 l_.konst(l_.one()));

    for (size_t i = 0; i < 8; ++i) {
      packed_v64 x;
      for (size_t k = 0; k < kNv64Elts; ++k) {
        x[k] = l_.add(0, max, [&](size_t b) {
          return l_.mul(is_last[b], bw[b].h1[i][k]);
        });
      }
      v64 hi = unpack(x);
      for (size_t k = 0; k < 64; ++k) {
        l_.assert_eq(hi[k], target[(7 - i) * 64 + k]);
      }
    }
  }

  void assert_zero_after(size_t max, const v8& nb,
                         const v8 in[/* 128*max */]) const {
    for (size_t b = 0; b < max; ++b) {
      auto unused = l_.vleq(nb, b);
      for (size_t j = 0; j < kBlockBytes; ++j) {
        l_.assert_implies(unused, l_.veq(in[kBlockBytes * b + j], 0));
      }
    }
  }

  v64 Sigma0(const v64& x) const {
    return l_.vxor3(l_.vrotr(x, 28), l_.vrotr(x, 34), l_.vrotr(x, 39));
  }
  v64 Sigma1(const v64& x) const {
    return l_.vxor3(l_.vrotr(x, 14), l_.vrotr(x, 18), l_.vrotr(x, 41));
  }
  v64 sigma0(const v64& x) const {
    return l_.vxor3(l_.vrotr(x, 1), l_.vrotr(x, 8), l_.vshr(x, 7));
  }
  v64 sigma1(const v64& x) const {
    return l_.vxor3(l_.vrotr(x, 19), l_.vrotr(x, 61), l_.vshr(x, 6));
  }
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_FLATSHA512_CIRCUIT_H_
