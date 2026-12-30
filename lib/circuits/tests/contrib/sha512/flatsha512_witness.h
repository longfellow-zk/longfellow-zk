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

#ifndef PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_FLATSHA512_WITNESS_H_
#define PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_FLATSHA512_WITNESS_H_

#include <stddef.h>
#include <stdint.h>

#include <array>

#include "arrays/dense.h"
#include "circuits/logic/bit_plucker_encoder.h"

namespace proofs {

class FlatSHA512Witness {
 public:
  template <class Field, size_t kPluckerSize>
  using packed_v64 =
      std::array<typename Field::Elt, (64 + kPluckerSize - 1) / kPluckerSize>;

  template <class Field, size_t kPluckerSize>
  static packed_v64<Field, kPluckerSize> pack(uint64_t x, const Field& F) {
    const BitPluckerEncoder<Field, kPluckerSize> enc(F);
    packed_v64<Field, kPluckerSize> r;
    for (auto& e : r) {
      e = enc.encode(x & ((1u << kPluckerSize) - 1));
      x >>= kPluckerSize;
    }
    return r;
  }

  struct BlockWitness {
    uint64_t outw[64];
    uint64_t oute[80];
    uint64_t outa[80];
    uint64_t h1[8];

    // Fills the inputs declared by FlatSHA512Circuit::BlockWitness::input().
    template <size_t kPluckerSize, class Field>
    void fill(DenseFiller<Field>& filler, const Field& F) const {
      auto push = [&](uint64_t x) {
        filler.push_back(pack<Field, kPluckerSize>(x, F));
      };
      for (uint64_t x : outw) push(x);
      for (size_t t = 0; t < 80; ++t) {
        push(oute[t]);
        push(outa[t]);
      }
      for (uint64_t x : h1) push(x);
    }
  };

  static void transform_and_witness_block(const uint64_t in[16],
                                          const uint64_t H0[8],
                                          BlockWitness& bw);

  // Pads msg into in[] and computes the witness of all max blocks.  numb is
  // the number of blocks that the padded message occupies; the remaining
  // blocks are zero.  The padded message must fit into max <= 255 blocks.
  static void transform_and_witness_message(size_t n, const uint8_t msg[/*n*/],
                                            size_t max, uint8_t& numb,
                                            uint8_t in[/* 128*max */],
                                            BlockWitness bw[/*max*/]);
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_FLATSHA512_WITNESS_H_
