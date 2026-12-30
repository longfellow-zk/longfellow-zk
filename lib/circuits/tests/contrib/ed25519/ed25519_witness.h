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

#ifndef PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_ED25519_WITNESS_H_
#define PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_ED25519_WITNESS_H_

#include <stddef.h>
#include <stdint.h>

#include <array>

#include "arrays/dense.h"
#include "circuits/tests/contrib/ed25519/edwards25519.h"

namespace proofs {

// Witness for Ed25519Circuit.  The computation is not constant-time.
class Ed25519Witness {
 public:
  using Field = Edwards25519::Field;
  using Point = Edwards25519::Point;
  using Bytes32 = std::array<uint8_t, 32>;

  // sums[w] is the sum of the first w + 1 windows of the scalar.
  std::array<Point, Edwards25519::kWindows> sums;

  // h is the first half of the SHA-512 hash of the private key.
  static Bytes32 clamp(Bytes32 h) {
    h[0] &= 0xf8;
    h[31] = (h[31] & 0x7f) | 0x40;
    return h;
  }

  // Computes scalar * B, where the scalar is little-endian.
  void compute(const Bytes32& scalar, const Edwards25519& ec) {
    static_assert(Edwards25519::kWindowBits == 4);
    Point p = ec.identity();
    for (size_t w = 0; w < sums.size(); ++w) {
      size_t digit = (scalar[w / 2] >> (4 * (w % 2))) & 0xf;
      sums[w] = p = ec.add(p, ec.base_multiple(w, digit));
    }
  }

  // RFC 8032, section 5.1.2.
  Bytes32 encoded(const Field& F) const {
    Bytes32 r;
    F.to_bytes_field(r.data(), sums.back().y);
    r[31] |= F.from_montgomery(sums.back().x).bit(0) << 7;
    return r;
  }

  // Fills the inputs declared by Ed25519Circuit::Witness::input().
  void fill(DenseFiller<Field>& filler, const Field& F) const {
    for (size_t w = 1; w + 1 < sums.size(); ++w) {
      filler.push_back(sums[w].x);
      filler.push_back(sums[w].y);
    }
    auto x = F.from_montgomery(sums.back().x);
    for (size_t i = 0; i < 255; ++i) {
      filler.push_back(F.of_scalar(x.bit(i)));
    }
  }
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_ED25519_WITNESS_H_
