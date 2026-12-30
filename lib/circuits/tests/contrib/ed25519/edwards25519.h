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

#ifndef PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_EDWARDS25519_H_
#define PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_EDWARDS25519_H_

#include <stddef.h>
#include <stdint.h>

#include <vector>

#include "algebra/fp.h"

namespace proofs {

// The field with p = 2^255 - 19 elements.
class Fp25519 : public Fp<4, true> {
 public:
  Fp25519()
      : Fp<4, true>(
            "0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffff"
            "fffffffed") {}
};

// The curve -x^2 + y^2 = 1 + d x^2 y^2 of RFC 8032, in affine coordinates.
// Since -1 is a square and d is not, the addition law has no exceptional
// cases: the denominators are nonzero for all pairs of points on the curve.
class Edwards25519 {
 public:
  using Field = Fp25519;
  using Elt = Field::Elt;
  using Nat = Field::N;

  static constexpr size_t kBits = 256;
  static constexpr size_t kWindowBits = 4;
  static constexpr size_t kWindows = kBits / kWindowBits;
  static constexpr size_t kWindowSize = 1 << kWindowBits;

  struct Point {
    Elt x, y;
    bool operator==(const Point& p) const { return x == p.x && y == p.y; }
  };

  const Field& f_;
  const Elt d_;

  explicit Edwards25519(const Field& F)
      : f_(F),
        d_(F.of_string(
            "0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4d"
            "ca135978a3")),
        table_(kWindows * kWindowSize) {
    Point p = {
        F.of_string("0x216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9"
                    "562d608f25d51a"),
        F.of_string("0x66666666666666666666666666666666666666666666666666"
                    "66666666666658")};
    for (size_t w = 0; w < kWindows; ++w) {
      Point q = identity();
      for (size_t i = 0; i < kWindowSize; ++i) {
        table_[w * kWindowSize + i] = q;
        q = add(q, p);
      }
      p = q;
    }
  }

  Point identity() const { return {f_.zero(), f_.one()}; }
  const Point& base() const { return base_multiple(0, 1); }

  // i * 16^w * B, where B is the base point.
  const Point& base_multiple(size_t w, size_t i) const {
    return table_[w * kWindowSize + i];
  }

  Point add(const Point& p, const Point& q) const {
    const Field& F = f_;
    Elt xx = F.mulf(p.x, q.x), yy = F.mulf(p.y, q.y);
    Elt k = F.mulf(d_, F.mulf(xx, yy));
    Elt x = F.addf(F.mulf(p.x, q.y), F.mulf(p.y, q.x));
    Elt y = F.addf(yy, xx);
    return {F.mulf(x, F.invertf(F.addf(F.one(), k))),
            F.mulf(y, F.invertf(F.subf(F.one(), k)))};
  }

  bool is_on_curve(const Point& p) const {
    const Field& F = f_;
    Elt xx = F.mulf(p.x, p.x), yy = F.mulf(p.y, p.y);
    return F.subf(yy, xx) == F.addf(F.one(), F.mulf(d_, F.mulf(xx, yy)));
  }

 private:
  std::vector<Point> table_;
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_EDWARDS25519_H_
