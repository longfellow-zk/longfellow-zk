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

#ifndef PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_ED25519_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_ED25519_CIRCUIT_H_

#include <stddef.h>

#include <array>

#include "circuits/tests/contrib/ed25519/edwards25519.h"

namespace proofs {

// Derivation of an Ed25519 public key (RFC 8032, section 5.1.5) over the
// native field of the curve.
//
// The scalar is split into 64 windows of 4 bits, and the public key is the sum
// of one constant multiple of the base point per window, so that the circuit
// needs no doublings.  The prover supplies the partial sums, and the circuit
// checks all additions in parallel.
//
// All bit vectors are little-endian: bit i is bit i % 8 of byte i / 8.
template <class Logic>
class Ed25519Circuit {
 public:
  using BitW = typename Logic::BitW;
  using EltW = typename Logic::EltW;
  using Elt = typename Logic::Elt;
  using v256 = typename Logic::v256;
  using v255 = typename Logic::template bitvec<255>;
  static constexpr size_t kWindows = Edwards25519::kWindows;

  struct Witness {
    // Partial sums, except for the first and the last one, which the circuit
    // computes from the scalar and from the public key.
    EltW x[kWindows - 2], y[kWindows - 2];
    // The x coordinate of the public key.
    v255 pk_x;

    void input(const Logic& lc) {
      for (size_t w = 0; w < kWindows - 2; ++w) {
        x[w] = lc.eltw_input();
        y[w] = lc.eltw_input();
      }
      pk_x = lc.template vinput<255>();
    }
  };

  Ed25519Circuit(const Logic& l, const Edwards25519& ec) : l_(l), ec_(ec) {
    Elt x = l_.one();
    for (auto& p : pow2_) {
      p = x;
      x = l_.addf(x, x);
    }
  }

  // Asserts that pk encodes the public key whose private scalar comes from h,
  // the first half of the SHA-512 hash of the private key.  The caller must
  // ensure that h and pk consist of bits.
  void assert_public_key(const v256& h, const v256& pk,
                         const Witness& w) const {
    assert_base_multiple(clamp(h), pk, w);
  }

  // Asserts that pk encodes s * B.
  void assert_base_multiple(const v256& s, const v256& pk,
                            const Witness& w) const {
    const v255 pk_y = l_.template slice<0, 255>(pk);
    // Reject the encodings x + p and y + p.  Besides being invalid, x + p has
    // the wrong parity.
    assert_canonical(w.pk_x);
    assert_canonical(pk_y);
    l_.assert_eq(w.pk_x[0], pk[255]);

    PointW sum = base_multiple(0, s);
    for (size_t i = 1; i < kWindows; ++i) {
      PointW next = i < kWindows - 1
                        ? PointW{w.x[i - 1], w.y[i - 1]}
                        : PointW{as_element(w.pk_x), as_element(pk_y)};
      assert_sum(next, sum, base_multiple(i, s));
      sum = next;
    }
  }

  v256 clamp(const v256& h) const {
    v256 s(h);
    s[0] = s[1] = s[2] = s[255] = l_.bit(0);
    s[254] = l_.bit(1);
    return s;
  }

 private:
  struct PointW {
    EltW x, y;
  };

  const Logic& l_;
  const Edwards25519& ec_;
  std::array<Elt, 255> pow2_;

  // Asserts that r = p + q.  If p and q are on the curve then the denominators
  // of the addition law are nonzero, and thus r is unique and on the curve.
  void assert_sum(const PointW& r, const PointW& p, const PointW& q) const {
    EltW xx = l_.mul(p.x, q.x);
    EltW yy = l_.mul(p.y, q.y);
    EltW k = l_.mul(ec_.d_, xx, yy);
    // r.x * (1 + k) = p.x * q.y + p.y * q.x
    l_.assert_eq(l_.add(r.x, l_.mul(r.x, k)),
                 l_.add(l_.mul(p.x, q.y), l_.mul(p.y, q.x)));
    // r.y * (1 - k) = p.y * q.y + p.x * q.x
    l_.assert_eq(l_.sub(r.y, l_.mul(r.y, k)), l_.add(yy, xx));
  }

  // Returns s[4w + 3 : 4w] * 16^w * B.
  PointW base_multiple(size_t w, const v256& s) const {
    static_assert(Edwards25519::kWindowBits == 4);
    // Interpolate the table with a multilinear polynomial in the four bits.
    std::array<Edwards25519::Point, 16> c;
    for (size_t i = 0; i < 16; ++i) {
      c[i] = ec_.base_multiple(w, i);
    }
    for (size_t bit = 1; bit < 16; bit *= 2) {
      for (size_t i = 0; i < 16; ++i) {
        if (i & bit) {
          c[i].x = l_.f_.subf(c[i].x, c[i ^ bit].x);
          c[i].y = l_.f_.subf(c[i].y, c[i ^ bit].y);
        }
      }
    }

    const BitW* b = &s[4 * w];
    const EltW one = l_.konst(l_.one());
    const EltW lo[4] = {one, l_.eval(b[0]), l_.eval(b[1]),
                        l_.eval(l_.land(b[0], b[1]))};
    const EltW hi[4] = {one, l_.eval(b[2]), l_.eval(b[3]),
                        l_.eval(l_.land(b[2], b[3]))};
    PointW r = {l_.konst(l_.zero()), l_.konst(l_.zero())};
    for (size_t i = 0; i < 16; ++i) {
      r.x = l_.add(r.x, l_.mul(c[i].x, lo[i % 4], hi[i / 4]));
      r.y = l_.add(r.y, l_.mul(c[i].y, lo[i % 4], hi[i / 4]));
    }
    return r;
  }

  EltW as_element(const v255& v) const {
    EltW r = l_.konst(l_.zero());
    for (size_t i = 0; i < 255; ++i) {
      r = l_.axpy(r, pow2_[i], l_.eval(v[i]));
    }
    return r;
  }

  // Asserts that v < p.
  void assert_canonical(const v255& v) const {
    v255 p;
    for (size_t i = 0; i < 255; ++i) {
      p[i] = l_.bit(l_.f_.m_.bit(i));
    }
    l_.assert1(l_.vlt(v, p));
  }
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_ED25519_ED25519_CIRCUIT_H_
