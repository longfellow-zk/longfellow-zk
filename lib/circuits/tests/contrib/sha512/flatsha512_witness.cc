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

#include "circuits/tests/contrib/sha512/flatsha512_witness.h"

#include <stddef.h>
#include <stdint.h>

#include <algorithm>

#include "circuits/tests/contrib/sha512/sha512_constants.h"
#include "util/ceildiv.h"
#include "util/panic.h"

namespace proofs {
namespace {

uint64_t rotr(uint64_t x, size_t b) { return (x >> b) | (x << (64 - b)); }

uint64_t Ch(uint64_t x, uint64_t y, uint64_t z) { return (x & y) ^ (~x & z); }

uint64_t Maj(uint64_t x, uint64_t y, uint64_t z) {
  return (x & y) ^ (x & z) ^ (y & z);
}

// FIPS 180-4, section 4.1.3.
uint64_t Sigma0(uint64_t x) { return rotr(x, 28) ^ rotr(x, 34) ^ rotr(x, 39); }
uint64_t Sigma1(uint64_t x) { return rotr(x, 14) ^ rotr(x, 18) ^ rotr(x, 41); }
uint64_t sigma0(uint64_t x) { return rotr(x, 1) ^ rotr(x, 8) ^ (x >> 7); }
uint64_t sigma1(uint64_t x) { return rotr(x, 19) ^ rotr(x, 61) ^ (x >> 6); }

uint64_t ru64be(const uint8_t* d) {
  uint64_t r = 0;
  for (size_t i = 0; i < 8; ++i) {
    r = (r << 8) | d[i];
  }
  return r;
}

void wu64be(uint8_t* d, uint64_t n) {
  for (size_t i = 0; i < 8; ++i) {
    d[7 - i] = (n >> (8 * i)) & 0xffu;
  }
}

}  // namespace

void FlatSHA512Witness::transform_and_witness_block(const uint64_t in[16],
                                                    const uint64_t H0[8],
                                                    BlockWitness& bw) {
  uint64_t w[80];
  std::copy(in, in + 16, w);
  for (size_t i = 16; i < 80; ++i) {
    bw.outw[i - 16] = w[i] =
        sigma1(w[i - 2]) + w[i - 7] + sigma0(w[i - 15]) + w[i - 16];
  }

  uint64_t s[8];
  std::copy(H0, H0 + 8, s);
  for (size_t t = 0; t < 80; ++t) {
    uint64_t t1 =
        s[7] + Sigma1(s[4]) + Ch(s[4], s[5], s[6]) + kSha512Round[t] + w[t];
    uint64_t t2 = Sigma0(s[0]) + Maj(s[0], s[1], s[2]);
    std::copy_backward(s, s + 7, s + 8);
    bw.oute[t] = s[4] = s[4] + t1;
    bw.outa[t] = s[0] = t1 + t2;
  }

  for (size_t i = 0; i < 8; ++i) {
    bw.h1[i] = H0[i] + s[i];
  }
}

void FlatSHA512Witness::transform_and_witness_message(
    size_t n, const uint8_t msg[/*n*/], size_t max, uint8_t& numb,
    uint8_t in[/* 128*max */], BlockWitness bw[/*max*/]) {
  // The padding is one 0x80 byte, zeroes, and a 16-byte bit length.
  size_t nblocks = ceildiv<size_t>(n + 1 + 16, 128);
  check(max <= 255, "max <= 255");
  check(nblocks <= max, "message does not fit into max blocks");
  numb = static_cast<uint8_t>(nblocks);

  std::fill(in, in + 128 * max, 0);
  std::copy(msg, msg + n, in);
  in[n] = 0x80;
  wu64be(&in[128 * nblocks - 8], static_cast<uint64_t>(n) * 8);

  const uint64_t* H = kSha512Initial;
  for (size_t b = 0; b < max; ++b) {
    uint64_t block[16];
    for (size_t i = 0; i < 16; ++i) {
      block[i] = ru64be(&in[128 * b + 8 * i]);
    }
    transform_and_witness_block(block, H, bw[b]);
    H = bw[b].h1;
  }
}

}  // namespace proofs
