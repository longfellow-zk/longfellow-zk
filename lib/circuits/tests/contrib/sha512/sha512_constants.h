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

#ifndef PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_SHA512_CONSTANTS_H_
#define PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_SHA512_CONSTANTS_H_

#include <cstdint>

namespace proofs {

// FIPS 180-4, sections 4.2.3 and 5.3.5.
extern const uint64_t kSha512Round[80];
extern const uint64_t kSha512Initial[8];

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_CIRCUITS_TESTS_CONTRIB_SHA512_SHA512_CONSTANTS_H_
