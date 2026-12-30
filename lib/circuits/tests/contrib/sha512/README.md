# SHA-512

An experimental circuit for SHA-512 (FIPS 180-4), modeled on
`circuits/sha/flatsha256_circuit.h`. It has not been audited.

SHA-512 is the hash inside Ed25519, HMAC-SHA512, BIP-32 and SLIP-10, so it is
needed to prove statements about EdDSA keys and about keys derived from a seed.

## Statement

`FlatSHA512Circuit::assert_message_hash(max, nb, in, target, bw)` asserts that

- `1 <= nb <= max`,
- `target` is the SHA-512 hash of the first `nb` 128-byte blocks of `in`,
- the blocks of `in` after the first `nb` are zero.

As in the SHA-256 circuit, `in` is the message *after* padding, and the caller
must check the padding. `assert_transform_block()` exposes one compression with
an arbitrary chaining value, which is what HMAC needs.

## Design

- The 80 rounds are checked in parallel. The prover supplies the words `w[16..79]`,
  `e` and `a` of each round, and the output chaining value.
- Additions modulo 2^64 use `BitAdder<Logic, 64>`. In a prime field the
  characteristic must exceed 7 * 2^64. In GF(2^128) the sum `s` is represented
  as `X^s`, which is injective because `X` has order 2^128 - 1; a test checks
  the order.
- For prime fields, `BitAdder` used to compute `1 << N` in a `uint64_t`, which
  is undefined for `N = 64`. It now computes 2^N in the field. The constants for
  `N < 64` do not change, and neither do existing circuits.

## Metrics

One block over GF(2^128), including `assert_message_hash()`:

| Bits per witness element | Depth | Wires | Quad terms | Inputs |
|---|---|---|---|---|
| 1 | 15 | 171,456 | 291,380 | 16,393 |
| 2 (default in the tests) | 15 | 164,544 | 380,240 | 8,969 |
| 3 | 16 | 185,020 | 421,247 | 6,649 |
| 4 | 17 | 199,802 | 450,616 | 5,257 |

Of the inputs, 1 + 512 are public (the constant one and the hash).

Apple M3 Max, one thread, Ligero rate 7 with 132 queries, 2 bits per element:

| Blocks | Prover | Verifier |
|---|---|---|
| 1 | 11.2 ms | 3.8 ms |
| 2 | 20.1 ms | 6.9 ms |
| 8 | 74.2 ms | 26.0 ms |
| 32 | 283 ms | 99.7 ms |

The proof for two blocks takes about 97 KB.

## Tests

```
./flatsha512_circuit_test
./flatsha512_circuit_test --benchmark_filter=Sha512
```

The tests compare the witness with OpenSSL for all lengths up to 520 bytes, and
evaluate the circuit on FIPS 180-2 examples over GF(2^128) and the P-256 base
field. The negative tests include a forged trace for each of the 232 witness
words of a block: one word is wrong, and everything computed after it is
consistent with it, so that a single assertion has to fail.
