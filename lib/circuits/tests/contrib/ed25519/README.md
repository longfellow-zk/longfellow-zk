# Ed25519 public keys

An experimental circuit for the derivation of an Ed25519 public key (RFC 8032,
section 5.1.5) over the native field with 2^255 - 19 elements. It has not been
audited.

## Statement

`Ed25519Circuit::assert_public_key(h, pk, w)` asserts that `pk` is the 32-byte
encoding of `clamp(h) * B`, where `B` is the base point. RFC 8032 defines `h` as
the first half of the SHA-512 hash of the private key. The hash is not part of
this circuit. `assert_base_multiple(s, pk, w)` does the same for an arbitrary
256-bit scalar `s`.

The caller must ensure that `h` and `pk` consist of bits, which `vinput()` does.

## Design

- The scalar is split into 64 windows of 4 bits. The public key is the sum of
  one constant multiple of `B` per window, so there are no doublings. The entry
  for a window is a multilinear polynomial in its four bits.
- Points are affine. The prover supplies the partial sums, and all additions are
  checked in parallel:

  ```
  x3 * (1 + d*x1*x2*y1*y2) = x1*y2 + y1*x2
  y3 * (1 - d*x1*x2*y1*y2) = y1*y2 + x1*x2
  ```

  Since -1 is a square and `d` is not, the addition law is complete, and the
  factors of `x3` and `y3` are nonzero for all points of the curve. By
  induction, every partial sum is on the curve and is uniquely determined. A
  test checks both conditions.
- The sign bit of the encoding is the parity of `x`. The circuit checks that the
  binary representations of `x` and `y` are smaller than 2^255 - 19, because
  `x + p` has the opposite parity.
- 2^255 - 20 is not divisible by 8, so there are no roots of unity for the FFT,
  and the tests use the CRT Reed-Solomon backend, like secp256k1.

The witness computation is not constant-time.

## Metrics

| Depth | Wires | Quad terms | Inputs | Public inputs |
|---|---|---|---|---|
| 9 | 5,632 | 8,720 | 892 | 257 |

Apple M3 Max, one thread, Ligero rate 7 with 132 queries:

| Prover | Verifier | Proof |
|---|---|---|
| 21.1 ms | 16.2 ms | about 130 KB |

## Tests

```
./ed25519_circuit_test
./ed25519_circuit_test --benchmark_filter=Ed25519
```

The tests evaluate the circuit on the RFC 8032 test vectors and on 200 keys
derived by OpenSSL. The negative tests include non-canonical encodings, and for
each window a forged sum that is consistent with everything after it.
