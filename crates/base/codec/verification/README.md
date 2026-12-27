# Codec's proofs

- `CodecMeaning/`: what each parser and writer reads and writes.
- `CodecRfc/`: the main theorems, on the checksum of RFC 1071, numbers in either
  byte order, and spans.
- `checksum-simd/`: the same for the fast checksum. It is a library of its own,
  since it needs the rules of the SIMD operations.
- `generated/`: the Rust as Lean, written by `cargo xtask aeneas codec`.

`lake build codec`, from the root of the repository, checks them.
