# fictionet-simd

Fictionet's SIMD crate provides fixed-size byte-lane operations used by low-level stack code, with target-specific and portable implementations.

Programs use it through [`fictionet`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/fictionet). Its proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/base/simd/verification).
