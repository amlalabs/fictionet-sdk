Regenerate this crate's translation from the repository root with
`cargo xtask aeneas kdf`, then run `lake build` in this directory.
The translation is `crates/base/crypto/kdf/verification/generated/FictionetKdf.lean`; it imports `FictionetCore`
for the core items it names.

- `Crypto.lean`, `CryptoTls13.lean`: one theorem per translated function of
  `crates/base/crypto/kdf/src/lib.rs` (HMAC, HKDF, HKDF-Expand-Label, the nonce, the SSH
  key derivation) and `crates/base/crypto/kdf/src/tls13.rs` (the TLS 1.3 key
  schedule), each equal to its `CryptoSpec` definition (the spec package
  `crypto-spec`). The functions are generic over their hash; the proofs
  assume only that the trait instance is a Lean incremental hash that
  computes a valid hash with a block of at most 128 octets (`HashHyp`).
  `CryptoObligations.lean`: `translated_obligations`, every field of
  `CryptoSpec.Constructions.Obligations` for the translated functions.
  `CryptoVectors.lean`: the RFC 4231, RFC 5869, RFC 8448 and RFC 9001
  examples, stated about the translated functions and checked by the
  kernel.
- `CryptoSha1.lean`: one theorem per translated function of
  `crates/base/crypto/kdf/src/sha1.rs`. `compress_spec`: the compression function is
  RFC 6234 6.1's. A state stands for the message it has absorbed
  (`Absorbs`); `update_spec` and `finish_spec` keep and read that, so
  `sha1_computes` proves the translation, as a Lean incremental hash
  (`sha1Hash`), meets the `sha1_computes` field of
  `CryptoSpec.CryptoImpl.Obligations`, with no hypothesis.
