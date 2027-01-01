# The key schedules' proofs

Each translated function is proved equal to its definition in `rfc/crypto`: HMAC,
HKDF, HKDF-Expand-Label, the nonce, the SSH keys, the TLS 1.3 key schedule, and
SHA-1, SHA-256, SHA-384 and SHA-512. The first ones hold for any hash that computes
its digest in pieces, with a block of at most 128 bytes.

[`hmac_sha256`](proofs/KdfProofs/Top/HmacSha256.lean) proves that the translated
HMAC with the translated SHA-256 returns the value in RFC 2104 for every key,
message and 32-byte output buffer. It uses the partial block invariant of
`Sha256State` from the first call to the last.

`Vectors.lean` checks the examples of RFC 4231, 5869, 8448 and 9001.

`lake build kdf`, from the root of the repository, checks them.
