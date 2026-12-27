# fictionet-proto-jose

Signed tokens (JWS and JWT) and keys (JWK) with Ed25519, without allocation.

- `verify_jws` and `verify_jwt` check a compact token. You give the public key,
  the exact `typ` you expect, the buffers, and the Ed25519 check itself.
- `validate_claims` checks audience, expiry and not-before for a recipient. Whom
  to trust and how to stop replays is up to your program.
- `encode_jws`, `encode_public_jwk`, `decode_jwk`, `decode_public_jwk` and
  `thumbprint` write and read the rest.

It is strict where the RFCs leave a choice. It takes only the algorithm
`Ed25519`, and refuses `none`, HMAC and `EdDSA`. It refuses duplicate names,
nested tokens (`cty`), critical extensions it does not know, and a key with both
`use` and `key_ops`. It has no reader for key sets.

`JsonLimits` bounds the size, depth, members and strings of the JSON it reads.

The rules, with the RFC text beside each, are in
[`rfc/jose`](https://github.com/amlalabs/fictionet-sdk/tree/main/rfc/jose). The
proofs are in
[`verification/`](https://github.com/amlalabs/fictionet-sdk/tree/main/crates/protocols/jose/verification).
