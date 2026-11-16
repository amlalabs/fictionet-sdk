import CryptoSpec.Bytes

/-! # Signature schemes

A signature scheme is a parameter: TLS (RFC 8446 4.4.3), SSH (RFC 4253 6.6,
8) and the key formats use RSA, ECDSA and EdDSA through it. The package
states what any scheme must do and the fixed lengths of Ed25519 (RFC 8032
5.1). `Valid` asks only that honest signatures verify: it does not constrain
which other signatures a verifier accepts. Ed25519 is pinned by its
reference (`CryptoSpec.Ed25519`), which an implementation must equal on
every input, refusals included. RSA and ECDSA have no reference here, so
for them `Valid` is the whole rule; a protocol that uses them needs their
references (RFC 8017, FIPS 186-4) for the same strength. -/

namespace CryptoSpec

open Wire

/-- A signature scheme. `sign priv msg rand` signs with the signer's random
input `rand`: RSASSA-PSS and ECDSA draw fresh randomness per signature, and
a deterministic scheme such as Ed25519 ignores it (RFC 8032 5.1.6 computes
the nonce from the key and the message). `PrivateKeyOk` is the scheme's
private key format. -/
structure SignatureScheme where
  PrivateKeyOk : Bytes → Prop
  publicKey : Bytes → Bytes
  sign : (priv msg rand : Bytes) → Bytes
  verify : (pub msg sig : Bytes) → Bool

/-- A signature made with a private key verifies under its public key, for
every message and random input (RFC 8032 5.1.7 for Ed25519; RFC 8017 8.1,
8.2 for RSA; FIPS 186-4 6 for ECDSA). A verifier that accepts every
signature of the right length meets this; rejection comes from a scheme's
reference. -/
def SignatureScheme.Valid (S : SignatureScheme) : Prop :=
  ∀ priv msg rand, S.PrivateKeyOk priv → S.verify (S.publicKey priv) msg (S.sign priv msg rand) = true

/-- The scheme ignores the random input: the same key and message give the
same signature. -/
def SignatureScheme.Deterministic (S : SignatureScheme) : Prop :=
  ∀ priv msg r r', S.sign priv msg r = S.sign priv msg r'

/-- RFC 8032 5.1.5 and 5.1.6: an Ed25519 private key is 32 octets, its public
key 32 octets, and a signature 64 octets; signing is deterministic. RFC 8032
5.1.7: a signature that is not 64 octets does not verify. -/
structure SignatureScheme.IsEd25519Shape (S : SignatureScheme) : Prop where
  privateKeyOk : ∀ priv, S.PrivateKeyOk priv ↔ priv.length = 32
  length_publicKey : ∀ priv, priv.length = 32 → (S.publicKey priv).length = 32
  length_sign : ∀ priv msg rand, priv.length = 32 → (S.sign priv msg rand).length = 64
  deterministic : S.Deterministic
  verify_length : ∀ pub msg sig, sig.length ≠ 64 → S.verify pub msg sig = false

end CryptoSpec
