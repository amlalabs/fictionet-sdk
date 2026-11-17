module

public import CryptoSpec.Hash

@[expose] public section

/-! # Signature schemes

A signature scheme is a parameter: TLS (RFC 8446 4.4.3), SSH (RFC 4253 6.6,
8) and the key formats use RSA, ECDSA and EdDSA through it. This file states
what any scheme must do, and the fixed lengths of Ed25519 (RFC 8032 5.1).
`Valid` asks only that honest signatures verify. It says nothing about
which other signatures a verifier accepts. That is fixed by each scheme's
reference, which an implementation must equal on every input, refusals
included: Ed25519 (`CryptoSpec.Ed25519`), RSASSA-PSS and RSASSA-PKCS1-v1_5
(`CryptoSpec.Rsa`), and ECDSA (`CryptoSpec.Ecdsa`). -/

namespace CryptoSpec

open Wire

/-- A signature scheme over private keys `Priv` and public keys `Pub`.
`sign priv msg rand` signs with the signer's random input `rand`: RSASSA-PSS
takes its salt from it and ECDSA its per-message secret k, while a
deterministic scheme (Ed25519, RSASSA-PKCS1-v1_5) ignores it. `sign` gives
`none` when the scheme refuses: a malformed private key or random input, or
an RFC error such as RFC 8017 8.1.1 "encoding error". `PrivateKeyOk` is the
scheme's private key format. -/
structure SignatureScheme (Priv Pub : Type) where
  PrivateKeyOk : Priv → Prop
  publicKey : Priv → Pub
  sign : (priv : Priv) → (msg rand : Bytes) → Option Bytes
  verify : (pub : Pub) → (msg sig : Bytes) → Bool

/-- A signature made with a valid private key verifies under its public key,
for every message and random input (RFC 8032 5.1.7 for Ed25519; RFC 8017
8.1, 8.2 for RSA; FIPS 186-4 6.4 for ECDSA). A verifier that accepts every
signature meets this; rejection comes from a scheme's reference. -/
def SignatureScheme.Valid {Priv Pub : Type} (S : SignatureScheme Priv Pub) : Prop :=
  ∀ priv msg rand sig, S.PrivateKeyOk priv → S.sign priv msg rand = some sig →
    S.verify (S.publicKey priv) msg sig = true

/-- The scheme ignores the random input: the same key and message give the
same result. -/
def SignatureScheme.Deterministic {Priv Pub : Type} (S : SignatureScheme Priv Pub) : Prop :=
  ∀ priv msg r r', S.sign priv msg r = S.sign priv msg r'

/-- `S` is the scheme `R`: the same private key format, the same public keys
and signatures for every valid private key, and the same verification on
every input. This is what an implementation of a scheme with a reference
proves; it pins rejection as well as acceptance. -/
structure SignatureScheme.Matches {Priv Pub : Type} (S R : SignatureScheme Priv Pub) : Prop where
  privateKeyOk : ∀ priv, S.PrivateKeyOk priv ↔ R.PrivateKeyOk priv
  publicKey_eq : ∀ priv, R.PrivateKeyOk priv → S.publicKey priv = R.publicKey priv
  sign_eq : ∀ priv msg rand, R.PrivateKeyOk priv → S.sign priv msg rand = R.sign priv msg rand
  verify_eq : ∀ pub msg sig, S.verify pub msg sig = R.verify pub msg sig

/-- Every reference meets its own obligation. -/
theorem SignatureScheme.Matches.refl {Priv Pub : Type} (R : SignatureScheme Priv Pub) : R.Matches R :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The hash an RSA or ECDSA signature scheme names: RFC 8446 4.2.3
(rsa_pkcs1_sha256, rsa_pss_rsae_sha384, ecdsa_secp521r1_sha512, and the
legacy SHA-1 schemes), RFC 4253 6.6 (ssh-rsa, SHA-1), RFC 8332 3
(rsa-sha2-256, rsa-sha2-512) and RFC 5656 6.2.1 (ecdsa-sha2-nistp256 to
nistp521: SHA-256, SHA-384, SHA-512). -/
inductive SignatureHash where
  | sha1 | sha256 | sha384 | sha512
  deriving DecidableEq, Repr

/-- The FIPS 180-4 hash of each name. -/
def SignatureHash.fn : SignatureHash → HashFn
  | .sha1 => CryptoSpec.sha1
  | .sha256 => CryptoSpec.sha256
  | .sha384 => CryptoSpec.sha384
  | .sha512 => CryptoSpec.sha512

/-- RFC 8032 5.1.5 and 5.1.6: an Ed25519 private key is 32 octets, its public
key 32 octets, and a signature 64 octets; signing is deterministic and
accepts every 32-octet key. RFC 8032 5.1.7: a signature that is not 64
octets does not verify. -/
structure SignatureScheme.IsEd25519Shape (S : SignatureScheme Bytes Bytes) : Prop where
  privateKeyOk : ∀ priv, S.PrivateKeyOk priv ↔ priv.length = 32
  length_publicKey : ∀ priv, priv.length = 32 → (S.publicKey priv).length = 32
  sign_accepts : ∀ priv msg rand, priv.length = 32 → (S.sign priv msg rand).isSome
  length_sign : ∀ priv msg rand sig, S.sign priv msg rand = some sig → sig.length = 64
  deterministic : S.Deterministic
  verify_length : ∀ pub msg sig, sig.length ≠ 64 → S.verify pub msg sig = false

end CryptoSpec
