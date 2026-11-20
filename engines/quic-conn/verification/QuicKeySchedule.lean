import QuicPacketEngineSpec
import CryptoSpec.Quic

/-! # Packet protection keys (RFC 9001 sections 5.1, 5.2 and 6.1; RFC 9369 section 3.3)

The packet rules (`QuicSpec.Decoded`, `QuicSpec.ProtectedPacketSendOk`) take
the header protection keys (`HpKeys`) and the packet protection function
(`AeadOpen`) as parameters. This file says which keys those are: the ones
RFC 9001 derives with the TLS 1.3 HKDF-Expand-Label, as the shared crypto
specification states them (core/verification/crypto-spec, `CryptoSpec.Quic`:
`quicKey`, `quicIv`, `quicHp`, `quicNextSecret`, `initialSecret`).

| RFC | Requirement | Definition or theorem |
| --- | --- | --- |
| 9001 5.1 | The AEAD key, IV and header protection key of a level come from its secret with the labels "quic key", "quic iv" and "quic hp"; the nonce is the IV XOR the packet number | `LevelKeysOk` |
| 9001 5.2; 9369 3.3.1 | Initial secrets are HKDF-Extract of the version's salt and the client's first Destination Connection ID, then "client in" or "server in"; "The HKDF-Expand-Label function defined in TLS 1.3 MUST be used for Initial packets even where the TLS versions offered do not include TLS 1.3"; Initial packets use AEAD_AES_128_GCM and SHA-256 | `initialSecret`, `InitialKeysOk` |
| 9001 5.2 | The Destination Connection ID that keys Initial packets is the client's first one, or the server's choice after a Retry | `InitialKeysOk` (`keyDcid`) |
| 9001 6.1 | The secret of the next key generation is HKDF-Expand-Label with "quic ku"; the header protection key is not updated | `OneRttKeysOk` |
| 9001 5.2, 5.8; 9369 3.3 | The salts and Retry constants of the wire spec are those of the crypto spec | `salt_agrees`, `retry_key_agrees`, `retry_nonce_agrees` |

AES, ChaCha20, the hash and the AEAD themselves are the crypto
specification's (`CryptoSpec.HashFn`, `CryptoSpec.Aead`); their security is
not stated here.
-/

namespace QuicSpec.KeySchedule

open QuicSpec

/-- The octets of the shared prelude's `Wire.Bytes` as this spec's bytes
(the inverse of `toWire`). -/
def fromWire (bs : Wire.Bytes) : Bytes := bs.map fun b => ⟨b.bv⟩

/-- The crypto specification's name for a QUIC version. -/
def cryptoVersion : Version → CryptoSpec.QuicVersion
  | .v1 => .v1
  | .v2 => .v2

/-- RFC 9001 5.2 and RFC 9369 3.3.1: the wire spec's initial_salt is the
crypto spec's. -/
theorem salt_agrees (v : Version) : toWire (initialSalt v) = CryptoSpec.initialSalt (cryptoVersion v) := by
  cases v <;> decide

/-- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag key. -/
theorem retry_key_agrees (v : Version) : toWire (retryKey v) = CryptoSpec.retryKey (cryptoVersion v) := by
  cases v <;> decide

/-- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag nonce. -/
theorem retry_nonce_agrees (v : Version) :
    toWire (retryNonce v) = CryptoSpec.retryNonce (cryptoVersion v) := by
  cases v <;> decide

/-- RFC 9001 5.1: the keys of one packet type and version, from the secrets
of its key generations (`secret gen`; one secret for every generation of a
type without key update). "The current encryption level secret and the label
"quic key" are input to the KDF to produce the AEAD key; the label "quic iv"
is used to derive the Initialization Vector (IV) ... The header protection
key uses the "quic hp" label". 5.3: "The nonce, N, is formed by combining the
packet protection IV with the packet number ... The exclusive OR of the
padded packet number and the IV forms the AEAD nonce." `hash` is the hash of
the level's cipher suite, `alg` its AEAD and `hpKeyLen` the key length of its
header protection cipher. 6.1: "The header protection key is not updated",
so it comes from the first secret. -/
def LevelKeysOk (hash : CryptoSpec.HashFn) (alg : CryptoSpec.Aead) (hpKeyLen : Nat)
    (pt : PacketType) (v : Version) (secret : Nat → Wire.Bytes)
    (hpKey : HpKeys) (aead : AeadOpen) : Prop :=
  hpKey pt v = fromWire (CryptoSpec.quicHp hash (cryptoVersion v) (secret 0) hpKeyLen) ∧
  ∀ gen ad pn ciphertext,
    aead pt v gen ad pn ciphertext =
      (alg.decrypt (CryptoSpec.quicKey hash (cryptoVersion v) (secret gen) alg.params.keyLen)
        (CryptoSpec.xorNonce (CryptoSpec.quicIv hash (cryptoVersion v) (secret gen) alg.params) pn)
        (toWire ciphertext) (toWire ad)).map fromWire

/-- RFC 9001 5.2: the secret that protects the Initial packets `sender`
sends, for the Destination Connection ID `keyDcid`: "initial_secret =
HKDF-Extract(initial_salt, client_dst_connection_id)", then
"client_initial_secret = HKDF-Expand-Label(initial_secret, "client in", "",
Hash.length)" or "server in". -/
def initialSecret (v : Version) (sender : Role) (keyDcid : Bytes) : Wire.Bytes :=
  match sender with
  | .client => CryptoSpec.clientInitialSecret (cryptoVersion v) (toWire keyDcid)
  | .server => CryptoSpec.serverInitialSecret (cryptoVersion v) (toWire keyDcid)

/-- RFC 9001 5.2: the keys with which the endpoint in role `receiver` opens
Initial packets. "Initial packets apply the packet protection process, but
use a secret derived from the Destination Connection ID field from the
client's first Initial packet"; "The HKDF-Expand-Label function defined in
TLS 1.3 MUST be used for Initial packets even where the TLS versions offered
do not include TLS 1.3"; "The hash function for HKDF when deriving initial
secrets and keys is SHA-256"; "Initial packets use AEAD_AES_128_GCM". A
receiver opens what its peer sealed, so the secret is the peer's. `keyDcid`:
"This will be a randomly selected value unless the client creates the
Initial packet after receiving a Retry packet, where the Destination
Connection ID is selected by the server." `gcm` is AEAD_AES_128_GCM. The
keys of version 1 and version 2 differ (RFC 9369 3.3). -/
def InitialKeysOk (gcm : CryptoSpec.Aead) (receiver : Role) (keyDcid : Bytes)
    (hpKey : HpKeys) (aead : AeadOpen) : Prop :=
  gcm.HasParamsOf .aes128Gcm ∧
  ∀ v, LevelKeysOk CryptoSpec.sha256 gcm CryptoSpec.initialHp.keyLen .initial v
    (fun _ => initialSecret v (match receiver with | .client => .server | .server => .client) keyDcid)
    hpKey aead

/-- RFC 9001 6.1: the 1-RTT keys of every key generation. "The endpoint
creates a new write secret from the existing write secret ... using the KDF
function provided by TLS with a label of "quic ku"": secret_<n+1> =
HKDF-Expand-Label(secret_<n>, "quic ku", "", Hash.length). `first` is the
1-RTT secret TLS provides for the peer's direction. -/
def OneRttKeysOk (hash : CryptoSpec.HashFn) (alg : CryptoSpec.Aead) (hpKeyLen : Nat)
    (v : Version) (first : Wire.Bytes) (hpKey : HpKeys) (aead : AeadOpen) : Prop :=
  ∃ secret : Nat → Wire.Bytes, secret 0 = first ∧
    (∀ gen, secret (gen + 1) = CryptoSpec.quicNextSecret hash (cryptoVersion v) (secret gen)) ∧
    LevelKeysOk hash alg hpKeyLen .oneRtt v secret hpKey aead

/-- RFC 9001 5.2: the Initial header protection key a receiver holds under
`InitialKeysOk` is the crypto spec's `initialHpKey` of the peer's Initial
secret. -/
theorem initial_hp_key {gcm : CryptoSpec.Aead} {receiver : Role} {keyDcid : Bytes}
    {hpKey : HpKeys} {aead : AeadOpen} (ok : InitialKeysOk gcm receiver keyDcid hpKey aead)
    (v : Version) :
    hpKey .initial v = fromWire (CryptoSpec.initialHpKey (cryptoVersion v)
      (initialSecret v (match receiver with | .client => .server | .server => .client) keyDcid)) :=
  (ok.2 v).1

/-- RFC 9001 6.1: "The header protection key is not updated". Under
`OneRttKeysOk` it is the "quic hp" key of the first 1-RTT secret, whatever
the key generation in use. -/
theorem one_rtt_hp_key_fixed {hash : CryptoSpec.HashFn} {alg : CryptoSpec.Aead} {hpKeyLen : Nat}
    {v : Version} {first : Wire.Bytes} {hpKey : HpKeys} {aead : AeadOpen}
    (ok : OneRttKeysOk hash alg hpKeyLen v first hpKey aead) :
    hpKey .oneRtt v = fromWire (CryptoSpec.quicHp hash (cryptoVersion v) first hpKeyLen) := by
  obtain ⟨secret, start, _, keys⟩ := ok
  rw [← start]
  exact keys.1

#print axioms salt_agrees
#print axioms retry_key_agrees
#print axioms retry_nonce_agrees
#print axioms initial_hp_key
#print axioms one_rtt_hp_key_fixed

end QuicSpec.KeySchedule
