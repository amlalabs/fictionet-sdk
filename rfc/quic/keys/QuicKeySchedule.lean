import Quic.Facts.PacketRules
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

/- RFC 9369 §3.1, verbatim:

   The Version field of long headers is 0x6b3343cf.  This was generated
   by taking the first four bytes of the sha256sum of "QUICv2 version
   number".
-/
/-- The crypto specification's name for a QUIC version. -/
def cryptoVersion : Version → CryptoSpec.QuicVersion
  | .v1 => .v1
  | .v2 => .v2

/- RFC 9001 §5.2, verbatim:

   initial_salt = 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a
   initial_secret = HKDF-Extract(initial_salt,
                                 client_dst_connection_id)
-/
/- RFC 9369 §3.3.1, verbatim:

   The salt used to derive Initial keys in Section 5.2 of [QUIC-TLS]
   changes to:

   initial_salt = 0x0dede3def700a6db819381be6e269dcbf9bd2ed9

   This is the first 20 bytes of the sha256sum of "QUICv2 salt".
-/
/-- RFC 9001 5.2 and RFC 9369 3.3.1: the wire spec's initial_salt is the
crypto spec's. -/
theorem salt_agrees (v : Version) : toWire (initialSalt v) = CryptoSpec.initialSalt (cryptoVersion v) := by
  cases v <;> decide

/- RFC 9001 §5.8, verbatim:

   *  The secret key, K, is 128 bits equal to
      0xbe0c690b9f66575a1d766b54e368c84e.

   The secret key and the nonce are values derived by calling HKDF-
   Expand-Label using
   0xd9c9943e6101fd200021506bcc02814c73030f25c79d71ce876eca876e6fca8e as
   the secret, with labels being "quic key" and "quic iv" (Section 5.1).
-/
/- RFC 9369 §3.3.3, verbatim:

   The key and nonce used for the Retry Integrity Tag (Section 5.8 of
   [QUIC-TLS]) change to:

   secret =
     0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
   key = 0x8fb4b01b56ac48e260fbcbcead7ccc92
   nonce = 0xd86969bc2d7c6d9990efb04a

   The secret is the sha256sum of "QUICv2 retry secret".  The key and
   nonce are derived from this secret with the labels "quicv2 key" and
   "quicv2 iv", respectively.
-/
/-- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag key. -/
theorem retry_key_agrees (v : Version) : toWire (retryKey v) = CryptoSpec.retryKey (cryptoVersion v) := by
  cases v <;> decide

/- RFC 9001 §5.8, verbatim:

   *  The nonce, N, is 96 bits equal to 0x461599d35d632bf2239825bb.

   The secret key and the nonce are values derived by calling HKDF-
   Expand-Label using
   0xd9c9943e6101fd200021506bcc02814c73030f25c79d71ce876eca876e6fca8e as
   the secret, with labels being "quic key" and "quic iv" (Section 5.1).
-/
/- RFC 9369 §3.3.3, verbatim:

   The key and nonce used for the Retry Integrity Tag (Section 5.8 of
   [QUIC-TLS]) change to:

   secret =
     0xc4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f
   key = 0x8fb4b01b56ac48e260fbcbcead7ccc92
   nonce = 0xd86969bc2d7c6d9990efb04a

   The secret is the sha256sum of "QUICv2 retry secret".  The key and
   nonce are derived from this secret with the labels "quicv2 key" and
   "quicv2 iv", respectively.
-/
/-- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag nonce. -/
theorem retry_nonce_agrees (v : Version) :
    toWire (retryNonce v) = CryptoSpec.retryNonce (cryptoVersion v) := by
  cases v <;> decide

/- RFC 9001 §5.1, verbatim:

   The current encryption level secret and the label "quic key" are
   input to the KDF to produce the AEAD key; the label "quic iv" is used
   to derive the Initialization Vector (IV); see Section 5.3.  The
   header protection key uses the "quic hp" label; see Section 5.4.
   Using these labels provides key separation between QUIC and TLS; see
   Section 9.6.
-/
/- RFC 9001 §5.3, verbatim:

   The key and IV for the packet are computed as described in
   Section 5.1.  The nonce, N, is formed by combining the packet
   protection IV with the packet number.  The 62 bits of the
   reconstructed QUIC packet number in network byte order are left-
   padded with zeros to the size of the IV.  The exclusive OR of the
   padded packet number and the IV forms the AEAD nonce.
-/
/- RFC 9001 §6.1, verbatim:

   Endpoints maintain separate read and write secrets for packet
   protection.  An endpoint initiates a key update by updating its
   packet protection write secret and using that to protect new packets.
   The endpoint creates a new write secret from the existing write
   secret as performed in Section 7.2 of [TLS13].  This uses the KDF
   function provided by TLS with a label of "quic ku".  The
   corresponding key and IV are created from that secret as defined in
   Section 5.1.  The header protection key is not updated.
-/
/-- RFC 9001 5.1: the keys of one packet type and version, from the secrets
of its key generations (`secret gen`; one secret for every generation of a
type without key update). "The current encryption level secret and the label
"quic key" are input to the KDF to produce the AEAD key; the label "quic iv"
is used to derive the Initialization Vector (IV) ... The header protection
key uses the "quic hp" label". RFC 9001 5.3: "The nonce, N, is formed by combining the
packet protection IV with the packet number ... The exclusive OR of the
padded packet number and the IV forms the AEAD nonce." `hash` is the hash of
the level's cipher suite, `alg` its AEAD and `hpKeyLen` the key length of its
header protection cipher. RFC 9001 6.1: "The header protection key is not
updated",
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

/- RFC 9001 §5.2, verbatim:

   initial_salt = 0x38762cf7f55934b34d179ae6a4c80cadccbb7f0a
   initial_secret = HKDF-Extract(initial_salt,
                                 client_dst_connection_id)

   client_initial_secret = HKDF-Expand-Label(initial_secret,
                                             "client in", "",
                                             Hash.length)
   server_initial_secret = HKDF-Expand-Label(initial_secret,
                                             "server in", "",
                                             Hash.length)
-/
/- RFC 9001 §Appendix A.1, verbatim:

   client_initial_secret
       = HKDF-Expand-Label(initial_secret, "client in", "", 32)
       = c00cf151ca5be075ed0ebfb5c80323c4
         2d6b7db67881289af4008f1f6c357aea
-/
/-- RFC 9001 5.2: the secret that protects the Initial packets `sender`
sends, for the Destination Connection ID `keyDcid`: "initial_secret =
HKDF-Extract(initial_salt, client_dst_connection_id)", then
"client_initial_secret = HKDF-Expand-Label(initial_secret, "client in", "",
Hash.length)" or "server in". -/
def initialSecret (v : Version) (sender : Role) (keyDcid : Bytes) : Wire.Bytes :=
  match sender with
  | .client => CryptoSpec.clientInitialSecret (cryptoVersion v) (toWire keyDcid)
  | .server => CryptoSpec.serverInitialSecret (cryptoVersion v) (toWire keyDcid)

/- RFC 9001 §5.2, verbatim:

   Initial packets apply the packet protection process, but use a secret
   derived from the Destination Connection ID field from the client's
   first Initial packet.

   The secret used by clients to construct Initial packets uses the PRK
   and the label "client in" as input to the HKDF-Expand-Label function
   from TLS [TLS13] to produce a 32-byte secret.  Packets constructed by
   the server use the same process with the label "server in".  The hash
   function for HKDF when deriving initial secrets and keys is SHA-256
   [SHA].

   The HKDF-Expand-Label function defined in TLS 1.3 MUST be used for
   Initial packets even where the TLS versions offered do not include
   TLS 1.3.
-/
/- RFC 9001 §5, verbatim:

   *  Initial packets use AEAD_AES_128_GCM with keys derived from the
      Destination Connection ID field of the first Initial packet sent
      by the client; see Section 5.2.
-/
/- RFC 9001 §5.2, verbatim:

   The connection ID used with HKDF-Expand-Label is the Destination
   Connection ID in the Initial packet sent by the client.  This will be
   a randomly selected value unless the client creates the Initial
   packet after receiving a Retry packet, where the Destination
   Connection ID is selected by the server.
-/
/-- RFC 9001 5.2: the keys with which the endpoint in role `receiver` opens
Initial packets. "Initial packets apply the packet protection process, but
use a secret derived from the Destination Connection ID field from the
client's first Initial packet"; "The HKDF-Expand-Label function defined in
TLS 1.3 MUST be used for Initial packets even where the TLS versions offered
do not include TLS 1.3"; "The hash function for HKDF when deriving initial
secrets and keys is SHA-256";
"Initial packets use AEAD_AES_128_GCM" (RFC 9001 5). A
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

/- RFC 9001 §6.1, verbatim:

   Endpoints maintain separate read and write secrets for packet
   protection.  An endpoint initiates a key update by updating its
   packet protection write secret and using that to protect new packets.
   The endpoint creates a new write secret from the existing write
   secret as performed in Section 7.2 of [TLS13].  This uses the KDF
   function provided by TLS with a label of "quic ku".  The
   corresponding key and IV are created from that secret as defined in
   Section 5.1.  The header protection key is not updated.
-/
/-- RFC 9001 6.1: the 1-RTT keys of every key generation. "The endpoint
creates a new write secret from the existing write secret as performed in
Section 7.2 of [TLS13].  This uses the KDF function provided by TLS with a
label of "quic ku"": secret_<n+1> =
HKDF-Expand-Label(secret_<n>, "quic ku", "", Hash.length). `first` is the
1-RTT secret TLS provides for the peer's direction. -/
def OneRttKeysOk (hash : CryptoSpec.HashFn) (alg : CryptoSpec.Aead) (hpKeyLen : Nat)
    (v : Version) (first : Wire.Bytes) (hpKey : HpKeys) (aead : AeadOpen) : Prop :=
  ∃ secret : Nat → Wire.Bytes, secret 0 = first ∧
    (∀ gen, secret (gen + 1) = CryptoSpec.quicNextSecret hash (cryptoVersion v) (secret gen)) ∧
    LevelKeysOk hash alg hpKeyLen .oneRtt v secret hpKey aead

/- RFC 9001 §6.1, verbatim:

   Endpoints maintain separate read and write secrets for packet
   protection.  An endpoint initiates a key update by updating its
   packet protection write secret and using that to protect new packets.
   The endpoint creates a new write secret from the existing write
   secret as performed in Section 7.2 of [TLS13].  This uses the KDF
   function provided by TLS with a label of "quic ku".  The
   corresponding key and IV are created from that secret as defined in
   Section 5.1.  The header protection key is not updated.
-/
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
#print axioms one_rtt_hp_key_fixed

end QuicSpec.KeySchedule
