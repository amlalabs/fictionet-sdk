module
public import CryptoSpec.Tls13
public import CryptoSpec.Aead

@[expose] public section

/-! # QUIC packet protection keys (RFC 9001 sections 5, 6.1 and 6.6; RFC 9369 3.3)

The secrets and keys of RFC 9001 5.1, 5.2, 5.8 and 6.1, built on the TLS 1.3
HKDF-Expand-Label, for QUIC version 1 and for version 2, which changes only
the salt, the labels and the Retry key (RFC 9369 3.3). The nonce is
`xorNonce` (5.3). Header protection (5.4.3, 5.4.4) is stated over an AES
block function and the raw ChaCha20 function, which are parameters. Where
the packet bits go (5.4.1, 5.4.2) is packet layout and belongs to the QUIC
specification. -/

namespace CryptoSpec

open Wire

/-- The QUIC versions: 1 (RFC 9000) and 2 (RFC 9369). -/
inductive QuicVersion where
  | v1 | v2
  deriving DecidableEq, Repr

/-- RFC 9001 5.1, 6.1 and RFC 9369 3.3.2: the four packet protection labels,
"quic key", "quic iv", "quic hp", "quic ku" for version 1 and "quicv2 key",
"quicv2 iv", "quicv2 hp", "quicv2 ku" for version 2. -/
def QuicVersion.prefix : QuicVersion → String
  | .v1 => "quic "
  | .v2 => "quicv2 "

def QuicVersion.keyLabel (v : QuicVersion) : Bytes := ascii (v.prefix ++ "key")
def QuicVersion.ivLabel (v : QuicVersion) : Bytes := ascii (v.prefix ++ "iv")
def QuicVersion.hpLabel (v : QuicVersion) : Bytes := ascii (v.prefix ++ "hp")
def QuicVersion.kuLabel (v : QuicVersion) : Bytes := ascii (v.prefix ++ "ku")

/-- RFC 9001 5.1: the AEAD key, HKDF-Expand-Label(secret, "quic key", "",
key length). "All uses of HKDF-Expand-Label in QUIC use a zero-length
Context." -/
def quicKey (H : HashFn) (v : QuicVersion) (secret : Bytes) (keyLen : Nat) : Bytes :=
  expandLabel H secret v.keyLabel [] keyLen

/-- RFC 9001 5.1: the IV, "quic iv", whose length "is the minimum length of
the AEAD nonce or 8 bytes if that is larger" (`ivLength`). -/
def quicIv (H : HashFn) (v : QuicVersion) (secret : Bytes) (p : AeadParams) : Bytes :=
  expandLabel H secret v.ivLabel [] (ivLength p)

/-- RFC 9001 5.1: the header protection key, "quic hp", as long as the header
protection algorithm's key. -/
def quicHp (H : HashFn) (v : QuicVersion) (secret : Bytes) (hpKeyLen : Nat) : Bytes :=
  expandLabel H secret v.hpLabel [] hpKeyLen

/-- RFC 9001 6.1: secret_<n+1> = HKDF-Expand-Label(secret_<n>, "quic ku", "",
Hash.length). The header protection key is not updated. -/
def quicNextSecret (H : HashFn) (v : QuicVersion) (secret : Bytes) : Bytes :=
  expandLabel H secret v.kuLabel [] H.outLen

/-- RFC 9001 5.2 (version 1) and RFC 9369 3.3.1 (version 2): initial_salt. -/
def initialSalt : QuicVersion → Bytes
  | .v1 => hex "38762cf7f55934b34d179ae6a4c80cadccbb7f0a"
  | .v2 => hex "0dede3def700a6db819381be6e269dcbf9bd2ed9"

/-- RFC 9001 5.2: initial_secret = HKDF-Extract(initial_salt,
client_dst_connection_id), with SHA-256. -/
def initialSecret (v : QuicVersion) (dcid : Bytes) : Bytes :=
  hkdfExtract sha256 (some (initialSalt v)) dcid

/-- RFC 9001 5.2: client_initial_secret = HKDF-Expand-Label(initial_secret,
"client in", "", Hash.length). The label is the same in version 2. -/
def clientInitialSecret (v : QuicVersion) (dcid : Bytes) : Bytes :=
  expandLabel sha256 (initialSecret v dcid) (ascii "client in") [] sha256.outLen

/-- RFC 9001 5.2: server_initial_secret, with "server in". -/
def serverInitialSecret (v : QuicVersion) (dcid : Bytes) : Bytes :=
  expandLabel sha256 (initialSecret v dcid) (ascii "server in") [] sha256.outLen

/-- RFC 9001 5.8 and RFC 9369 3.3.3: the secret the Retry Integrity Tag key
and nonce come from; the key is its "quic key" (16 octets,
AEAD_AES_128_GCM) and the nonce its "quic iv" (12 octets). -/
def retrySecret : QuicVersion → Bytes
  | .v1 => hex "d9c9943e6101fd200021506bcc02814c73030f25c79d71ce876eca876e6fca8e"
  | .v2 => hex "c4dd2484d681aefa4ff4d69c2c20299984a765a5d3c31982f38fc74162155e9f"

/-- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag key. -/
def retryKey : QuicVersion → Bytes
  | .v1 => hex "be0c690b9f66575a1d766b54e368c84e"
  | .v2 => hex "8fb4b01b56ac48e260fbcbcead7ccc92"

/-- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag nonce. -/
def retryNonce : QuicVersion → Bytes
  | .v1 => hex "461599d35d632bf2239825bb"
  | .v2 => hex "d86969bc2d7c6d9990efb04a"

/-! ## Header protection -/

/-- A block cipher's forward function on one block, used in ECB mode for AES
header protection (RFC 9001 5.4.3; AES is FIPS 197). -/
structure BlockCipher where
  keyLen : Nat
  blockLen : Nat
  encryptBlock : (key block : Bytes) → Bytes

/-- A block function maps a block to a block. -/
def BlockCipher.Valid (E : BlockCipher) : Prop :=
  ∀ key block, key.length = E.keyLen → block.length = E.blockLen →
    (E.encryptBlock key block).length = E.blockLen

/-- The raw ChaCha20 function of RFC 8439 2.4: `encrypt key counter nonce
plaintext`, with a 32-octet key, a 32-bit block counter and a 12-octet
nonce; the output has the plaintext's length. -/
structure ChaCha20 where
  encrypt : (key : Bytes) → (counter : Nat) → (nonce plaintext : Bytes) → Bytes

/-- RFC 8439 2.3 and 2.4.1: every block uses a 32-bit counter. The
ceil(length / 64) successive blocks must fit before the counter is exhausted.
The total reference function has no specified meaning outside this domain. -/
def ChaCha20.CounterOk (counter length : Nat) : Prop :=
  counter < 2 ^ 32 ∧ counter + (length + 63) / 64 ≤ 2 ^ 32

instance : DecidableRel ChaCha20.CounterOk := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def ChaCha20.Valid (C : ChaCha20) : Prop :=
  ∀ key counter nonce plaintext, key.length = 32 → CounterOk counter plaintext.length → nonce.length = 12 →
    (C.encrypt key counter nonce plaintext).length = plaintext.length

/-- RFC 9001 5.4.3 and 5.4.4: the header protection algorithms. -/
inductive HpAlg where
  | aes128 | aes256 | chacha20
  deriving DecidableEq, Repr

/-- RFC 9001 5.4.3, 5.4.4: AES-128 and AES-256 in ECB mode take 16 and 32
octet keys; ChaCha20 a 256-bit key. -/
def HpAlg.keyLen : HpAlg → Nat
  | .aes128 => 16
  | .aes256 => 32
  | .chacha20 => 32

/-- RFC 9001 5: Initial packet protection always uses AES-128-GCM,
independently of the TLS cipher suite. RFC 9369 3.3 keeps this for version 2. -/
def initialAead : AeadAlg := .aes128Gcm

/-- RFC 9001 5.4.1 and 5.4.3: Initial headers use AES-128 protection. -/
def initialHp : HpAlg := .aes128

/-- RFC 9001 5.1 and 5.2: Initial keys use SHA-256 and the fixed Initial
algorithms, for either the client or server Initial secret. -/
def initialKey (v : QuicVersion) (secret : Bytes) : Bytes :=
  quicKey sha256 v secret initialAead.params.keyLen

/-- RFC 9001 5.1 and 5.2: the Initial IV uses the fixed AES-128-GCM nonce length. -/
def initialIv (v : QuicVersion) (secret : Bytes) : Bytes :=
  quicIv sha256 v secret initialAead.params

/-- RFC 9001 5.1 and 5.4.1: the Initial header protection key is an AES-128 key. -/
def initialHpKey (v : QuicVersion) (secret : Bytes) : Bytes :=
  quicHp sha256 v secret initialHp.keyLen

/-- RFC 9001 5.4.1, 5.4.3, 5.4.4: the header protection algorithm of each
AEAD. TLS_AES_128_CCM_8_SHA256 has none, and RFC 9001 5.3: "A cipher suite
MUST NOT be negotiated unless a header protection scheme is defined for the
cipher suite." -/
def AeadAlg.hpAlg : AeadAlg → Option HpAlg
  | .aes128Gcm => some .aes128
  | .aes128Ccm => some .aes128
  | .aes256Gcm => some .aes256
  | .chacha20Poly1305 => some .chacha20
  | .aes128Ccm8 => none

/-- RFC 9001 5.3: the AEADs QUIC may use. -/
def QuicAeadOk (alg : AeadAlg) : Prop := alg.hpAlg.isSome = true

instance : DecidablePred QuicAeadOk := fun _ => inferInstanceAs (Decidable (_ = true))

/-- ⌊2^21.5⌋. RFC 9001 6.6 gives AEAD_AES_128_CCM's limits as 2^21.5
packets; a whole number of packets exceeds 2^21.5 exactly when it exceeds
this. -/
def twoPow21_5 : Nat := 2965820

theorem twoPow21_5_floor : twoPow21_5 ^ 2 ≤ 2 ^ 43 ∧ 2 ^ 43 < (twoPow21_5 + 1) ^ 2 := by decide

/-- ⌊2^26.5⌋, AEAD_AES_128_CCM's limits for small packets (RFC 9001 B.2). -/
def twoPow26_5 : Nat := 94906265

theorem twoPow26_5_floor : twoPow26_5 ^ 2 ≤ 2 ^ 53 ∧ 2 ^ 53 < (twoPow26_5 + 1) ^ 2 := by decide

/-- RFC 9001 6.6: the confidentiality limit, the number of packets one key may
encrypt. ChaCha20-Poly1305's "is greater than the number of possible packets
(2^62)" (RFC 9001 6.6). "Endpoints that limit the size of packets MAY use higher
confidentiality and integrity limits" (RFC 9001 6.6; a choice, `small`): for packets of at
most 2^11 octets, 2^28 for AES-GCM (B.1.1) and 2^26.5 for AES-CCM (B.2).
`none` for AES-128-CCM-8, which QUIC does not use (5.3), and for which
RFC 9001 defines no limit. -/
def AeadAlg.confidentialityLimit (small : Bool) : AeadAlg → Option Nat
  | .aes128Gcm => some (if small then 2 ^ 28 else 2 ^ 23)
  | .aes256Gcm => some (if small then 2 ^ 28 else 2 ^ 23)
  | .chacha20Poly1305 => some (2 ^ 62)
  | .aes128Ccm => some (if small then twoPow26_5 else twoPow21_5)
  | .aes128Ccm8 => none

/-- RFC 9001 6.6: the integrity limit, the number of received packets that
may fail authentication in one connection. With `small` (an endpoint that
does not remove protection from packets larger than 2^11 octets): 2^57 for
AES-GCM (B.1.2, which recommends the AES-128 value for AES-256 as well) and
2^26.5 for AES-CCM (B.2). -/
def AeadAlg.integrityLimit (small : Bool) : AeadAlg → Option Nat
  | .aes128Gcm => some (if small then 2 ^ 57 else 2 ^ 52)
  | .aes256Gcm => some (if small then 2 ^ 57 else 2 ^ 52)
  | .chacha20Poly1305 => some (2 ^ 36)
  | .aes128Ccm => some (if small then twoPow26_5 else twoPow21_5)
  | .aes128Ccm8 => none

/-- RFC 9001 6.6: "Any TLS cipher suite that is specified for use with QUIC
MUST define limits on the use of the associated AEAD function". -/
theorem quicAeadOk_limits (small : Bool) (alg : AeadAlg) :
    QuicAeadOk alg ↔
      ((alg.confidentialityLimit small).isSome ∧ (alg.integrityLimit small).isSome) := by
  cases alg <;> cases small <;> decide


/-- RFC 9001 5.4.2: every header protection algorithm here samples 16 octets
of ciphertext. -/
def hpSampleLen : Nat := 16

/-- RFC 9001 5.4.3: mask = AES-ECB(hp_key, sample); 5.4.1 applies its first
five octets. -/
def aesMask (E : BlockCipher) (hpKey sample : Bytes) : Bytes :=
  (E.encryptBlock hpKey sample).take 5

/-- RFC 9001 5.4.4: counter = sample[0..3] (little-endian), nonce =
sample[4..15], mask = ChaCha20(hp_key, counter, nonce, {0,0,0,0,0}). -/
def chachaMask (C : ChaCha20) (hpKey sample : Bytes) : Bytes :=
  C.encrypt hpKey (leNat (sample.take 4)) (sample.drop 4) (zeros 5)

/-- RFC 9001 5.4.1: header protection produces a five-octet mask from the
header protection key and the 16-octet sample. `aes128` and `aes256` are the
AES block function with a 16 and a 32 octet key. -/
def hpMask (aes128 aes256 : BlockCipher) (chacha : ChaCha20) (alg : HpAlg) (hpKey sample : Bytes) :
    Bytes :=
  match alg with
  | .aes128 => aesMask aes128 hpKey sample
  | .aes256 => aesMask aes256 hpKey sample
  | .chacha20 => chachaMask chacha hpKey sample

theorem length_aesMask {E : BlockCipher} (hE : E.Valid) (h16 : E.blockLen = 16) {hpKey sample : Bytes}
    (hk : hpKey.length = E.keyLen) (hs : sample.length = hpSampleLen) :
    (aesMask E hpKey sample).length = 5 := by
  simp [aesMask, hE hpKey sample hk (by rw [hs, h16]; rfl), h16]

theorem length_chachaMask {C : ChaCha20} (hC : C.Valid) {hpKey sample : Bytes}
    (hk : hpKey.length = 32) (hs : sample.length = hpSampleLen) :
    (chachaMask C hpKey sample).length = 5 := by
  have hc : leNat (sample.take 4) < 2 ^ 32 := by
    have := leNat_lt (sample.take 4)
    have h4 : (sample.take 4).length = 4 := by simp [hs, hpSampleLen]
    rw [h4] at this; norm_num at this ⊢; exact this
  have hn : (sample.drop 4).length = 12 := by simp [hs, hpSampleLen]
  have domain : ChaCha20.CounterOk (leNat (sample.take 4)) (zeros 5).length := by
    simp only [ChaCha20.CounterOk, length_zeros]
    exact ⟨hc, by omega⟩
  rw [chachaMask, hC hpKey _ (sample.drop 4) (zeros 5) hk domain hn, length_zeros]

end CryptoSpec
