import CryptoSpec.Tls13
import CryptoSpec.Quic
import CryptoSpec.Ssh
import CryptoSpec.Montgomery
import CryptoSpec.Signature

/-! # What an implementation must prove

`CryptoImpl` lists the functions an implementation of the crypto interfaces
provides, in the shape the Rust translation has (see INTERFACE in
`CryptoSpec`). `CryptoImpl.Obligations` is the statement it must satisfy:
one field per obligation. The constructions (HMAC, HKDF, HKDF-Expand-Label,
the SSH keys) are generic over the hash and must equal the specification for
every hash state that computes a valid hash. -/

namespace CryptoSpec

open Wire

/-- The incremental form of a hash: a state, `update` to absorb octets, and
`finish`. This is the shape of the Rust `Hash` trait. -/
structure HashState (σ : Type) where
  outLen : Nat
  blockLen : Nat
  init : σ
  update : σ → Bytes → σ
  finish : σ → Bytes

/-- `I` computes `H`: absorbing any sequence of parts and finishing gives the
hash of their concatenation, so the result does not depend on how the input
is split; the lengths are `H`'s. -/
def HashState.Computes {σ : Type} (I : HashState σ) (H : HashFn) : Prop :=
  I.outLen = H.outLen ∧ I.blockLen = H.blockLen ∧
    ∀ parts : List Bytes, I.finish (parts.foldl I.update I.init) = H.digest parts.flatten

/-- The functions an implementation provides. -/
structure CryptoImpl where
  Sha1State : Type
  Sha256State : Type
  Sha384State : Type
  Sha512State : Type
  sha1 : HashState Sha1State
  sha256 : HashState Sha256State
  sha384 : HashState Sha384State
  sha512 : HashState Sha512State
  /-- HMAC over any hash state; `none`-free: every key and text is accepted. -/
  hmac : {σ : Type} → HashState σ → (key text : Bytes) → Bytes
  hkdfExtract : {σ : Type} → HashState σ → (salt : Option Bytes) → (ikm : Bytes) → Bytes
  /-- `none` is the refusal of inputs outside RFC 5869 2.3. -/
  hkdfExpand : {σ : Type} → HashState σ → (prk info : Bytes) → (length : Nat) → Option Bytes
  /-- `none` is the refusal of inputs outside RFC 8446 7.1 and RFC 5869 2.3. -/
  expandLabel : {σ : Type} → HashState σ → (secret label context : Bytes) → (length : Nat) →
    Option Bytes
  xorNonce : (iv : Bytes) → (n : Nat) → Bytes
  sshKey : {σ : Type} → HashState σ → (k h : Bytes) → SshKeyUse → (sessionId : Bytes) →
    (need : Nat) → Bytes
  aead : AeadAlg → Aead
  aes128 : BlockCipher
  aes256 : BlockCipher
  chacha20 : ChaCha20
  x25519 : (k u : Bytes) → Bytes
  x448 : (k u : Bytes) → Bytes
  ed25519 : SignatureScheme

/-- RFC 8439 2.8.2: the AEAD_CHACHA20_POLY1305 example. -/
def chachaPolyExampleKey : Bytes :=
  hex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
def chachaPolyExampleNonce : Bytes := hex "070000004041424344454647"
def chachaPolyExampleAad : Bytes := hex "50515253c0c1c2c3c4c5c6c7"
def chachaPolyExamplePlaintext : Bytes := ascii ("Ladies and Gentlemen of the class of '99: " ++
  "If I could offer you only one tip for the future, sunscreen would be it.")
def chachaPolyExampleCiphertext : Bytes := hex ("d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6" ++
  "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58" ++
  "fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b6116" ++
  "1ae10b594f09e26a7e902ecbd0600691")

/-- RFC 9001 A.4: the Retry Pseudo-Packet of the example (ODCID length and
ODCID, then the Retry packet without its tag) and the Retry Integrity Tag. -/
def retryExamplePseudoPacket : Bytes :=
  hex "088394c8f03e515708ff000000010008f067a5502a4262b5746f6b656e"
def retryExampleTag : Bytes := hex "04a265ba2eff4d829058fb3f0f2496ba"

-- The example data has the lengths the RFCs print.
#guard chachaPolyExamplePlaintext.length == 114
#guard chachaPolyExampleCiphertext.length == 114 + 16
#guard retryExamplePseudoPacket.length == 1 + 8 + 20

/-- The obligations. Each field cites the rule it discharges. -/
structure CryptoImpl.Obligations (c : CryptoImpl) : Prop where
  /-- FIPS 180-4 (RFC 6234 6): the four hash states compute the four hashes. -/
  sha1_computes : c.sha1.Computes CryptoSpec.sha1
  sha256_computes : c.sha256.Computes CryptoSpec.sha256
  sha384_computes : c.sha384.Computes CryptoSpec.sha384
  sha512_computes : c.sha512.Computes CryptoSpec.sha512
  /-- RFC 2104 2: HMAC, for every hash state that computes a valid hash. -/
  hmac_eq : ∀ {σ : Type} (I : HashState σ) (H : HashFn), H.Valid → I.Computes H →
    ∀ key text, c.hmac I key text = CryptoSpec.hmac H key text
  /-- RFC 5869 2.2. -/
  hkdfExtract_eq : ∀ {σ : Type} (I : HashState σ) (H : HashFn), H.Valid → I.Computes H →
    ∀ salt ikm, c.hkdfExtract I salt ikm = CryptoSpec.hkdfExtract H salt ikm
  /-- RFC 5869 2.3: for a PRK of at least HashLen octets, the output for
  L ≤ 255 * HashLen and refusal for a longer L. -/
  hkdfExpand_eq : ∀ {σ : Type} (I : HashState σ) (H : HashFn), H.Valid → I.Computes H →
    ∀ prk info l, HkdfPrkOk H prk → c.hkdfExpand I prk info l =
      if HkdfExpandOk H l then some (CryptoSpec.hkdfExpand H prk info l) else none
  /-- RFC 8446 7.1: HKDF-Expand-Label inside its bounds, refusal outside, for a
  secret of at least Hash.length octets (every secret of RFC 8446 7.1 and
  RFC 9001 5 is one). -/
  expandLabel_eq : ∀ {σ : Type} (I : HashState σ) (H : HashFn), H.Valid → I.Computes H →
    ∀ secret label context l, HkdfPrkOk H secret → c.expandLabel I secret label context l =
      if ExpandLabelOk H label context l then some (CryptoSpec.expandLabel H secret label context l)
      else none
  /-- RFC 8446 5.3, RFC 9001 5.3: the nonce of a 64-bit number and an IV of at
  least 8 octets. -/
  xorNonce_eq : ∀ iv n, 8 ≤ iv.length → n < 2 ^ 64 → c.xorNonce iv n = CryptoSpec.xorNonce iv n
  /-- RFC 4253 7.2. -/
  sshKey_eq : ∀ {σ : Type} (I : HashState σ) (H : HashFn), H.Valid → I.Computes H →
    ∀ k h use sessionId need, c.sshKey I k h use sessionId need = CryptoSpec.sshKey H k h use sessionId need
  /-- RFC 5116 2 and 4 for each algorithm, with the parameters of RFC 5116 5,
  RFC 6655 3 and RFC 8439 2.8. -/
  aead_valid : ∀ alg, (c.aead alg).Valid
  aead_is : ∀ alg, (c.aead alg).Is alg
  /-- RFC 5116 4 lets an implementation accept less than P_MAX and A_MAX
  (`Aead.pLimit`, `Aead.aLimit`). These limits cover every TLS 1.3 record
  (RFC 8446 5.2: at most 2^14 + 256 octets) and every QUIC packet in a UDP
  datagram (at most 65527 octets), and meet RFC 5116 4's "SHOULD be at least
  65,536". -/
  aead_limits : ∀ alg, 2 ^ 16 ≤ (c.aead alg).pLimit ∧ 2 ^ 16 ≤ (c.aead alg).aLimit
  /-- RFC 8439 2.8.2. -/
  chachaPoly_example : (c.aead .chacha20Poly1305).encrypt chachaPolyExampleKey chachaPolyExampleNonce
    chachaPolyExamplePlaintext chachaPolyExampleAad = some chachaPolyExampleCiphertext
  /-- RFC 9001 A.5: the protected payload of the short header packet. -/
  chachaPoly_quic_example : (c.aead .chacha20Poly1305).encrypt
    (hex "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8")
    (hex "e0459b3474bdd0e46d417eb0") (hex "01") (hex "4200bff4") =
      some (hex "655e5cd55c41f69080575d7999c25a5bfb")
  /-- RFC 9001 5.8 and A.4: the Retry Integrity Tag is AEAD_AES_128_GCM of the
  empty plaintext. -/
  aes128Gcm_retry_example : (c.aead .aes128Gcm).encrypt (retryKey .v1) (retryNonce .v1) [] retryExamplePseudoPacket =
    some retryExampleTag
  /-- RFC 9001 5.4.3: AES-128 and AES-256 block functions on 16-octet blocks. -/
  aes128_shape : c.aes128.Valid ∧ c.aes128.keyLen = 16 ∧ c.aes128.blockLen = 16
  aes256_shape : c.aes256.Valid ∧ c.aes256.keyLen = 32 ∧ c.aes256.blockLen = 16
  /-- RFC 9001 A.2: the AES header protection mask of the client Initial. -/
  aes128_hp_example : aesMask c.aes128 (hex "9f50449e04a0e810283a1e9933adedd2")
    (hex "d1b1c98dd7689fb8ec11d242b123dc9b") = hex "437b9aec36"
  /-- RFC 8439 2.4. -/
  chacha20_valid : c.chacha20.Valid
  /-- RFC 9001 A.5: the ChaCha20 header protection mask. -/
  chacha20_hp_example : chachaMask c.chacha20
    (hex "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4")
    (hex "5e5cd55c41f69080575d7999c25a5bfb") = hex "aefefe7d03"
  /-- RFC 7748 5: X25519 and X448 on every input of the right length. -/
  x25519_eq : ∀ k u, k.length = 32 → u.length = 32 → c.x25519 k u = CryptoSpec.x25519 k u
  x448_eq : ∀ k u, k.length = 56 → u.length = 56 → c.x448 k u = CryptoSpec.x448 k u
  /-- RFC 8032 5.1: Ed25519 signatures verify; the fixed lengths. -/
  ed25519_valid : c.ed25519.Valid
  ed25519_shape : c.ed25519.IsEd25519Shape
  /-- RFC 8032 7.1, TEST 1 and TEST 2. -/
  ed25519_test1 : ∀ rand,
    c.ed25519.publicKey (hex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60") =
      hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a" ∧
    c.ed25519.sign (hex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60") [] rand =
      hex ("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155" ++
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
  ed25519_test2 : ∀ rand,
    c.ed25519.publicKey (hex "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb") =
      hex "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c" ∧
    c.ed25519.sign (hex "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
      (hex "72") rand =
      hex ("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da" ++
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00")

end CryptoSpec
