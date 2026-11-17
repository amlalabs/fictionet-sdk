module
public import CryptoSpec.Tls13
public import CryptoSpec.Quic
public import CryptoSpec.Ssh
public import CryptoSpec.KeyAgreement
public import CryptoSpec.Ed25519
public import CryptoSpec.Ecdsa
public import CryptoSpec.AeadValid
public import CryptoSpec.MlKem

@[expose] public section

/-! # What an implementation must prove

`CryptoImpl` lists the functions an implementation of the crypto interfaces
provides, in the shape the Rust translation has (see INTERFACE in
`CryptoSpec`). `CryptoImpl.Obligations` is the statement it must satisfy:
one field per obligation. The constructions (HMAC, HKDF, HKDF-Expand-Label,
the SSH keys) are generic over the hash and must equal the specification for
every hash state that computes a valid hash. Every primitive has a reference
definition here, and the implementation must equal it on every input in its
domain: the hashes, AES, the AEADs, ChaCha20, X25519, X448, the TLS key
agreement groups, Ed25519, RSASSA-PSS, RSASSA-PKCS1-v1_5 and ECDSA. -/

namespace CryptoSpec

open Wire

/-- The platform's `usize::MAX`: an upper bound on every Rust slice length.
The obligations include every input representable on that platform, including
inputs longer than four GiB on a 64-bit platform. -/
def sliceMax : Nat := 2 ^ System.Platform.numBits - 1

theorem sliceMax_ge : 2 ^ 32 - 1 ≤ sliceMax := by
  rcases System.Platform.numBits_eq with h | h <;> simp [sliceMax, h]

theorem sliceMax_pos : 0 < sliceMax := by
  have := sliceMax_ge
  omega

/-- The largest hash block (B, RFC 2104 section 2) the generic constructions
take. The Rust constructions hold K0 in a buffer of this many octets
(`MAX_BLOCK`). Every hash the protocols use for HMAC, HKDF or key derivation
fits: SHA-1 and SHA-256 have 64-octet blocks, SHA-384 and SHA-512 have
128-octet blocks (RFC 6234 1). -/
def blockMax : Nat := 128

/-- The incremental form of a hash: a state, `update` to absorb octets, and
`finish`. This is the shape of the Rust `IncrementalHash` trait. -/
structure IncrementalHash (σ : Type) where
  outLen : Nat
  blockLen : Nat
  init : σ
  update : σ → Bytes → σ
  finish : σ → Bytes

/-- `I` computes `H`: absorbing any sequence of parts and finishing gives the
hash of their concatenation, so the result does not depend on how the input
is split; the lengths are `H`'s. Each part is what one Rust `update` call
takes, a slice, so it has at most `sliceMax` octets; the whole message has
any length. -/
def IncrementalHash.Computes {σ : Type} (I : IncrementalHash σ) (H : HashFn) : Prop :=
  I.outLen = H.outLen ∧ I.blockLen = H.blockLen ∧
    ∀ parts : List Bytes, (∀ part ∈ parts, part.length ≤ sliceMax) →
      I.finish (parts.foldl I.update I.init) = H.digest parts.flatten

/-- RFC 5116 5.1 to 5.3, RFC 6655 3, RFC 8439 2.8: the reference of each
AEAD algorithm. -/
def AeadAlg.reference : AeadAlg → Aead
  | .aes128Gcm => aes128GcmRef
  | .aes256Gcm => aes256GcmRef
  | .chacha20Poly1305 => chacha20Poly1305Ref
  | .aes128Ccm => aes128CcmRef
  | .aes128Ccm8 => aes128Ccm8Ref

/-- The AEAD obligations can be met together: each reference satisfies
RFC 5116 2 and 4 (`CryptoSpec.AeadValid`), has its algorithm's parameters,
and accepts the 2^16-octet inputs `aead_limits` asks for. -/
theorem AeadAlg.reference_meets (alg : AeadAlg) :
    alg.reference.Valid ∧ alg.reference.HasParamsOf alg ∧
      2 ^ 16 ≤ alg.reference.pLimit ∧ 2 ^ 16 ≤ alg.reference.aLimit := by
  cases alg
  · exact ⟨aes128GcmRef_valid, rfl, by decide, by decide⟩
  · exact ⟨aes256GcmRef_valid, rfl, by decide, by decide⟩
  · exact ⟨chacha20Poly1305Ref_valid, rfl, by decide, by decide⟩
  · exact ⟨aes128CcmRef_valid, rfl, by decide, by decide⟩
  · exact ⟨aes128Ccm8Ref_valid, rfl, by decide, by decide⟩

/-- RFC 8446 section 7 and section 4.4.4: the schedule for one hash
instance. Secret outputs have the hash's output length. -/
structure Tls13Schedule where
  earlySecret : Option Bytes → Bytes
  derivedSalt : Bytes → Option Bytes
  handshakeSecret : Bytes → Option Bytes → Option Bytes
  masterSecret : Bytes → Option Bytes
  deriveSecret : (secret label transcriptHash : Bytes) → Option Bytes
  scheduleSecret : Bytes → ScheduleLabel → Bytes → Option Bytes
  nextTrafficSecret : Bytes → Option Bytes
  trafficKey : Bytes → Nat → Option Bytes
  trafficIv : Bytes → Nat → Option Bytes
  exporter : (secret label contextValue : Bytes) → Nat → Option Bytes
  finishedKey : Bytes → Option Bytes
  verifyData : (baseKey transcriptHash : Bytes) → Option Bytes

/-- Every schedule function equals its RFC definition, including refusal
outside the label and expansion bounds. Secret inputs meet RFC 5869's PRK
domain; the RFC does not prescribe expansion with a shorter PRK. -/
structure Tls13Schedule.Obligations (s : Tls13Schedule) (H : HashFn) : Prop where
  earlySecret_eq : ∀ psk, (∀ p ∈ psk, p.length ≤ sliceMax) →
    s.earlySecret psk = CryptoSpec.earlySecret H psk
  derivedSalt_eq : ∀ secret, secret.length ≤ sliceMax →
    HkdfPrkOk H secret →
    s.derivedSalt secret = some (CryptoSpec.derivedSalt H secret)
  handshakeSecret_eq : ∀ early dhe, early.length ≤ sliceMax →
    (∀ d ∈ dhe, d.length ≤ sliceMax) →
    HkdfPrkOk H early →
    s.handshakeSecret early dhe = some (CryptoSpec.handshakeSecret H early dhe)
  masterSecret_eq : ∀ handshake, handshake.length ≤ sliceMax →
    HkdfPrkOk H handshake →
    s.masterSecret handshake = some (CryptoSpec.masterSecret H handshake)
  deriveSecret_eq : ∀ secret label th, secret.length ≤ sliceMax → label.length ≤ sliceMax →
    th.length ≤ sliceMax → HkdfPrkOk H secret → s.deriveSecret secret label th =
      if ExpandLabelOk H label th H.outLen then some (CryptoSpec.deriveSecret H secret label th)
      else none
  scheduleSecret_eq : ∀ secret label th, secret.length ≤ sliceMax → th.length ≤ sliceMax →
    HkdfPrkOk H secret →
    s.scheduleSecret secret label th =
      if th.length ≤ 255 then some (CryptoSpec.scheduleSecret H secret label th) else none
  nextTrafficSecret_eq : ∀ secret, secret.length ≤ sliceMax →
    HkdfPrkOk H secret →
    s.nextTrafficSecret secret = some (CryptoSpec.nextTrafficSecret H secret)
  trafficKey_eq : ∀ secret l, secret.length ≤ sliceMax → l ≤ sliceMax →
    HkdfPrkOk H secret →
    s.trafficKey secret l =
      if ExpandLabelOk H (ascii "key") [] l then some (CryptoSpec.trafficKey H secret l) else none
  trafficIv_eq : ∀ secret l, secret.length ≤ sliceMax → l ≤ sliceMax →
    HkdfPrkOk H secret →
    s.trafficIv secret l =
      if ExpandLabelOk H (ascii "iv") [] l then some (CryptoSpec.trafficIv H secret l) else none
  exporter_eq : ∀ secret label context l, secret.length ≤ sliceMax → label.length ≤ sliceMax →
    context.length ≤ sliceMax → l ≤ sliceMax → HkdfPrkOk H secret →
    s.exporter secret label context l =
      if ExpandLabelOk H label (H.digest []) H.outLen ∧
          ExpandLabelOk H (ascii "exporter") (H.digest context) l then
        some (CryptoSpec.exporter H secret label context l) else none
  finishedKey_eq : ∀ secret, secret.length ≤ sliceMax →
    HkdfPrkOk H secret →
    s.finishedKey secret = some (CryptoSpec.finishedKey H secret)
  verifyData_eq : ∀ secret th, secret.length ≤ sliceMax → th.length ≤ sliceMax →
    HkdfPrkOk H secret →
    s.verifyData secret th = some (CryptoSpec.verifyData H secret th)

/-- The generic constructions an implementation provides, over any hash
state. They use no primitive but the hash they are given, so their
obligations (`Constructions.Obligations`) are met, and proved, apart from the
primitives'. -/
structure Constructions where
  tls13 : {σ : Type} → IncrementalHash σ → Tls13Schedule
  /-- HMAC over any hash state; every key and text is accepted. -/
  hmac : {σ : Type} → IncrementalHash σ → (key text : Bytes) → Bytes
  hkdfExtract : {σ : Type} → IncrementalHash σ → (salt : Option Bytes) → (ikm : Bytes) → Bytes
  /-- `none` is the refusal of inputs outside RFC 5869 2.3. -/
  hkdfExpand : {σ : Type} → IncrementalHash σ → (prk info : Bytes) → (length : Nat) → Option Bytes
  /-- `none` is the refusal of inputs outside RFC 8446 7.1 and RFC 5869 2.3. -/
  expandLabel : {σ : Type} → IncrementalHash σ → (secret label context : Bytes) → (length : Nat) →
    Option Bytes
  xorNonce : (iv : Bytes) → (n : Nat) → Bytes
  sshKey : {σ : Type} → IncrementalHash σ → (k h : Bytes) → SshKeyUse → (sessionId : Bytes) →
    (need : Nat) → Bytes

/-- The obligations of the constructions: each equals its RFC definition for
every hash state that computes a valid hash with a block of at most
`blockMax` octets, on every input that fits in a slice (`sliceMax`). -/
structure Constructions.Obligations (c : Constructions) : Prop where
  /-- RFC 8446 section 7 and section 4.4.4: the entire schedule. -/
  tls13_obligations : ∀ {σ : Type} (I : IncrementalHash σ) (H : HashFn), H.Valid →
    H.blockLen ≤ blockMax → I.Computes H → (c.tls13 I).Obligations H
  /-- RFC 2104 2: HMAC. -/
  hmac_eq : ∀ {σ : Type} (I : IncrementalHash σ) (H : HashFn), H.Valid → H.blockLen ≤ blockMax →
    I.Computes H → ∀ key text, key.length ≤ sliceMax → text.length ≤ sliceMax →
      c.hmac I key text = CryptoSpec.hmac H key text
  /-- RFC 5869 2.2. -/
  hkdfExtract_eq : ∀ {σ : Type} (I : IncrementalHash σ) (H : HashFn), H.Valid →
    H.blockLen ≤ blockMax → I.Computes H → ∀ salt ikm, (∀ s ∈ salt, s.length ≤ sliceMax) →
      ikm.length ≤ sliceMax → c.hkdfExtract I salt ikm = CryptoSpec.hkdfExtract H salt ikm
  /-- RFC 5869 2.3: for a PRK of at least HashLen octets, the output for
  L ≤ 255 * HashLen and refusal for a longer L. -/
  hkdfExpand_eq : ∀ {σ : Type} (I : IncrementalHash σ) (H : HashFn), H.Valid →
    H.blockLen ≤ blockMax → I.Computes H → ∀ prk info l, prk.length ≤ sliceMax →
      info.length ≤ sliceMax → l ≤ sliceMax → HkdfPrkOk H prk → c.hkdfExpand I prk info l =
        if HkdfExpandOk H l then some (CryptoSpec.hkdfExpand H prk info l) else none
  /-- RFC 8446 7.1: HKDF-Expand-Label inside its bounds, refusal outside, for a
  secret of at least Hash.length octets (every secret of RFC 8446 7.1 and
  RFC 9001 5 is one). -/
  expandLabel_eq : ∀ {σ : Type} (I : IncrementalHash σ) (H : HashFn), H.Valid →
    H.blockLen ≤ blockMax → I.Computes H → ∀ secret label context l,
      secret.length ≤ sliceMax → label.length ≤ sliceMax → context.length ≤ sliceMax →
      l ≤ sliceMax → HkdfPrkOk H secret → c.expandLabel I secret label context l =
        if ExpandLabelOk H label context l then
          some (CryptoSpec.expandLabel H secret label context l)
        else none
  /-- RFC 8446 5.3, RFC 9001 5.3: the nonce of a 64-bit number and an IV of at
  least 8 octets. -/
  xorNonce_eq : ∀ iv n, 8 ≤ iv.length → iv.length ≤ sliceMax → n < 2 ^ 64 →
    c.xorNonce iv n = CryptoSpec.xorNonce iv n
  /-- RFC 4253 7.2. -/
  sshKey_eq : ∀ {σ : Type} (I : IncrementalHash σ) (H : HashFn), H.Valid →
    H.blockLen ≤ blockMax → I.Computes H → ∀ k h use sessionId need, k.length ≤ sliceMax →
      h.length ≤ sliceMax → sessionId.length ≤ sliceMax → need ≤ sliceMax →
      c.sshKey I k h use sessionId need = CryptoSpec.sshKey H k h use sessionId need

/-- The functions an implementation provides: the constructions and the
primitives. -/
structure CryptoImpl extends Constructions where
  Sha1State : Type
  Sha256State : Type
  Sha384State : Type
  Sha512State : Type
  sha1 : IncrementalHash Sha1State
  sha256 : IncrementalHash Sha256State
  sha384 : IncrementalHash Sha384State
  sha512 : IncrementalHash Sha512State
  aead : AeadAlg → Aead
  aes128 : BlockCipher
  aes256 : BlockCipher
  chacha20 : ChaCha20
  x25519 : (k u : Bytes) → Bytes
  x448 : (k u : Bytes) → Bytes
  /-- The TLS 1.3 key exchange of each named group. -/
  group : NamedGroup → KeyAgreement
  ed25519 : SignatureScheme Bytes Bytes
  /-- RSASSA-PSS and RSASSA-PKCS1-v1_5 with each hash. -/
  rsaPss : SignatureHash → SignatureScheme RsaPrivateKey RsaPublicKey
  rsaPkcs1 : SignatureHash → SignatureScheme RsaPrivateKey RsaPublicKey
  /-- ECDSA on each curve with each hash. -/
  ecdsa : EcdsaCurve → SignatureHash → SignatureScheme Bytes Bytes
  /-- RFC 8032 5.1.7 step 3: which group equation the verifier checks
  (`true`: [8][S]B = [8]R + [8][k]A'; `false`: [S]B = R + [k]A'). -/
  ed25519Cofactored : Bool
  /-- ML-KEM-768 (FIPS 203), the KEM of X25519MLKEM768, with its randomness
  as inputs. -/
  mlKem768 : Kem
  /-- FIPS 203 Appendix B: the implementation's bound on SampleNTT's loop,
  `none` for no bound. -/
  mlKemLimit : MlKem.Limit
  /-- Hybrid draft section 4.1: decapsulation key and client share. -/
  x25519MlKem768Offer : (d z x : Bytes) → Option (Bytes × Bytes)
  /-- Hybrid draft sections 4.2 and 4.3: server share and shared secret. -/
  x25519MlKem768Answer : (share m y : Bytes) → Option (Bytes × Bytes)
  /-- Hybrid draft sections 4.2 and 4.3: client's shared secret. -/
  x25519MlKem768Finish : (dk x share : Bytes) → Option Bytes

/-- The obligations. Each field cites the rule it discharges; the
constructions' are `Constructions.Obligations`. -/
structure CryptoImpl.Obligations (c : CryptoImpl) : Prop
    extends Constructions.Obligations c.toConstructions where
  /-- FIPS 180-4 (RFC 6234 6): the four hash states compute the four hashes. -/
  sha1_computes : c.sha1.Computes CryptoSpec.sha1
  sha256_computes : c.sha256.Computes CryptoSpec.sha256
  sha384_computes : c.sha384.Computes CryptoSpec.sha384
  sha512_computes : c.sha512.Computes CryptoSpec.sha512
  /-- RFC 5116 2 and 4 for each algorithm, with the parameters of RFC 5116 5,
  RFC 6655 3 and RFC 8439 2.8. -/
  aead_valid : ∀ alg, (c.aead alg).Valid
  aead_params : ∀ alg, (c.aead alg).HasParamsOf alg
  /-- RFC 5116 2.1 lets an implementation accept less than P_MAX and A_MAX
  (`Aead.pLimit`, `Aead.aLimit`). These limits cover every TLS 1.3 record
  (RFC 8446 5.2: at most 2^14 + 256 octets) and every QUIC packet in a UDP
  datagram (at most 65527 octets), and meet RFC 5116 4's "SHOULD be at least
  65,536". -/
  aead_limits : ∀ alg, 2 ^ 16 ≤ (c.aead alg).pLimit ∧ 2 ^ 16 ≤ (c.aead alg).aLimit
  /-- RFC 5116 5.1 to 5.3, RFC 6655 3, RFC 8439 2.8: on every input the
  implementation accepts, encryption is the algorithm's. With `aead_valid`
  this fixes decryption too: it returns the plaintext whose encryption is
  the ciphertext, and FAIL for every other input (RFC 5116 2.2). -/
  aead_encrypt_eq : ∀ alg k n p a, (c.aead alg).Admits k n p a →
    (c.aead alg).encrypt k n p a = alg.reference.encrypt k n p a
  /-- FIPS 197: the AES block functions on 16-octet blocks with 16 and 32
  octet keys (RFC 9001 5.4.3 header protection). -/
  aes128_shape : c.aes128.keyLen = 16 ∧ c.aes128.blockLen = 16
  aes256_shape : c.aes256.keyLen = 32 ∧ c.aes256.blockLen = 16
  aes128_eq : ∀ key block, key.length = 16 → block.length = 16 →
    c.aes128.encryptBlock key block = CryptoSpec.aes128.encryptBlock key block
  aes256_eq : ∀ key block, key.length = 32 → block.length = 16 →
    c.aes256.encryptBlock key block = CryptoSpec.aes256.encryptBlock key block
  /-- RFC 8439 2.3 and 2.4: the raw ChaCha20 function within the 32-bit
  block counter domain. QUIC header protection uses only one block
  (RFC 9001 5.4.4), so every 32-bit initial counter is admissible. -/
  chacha20_eq : ∀ key counter nonce p, key.length = 32 →
    ChaCha20.CounterOk counter p.length → nonce.length = 12 →
    c.chacha20.encrypt key counter nonce p = CryptoSpec.chacha20.encrypt key counter nonce p
  /-- RFC 7748 5: X25519 and X448 on every input of the right length. -/
  x25519_eq : ∀ k u, k.length = 32 → u.length = 32 → c.x25519 k u = CryptoSpec.x25519 k u
  x448_eq : ∀ k u, k.length = 56 → u.length = 56 → c.x448 k u = CryptoSpec.x448 k u
  /-- RFC 8446 4.2.7, 4.2.8, 7.4: each named group has the specification's
  domains and length, and its public keys and shared secrets for valid
  private keys. Peer values are validated (`agree_eq` holds for every peer
  value, so the refusals of 4.2.8.1 and 4.2.8.2 and the all-zero check of
  7.4.2 carry over). -/
  group_shape : ∀ g, (c.group g).PrivateKeyOk = g.group.PrivateKeyOk ∧
    (c.group g).PeerOk = g.group.PeerOk ∧ (c.group g).sharedLen = g.group.sharedLen
  group_publicKey_eq : ∀ g a, g.group.PrivateKeyOk a → (c.group g).publicKey a = g.group.publicKey a
  group_agree_eq : ∀ g a peer, g.group.PrivateKeyOk a → (c.group g).agree a peer = g.group.agree a peer
  /-- RFC 8032 5.1.5 to 5.1.7: the fixed lengths and deterministic signing. -/
  ed25519_shape : c.ed25519.IsEd25519Shape
  /-- RFC 8032 5.1.5 to 5.1.7: public keys and signatures of 32-octet private
  keys are Ed25519's, and verification is Ed25519's on every input, with the
  implementation's choice of group equation. -/
  ed25519_matches : c.ed25519.Matches (CryptoSpec.ed25519 c.ed25519Cofactored)
  /-- RFC 8032 5.1.7 on the RFC 8032 7.1 examples: TEST 1's signature with a
  flipped bit, TEST 2's signature on a changed message, and TEST 1's
  signature with S + L in place of S (step 1, 0 <= s < L) do not verify. -/
  ed25519_rejects :
    c.ed25519.verify ed25519Test1Pub [] ed25519Test1SigFlipped = false ∧
    c.ed25519.verify ed25519Test2Pub ed25519Test2MsgChanged ed25519Test2Sig = false ∧
    c.ed25519.verify ed25519Test1Pub [] ed25519Test1SigSPlusL = false
  /-- RFC 8017 8.1 (RSASSA-PSS as RFC 8446 4.2.3 uses it) and 8.2
  (RSASSA-PKCS1-v1_5, RFC 8446 4.2.3, RFC 4253 6.6, RFC 8332 3), for every
  hash: signatures of valid keys are the reference's, and verification is
  the reference's on every input, so every refusal of RFC 8017 8.1.2, 8.2.2
  and 9.1.2 carries over. -/
  rsaPss_matches : ∀ h, (c.rsaPss h).Matches (CryptoSpec.rsaPss h)
  rsaPkcs1_matches : ∀ h, (c.rsaPkcs1 h).Matches (CryptoSpec.rsaPkcs1 h)
  /-- FIPS 186-4 6.3, 6.4 (SEC 1 4.1.3, 4.1.4) on each curve with each hash
  (RFC 8446 4.2.3, RFC 5656 6.2.1): the same, with the refusals of r and s
  outside [1, n-1] and of invalid public keys. -/
  ecdsa_matches : ∀ curve h, (c.ecdsa curve h).Matches (CryptoSpec.ecdsa curve.curve h)
  /-- FIPS 203 Appendix B: a bound on SampleNTT's loop, if there is one, is
  at least 280 iterations. -/
  mlKemLimit_ok : c.mlKemLimit.Ok
  /-- FIPS 203 Algorithm 19 (KeyGen, with Algorithm 16) for 32-octet d and
  z: the keys of ML-KEM-768, `none` only past the SampleNTT bound. -/
  mlKem768_keyGen_eq : ∀ d z, d.length = 32 → z.length = 32 →
    c.mlKem768.keyGen d z = MlKem.keyGen MlKem.mlKem768 c.mlKemLimit d z
  /-- FIPS 203 Algorithm 20 (Encaps, with Algorithm 17) for 32-octet m, with
  the 7.2 encapsulation key check: a key that fails it is refused. -/
  mlKem768_encaps_eq : ∀ ek m, ek.length ≤ sliceMax → m.length = 32 →
    c.mlKem768.encaps ek m = MlKem.encaps MlKem.mlKem768 c.mlKemLimit ek m
  /-- FIPS 203 Algorithm 21 (Decaps, with Algorithm 18 and implicit
  rejection), with the 7.3 input checks: inputs that fail them are
  refused. -/
  mlKem768_decaps_eq : ∀ dk ct, dk.length ≤ sliceMax → ct.length ≤ sliceMax →
    c.mlKem768.decaps dk ct = MlKem.decaps MlKem.mlKem768 c.mlKemLimit dk ct
  /-- Hybrid draft section 4.1: client key generation and share ordering. -/
  x25519MlKem768Offer_eq : ∀ d z x, d.length = 32 → z.length = 32 → x.length = 32 →
    c.x25519MlKem768Offer d z x = X25519MlKem768.offer (MlKem.kem MlKem.mlKem768 c.mlKemLimit) d z x
  /-- Hybrid draft sections 4.2 and 4.3: exact share lengths, checked
  encapsulation key, X25519 validation and secret concatenation. -/
  x25519MlKem768Answer_eq : ∀ share m y, share.length ≤ sliceMax → m.length = 32 → y.length = 32 →
    c.x25519MlKem768Answer share m y =
      X25519MlKem768.answer (MlKem.kem MlKem.mlKem768 c.mlKemLimit) share m y
  /-- Hybrid draft sections 4.2 and 4.3: exact share lengths,
  decapsulation checks, X25519 validation and secret concatenation. -/
  x25519MlKem768Finish_eq : ∀ dk x share, dk.length ≤ sliceMax → x.length = 32 →
    share.length ≤ sliceMax → c.x25519MlKem768Finish dk x share =
      X25519MlKem768.finish (MlKem.kem MlKem.mlKem768 c.mlKemLimit) dk x share

end CryptoSpec
