module
public import CryptoSpec.Obligations

@[expose] public section

/-! # A reference satisfying the complete crypto interface

The hash state retains the absorbed bytes. The generic constructions digest
through the supplied incremental interface; no reference hash is guessed or
selected from a proof. This is an executable specification witness, not a
bounded-memory Rust implementation. -/

namespace CryptoSpec

open Wire

/-- A concrete incremental presentation of any hash, preserving the digest
of the complete message (FIPS 180-4, RFC 6234 6). -/
def IncrementalHash.reference (H : HashFn) : IncrementalHash Bytes where
  outLen := H.outLen
  blockLen := H.blockLen
  init := []
  update := List.append
  finish := H.digest

theorem IncrementalHash.reference_computes (H : HashFn) :
    (IncrementalHash.reference H).Computes H := by
  refine ⟨rfl, rfl, ?_⟩
  intro parts
  have fold (acc : Bytes) : parts.foldl List.append acc = acc ++ parts.flatten := by
    induction parts generalizing acc with
    | nil => simp
    | cons part parts ih => simp [ih, List.append_assoc]
  simp [IncrementalHash.reference, fold]

/-- Digest one complete message through the incremental interface, as used
by HMAC (RFC 2104 2) and the key derivations. -/
def IncrementalHash.toHashFn {σ : Type} (I : IncrementalHash σ) : HashFn where
  outLen := I.outLen
  blockLen := I.blockLen
  digest msg := I.finish (I.update I.init msg)

theorem IncrementalHash.toHashFn_eq {σ : Type} {I : IncrementalHash σ} {H : HashFn}
    (h : I.Computes H) : I.toHashFn = H := by
  obtain ⟨ho, hb, hd⟩ := h
  have digest : (fun msg => I.finish (I.update I.init msg)) = H.digest := by
    funext msg
    simpa using hd [msg]
  cases H
  simp_all [IncrementalHash.toHashFn]

/-- All primitives use their reference definitions cited in `Obligations`.
The constructions of RFC 2104 2, RFC 5869 2, RFC 8446 7.1 and RFC 4253 7.2
use only the supplied hash state operations and lengths. -/
def CryptoImpl.reference : CryptoImpl where
  Sha1State := Bytes
  Sha256State := Bytes
  Sha384State := Bytes
  Sha512State := Bytes
  sha1 := IncrementalHash.reference CryptoSpec.sha1
  sha256 := IncrementalHash.reference CryptoSpec.sha256
  sha384 := IncrementalHash.reference CryptoSpec.sha384
  sha512 := IncrementalHash.reference CryptoSpec.sha512
  hmac I := CryptoSpec.hmac I.toHashFn
  hkdfExtract I := CryptoSpec.hkdfExtract I.toHashFn
  hkdfExpand I prk info length :=
    if HkdfExpandOk I.toHashFn length then some (CryptoSpec.hkdfExpand I.toHashFn prk info length)
    else none
  expandLabel I secret label context length :=
    if ExpandLabelOk I.toHashFn label context length then
      some (CryptoSpec.expandLabel I.toHashFn secret label context length)
    else none
  xorNonce := CryptoSpec.xorNonce
  sshKey I := CryptoSpec.sshKey I.toHashFn
  aead := AeadAlg.reference
  aes128 := CryptoSpec.aes128
  aes256 := CryptoSpec.aes256
  chacha20 := CryptoSpec.chacha20
  x25519 := CryptoSpec.x25519
  x448 := CryptoSpec.x448
  group := NamedGroup.group
  ed25519 := CryptoSpec.ed25519 true
  rsaPss := CryptoSpec.rsaPss
  rsaPkcs1 := CryptoSpec.rsaPkcs1
  ecdsa curve := CryptoSpec.ecdsa curve.curve
  ed25519Cofactored := true
  mlKem768 := MlKem.kemUpTo MlKem.mlKem768 280
  mlKemLimit := some 280
  x25519MlKem768Offer := X25519MlKem768.offer (MlKem.kemUpTo MlKem.mlKem768 280)
  x25519MlKem768Answer := X25519MlKem768.answer (MlKem.kemUpTo MlKem.mlKem768 280)
  x25519MlKem768Finish := X25519MlKem768.finish (MlKem.kemUpTo MlKem.mlKem768 280)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The complete obligation structure has a concrete inhabitant, with no
assumptions. The rejection examples are checked by kernel reduction. -/
theorem CryptoImpl.reference_obligations : CryptoImpl.reference.Obligations where
  sha1_computes := IncrementalHash.reference_computes _
  sha256_computes := IncrementalHash.reference_computes _
  sha384_computes := IncrementalHash.reference_computes _
  sha512_computes := IncrementalHash.reference_computes _
  hmac_eq I H _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  hkdfExtract_eq I H _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  hkdfExpand_eq I H _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  expandLabel_eq I H _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  xorNonce_eq _ _ _ _ := rfl
  sshKey_eq I H _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  aead_valid alg := alg.reference_meets.1
  aead_params alg := alg.reference_meets.2.1
  aead_limits alg := alg.reference_meets.2.2
  aead_encrypt_eq _ _ _ _ _ _ := rfl
  aes128_shape := ⟨rfl, rfl⟩
  aes256_shape := ⟨rfl, rfl⟩
  aes128_eq _ _ _ _ := rfl
  aes256_eq _ _ _ _ := rfl
  chacha20_eq _ _ _ _ _ _ _ := rfl
  x25519_eq _ _ _ _ := rfl
  x448_eq _ _ _ _ := rfl
  group_shape _ := ⟨rfl, rfl, rfl⟩
  group_publicKey_eq _ _ _ := rfl
  group_agree_eq _ _ _ _ := rfl
  ed25519_shape := CryptoSpec.ed25519_shape true
  ed25519_matches := SignatureScheme.Matches.refl _
  ed25519_rejects := by decide +kernel
  rsaPss_matches _ := SignatureScheme.Matches.refl _
  rsaPkcs1_matches _ := SignatureScheme.Matches.refl _
  ecdsa_matches _ _ := SignatureScheme.Matches.refl _

  mlKemLimit_ok := Nat.le_refl 280
  mlKem768_keyGen_eq _ _ _ _ := rfl
  mlKem768_encaps_eq _ _ _ := rfl
  mlKem768_decaps_eq _ _ := rfl
  x25519MlKem768Offer_eq _ _ _ _ _ _ := rfl
  x25519MlKem768Answer_eq _ _ _ _ _ := rfl
  x25519MlKem768Finish_eq _ _ _ _ := rfl

#print axioms CryptoImpl.reference_obligations

end CryptoSpec
