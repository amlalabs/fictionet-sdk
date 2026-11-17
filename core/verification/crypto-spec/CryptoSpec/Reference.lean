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
  have fold (parts : List Bytes) (acc : Bytes) :
      parts.foldl List.append acc = acc ++ parts.flatten := by
    induction parts generalizing acc with
    | nil => simp
    | cons part parts ih => simp [ih, List.append_assoc]
  refine ⟨rfl, rfl, fun parts _ => ?_⟩
  simp [IncrementalHash.reference, fold]

theorem flatten_chunks {n : Nat} (hn : 0 < n) :
    ∀ (fuel : Nat) (l : Bytes), l.length ≤ fuel → (chunks n fuel l).flatten = l
  | 0, l, h => by rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]; simp [chunks]
  | fuel + 1, l, h => by
    by_cases he : l.isEmpty
    · rw [List.isEmpty_iff.mp he]; simp [chunks]
    · have hne : l ≠ [] := by simpa using he
      have hlen : (l.drop n).length ≤ fuel := by
        have := List.length_pos_of_ne_nil hne
        simp; omega
      simp [chunks, he, flatten_chunks hn fuel (l.drop n) hlen]

theorem length_le_of_mem_chunks {n : Nat} :
    ∀ (fuel : Nat) (l : Bytes), ∀ c ∈ chunks n fuel l, c.length ≤ n
  | 0, _, c, hc => by simp [chunks] at hc
  | fuel + 1, l, c, hc => by
    by_cases he : l.isEmpty
    · simp [chunks, he] at hc
    · simp only [chunks, he, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
      rcases hc with hc | hc
      · rw [hc]; simp
      · exact length_le_of_mem_chunks fuel (l.drop n) c hc

/-- Digest one complete message through the incremental interface, as used
by HMAC (RFC 2104 2) and the key derivations: the message is absorbed in
parts of at most `sliceMax` octets, as a Rust caller passes it. -/
def IncrementalHash.toHashFn {σ : Type} (I : IncrementalHash σ) : HashFn where
  outLen := I.outLen
  blockLen := I.blockLen
  digest msg := I.finish ((chunks sliceMax msg.length msg).foldl I.update I.init)

theorem IncrementalHash.toHashFn_eq {σ : Type} {I : IncrementalHash σ} {H : HashFn}
    (h : I.Computes H) : I.toHashFn = H := by
  obtain ⟨ho, hb, hd⟩ := h
  have digest : (fun msg => I.finish ((chunks sliceMax msg.length msg).foldl I.update I.init)) =
      H.digest := by
    funext msg
    rw [hd _ (length_le_of_mem_chunks _ _), flatten_chunks sliceMax_pos _ _ (Nat.le_refl _)]
  cases H
  simp_all [IncrementalHash.toHashFn]

/-- A complete schedule using the RFC 8446 reference definitions. -/
def Tls13Schedule.reference (H : HashFn) : Tls13Schedule where
  earlySecret := CryptoSpec.earlySecret H
  derivedSalt s := some (CryptoSpec.derivedSalt H s)
  handshakeSecret s d := some (CryptoSpec.handshakeSecret H s d)
  masterSecret s := some (CryptoSpec.masterSecret H s)
  deriveSecret s l t := if ExpandLabelOk H l t H.outLen then some (CryptoSpec.deriveSecret H s l t)
    else none
  scheduleSecret s l t := if t.length ≤ 255 then some (CryptoSpec.scheduleSecret H s l t) else none
  nextTrafficSecret s := some (CryptoSpec.nextTrafficSecret H s)
  trafficKey s l := if ExpandLabelOk H (ascii "key") [] l then some (CryptoSpec.trafficKey H s l)
    else none
  trafficIv s l := if ExpandLabelOk H (ascii "iv") [] l then some (CryptoSpec.trafficIv H s l)
    else none
  exporter s label context l := if ExpandLabelOk H label (H.digest []) H.outLen ∧
      ExpandLabelOk H (ascii "exporter") (H.digest context) l then
    some (CryptoSpec.exporter H s label context l) else none
  finishedKey s := some (CryptoSpec.finishedKey H s)
  verifyData s t := some (CryptoSpec.verifyData H s t)

theorem Tls13Schedule.reference_obligations (H : HashFn) : (Tls13Schedule.reference H).Obligations H where
  earlySecret_eq _ _ := rfl
  derivedSalt_eq _ _ _ := rfl
  handshakeSecret_eq _ _ _ _ _ := rfl
  masterSecret_eq _ _ _ := rfl
  deriveSecret_eq _ _ _ _ _ _ _ := rfl
  scheduleSecret_eq _ _ _ _ _ _ := rfl
  nextTrafficSecret_eq _ _ _ := rfl
  trafficKey_eq _ _ _ _ _ := rfl
  trafficIv_eq _ _ _ _ _ := rfl
  exporter_eq _ _ _ _ _ _ _ _ _ := rfl
  finishedKey_eq _ _ _ := rfl
  verifyData_eq _ _ _ _ _ := rfl

#print axioms Tls13Schedule.reference_obligations

/-- The constructions of RFC 2104 2, RFC 5869 2, RFC 8446 7.1, RFC 8446 5.3
and RFC 4253 7.2, using only the supplied hash state operations and
lengths. -/
def Constructions.reference : Constructions where
  tls13 I := Tls13Schedule.reference I.toHashFn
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

/-- The constructions' obligations have a concrete inhabitant, with no
assumptions. -/
theorem Constructions.reference_obligations : Constructions.reference.Obligations where
  tls13_obligations I H _ _ h := by
    simpa [reference, IncrementalHash.toHashFn_eq h] using Tls13Schedule.reference_obligations H
  hmac_eq I H _ _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  hkdfExtract_eq I H _ _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  hkdfExpand_eq I H _ _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  expandLabel_eq I H _ _ h := by simp [reference, IncrementalHash.toHashFn_eq h]
  xorNonce_eq _ _ _ _ _ := rfl
  sshKey_eq I H _ _ h := by simp [reference, IncrementalHash.toHashFn_eq h]

#print axioms Constructions.reference_obligations

/-- All primitives use their reference definitions cited in `Obligations`,
and the constructions are `Constructions.reference`. -/
def CryptoImpl.reference : CryptoImpl where
  toConstructions := Constructions.reference
  Sha1State := Bytes
  Sha256State := Bytes
  Sha384State := Bytes
  Sha512State := Bytes
  sha1 := IncrementalHash.reference CryptoSpec.sha1
  sha256 := IncrementalHash.reference CryptoSpec.sha256
  sha384 := IncrementalHash.reference CryptoSpec.sha384
  sha512 := IncrementalHash.reference CryptoSpec.sha512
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
  toObligations := Constructions.reference_obligations
  sha1_computes := IncrementalHash.reference_computes _
  sha256_computes := IncrementalHash.reference_computes _
  sha384_computes := IncrementalHash.reference_computes _
  sha512_computes := IncrementalHash.reference_computes _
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
  mlKem768_encaps_eq _ _ _ _ := rfl
  mlKem768_decaps_eq _ _ _ _ := rfl
  x25519MlKem768Offer_eq _ _ _ _ _ _ := rfl
  x25519MlKem768Answer_eq _ _ _ _ _ _ := rfl
  x25519MlKem768Finish_eq _ _ _ _ _ _ := rfl

#print axioms CryptoImpl.reference_obligations

end CryptoSpec
