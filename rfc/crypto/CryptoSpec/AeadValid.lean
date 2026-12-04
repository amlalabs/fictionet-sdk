module
public import CryptoSpec.ChaChaPoly

@[expose] public section

/-! Length and recovery for the reference AEADs (RFC 5116 sections 2 and 4).
The counter modes share one proof, using only the length of each stream block. -/

namespace CryptoSpec

open Wire

theorem xorBytes_twice : ∀ (p stream : Bytes), p.length ≤ stream.length →
    xorBytes (xorBytes p stream) stream = p
  | [], _, _ => by simp [xorBytes]
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [xorBytes, List.cons.injEq]
      constructor
      · calc
          byte ((byte (x.val ^^^ y.val)).val ^^^ y.val) = byte x.val := by
            congr 1
            rw [byte_val, Nat.mod_eq_of_lt (byte_xor_lt x y)]
            simp
          _ = x := byte_val_self x
      · exact xorBytes_twice xs ys (by simpa using h)

theorem chunks_nil (size fuel : Nat) : chunks size fuel [] = [] := by
  cases fuel <;> simp [chunks]

/-- A counter mode preserves length and is its own inverse. The fuel covers
the input's length, including its final partial block. -/
theorem counterMode_length_recover {S : Type} (size : Nat) (hs : 0 < size)
    (stream : S → Bytes) (next : S → S) (run : List Bytes → S → Bytes)
    (hnil : ∀ s, run [] s = [])
    (hcons : ∀ b bs s, run (b :: bs) s = xorBytes b (stream s) ++ run bs (next s))
    (hstream : ∀ s, (stream s).length = size) :
    ∀ fuel p s, p.length ≤ fuel →
      (run (chunks size fuel p) s).length = p.length ∧
      run (chunks size fuel (run (chunks size fuel p) s)) s = p := by
  intro fuel
  induction fuel with
  | zero =>
      intro p s hp
      have he : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [he, chunks, hnil]
  | succ fuel ih =>
      intro p s hp
      by_cases he : p = []
      · simp [he, chunks_nil, hnil]
      have hn : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      have ht : (p.take size).length ≤ (stream s).length := by simp [hstream]
      have hx : (xorBytes (p.take size) (stream s)).length = min size p.length := by
        simp [hstream]
      have hd : (p.drop size).length ≤ fuel := by simp; omega
      obtain ⟨hl, hr⟩ := ih (p.drop size) (next s) hd
      have hout : (run (chunks size (fuel + 1) p) s).length = p.length := by
        simp only [chunks, hn, Bool.false_eq_true, ↓reduceIte, hcons,
          List.length_append, hx, hl, List.length_drop]
        omega
      refine ⟨hout, ?_⟩
      have houtn : (run (chunks size (fuel + 1) p) s).isEmpty = false := by
        apply List.isEmpty_eq_false_iff.mpr
        intro h
        have : p.length = 0 := by rw [← hout, h]; rfl
        exact he (List.eq_nil_of_length_eq_zero this)
      rw [chunks, houtn]
      simp only [Bool.false_eq_true, ↓reduceIte, hcons]
      by_cases hshort : p.length ≤ size
      · have hdrop : p.drop size = [] := List.drop_eq_nil_iff.mpr hshort
        have htake : p.take size = p := List.take_of_length_le hshort
        simp only [chunks, hn, Bool.false_eq_true, ↓reduceIte, hcons,
          hdrop, chunks_nil, hnil, List.append_nil, htake]
        have hxl : (xorBytes p (stream s)).length ≤ size := by simp [hstream]
        rw [List.take_of_length_le hxl, List.drop_eq_nil_iff.mpr hxl,
          chunks_nil, hnil, List.append_nil, xorBytes_twice p (stream s) (by rw [hstream]; exact hshort)]
      · have hfull : (xorBytes (p.take size) (stream s)).length = size := by
          rw [hx]; omega
        simp only [chunks, hn, Bool.false_eq_true, ↓reduceIte, hcons]
        rw [List.take_append, List.drop_append, hfull]
        rw [List.drop_eq_nil_iff.mpr (Nat.le_of_eq hfull)]
        simp only [Nat.sub_self, List.take_zero, List.drop_zero, List.append_nil,
          List.nil_append]
        rw [List.take_of_length_le (by omega), xorBytes_twice _ _ ht, hr]
        exact List.take_append_drop size p

theorem gctr_length_recover (E : BlockCipher)
    (hE : ∀ k b, (E.encryptBlock k b).length = 16) (k p cb : Bytes) :
    (gctr E k (blocks16 p) cb).length = p.length ∧
    gctr E k (blocks16 (gctr E k (blocks16 p) cb)) cb = p := by
  have h := counterMode_length_recover 16 (by omega) (E.encryptBlock k) inc32 (gctr E k)
    (fun _ => rfl) (fun _ _ _ => rfl) (hE k) p.length p cb (by omega)
  refine ⟨h.1, ?_⟩
  unfold blocks16
  rw [h.1]
  exact h.2

theorem ccmCtr_length_recover (E : BlockCipher)
    (hE : ∀ k b, (E.encryptBlock k b).length = 16) (k n p : Bytes) (i : Nat) :
    (ccmCtr E k n (blocks16 p) i).length = p.length ∧
    ccmCtr E k n (blocks16 (ccmCtr E k n (blocks16 p) i)) i = p := by
  have h := counterMode_length_recover 16 (by omega) (fun i => E.encryptBlock k (ccmCounterBlock n i))
    (· + 1) (ccmCtr E k n) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => hE _ _) p.length p i (by omega)
  refine ⟨h.1, ?_⟩
  unfold blocks16
  rw [h.1]
  exact h.2

theorem length_chachaBlock (k : Bytes) (i : Nat) (n : Bytes) :
    (chachaBlock k i n).length = 64 := by
  simp [chachaBlock, List.length_flatMap]

theorem chacha20Encrypt_length_recover (k n p : Bytes) (i : Nat) :
    (chacha20Encrypt k i n p).length = p.length ∧
    chacha20Encrypt k i n (chacha20Encrypt k i n p) = p := by
  have h := counterMode_length_recover 64 (by omega) (fun i => chachaBlock k i n)
    (· + 1) (chachaBlocks k n) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => length_chachaBlock _ _ _) p.length p i (by omega)
  refine ⟨h.1, ?_⟩
  unfold chacha20Encrypt
  rw [h.1]
  exact h.2

/-- Appending a fixed tag and recovering the encrypted prefix suffice for
the AEAD interface's length, acceptance, and authenticated inverse laws. -/
theorem aeadOf_valid (alg : AeadAlg) (sealFn : Bytes → Bytes → Bytes → Bytes → Bytes)
    (recover : Bytes → Bytes → Bytes → Bytes)
    (hlen : ∀ k n p a, alg.params.Admits k n p a →
      (sealFn k n p a).length = p.length + alg.tagLen)
    (hrec : ∀ k n p a, alg.params.Admits k n p a →
      recover k n ((sealFn k n p a).take p.length) = p) :
    (aeadOf alg sealFn recover).Valid := by
  have hadm : ∀ k n p a, (aeadOf alg sealFn recover).Admits k n p a ↔
      alg.params.Admits k n p a := fun _ _ _ _ => Iff.rfl
  refine ⟨alg.params_valid, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k n p a h
    simp only [hadm] at h
    simp [aeadOf, h]
  · intro k n p a h
    simp only [hadm] at h
    simp [aeadOf, h]
  · intro k n c a h
    change ¬ (k.length = alg.params.keyLen ∧ alg.params.nMin ≤ n.length ∧
      n.length ≤ alg.params.nMax ∧ a.length ≤ alg.params.aMax) at h
    simp only [aeadOf]
    split
    · rename_i hh
      exact False.elim (h ⟨hh.1.1, hh.1.2.1, hh.1.2.2.1, hh.1.2.2.2.2⟩)
    · rfl
  · intro k n p a c h
    change (if alg.params.Admits k n p a then some (sealFn k n p a) else none) = some c at h
    split at h
    · rename_i ha
      cases h
      exact (hlen k n p a ha).trans (alg.ctLen_eq p.length).symm
    · cases h
  · intro k n p a c h
    change (if alg.params.Admits k n p a then some (sealFn k n p a) else none) = some c at h
    split at h
    · rename_i ha
      cases h
      change (if alg.params.Admits k n _ a ∧ sealFn k n _ a = sealFn k n p a then _ else _) = _
      rw [hlen k n p a ha, Nat.add_sub_cancel, hrec k n p a ha]
      simp [ha]
    · cases h
  · intro k n c a p h
    change (if alg.params.Admits k n _ a ∧ sealFn k n _ a = c then _ else _) = some p at h
    split at h
    · rename_i hh
      cases h
      simp [aeadOf, hh.1, hh.2]
    · cases h

theorem gcmSeal_length_recover (E : BlockCipher)
    (hE : ∀ k b, (E.encryptBlock k b).length = 16) (k n p a : Bytes) :
    (gcmSeal E k n p a).length = p.length + 16 ∧
    gcmRecover E k n ((gcmSeal E k n p a).take p.length) = p := by
  obtain ⟨hl, hr⟩ := gctr_length_recover E hE k p (inc32 (gcmJ0 n))
  constructor
  · simp [gcmSeal, gctr, hl, hE]
  · unfold gcmSeal gcmRecover
    rw [← hl, List.take_left]
    exact hr

theorem length_cbcMac (E : BlockCipher)
    (hE : ∀ k b, (E.encryptBlock k b).length = 16) (k x : Bytes) :
    (cbcMac E k x).length = 16 := by
  have hfold : ∀ (bs : List Bytes) (acc : Bytes), acc.length = 16 →
      (bs.foldl (fun y b => E.encryptBlock k (xorBytes y b)) acc).length = 16 := by
    intro bs
    induction bs with
    | nil => intro acc ha; exact ha
    | cons b bs ih => intro acc _; exact ih _ (hE _ _)
  exact hfold (blocks16 x) (zeros 16) (length_zeros 16)

theorem ccmSeal_length_recover (E : BlockCipher)
    (hE : ∀ k b, (E.encryptBlock k b).length = 16) (tagLen : Nat)
    (ht : tagLen ≤ 16) (k n p a : Bytes) :
    (ccmSeal E tagLen k n p a).length = p.length + tagLen ∧
    ccmRecover E k n ((ccmSeal E tagLen k n p a).take p.length) = p := by
  obtain ⟨hl, hr⟩ := ccmCtr_length_recover E hE k n p 1
  constructor
  · simp [ccmSeal, hl, length_cbcMac E hE, hE, Nat.min_eq_left ht]
  · unfold ccmSeal ccmRecover
    rw [← hl, List.take_left]
    exact hr

theorem chachaPolySeal_length_recover (k n p a : Bytes) :
    (chachaPolySeal k n p a).length = p.length + 16 ∧
    chacha20Encrypt k 1 n ((chachaPolySeal k n p a).take p.length) = p := by
  obtain ⟨hl, hr⟩ := chacha20Encrypt_length_recover k n p 1
  constructor
  · simp [chachaPolySeal, poly1305, hl]
  · unfold chachaPolySeal
    rw [← hl, List.take_left]
    exact hr

theorem aes128GcmRef_valid : aes128GcmRef.Valid :=
  aeadOf_valid .aes128Gcm _ _
    (fun k n p a _ => (gcmSeal_length_recover aes128 length_aesCipher k n p a).1)
    (fun k n p a _ => (gcmSeal_length_recover aes128 length_aesCipher k n p a).2)

theorem aes256GcmRef_valid : aes256GcmRef.Valid :=
  aeadOf_valid .aes256Gcm _ _
    (fun k n p a _ => (gcmSeal_length_recover aes256 length_aesCipher k n p a).1)
    (fun k n p a _ => (gcmSeal_length_recover aes256 length_aesCipher k n p a).2)

theorem aes128CcmRef_valid : aes128CcmRef.Valid :=
  aeadOf_valid .aes128Ccm _ _
    (fun k n p a _ => (ccmSeal_length_recover aes128 length_aesCipher 16 (by omega) k n p a).1)
    (fun k n p a _ => (ccmSeal_length_recover aes128 length_aesCipher 16 (by omega) k n p a).2)

theorem aes128Ccm8Ref_valid : aes128Ccm8Ref.Valid :=
  aeadOf_valid .aes128Ccm8 _ _
    (fun k n p a _ => (ccmSeal_length_recover aes128 length_aesCipher 8 (by omega) k n p a).1)
    (fun k n p a _ => (ccmSeal_length_recover aes128 length_aesCipher 8 (by omega) k n p a).2)

theorem chacha20Poly1305Ref_valid : chacha20Poly1305Ref.Valid :=
  aeadOf_valid .chacha20Poly1305 _ _
    (fun k n p a _ => (chachaPolySeal_length_recover k n p a).1)
    (fun k n p a _ => (chachaPolySeal_length_recover k n p a).2)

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

end CryptoSpec
