module

public import FictionetCore
public import FictionetKdf
public import CryptoSpec
public import Table

@[expose] public section

/-! # The key derivations, over the translation

Theorems about the Aeneas translation of `crypto/kdf/src/lib.rs`, one per
translated function, for every input.

The constructions are generic over their hash. Their theorems hold for every
trait instance `inst` that is a Lean incremental hash `I` (`Refines`: the
translation's `start`, `update`, `finish`, `OUT` and `BLOCK` are `I`'s, which
is conversion only) and every hash `H` that `I` computes, with `H` valid and
its block at most `blockMax` octets (`HashHyp`). That is the hash's own
obligation; the proofs use nothing else about it.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CryptoProofs

open CryptoSpec

variable {Hty σ : Type}

/-! ## The hash -/

/-- The trait instance is the Lean incremental hash `I`. -/
structure Refines (inst : fictionet_kdf.IncrementalHash Hty σ) (I : CryptoSpec.IncrementalHash σ) :
    Prop where
  out : ∃ o : Usize, inst.OUT = ok o ∧ o.val = I.outLen
  block : ∃ b : Usize, inst.BLOCK = ok b ∧ b.val = I.blockLen
  start : inst.start = ok I.init
  update : ∀ s (d : Slice U8), inst.update s d = ok (I.update s d.val)
  /-- `finish` writes the digest into `out`, which holds `OUT` octets: the
  first `OUT` octets of `I`'s. -/
  finish : ∀ s (out : Slice U8), out.val.length = I.outLen →
    ∃ r : Slice U8, inst.finish s out = ok r ∧ r.val = (I.finish s).take I.outLen

/-- What the constructions assume of their hash: the trait instance is `I`,
and `I` computes a valid hash `H` whose block is at most `blockMax` octets. -/
structure HashHyp (inst : fictionet_kdf.IncrementalHash Hty σ) (I : CryptoSpec.IncrementalHash σ)
    (H : HashFn) : Prop where
  refines : Refines inst I
  valid : H.Valid
  block_le : H.blockLen ≤ blockMax
  computes : I.Computes H

/-- The state after absorbing `parts` in order. -/
def absorbed (I : CryptoSpec.IncrementalHash σ) (parts : List Wire.Bytes) : σ :=
  parts.foldl I.update I.init

/-- Every part fits in a slice. -/
def Fits (parts : List Wire.Bytes) : Prop := ∀ p ∈ parts, p.length ≤ sliceMax

theorem fits_append {a b : List Wire.Bytes} (ha : Fits a) (hb : Fits b) : Fits (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem fits_singleton {p : Wire.Bytes} (h : p.length ≤ sliceMax) : Fits [p] := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact h

theorem absorbed_append (I : CryptoSpec.IncrementalHash σ) (parts : List Wire.Bytes)
    (p : Wire.Bytes) : I.update (absorbed I parts) p = absorbed I (parts ++ [p]) := by
  simp [absorbed]

section Hyp

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

theorem HashHyp.outLen_eq (h : HashHyp inst I H) : I.outLen = H.outLen := h.computes.1

theorem HashHyp.blockLen_eq (h : HashHyp inst I H) : I.blockLen = H.blockLen := h.computes.2.1

theorem HashHyp.out_le (h : HashHyp inst I H) : H.outLen ≤ H.blockLen :=
  h.valid.outLen_le_blockLen

theorem HashHyp.blockLen_le_128 (h : HashHyp inst I H) : H.blockLen ≤ 128 := h.block_le

theorem HashHyp.out_pos (h : HashHyp inst I H) : 0 < H.outLen := h.valid.outLen_pos

theorem HashHyp.finish_absorbed (h : HashHyp inst I H) {parts : List Wire.Bytes} (hp : Fits parts) :
    I.finish (absorbed I parts) = H.digest parts.flatten :=
  h.computes.2.2 parts hp

theorem HashHyp.out_spec (h : HashHyp inst I H) :
    inst.OUT ⦃ o => o.val = H.outLen ⦄ := by
  obtain ⟨o, ho, hv⟩ := h.refines.out
  rw [ho, h.outLen_eq] at *
  simpa using hv

theorem HashHyp.block_spec (h : HashHyp inst I H) :
    inst.BLOCK ⦃ b => b.val = H.blockLen ⦄ := by
  obtain ⟨b, hb, hv⟩ := h.refines.block
  rw [hb, h.blockLen_eq] at *
  simpa using hv

theorem HashHyp.start_spec (h : HashHyp inst I H) :
    inst.start ⦃ s => s = absorbed I [] ⦄ := by
  rw [h.refines.start]
  simp [absorbed]

theorem HashHyp.update_spec (h : HashHyp inst I H) (parts : List Wire.Bytes) (d : Slice U8) :
    inst.update (absorbed I parts) d ⦃ s => s = absorbed I (parts ++ [d.val]) ⦄ := by
  rw [h.refines.update, absorbed_append]
  simp

theorem HashHyp.finish_spec (h : HashHyp inst I H) {parts : List Wire.Bytes} (hp : Fits parts)
    (out : Slice U8) (hout : out.val.length = H.outLen) :
    inst.finish (absorbed I parts) out ⦃ r => r.val = H.digest parts.flatten ⦄ := by
  obtain ⟨r, hr, hv⟩ := h.refines.finish (absorbed I parts) out (by rw [h.outLen_eq]; exact hout)
  rw [hr]
  simp only [WP.spec_ok]
  rw [hv, h.finish_absorbed hp, h.outLen_eq]
  exact List.take_of_length_le (le_of_eq (h.valid.length_digest _))

/-- The forms of the instance's specs the `step` tactic uses inside a proof. -/
theorem HashHyp.start_spec' (h : HashHyp inst I H) : inst.start ⦃ s => s = I.init ⦄ := by
  rw [h.refines.start]; simp

theorem HashHyp.update_spec' (h : HashHyp inst I H) :
    ∀ s (d : Slice U8), inst.update s d ⦃ s' => s' = I.update s d.val ⦄ := by
  intro s d; rw [h.refines.update]; simp

theorem HashHyp.finish_spec' (h : HashHyp inst I H) :
    ∀ s (out : Slice U8), out.val.length = H.outLen →
      inst.finish s out ⦃ r => r.val = (I.finish s).take H.outLen ⦄ := by
  intro s out hout
  obtain ⟨r, hr, hv⟩ := h.refines.finish s out (by rw [h.outLen_eq]; exact hout)
  rw [hr]
  simpa [h.outLen_eq] using hv

/-- Finishing a state that absorbed `parts`, through `finish_spec'`. -/
theorem HashHyp.take_digest (h : HashHyp inst I H) (s : σ) (parts : List Wire.Bytes)
    (hs : s = absorbed I parts) (hp : Fits parts) :
    (I.finish s).take H.outLen = H.digest parts.flatten := by
  rw [hs, h.finish_absorbed hp]
  exact List.take_of_length_le (le_of_eq (h.valid.length_digest _))

/-- The digest of the parts absorbed one after another. -/
theorem HashHyp.finish_parts (h : HashHyp inst I H) (parts : List Wire.Bytes) (hp : Fits parts) :
    I.finish (parts.foldl I.update I.init) = H.digest parts.flatten :=
  h.computes.2.2 parts hp

end Hyp

/-! ## Lists -/

theorem setSlice_eq {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  have : min s'.length (s.length - i) = s'.length := by omega
  rw [this, List.take_of_length_le (Nat.le_refl _)]

theorem slice_zero {α : Type} (n : Nat) (l : List α) : l.slice 0 n = l.take n := by
  simp [List.slice]

/-- Writing one more element of `src` at the end of the part already written. -/
theorem set_put_step {α : Type} (base src : List α) (a j : Nat) (hj : j < src.length)
    (hfit : a + src.length ≤ base.length) :
    (base.take a ++ src.take j ++ base.drop (a + j)).set (a + j) src[j] =
      base.take a ++ src.take (j + 1) ++ base.drop (a + (j + 1)) := by
  have hl : (base.take a ++ src.take j).length = a + j := by simp; omega
  have hd : base.drop (a + j) = base[a + j]'(by omega) :: base.drop (a + (j + 1)) := by
    rw [List.drop_eq_getElem_cons (by omega)]; rfl
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, hd, List.set_cons_zero,
    List.take_succ_eq_append_getElem hj]
  simp only [List.append_assoc, List.singleton_append]

theorem byte_zero : Wire.byte 0 = 0#u8 := by decide

theorem zeros_eq (n : Nat) : zeros n = List.replicate n 0#u8 := by simp [zeros, byte_zero]

theorem byte_xor (a b : U8) : Wire.byte (a.val ^^^ b.val) = a ^^^ b := by
  apply UScalar.eq_of_val_eq
  rw [Wire.byte_val, UScalar.val_xor]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (Wire.val_lt a) (Wire.val_lt b))

theorem xorBytes_take_succ (l : List U8) (b : U8) (j : Nat) (hj : j < l.length) :
    xorBytes (l.take (j + 1)) (List.replicate (j + 1) b) =
      xorBytes (l.take j) (List.replicate j b) ++ [l[j] ^^^ b] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [xorBytes, byte_xor]
    | succ j =>
      simp only [List.take_succ_cons, List.replicate_succ, xorBytes, byte_xor, List.cons_append,
        List.cons.injEq, true_and]
      exact ih j (by simpa using hj)

theorem length_xorBytes_replicate (l : List U8) (b : U8) (j : Nat) (hj : j ≤ l.length) :
    (xorBytes (l.take j) (List.replicate j b)).length = j := by
  simp; omega

/-! ## Shared helpers -/

/-- `put`'s loop: the octets of `src` from `i` on written from `a + i`. -/
theorem put_loop_spec (base : List U8) (d : Slice U8) (a : Usize) (src : Slice U8) (i : Usize)
    (hi : i.val ≤ src.val.length) (hfit : a.val + src.val.length ≤ base.length)
    (hd : d.val = base.take a.val ++ src.val.take i.val ++ base.drop (a.val + i.val)) :
    fictionet_kdf.put_loop d a src i ⦃ r =>
      r.val = base.take a.val ++ src.val ++ base.drop (a.val + src.val.length) ⦄ := by
  unfold fictionet_kdf.put_loop
  apply loop.spec_decr_nat (fun p => src.val.length - p.2.val)
    (fun p => p.2.val ≤ src.val.length ∧
      p.1.val = base.take a.val ++ src.val.take p.2.val ++ base.drop (a.val + p.2.val))
  · rintro ⟨d, j⟩ ⟨hj, hd⟩
    dsimp only at hj hd
    simp only [fictionet_kdf.put_loop.body]
    have hlen : d.val.length = base.length := by rw [hd]; simp; omega
    split
    · rename_i hlt
      have hlt' : j.val < src.val.length := by scalar_tac
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      simp only [*, Slice.set_val_eq]
      exact set_put_step base src.val a.val j.val hlt' hfit
    · have hj' : j.val = src.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [hd, hj', List.take_of_length_le (Nat.le_refl _)]
  · exact ⟨hi, hd⟩

/-- `put`: `src` written into `dst` from position `a`. -/
theorem put_spec (dst : Slice U8) (a : Usize) (src : Slice U8)
    (hfit : a.val + src.val.length ≤ dst.val.length) :
    fictionet_kdf.put dst a src ⦃ r =>
      r.val = dst.val.take a.val ++ src.val ++ dst.val.drop (a.val + src.val.length) ⦄ := by
  unfold fictionet_kdf.put
  exact put_loop_spec dst.val dst a src 0#usize (by simp) hfit (by simp)

/-- `xor_pad`'s loop: octets `i` to `n - 1` XORed with `b`. -/
theorem xor_pad_loop_spec (pad0 : List U8) (pad : Array U8 128#usize) (n : Usize) (b : U8)
    (i : Usize) (hn : n.val ≤ 128) (hi : i.val ≤ n.val) (hlen : pad0.length = 128)
    (hp : pad.val = xorBytes (pad0.take i.val) (List.replicate i.val b) ++ pad0.drop i.val) :
    fictionet_kdf.xor_pad_loop pad n b i ⦃ r =>
      r.val = xorBytes (pad0.take n.val) (List.replicate n.val b) ++ pad0.drop n.val ⦄ := by
  unfold fictionet_kdf.xor_pad_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧
      p.1.val = xorBytes (pad0.take p.2.val) (List.replicate p.2.val b) ++ pad0.drop p.2.val)
  · rintro ⟨p, j⟩ ⟨hj, hp⟩
    dsimp only at hj hp
    simp only [fictionet_kdf.xor_pad_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      have hl1 := length_xorBytes_replicate pad0 b j.val (by omega)
      have hget : p.val[j.val]'(by scalar_tac) = pad0[j.val]'(by omega) := by
        simp only [hp]
        rw [List.getElem_append_right (by omega)]
        simp [hl1]
      step* by scalar_tac
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hi2 : i2 = pad0[j.val]'(by omega) ^^^ b := by
        apply UScalar.eq_of_val_eq
        rw [i2_post, UScalar.val_xor, UScalar.val_xor, i1_post, hget]
      simp only [*, Array.set_val_eq]
      rw [List.set_append_right _ _ (by omega), hl1, Nat.sub_self,
        List.drop_eq_getElem_cons (show j.val < pad0.length by omega), List.set_cons_zero,
        xorBytes_take_succ pad0 b j.val (by omega)]
      simp only [List.append_assoc, List.singleton_append]
    · have hj' : j.val = n.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hp, hj']
  · exact ⟨hi, hp⟩

/-- `xor_pad`: the first `n` octets XORed with `b`. -/
theorem xor_pad_spec (pad : Array U8 128#usize) (n : Usize) (b : U8) (hn : n.val ≤ 128) :
    fictionet_kdf.xor_pad pad n b ⦃ r =>
      r.val = xorBytes (pad.val.take n.val) (List.replicate n.val b) ++ pad.val.drop n.val ⦄ := by
  unfold fictionet_kdf.xor_pad
  exact xor_pad_loop_spec pad.val pad n b 0#usize hn (by simp) (by simp) (by simp [xorBytes])

attribute [step] put_spec xor_pad_spec

theorem replicate_split {α : Type} (x : α) {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    List.replicate (b - a) x ++ List.replicate (c - b) x = List.replicate (c - a) x := by
  rw [List.replicate_append_replicate]; congr 1; omega

/-! ## HMAC -/

section Hmac

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

/-- `hmac_key`: K0 (RFC 2104 section 2 step (1)) in the first B octets, zeros
after. -/
theorem hmac_key_spec (h : HashHyp inst I H) (key : Slice U8) (hk : key.val.length ≤ sliceMax) :
    fictionet_kdf.hmac_key inst key ⦃ k0 => k0.val = hmacKey H key.val ++ zeros (128 - H.blockLen) ⦄ := by
  have hb := h.block_spec
  have ho := h.out_spec
  have hs := h.start_spec'
  have hu := h.update_spec'
  have hf := h.finish_spec'
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.hmac_key
  step* by scalar_tac
  · have hd : I.finish state1 = H.digest key.val := by
      rw [state1_post, state_post]
      simpa using h.finish_parts [key.val] (fits_singleton hk)
    have hlong : H.blockLen < key.val.length := by scalar_tac
    rw [s_post2, s1_post, hd, List.take_of_length_le (le_of_eq (hlen _)), Array.repeat_val,
      setSlice_eq _ _ _ (by simp [hlen]; omega)]
    simp only [hmacKey, hlong, ↓reduceIte, hlen, zeros_eq, List.take_zero, List.nil_append,
      List.drop_replicate, List.append_assoc, replicate_split _ hle hbl, Nat.zero_add,
      show (128#usize).val = 128 from rfl]
  · have hshort : key.val.length ≤ H.blockLen := by scalar_tac
    have hs1 : s1.val = key.val ++ List.replicate (128 - key.val.length) 0#u8 := by
      rw [s1_post, s_post, Array.repeat_val]
      simp only [List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate,
        show (128#usize).val = 128 from rfl]
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ (by rw [hs1]; simp; omega), hs1]
    simp only [hmacKey, show ¬ H.blockLen < key.val.length by omega, ↓reduceIte, zeros_eq,
      List.append_assoc, replicate_split _ hshort hbl]

theorem pad_take (K : Wire.Bytes) (b : U8) (n : Nat) (hK : K.length = n) (rest : List U8) :
    ((xorBytes ((K ++ rest).take n) (List.replicate n b) ++ (K ++ rest).drop n).slice 0 n) =
      xorBytes K (List.replicate n b) := by
  have hx : (xorBytes K (List.replicate n b)).length = n := by simp [hK]
  rw [List.take_left' hK, List.drop_left' hK, slice_zero, List.take_left' hx]

theorem byte_36 : Wire.byte 0x36 = 54#u8 := by decide
theorem byte_5c : Wire.byte 0x5c = 92#u8 := by decide

/-- `hmac_start`: the hash state that has absorbed K0 XOR ipad (RFC 2104
section 2 steps (2) and (3)). -/
theorem hmac_start_spec (h : HashHyp inst I H) (k0 : Array U8 128#usize) (K : Wire.Bytes)
    (hK : K.length = H.blockLen) (hk0 : k0.val = K ++ zeros (128 - H.blockLen)) :
    fictionet_kdf.hmac_start inst k0 ⦃ st => st = absorbed I [xorBytes K (ipad H)] ⦄ := by
  have hb := h.block_spec
  have hs := h.start_spec'
  have hu := h.update_spec'
  have hbl := h.blockLen_le_128
  unfold fictionet_kdf.hmac_start
  step* by scalar_tac
  rw [st_post, state_post, s_post, Array.val_to_slice, k01_post, hk0, i_post,
    pad_take K 54#u8 H.blockLen hK (zeros (128 - H.blockLen))]
  simp [absorbed, ipad, byte_36]

/-- `hmac_finish`: H(K0 XOR opad, inner digest) (RFC 2104 section 2 steps (4)
to (7)), for an inner state that has absorbed `parts`. -/
theorem hmac_finish_spec (h : HashHyp inst I H) (k0 : Array U8 128#usize) (K : Wire.Bytes)
    (hK : K.length = H.blockLen) (hk0 : k0.val = K ++ zeros (128 - H.blockLen))
    (inner : σ) (parts : List Wire.Bytes) (hinner : inner = absorbed I parts) (hp : Fits parts)
    (out : Slice U8) (hout : out.val.length = H.outLen) :
    fictionet_kdf.hmac_finish inst k0 inner out ⦃ r =>
      r.val = H.digest (xorBytes K (opad H) ++ H.digest parts.flatten) ⦄ := by
  have hb := h.block_spec
  have ho := h.out_spec
  have hs := h.start_spec'
  have hu := h.update_spec'
  have hf := h.finish_spec'
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.hmac_finish
  step* by scalar_tac
  have hd : s1.val = H.digest parts.flatten := by rw [s1_post]; exact h.take_digest _ _ hinner hp
  have hs3 : s3.val = H.digest parts.flatten := by
    rw [s3_post, Array.val_to_slice, s_post2, Array.repeat_val,
      setSlice_eq _ _ _ (by simp [hd, hlen]; omega), hd, i_post]
    simp only [List.take_zero, List.nil_append, slice_zero]
    exact List.take_left' (hlen _)
  have hs2 : s2.val = xorBytes K (opad H) := by
    rw [s2_post, Array.val_to_slice, k01_post, hk0, i1_post, pad_take K 92#u8 _ hK]
    simp [opad, byte_5c]
  have hfits : Fits [xorBytes K (opad H), H.digest parts.flatten] := by
    have hmax := sliceMax_ge
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> rw [hp]
    · simp [opad, hK]; omega
    · rw [hlen]; omega
  rw [r_post, state2_post, state1_post, state_post, hs2, hs3]
  simpa [absorbed] using h.take_digest _ _ rfl hfits

theorem length_hmacKey' (h : HashHyp inst I H) (key : Wire.Bytes) :
    (hmacKey H key).length = H.blockLen := length_hmacKey h.valid key

theorem fits_short {p : Wire.Bytes} (hp : p.length ≤ 128) : p.length ≤ sliceMax := by
  have := sliceMax_ge
  omega

/-- `hmac`: HMAC(key, text) (RFC 2104 section 2). -/
theorem hmac_spec (h : HashHyp inst I H) (key text out : Slice U8)
    (hk : key.val.length ≤ sliceMax) (ht : text.val.length ≤ sliceMax)
    (hout : out.val.length = H.outLen) :
    fictionet_kdf.hmac inst key text out ⦃ r => r.val = CryptoSpec.hmac H key.val text.val ⦄ := by
  have hu := h.update_spec'
  unfold fictionet_kdf.hmac
  step with hmac_key_spec h key hk as ⟨k0, hk0⟩
  step with hmac_start_spec h k0 (hmacKey H key.val) (length_hmacKey' h _) hk0 as ⟨st, hst⟩
  step as ⟨st1, hst1⟩
  have hfits : Fits [xorBytes (hmacKey H key.val) (ipad H), text.val] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp <;> rw [hp]
    · exact fits_short (by simp [ipad, length_hmacKey' h]; exact h.blockLen_le_128)
    · exact ht
  step with hmac_finish_spec h k0 (hmacKey H key.val) (length_hmacKey' h _) hk0 st1
    [xorBytes (hmacKey H key.val) (ipad H), text.val] (by rw [hst1, hst]; simp [absorbed])
    hfits out hout as ⟨r, hr⟩
  rw [hr]
  simp [CryptoSpec.hmac]

end Hmac

attribute [step] hmac_key_spec hmac_start_spec hmac_finish_spec hmac_spec

/-! ## HKDF -/

section Hkdf

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

theorem zeros_slice (n m : Nat) (hn : n ≤ m) :
    (List.replicate m 0#u8).slice 0 n = zeros n := by
  rw [slice_zero, List.take_replicate, zeros_eq]; congr 1; omega

/-- `hkdf_extract`: PRK = HMAC(salt, IKM) (RFC 5869 2.2), an absent salt
being HashLen zeros. -/
theorem hkdf_extract_spec (h : HashHyp inst I H) (salt : Option (Slice U8)) (ikm out : Slice U8)
    (hs : ∀ s ∈ salt, s.val.length ≤ sliceMax) (hi : ikm.val.length ≤ sliceMax)
    (hout : out.val.length = H.outLen) :
    fictionet_kdf.hkdf_extract inst salt ikm out ⦃ r =>
      r.val = hkdfExtract H (salt.map (·.val)) ikm.val ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  unfold fictionet_kdf.hkdf_extract
  cases salt with
  | none =>
    simp only
    step as ⟨o, hov⟩
    step as ⟨z, hz, hz1⟩
    have hzv : z.val = zeros H.outLen := by
      rw [hz, Array.val_to_slice, Array.repeat_val, hov]
      exact zeros_slice _ _ (by simp; omega)
    step with hmac_spec h z ikm out (by rw [hzv]; exact fits_short (by simp; omega)) hi hout
      as ⟨r, hr⟩
    rw [hr, hzv]
    simp [hkdfExtract]
  | some s =>
    simp only
    step with hmac_spec h s ikm out (hs s rfl) hi hout as ⟨r, hr⟩
    rw [hr]
    simp [hkdfExtract]

theorem take_after {α : Type} (A B : List α) (k : Nat) :
    (A ++ B).take (A.length + k) = A ++ B.take k := by
  simp [List.take_append]

theorem drop_after {α : Type} (A B : List α) (k : Nat) :
    (A ++ B).drop (A.length + k) = B.drop k := by
  simp [List.drop_append]

theorem prefix_take {α : Type} {a b : List α} (h : a <+: b) {n : Nat} (hn : n ≤ a.length) :
    a.take n = b.take n := by
  obtain ⟨t, rfl⟩ := h
  rw [List.take_append_of_le_length hn]

/-- What `hkdf_expand`'s loop keeps after `j` blocks: the first `done` octets
of `out` are those of T(1) | ... | T(j), the rest are still the input's, and
T(j) is the first `previous` octets of `t`. -/
def HkdfExpandInv (H : HashFn) (prk info out0 : Wire.Bytes) (j : Nat)
    (p : Slice U8 × Array U8 128#usize × Usize × Usize × Usize) : Prop :=
  p.2.2.2.1.val = min (j * H.outLen) out0.length ∧ p.2.2.2.2.val = j + 1 ∧
    p.1.val = (hkdfT H prk info j).2.take p.2.2.2.1.val ++ out0.drop p.2.2.2.1.val ∧
    p.2.2.1.val ≤ 128 ∧ p.2.1.val.take p.2.2.1.val = (hkdfT H prk info j).1

theorem length_hkdfT_fst (h : HashHyp inst I H) (prk info : Wire.Bytes) (j : Nat) :
    (hkdfT H prk info j).1.length ≤ H.outLen := by
  cases j with
  | zero => simp [hkdfT]
  | succ j => simp [hkdfT, hkdfNext, length_hmac h.valid]

theorem cast_u8 (x : Usize) : UScalar.cast .U8 x = Wire.byte x.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, Wire.byte_val]
  simp

/-- `hkdf_expand`'s loop: from `j` blocks done to the whole OKM. -/
theorem hkdf_expand_loop_spec (h : HashHyp inst I H) (o : Usize) (hov : o.val = H.outLen)
    (prk info : Slice U8) (hinfo : info.val.length ≤ sliceMax)
    (k0 : Array U8 128#usize) (hk0 : k0.val = hmacKey H prk.val ++ zeros (128 - H.blockLen))
    (out0 : Wire.Bytes) (hn : out0.length ≤ 255 * H.outLen)
    (p : Slice U8 × Array U8 128#usize × Usize × Usize × Usize)
    (hp : ∃ j, HkdfExpandInv H prk.val info.val out0 j p) :
    fictionet_kdf.hkdf_expand_loop inst o info p.1 k0 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 ⦃ r =>
      r.val = hkdfExpand H prk.val info.val out0.length ⦄ := by
  have hu := h.update_spec'
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  have hpos := h.out_pos
  have hlen := h.valid.length_digest
  unfold fictionet_kdf.hkdf_expand_loop
  apply loop.spec_decr_nat (fun p => out0.length - p.2.2.2.1.val)
    (fun p => ∃ j, HkdfExpandInv H prk.val info.val out0 j p) _ _ _ ?_ hp
  rintro ⟨out, t, previous, done, block⟩ ⟨j, hdone, hblock, hout, hprev, ht⟩
  dsimp only at hdone hblock hout hprev ht ⊢
  have hlenT := length_hkdfT h.valid prk.val info.val j
  have houtlen : out.val.length = out0.length := by
    rw [hout]; simp [hlenT]; omega
  simp only [fictionet_kdf.hkdf_expand_loop.body]
  split
  · rename_i hlt
    have hlt' : done.val < out0.length := by scalar_tac
    have hjd : done.val = j * H.outLen := by
      rw [hdone]; exact Nat.min_eq_left (by omega)
    have hj : j < 255 := by
      by_contra hc
      have : 255 * H.outLen ≤ j * H.outLen := Nat.mul_le_mul_right _ (by omega)
      omega
    step as ⟨left, hleft⟩
    have hleftv : left.val = out0.length - done.val := by
      rw [hleft, Slice.len_val, Slice.length, houtlen]
    have hmin : ∃ tk : Usize, (if left < o then ok left else ok o : Result Usize) = ok tk ∧
        tk.val = min (out0.length - done.val) H.outLen := by
      split
      · rename_i hc
        have hc' : left.val < o.val := (UScalar.lt_equiv _ _).mp hc
        exact ⟨left, rfl, by omega⟩
      · rename_i hc
        have hc' : ¬ left.val < o.val := fun x => hc ((UScalar.lt_equiv _ _).mpr x)
        exact ⟨o, rfl, by omega⟩
    obtain ⟨tk, htk, htkv⟩ := hmin
    rw [htk]
    simp only [bind_ok]
    step with hmac_start_spec h k0 (hmacKey H prk.val) (length_hmacKey' h _) hk0 as ⟨st, hst⟩
    step as ⟨s, hs, hs1⟩
    step as ⟨st1, hst1⟩
    step as ⟨st2, hst2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, hs1v⟩
    step as ⟨st3, hst3⟩
    step as ⟨s2, back, hs2, hs2l, hback⟩
    have hTj : s.val = (hkdfT H prk.val info.val j).1 := by
      rw [hs, Array.val_to_slice, slice_zero, ht]
    have hi3v : i3 = Wire.byte (j + 1) := by rw [hi3, cast_u8, hblock]
    have hs1val : s1.val = [Wire.byte (j + 1)] := by
      rw [hs1v, Array.val_to_slice, Array.make_val, hi3v]
    have hst3' : st3 = absorbed I [xorBytes (hmacKey H prk.val) (ipad H),
        (hkdfT H prk.val info.val j).1, info.val, [Wire.byte (j + 1)]] := by
      rw [hst3, hst2, hst1, hst, hTj, hs1val]; simp [absorbed]
    have hfits : Fits [xorBytes (hmacKey H prk.val) (ipad H), (hkdfT H prk.val info.val j).1,
        info.val, [Wire.byte (j + 1)]] := by
      have h1 := length_hkdfT_fst h prk.val info.val j
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with hq | hq | hq | hq <;> rw [hq]
      · exact fits_short (by simp [ipad, length_hmacKey' h]; exact hbl)
      · exact fits_short (by omega)
      · exact hinfo
      · exact fits_short (by simp)
    have hs2len : s2.val.length = H.outLen := by
      have := hs2l; simp only [Slice.length] at this; omega
    step with hmac_finish_spec h k0 (hmacKey H prk.val) (length_hmacKey' h _) hk0 st3 _ hst3'
      hfits s2 hs2len as ⟨s3, hs3⟩
    have hT1 : s3.val = (hkdfT H prk.val info.val (j + 1)).1 := by
      rw [hs3]; simp [hkdfT, hkdfNext, CryptoSpec.hmac, List.append_assoc]
    have hs3len : s3.val.length = H.outLen := by rw [hs3]; exact hlen _
    have htlen : t.val.length = 128 := by simp
    have hback3 : (back s3).val = s3.val ++ t.val.drop H.outLen := by
      rw [hback, setSlice_eq _ _ _ (by omega)]; simp [hs3len]
    step as ⟨s4, hs4, hs4l⟩
    have hs4v : s4.val = s3.val.take tk.val := by
      rw [hs4, Array.val_to_slice, slice_zero, hback3,
        List.take_append_of_le_length (by omega)]
    step as ⟨out1, hout1⟩
    step as ⟨done2, hdone2⟩
    step as ⟨block1, hblock1⟩
    have hs4len : s4.val.length = tk.val := by rw [hs4v]; simp [hs3len]; omega
    have hpre : (List.take done.val (hkdfT H prk.val info.val j).2).length = done.val := by
      simp [hlenT]; omega
    refine ⟨⟨j + 1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show done2.val = _; rw [hdone2, htkv, Nat.succ_mul]; omega
    · show block1.val = _; rw [hblock1, hblock]
    · show out1.val = _
      have hA : List.take done.val (hkdfT H prk.val info.val j).2 = (hkdfT H prk.val info.val j).2 :=
        List.take_of_length_le (by omega)
      have hT : (hkdfT H prk.val info.val j).2.length = done.val := by omega
      have hstep : (hkdfT H prk.val info.val (j + 1)).2 =
          (hkdfT H prk.val info.val j).2 ++ (hkdfT H prk.val info.val (j + 1)).1 := by
        simp [hkdfT]
      rw [hout1, hs4len, hs4v, hT1, hdone2, hout, hA, hstep, ← hT, take_after, drop_after,
        List.take_left', List.drop_drop]
      simp
    · show o.val ≤ 128; omega
    · show (List.take o.val (back s3).val) = _
      rw [hback3, hov, List.take_left' hs3len, hT1]
    · show out0.length - done2.val < out0.length - done.val
      rw [hdone2]; omega
  · have hge : out0.length ≤ done.val := by scalar_tac
    have hd : done.val = out0.length := by omega
    have hjn : out0.length ≤ j * H.outLen := by omega
    simp only [WP.spec_ok]
    rw [hout, hd, List.drop_length, List.append_nil, hkdfExpand]
    rcases Nat.le_total j (hkdfBlockCount H out0.length) with hj | hj
    · exact prefix_take (hkdfT_prefix H _ _ hj) (by rw [hlenT]; exact hjn)
    · exact (prefix_take (hkdfT_prefix H _ _ hj)
        (by rw [length_hkdfT h.valid]; exact le_hkdfBlocks_mul h.valid _)).symm

/-- A call that returns `Result<(), Refused>`: `Ok` with the output `v` when
`ok` holds, `Err` otherwise. -/
def Answers (ok : Prop) (v : Wire.Bytes)
    (r : core.result.Result Unit fictionet_kdf.Refused × Slice U8) : Prop :=
  (ok → r.1 = .Ok () ∧ r.2.val = v) ∧ (¬ ok → r.1 = .Err ())

/-- `hkdf_expand`: the first L octets of T(1) | T(2) | ... (RFC 5869 2.3),
refused when L > 255 HashLen. -/
theorem hkdf_expand_spec (h : HashHyp inst I H) (prk info out : Slice U8)
    (hprk : prk.val.length ≤ sliceMax) (hinfo : info.val.length ≤ sliceMax) :
    fictionet_kdf.hkdf_expand inst prk info out ⦃ r =>
      Answers (HkdfExpandOk H out.val.length) (hkdfExpand H prk.val info.val out.val.length) r ⦄ := by
  have ho := h.out_spec
  have hle := h.out_le
  have hbl := h.blockLen_le_128
  unfold fictionet_kdf.hkdf_expand
  step as ⟨o, hov⟩
  step as ⟨m, hm⟩
  split
  · rename_i hgt
    have hgt' : ¬ HkdfExpandOk H out.val.length := by
      simp only [HkdfExpandOk]; scalar_tac
    simp [Answers, hgt']
  · rename_i hle'
    have hok : HkdfExpandOk H out.val.length := by
      simp only [HkdfExpandOk]; scalar_tac
    step with hmac_key_spec h prk hprk as ⟨k0, hk0⟩
    step with hkdf_expand_loop_spec h o hov prk info hinfo k0 hk0 out.val (by exact hok)
      (out, Array.repeat 128#usize 0#u8, 0#usize, 0#usize, 1#usize)
      ⟨0, by simp, by simp, by simp, by simp, by simp [hkdfT]⟩ as ⟨r, hr⟩
    simp [Answers, hok, hr]

end Hkdf

attribute [step] hkdf_extract_spec hkdf_expand_spec

/-! ## HKDF-Expand-Label -/

section ExpandLabel

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

theorem set_after (P : List U8) (m a : Nat) (ha : P.length = a) (hm : 0 < m) (x : U8) :
    (P ++ List.replicate m 0#u8).set a x = (P ++ [x]) ++ List.replicate (m - 1) 0#u8 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [List.set_append_right _ _ (by omega), ha, Nat.sub_self, List.replicate_succ,
    List.set_cons_zero]
  simp

theorem put_after (P src : List U8) (m a : Nat) (ha : P.length = a) :
    (P ++ List.replicate m 0#u8).take a ++ src ++
        (P ++ List.replicate m 0#u8).drop (a + src.length) =
      (P ++ src) ++ List.replicate (m - src.length) 0#u8 := by
  rw [← ha, List.take_left' rfl, drop_after, List.drop_replicate]

theorem tls13_prefix_val : fictionet_kdf.TLS13_PREFIX.val = tls13Prefix := by
  simp [fictionet_kdf.TLS13_PREFIX, tls13Prefix]; decide

theorem byte_shift (n : Nat) : Wire.byte (n >>> 8) = Wire.byte (n / 256) := by
  rw [Nat.shiftRight_eq_div_pow]

/-- `expand_label`: HKDF-Expand-Label(Secret, Label, Context, Length) with
Length the output's (RFC 8446 7.1), refused outside HkdfLabel's bounds and
HKDF-Expand's. -/
theorem expand_label_spec (h : HashHyp inst I H) (secret label context out : Slice U8)
    (hs : secret.val.length ≤ sliceMax) :
    fictionet_kdf.expand_label inst secret label context out ⦃ r =>
      Answers (ExpandLabelOk H label.val context.val out.val.length)
        (expandLabel H secret.val label.val context.val out.val.length) r ⦄ := by
  have hbits : 8 < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> decide
  unfold fictionet_kdf.expand_label
  step*
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · simp only [Answers, ExpandLabelOk, HkdfLabelOk]; scalar_tac
  · have := sliceMax_ge
    scalar_tac
  · rename_i hne h249 h255 h65535 _
    have hl1 : 1 ≤ label.val.length := by scalar_tac
    have hl2 : label.val.length ≤ 249 := by scalar_tac
    have hc : context.val.length ≤ 255 := by scalar_tac
    have hn : out.val.length < 2 ^ 16 := by scalar_tac
    have hlabel : HkdfLabelOk label.val context.val out.val.length := ⟨hl1, hl2, hc, hn⟩
    have hpre := tls13_prefix_val
    have hplen : tls13Prefix.length = 6 := rfl
    have e1 : info1.val = [i5] ++ List.replicate 513 0#u8 := by
      rw [info1_post, Array.set_val_eq, Array.repeat_val]
      have := set_after [] 514 0 rfl (by decide) i5
      rw [List.nil_append, List.nil_append] at this
      exact this
    have e2 : info2.val = [i5, i7] ++ List.replicate 512 0#u8 := by
      rw [info2_post, Array.set_val_eq, e1]
      exact set_after [i5] 513 1 rfl (by decide) i7
    have e3 : info3.val = [i5, i7, i11] ++ List.replicate 511 0#u8 := by
      rw [info3_post, Array.set_val_eq, e2]
      exact set_after [i5, i7] 512 2 rfl (by decide) i11
    have hs2v : s2.val = tls13Prefix := by rw [s2_post, Array.val_to_slice, hpre]
    have e4 : s3.val = ([i5, i7, i11] ++ tls13Prefix) ++ List.replicate 505 0#u8 := by
      rw [s3_post, s1_post, e3, hs2v, put_after _ _ _ 3 rfl, hplen]
    have e5 : s4.val = ([i5, i7, i11] ++ tls13Prefix) ++ List.replicate 505 0#u8 := by
      rw [s4_post, to_slice_mut_back_post, Array.from_slice_val _ _ (by
        rw [e4]; simp only [List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, hplen]; rfl), e4]
    have e6 : s5.val = ([i5, i7, i11] ++ tls13Prefix ++ label.val) ++
        List.replicate (505 - label.val.length) 0#u8 := by
      rw [s5_post, e5, put_after _ _ _ 9 (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen])]
    have e7 : info6.val = ([i5, i7, i11] ++ tls13Prefix ++ label.val ++ [i14]) ++
        List.replicate (505 - label.val.length - 1) 0#u8 := by
      rw [info6_post, Array.set_val_eq, to_slice_mut_back1_post,
        Array.from_slice_val _ _ (by
          rw [e6]; simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, hplen]; scalar_tac), e6]
      exact set_after _ _ _ (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen, at_post,
          Slice.len_val, Slice.length]) (by omega) i14
    have e8 : s7.val = ([i5, i7, i11] ++ tls13Prefix ++ label.val ++ [i14] ++ context.val) ++
        List.replicate (505 - label.val.length - 1 - context.val.length) 0#u8 := by
      rw [s7_post, s6_post, e7, put_after _ _ _ _ (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen, i15_post,
          at_post, Slice.len_val, Slice.length])]
    have e9 : s8.val = [i5, i7, i11] ++ tls13Prefix ++ label.val ++ [i14] ++ context.val := by
      rw [s8_post, Array.val_to_slice, to_slice_mut_back2_post,
        Array.from_slice_val _ _ (by
          rw [e8]; simp only [List.length_append, List.length_replicate, List.length_cons,
            List.length_nil, hplen]; scalar_tac), e8, slice_zero]
      exact List.take_left' (by
        simp only [List.length_append, List.length_cons, List.length_nil, hplen, i17_post,
          i15_post, at_post, Slice.len_val, Slice.length])
    have hlab : s8.val = hkdfLabel label.val context.val out.val.length := by
      rw [e9, i5_post, i7_post, i11_post, i14_post, cast_u8, cast_u8, cast_u8, cast_u8, i4_post,
        i10_post]
      simp only [hkdfLabel, Slice.len_val, Slice.length, hplen, Wire.beBytes, s_post,
        Array.length_to_slice]
      rw [byte_shift]
      simp [List.append_assoc]
    obtain ⟨hr1, hr2⟩ := r_post
    rw [hlab] at hr1
    refine ⟨fun hok => ?_, fun hnok => hr2 (fun hx => hnok ⟨hlabel, hx⟩)⟩
    obtain ⟨a, b⟩ := hr1 hok.2
    exact ⟨a, by rw [b]; rfl⟩

end ExpandLabel

attribute [step] expand_label_spec

/-! ## The nonce -/

theorem xorNonce_getElem (iv : Wire.Bytes) (n i : Nat) (h : i < iv.length) :
    (xorNonce iv n)[i]'(by simp [length_xorNonce, h]) =
      iv[i] ^^^ Wire.byte (n / 256 ^ (iv.length - 1 - i)) := by
  have hb : (Wire.beBytes iv.length n)[i]'(by simp [h]) =
      Wire.byte (n / 256 ^ (iv.length - 1 - i)) := by
    have := Wire.beBytes_getElem? iv.length n i h
    rw [List.getElem?_eq_getElem (by simp [h])] at this
    exact Option.some.inj this
  have hx : ∀ (a b : Wire.Bytes) (i : Nat) (ha : i < a.length) (hb : i < b.length),
      (xorBytes a b)[i]'(by simp; omega) = a[i] ^^^ b[i] := by
    intro a b
    induction a generalizing b with
    | nil => intro i ha; simp at ha
    | cons x xs ih =>
      intro i ha hb
      cases b with
      | nil => simp at hb
      | cons y ys =>
        cases i with
        | zero => simp [xorBytes, byte_xor]
        | succ i =>
          simp only [xorBytes, List.getElem_cons_succ]
          exact ih ys i (by simpa using ha) (by simpa using hb)
  simp only [xorNonce]
  rw [hx _ _ i (by simp [h]) h, hb]
  apply UScalar.eq_of_val_eq
  simp [Nat.xor_comm]

/-- The octet of `n` at `from_right` octets from the right: zero past the
eighth. -/
theorem octet_eq (n : U64) (k : Nat) (hk : 8 ≤ k) : Wire.byte (n.val / 256 ^ k) = 0#u8 := by
  have : n.val / 256 ^ k = 0 := by
    apply Nat.div_eq_of_lt
    have h1 : n.val < 2 ^ 64 := by scalar_tac
    have h2 : 2 ^ 64 ≤ 256 ^ k := by
      calc 2 ^ 64 = 256 ^ 8 := by norm_num
        _ ≤ 256 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  rw [this]; decide

theorem cast_u8_of {ty : UScalarTy} (x : UScalar ty) : UScalar.cast .U8 x = Wire.byte x.val := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, Wire.byte_val]
  simp

theorem shift_div (x k : Nat) : x >>> (8 * k) = x / 256 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Writing element `i` of `X` over a list whose first `i` elements are
already `X`'s. -/
theorem set_take_step {α : Type} (X Y : List α) (i : Nat) (hX : i < X.length)
    (hY : i < Y.length) :
    (X.take i ++ Y.drop i).set i X[i] = X.take (i + 1) ++ Y.drop (i + 1) := by
  have hl : (X.take i).length = i := by simp; omega
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self,
    List.drop_eq_getElem_cons hY, List.set_cons_zero, List.take_succ_eq_append_getElem hX]
  simp only [List.append_assoc, List.singleton_append]

/-- `octet`: the octet of `n` that is `from_right` octets from the right. -/
theorem octet_spec (n : U64) (fr : Usize) :
    fictionet_kdf.octet n fr ⦃ o => o = Wire.byte (n.val / 256 ^ fr.val) ⦄ := by
  unfold fictionet_kdf.octet
  split
  · rename_i h8
    have h8' : fr.val < 8 := (UScalar.lt_equiv _ _).mp h8
    step as ⟨s, hs⟩
    step as ⟨x, hx, hx'⟩
    simp only [cast_u8_of, hx, hs, shift_div]
  · rename_i h8
    have h8' : ¬ fr.val < 8 := fun x => h8 ((UScalar.lt_equiv _ _).mpr x)
    simp only [WP.spec_ok]
    exact (octet_eq n _ (by omega)).symm

attribute [step] octet_spec

/-- `xor_nonce`'s loop. -/
theorem xor_nonce_loop_spec (iv : Slice U8) (n : U64) (out0 : List U8)
    (hlen : out0.length = iv.val.length) (p : Slice U8 × Usize)
    (hp : p.2.val ≤ iv.val.length ∧
      p.1.val = (xorNonce iv.val n.val).take p.2.val ++ out0.drop p.2.val) :
    fictionet_kdf.xor_nonce_loop iv n p.1 p.2 ⦃ r => r.val = xorNonce iv.val n.val ⦄ := by
  unfold fictionet_kdf.xor_nonce_loop
  apply loop.spec_decr_nat (fun p => iv.val.length - p.2.val)
    (fun p => p.2.val ≤ iv.val.length ∧
      p.1.val = (xorNonce iv.val n.val).take p.2.val ++ out0.drop p.2.val) _ _ _ ?_ hp
  rintro ⟨out, i⟩ ⟨hi, hout⟩
  dsimp only at hi hout ⊢
  have hxl : (xorNonce iv.val n.val).length = iv.val.length := length_xorNonce _ _
  have hol : out.val.length = iv.val.length := by rw [hout]; simp [hxl]; omega
  simp only [fictionet_kdf.xor_nonce_loop.body]
  split
  · rename_i hlt
    have hlt' : i.val < iv.val.length := by scalar_tac
    have hn := xorNonce_getElem iv.val n.val i.val hlt'
    step* by scalar_tac
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    have hyv : i7 = (xorNonce iv.val n.val)[i.val]'(by omega) := by
      apply UScalar.eq_of_val_eq
      rw [i7_post, hn, i6_post, i2_post, i5_post, i4_post]
      simp
    rw [s_post, Slice.set_val_eq, hout, hyv, i8_post,
      set_take_step _ _ _ (by omega) (by omega)]
  · have hi' : i.val = iv.val.length := by scalar_tac
    simp only [WP.spec_ok]
    rw [hout, hi', List.take_of_length_le (by simp [length_xorNonce]), ← hlen, List.drop_length,
      List.append_nil]

/-- `xor_nonce`: the nonce of `n` and `iv` (RFC 8446 5.3, RFC 9001 5.3). -/
theorem xor_nonce_spec (iv : Slice U8) (n : U64) (out : Slice U8)
    (hlen : out.val.length = iv.val.length) :
    fictionet_kdf.xor_nonce iv n out ⦃ r => r.val = xorNonce iv.val n.val ⦄ := by
  unfold fictionet_kdf.xor_nonce
  exact xor_nonce_loop_spec iv n out.val hlen (out, 0#usize) ⟨by simp, by simp⟩

/-! ## SSH key derivation -/

/-- The spec's name for each derived value. -/
def useOf : fictionet_kdf.SshKeyUse → SshKeyUse
  | .IvClientToServer => .ivClientToServer
  | .IvServerToClient => .ivServerToClient
  | .EncClientToServer => .encClientToServer
  | .EncServerToClient => .encServerToClient
  | .MacClientToServer => .macClientToServer
  | .MacServerToClient => .macServerToClient

/-- `letter`: "A" to "F" (RFC 4253 7.2). -/
theorem letter_spec (u : fictionet_kdf.SshKeyUse) :
    fictionet_kdf.SshKeyUse.letter u ⦃ x => x = (useOf u).letter ⦄ := by
  cases u <;> simp only [fictionet_kdf.SshKeyUse.letter, useOf, SshKeyUse.letter, WP.spec_ok] <;> decide

attribute [step] letter_spec

section Ssh

variable {inst : fictionet_kdf.IncrementalHash Hty σ} {I : CryptoSpec.IncrementalHash σ} {H : HashFn}

/-- K1 | ... | Kj (RFC 4253 7.2), none for `j = 0`. -/
def sshSoFar (H : HashFn) (k h first : Wire.Bytes) (j : Nat) : Wire.Bytes :=
  if j = 0 then [] else sshExtend H k h (j - 1) (H.digest first)

theorem sshSoFar_succ (H : HashFn) (k h first : Wire.Bytes) (j : Nat) :
    sshSoFar H k h first (j + 1) = sshSoFar H k h first j ++
      H.digest (if j = 0 then first else k ++ h ++ sshSoFar H k h first j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sshSoFar, sshExtend]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [sshSoFar, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact sshExtend_succ H k h m _

theorem length_sshSoFar {H : HashFn} (hv : H.Valid) (k h first : Wire.Bytes) (j : Nat) :
    (sshSoFar H k h first j).length = j * H.outLen := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [sshSoFar]
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [sshSoFar, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      length_sshExtend hv, hv.length_digest, Nat.succ_mul]
    omega

/-- The first `need` octets of K1 | ... | Kj are the key, once `j` blocks
cover it (RFC 4253 7.2). -/
theorem sshKey_soFar {H : HashFn} (hv : H.Valid) (k h : Wire.Bytes) (use : SshKeyUse)
    (sid : Wire.Bytes) (need j : Nat) (hj : need ≤ j * H.outLen) :
    (sshSoFar H k h (k ++ h ++ [use.letter] ++ sid) j).take need = sshKey H k h use sid need := by
  rcases Nat.eq_zero_or_pos need with rfl | hn
  · simp [sshKey]
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [sshSoFar, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, sshKey]
    have hl1 : need ≤ (sshExtend H k h m (H.digest (k ++ h ++ [use.letter] ++ sid))).length := by
      rw [length_sshExtend hv, hv.length_digest]; rw [Nat.succ_mul] at hj; omega
    have hl2 : need ≤ (sshExtend H k h (hkdfBlockCount H need - 1)
        (H.digest (k ++ h ++ [use.letter] ++ sid))).length := by
      rw [length_sshExtend hv, hv.length_digest]; exact need_le_sshRounds hv need
    rcases Nat.le_total m (hkdfBlockCount H need - 1) with hm | hm
    · exact prefix_take (sshExtend_prefix H k h _ hm) hl1
    · exact (prefix_take (sshExtend_prefix H k h _ hm) hl2).symm

/-- `ssh_key`'s loop: from `j` blocks of the key to the whole key. -/
theorem ssh_key_loop_spec (hh : HashHyp inst I H) (k h : Slice U8) (u : fictionet_kdf.SshKeyUse)
    (sid : Slice U8) (hk : k.val.length ≤ sliceMax) (hhl : h.val.length ≤ sliceMax)
    (hsid : sid.val.length ≤ sliceMax) (out0 : Wire.Bytes) (hn : out0.length ≤ sliceMax)
    (p : Slice U8 × Array U8 128#usize × Usize)
    (hp : ∃ j, p.2.2.val = min (j * H.outLen) out0.length ∧
      p.1.val = (sshSoFar H k.val h.val (k.val ++ h.val ++ [(useOf u).letter] ++ sid.val) j).take
        p.2.2.val ++ out0.drop p.2.2.val) :
    fictionet_kdf.ssh_key_loop inst k h u sid p.1 p.2.1 p.2.2 ⦃ r =>
      r.val = sshKey H k.val h.val (useOf u) sid.val out0.length ⦄ := by
  have ho := hh.out_spec
  have hs := hh.start_spec'
  have hu := hh.update_spec'
  have hf := hh.finish_spec'
  have hle := hh.out_le
  have hbl := hh.blockLen_le_128
  have hpos := hh.out_pos
  have hlen := hh.valid.length_digest
  set first := k.val ++ h.val ++ [(useOf u).letter] ++ sid.val with hfirst
  unfold fictionet_kdf.ssh_key_loop
  apply loop.spec_decr_nat (fun p => out0.length - p.2.2.val)
    (fun p => ∃ j, p.2.2.val = min (j * H.outLen) out0.length ∧
      p.1.val = (sshSoFar H k.val h.val first j).take p.2.2.val ++ out0.drop p.2.2.val) _ _ _ ?_ hp
  rintro ⟨out, t, done⟩ ⟨j, hdone, hout⟩
  dsimp only at hdone hout ⊢
  have hlenS := length_sshSoFar hh.valid k.val h.val first j
  have houtlen : out.val.length = out0.length := by rw [hout]; simp [hlenS]; omega
  simp only [fictionet_kdf.ssh_key_loop.body]
  split
  · rename_i hlt
    have hlt' : done.val < out0.length := by scalar_tac
    have hjd : done.val = j * H.outLen := by rw [hdone]; exact Nat.min_eq_left (by omega)
    step as ⟨left, hleft⟩
    have hleftv : left.val = out0.length - done.val := by
      rw [hleft, Slice.len_val, Slice.length, houtlen]
    step as ⟨o, hov⟩
    have hmin : ∃ tk : Usize, (if left < o then ok left else ok o : Result Usize) = ok tk ∧
        tk.val = min (out0.length - done.val) H.outLen := by
      split
      · rename_i hc
        have hc' : left.val < o.val := (UScalar.lt_equiv _ _).mp hc
        exact ⟨left, rfl, by omega⟩
      · rename_i hc
        have hc' : ¬ left.val < o.val := fun x => hc ((UScalar.lt_equiv _ _).mpr x)
        exact ⟨o, rfl, by omega⟩
    obtain ⟨tk, htk, htkv⟩ := hmin
    rw [htk]
    simp only [bind_ok]
    step as ⟨st, hst⟩
    step as ⟨st1, hst1⟩
    step as ⟨st2, hst2⟩
    have hS : (sshSoFar H k.val h.val first j).length ≤ sliceMax := by rw [hlenS]; omega
    -- The state after the third part: the letter and session id, or the key so far.
    have hthird : (if done = 0#usize then do
          let i3 ← fictionet_kdf.SshKeyUse.letter u
          let s ← lift (Array.to_slice (Array.make 1#usize [ i3 ]))
          let state4 ← inst.update st2 s
          inst.update state4 sid
        else do
          let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := done } out
          inst.update st2 s : Result σ) ⦃ st3 =>
        I.finish st3 = H.digest (if j = 0 then first else
          k.val ++ h.val ++ sshSoFar H k.val h.val first j) ⦄ := by
      split
      · rename_i hz
        have hj0 : j = 0 := by
          have : done.val = 0 := by rw [hz]; rfl
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · exact h0
          · have : H.outLen ≤ j * H.outLen := Nat.le_mul_of_pos_left _ h0
            omega
        step as ⟨l, hl⟩
        step as ⟨s, hs⟩
        step as ⟨st4, hst4⟩
        step as ⟨st5, hst5⟩
        have hfits : Fits [k.val, h.val, [(useOf u).letter], sid.val] := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq | hq | hq | hq <;> rw [hq]
          · exact hk
          · exact hhl
          · exact fits_short (by simp)
          · exact hsid
        rw [hst5, hst4, hst2, hst1, hst, hs, Array.val_to_slice, Array.make_val, hl, hfirst]
        simp only [hj0, ↓reduceIte]
        simpa [absorbed, List.append_assoc] using hh.finish_absorbed hfits
      · rename_i hz
        have hj0 : j ≠ 0 := by
          intro h0
          apply hz
          apply UScalar.eq_of_val_eq
          rw [hjd, h0]; simp
        step as ⟨s, hs, hs1⟩
        step as ⟨st4, hst4⟩
        have hsv : s.val = sshSoFar H k.val h.val first j := by
          rw [hs, slice_zero, hout, List.take_left' (by simp [hlenS]; omega)]
          exact List.take_of_length_le (by omega)
        have hfits : Fits [k.val, h.val, sshSoFar H k.val h.val first j] := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq | hq | hq <;> rw [hq]
          · exact hk
          · exact hhl
          · exact hS
        rw [hst4, hst2, hst1, hst, hsv]
        simp only [hj0, ↓reduceIte]
        simpa [absorbed, List.append_assoc] using hh.finish_absorbed hfits
    step with hthird as ⟨st3, hst3⟩
    step as ⟨s, back, hs, hs1, hback⟩
    step with hf st3 s (by have := hs1; simp only [Slice.length] at this; omega) as ⟨s1, hs1v⟩
    set d := H.digest (if j = 0 then first else k.val ++ h.val ++ sshSoFar H k.val h.val first j)
      with hd
    have hdl : d.length = H.outLen := hlen _
    have hs1d : s1.val = d := by rw [hs1v, hst3]; exact List.take_of_length_le (le_of_eq hdl)
    have hback1 : (back s1).val = d ++ t.val.drop H.outLen := by
      rw [hback, setSlice_eq _ _ _ (by simp [hs1d, hdl]; omega), hs1d]; simp [hdl]
    step as ⟨s2, hs2, hs2l⟩
    have hs2v : s2.val = d.take tk.val := by
      rw [hs2, Array.val_to_slice, slice_zero, hback1, List.take_append_of_le_length (by omega)]
    step as ⟨out1, hout1⟩
    step as ⟨done2, hdone2⟩
    have hs2len : s2.val.length = tk.val := by rw [hs2v]; simp [hdl]; omega
    refine ⟨⟨j + 1, ?_, ?_⟩, ?_⟩
    · show done2.val = _; rw [hdone2, htkv, Nat.succ_mul]; omega
    · show out1.val = _
      have hA : List.take done.val (sshSoFar H k.val h.val first j) = sshSoFar H k.val h.val first j :=
        List.take_of_length_le (by omega)
      have hT : (sshSoFar H k.val h.val first j).length = done.val := by omega
      rw [hout1, hs2len, hs2v, hdone2, hout, hA, sshSoFar_succ, ← hT, take_after, drop_after,
        List.take_left', List.drop_drop]
      simp
    · show out0.length - done2.val < out0.length - done.val
      rw [hdone2]; omega
  · have hge : out0.length ≤ done.val := by scalar_tac
    have hd : done.val = out0.length := by omega
    have hjn : out0.length ≤ j * H.outLen := by omega
    simp only [WP.spec_ok]
    rw [hout, hd, List.drop_length, List.append_nil, hfirst]
    exact sshKey_soFar hh.valid _ _ _ _ _ j hjn

/-- `ssh_key`: the key for `u`, `out.len()` octets (RFC 4253 7.2). -/
theorem ssh_key_spec (hh : HashHyp inst I H) (k h : Slice U8) (u : fictionet_kdf.SshKeyUse)
    (sid out : Slice U8) (hk : k.val.length ≤ sliceMax) (hhl : h.val.length ≤ sliceMax)
    (hsid : sid.val.length ≤ sliceMax) (hn : out.val.length ≤ sliceMax) :
    fictionet_kdf.ssh_key inst k h u sid out ⦃ r =>
      r.val = sshKey H k.val h.val (useOf u) sid.val out.val.length ⦄ := by
  unfold fictionet_kdf.ssh_key
  exact ssh_key_loop_spec hh k h u sid hk hhl hsid out.val hn
    (out, Array.repeat 128#usize 0#u8, 0#usize) ⟨0, by simp, by simp [sshSoFar]⟩

end Ssh

end CryptoProofs
