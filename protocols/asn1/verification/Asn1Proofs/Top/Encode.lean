import Asn1Proofs.Lemmas.Codec
import Asn1Proofs.Lemmas.Header
import Asn1.Spec.Header
import Asn1.Facts.ProtoSpec

/-!
# The translated DER header writer meets X.690

`Header::emitter(Der)` for any definite length and any tag number builds
exactly `Asn1Spec.identifierOctets` followed by
`Asn1Spec.lengthOctets` (X.690 8.1.2.2, 8.1.3, 10.1): `header_encode_rfc`.
-/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Encode

theorem tagClass_ofBits (c : asn1.Class) :
    Asn1Codec.tagClass c =
      Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant c).val.toNat := by
  cases c <;> simp [Asn1Codec.tagClass, asn1.Class.read_discriminant] <;> rfl

theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α),
    List.set_opt l i (some x) = l.set i x := by
  intro l
  induction l with
  | nil => intro i x; simp [List.set_opt]
  | cons hd tl ih =>
    intro i x
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

/-- Writing one octet into the header buffer. -/
theorem put_ok (s : Slice U8) (used : Usize) (b : U8) (h : used.val < s.val.length) :
    ∃ u' : Usize, asn1.put s used b = ok (.Ok (), Slice.set s used b, u') ∧
      u'.val = used.val + 1 := by
  have hadd := Usize.checked_add_bv_spec used 1#usize
  obtain ⟨u', hu', hv⟩ : ∃ u' : Usize, Usize.checked_add used 1#usize = some u' ∧
      u'.val = used.val + 1 := by
    split at hadd
    · rename_i z hz
      exact ⟨z, hz, hadd.2.1⟩
    · simp at hadd
      have := s.property
      omega
  refine ⟨u', ?_, hv⟩
  have hget : s[used]? = some s.val[used.val] := by
    simp [Slice.getElem?_Usize_eq, h]
  simp [asn1.put, core.slice.Slice.get_mut, hget, lift, hu', core.option.Option.ok_or,
    Library.result_branch_ok, Slice.set_opt, Slice.set]
  apply (Slice.eq_iff _ _).mpr
  simp [Slice.setAtNat, set_opt_some]

/-- The last `r` big-endian octets of `n`, most significant first. -/
def beDigits (n : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => n / 256 ^ r % 256 :: beDigits n r

/-- `beDigits n (r + 1)` is `beDigits (n / 256) r` followed by the last
digit of `n`. -/
theorem beDigits_succ : ∀ (r n : Nat), beDigits n (r + 1) = beDigits (n / 256) r ++ [n % 256] := by
  intro r
  induction r with
  | zero => intro n; simp [beDigits]
  | succ r ih =>
    intro n
    have h : n / 256 ^ (r + 1) = n / 256 / 256 ^ r := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    show n / 256 ^ (r + 1) % 256 :: beDigits n (r + 1) =
      (n / 256 / 256 ^ r % 256 :: beDigits (n / 256) r) ++ [n % 256]
    rw [ih, h]
    rfl

theorem base256_eq_beDigits (n : Nat) :
    Asn1Spec.base256 n = beDigits n (Asn1Spec.base256 n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 256
    · rw [Asn1Spec.base256_length_one _ h]
      simp [beDigits, Nat.mod_eq_of_lt h]
    · have hb : Asn1Spec.base256 n = Asn1Spec.base256 (n / 256) ++ [n % 256] := by
        rw [Asn1Spec.base256]
        simp [h]
      have ih' := ih (n / 256) (by omega)
      rw [hb, List.length_append, List.length_singleton, beDigits_succ, ← ih']

theorem base256_split (n : Nat) (h : ¬ n < 256) :
    Asn1Spec.base256 n = Asn1Spec.base256 (n / 256) ++ [n % 256] := by
  rw [Asn1Spec.base256]
  simp [h]

/-- A number from `256 ^ (L - 1)` to below `256 ^ L` has `L` base-256 digits. -/
theorem base256_length_of : ∀ (L n : Nat), 1 ≤ L → 256 ^ (L - 1) ≤ n → n < 256 ^ L →
    (Asn1Spec.base256 n).length = L := by
  intro L
  induction L with
  | zero => intro n h; omega
  | succ L ih =>
    intro n _ hlo hhi
    by_cases hL : L = 0
    · subst hL
      simp at hhi
      rw [Asn1Spec.base256_length_one _ hhi]
      rfl
    · simp only [Nat.add_sub_cancel] at hlo
      have h256 : 256 ≤ 256 ^ L := by
        calc 256 = 256 ^ 1 := rfl
          _ ≤ 256 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      rw [base256_split n (by omega), List.length_append, List.length_singleton]
      have hpow : 256 ^ (L - 1) * 256 = 256 ^ L := by
        rw [← pow_succ]
        congr 1
        omega
      rw [ih (n / 256) (by omega) ?_ ?_]
      · rw [Nat.le_div_iff_mul_le (by decide), hpow]
        exact hlo
      · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hhi

/-- A number below `256 ^ k` has at most `k` base-256 digits. -/
theorem base256_len_le : ∀ (k n : Nat), 1 ≤ k → n < 256 ^ k → (Asn1Spec.base256 n).length ≤ k := by
  intro k
  induction k with
  | zero => intro n h; omega
  | succ k ih =>
    intro n _ hn
    by_cases h : n < 256
    · rw [Asn1Spec.base256_length_one _ h]
      simp
    · have hk : k ≠ 0 := by
        intro hk
        subst hk
        simp at hn
        omega
      rw [base256_split n h, List.length_append, List.length_singleton]
      have := ih (n / 256) (by omega) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hn)
      omega

/-- `usize` is 32 or 64 bits wide. -/
theorem usize_bits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
  simp only [UScalarTy.numBits]
  exact System.Platform.numBits_eq

/-- A `usize` has at most eight base-256 digits. -/
theorem usize_base256_len (n : Usize) : (Asn1Spec.base256 n.val).length ≤ 8 := by
  have hlt : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
  have hle : 2 ^ UScalarTy.Usize.numBits ≤ 256 ^ 8 := by
    rcases usize_bits with h | h <;> rw [h] <;> norm_num
  exact base256_len_le 8 n.val (by decide) (by omega)

theorem take_set_prefix {α : Type} (l : List α) (w : Nat) (y : α) :
    (l.set w y).take w = l.take w := by
  rw [List.set_eq_take_append_cons_drop]
  split
  · rw [List.take_append_of_le_length (by simp; omega)]
    simp
  · rfl

/-- The long-form length loop writes the last `k` big-endian octets of `n`. -/
theorem loop_spec : ∀ (k : Nat) (bytes : Array U8 16#usize) (used n : Usize) (r : U32),
    r.val = k → 8 * k ≤ UScalarTy.Usize.numBits → used.val + k ≤ 16 →
    ∃ p : asn1.PutHeader, asn1.Header.finish_emitter_loop bytes used n r = ok (.Ok p) ∧
      p.len.val = used.val + k ∧
      (p.bytes.val.take p.len.val).map (·.val) =
        (bytes.val.take used.val).map (·.val) ++ beDigits n.val k := by
  intro k
  induction k with
  | zero =>
    intro bytes used n r hr _ _
    have : r = 0#u32 := UScalar.eq_of_val_eq (by simp [hr])
    subst this
    refine ⟨⟨bytes, used, 0#usize⟩, ?_, rfl, by simp [beDigits]⟩
    rw [asn1.Header.finish_emitter_loop]
    simp
  | succ k ih =>
    intro bytes used n r hr hk hu
    have hbits := usize_bits
    have hr0 : r ≠ 0#u32 := by intro h; subst h; simp at hr
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : U32, r - 1#u32 = ok r1 ∧ r1.val = k := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.sub_spec (x := r) (y := 1#u32) (by simp; omega))
      exact ⟨z, hz, by simp at hzv; omega⟩
    obtain ⟨i, hi, hiv⟩ : ∃ i : U32, r1 * 8#u32 = ok i ∧ i.val = 8 * k := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.mul_spec (x := r1) (y := 8#u32) (by
        rw [hr1v]; simp [U32.max_eq]; omega))
      exact ⟨z, hz, by rw [hzv, hr1v]; norm_num [Nat.mul_comm]⟩
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, n >>> i = ok i1 ∧ i1.val = n.val / 256 ^ k := by
      have hb : i.val < UScalarTy.Usize.numBits := by
        omega
      obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (UScalar.ShiftRight_spec n i hb)
      refine ⟨z, hz, ?_⟩
      rw [hzv, hiv, Nat.shiftRight_eq_div_pow, pow_mul]
      norm_num
    have hlen : bytes.val.length = 16 := by simp
    obtain ⟨u1, hput, hu1⟩ := put_ok (Array.to_slice bytes) used (UScalar.cast .U8 i1)
      (by simp [Array.to_slice]; omega)
    let bytes1 := Array.from_slice bytes (Slice.set (Array.to_slice bytes) used (UScalar.cast .U8 i1))
    have hb1 : bytes1.val = bytes.val.set used.val (UScalar.cast .U8 i1) := by
      simp [bytes1, Array.to_slice, Slice.set_val_eq]
    obtain ⟨p, hrun, hlenp, hval⟩ := ih bytes1 u1 n r1 hr1v (by omega) (by omega)
    refine ⟨p, ?_, by omega, ?_⟩
    · rw [asn1.Header.finish_emitter_loop]
      simp [hr0, hr1, lift, Array.to_slice_mut, hi, hi1, hput, Library.result_branch_ok]
      exact hrun
    · rw [hval, hb1, hu1, Library.take_set_succ _ _ _ (by omega)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, beDigits]
      congr 2
      rw [UScalar.cast_val_eq, hi1v]
      simp

/-- The number of long-form length octets the writer computes for a
length of 128 or more. -/
theorem width_spec (n : Usize) (hlo : 128 ≤ n.val) :
    ∃ i2 width : U32, core.num.Usize.BITS - core.num.Usize.leading_zeros n = ok i2 ∧
      core.num.U32.div_ceil i2 8#u32 = ok width ∧
      width.val = (Asn1Spec.base256 n.val).length ∧
      8 * width.val ≤ UScalarTy.Usize.numBits ∧
      Asn1Spec.base256 n.val = beDigits n.val width.val := by
  have hnb : n.bv.toNat = n.val := rfl
  have hn0 : n.bv ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hnb] at this
    simp at this
    omega
  have hbits := usize_bits
  have hlt : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
  have hLhi : Nat.log 2 n.val < UScalarTy.Usize.numBits := Nat.log_lt_of_lt_pow (by omega) hlt
  have hLlo : 7 ≤ Nat.log 2 n.val := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlz : (core.num.Usize.leading_zeros n).val =
      UScalarTy.Usize.numBits - Nat.log 2 n.val - 1 := by
    simp only [core.num.Usize.leading_zeros, BitVec.leadingZeros, hn0, ↓reduceIte, hnb]
    change (BitVec.ofNat 32 (UScalarTy.Usize.numBits - Nat.log 2 n.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hBITS : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    simp [core.num.Usize.BITS]
  obtain ⟨i2, hi2, hi2v⟩ : ∃ i2 : U32,
      core.num.Usize.BITS - core.num.Usize.leading_zeros n = ok i2 ∧
        i2.val = Nat.log 2 n.val + 1 := by
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.sub_spec
      (x := core.num.Usize.BITS) (y := core.num.Usize.leading_zeros n) (by omega))
    exact ⟨z, hz, by omega⟩
  obtain ⟨w, hw, hwv⟩ : ∃ w : U32, core.num.U32.div_ceil i2 8#u32 = ok w ∧
      w.val = (Nat.log 2 n.val + 1 + 7) / 8 := by
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (UScalar.div_ceil.spec i2 8#u32 (by simp))
    refine ⟨z, hz, ?_⟩
    rw [hzv, Nat.ceilDiv_eq_add_pred_div, hi2v]
    simp only [UScalar.val]
    norm_num
    omega
  have h256 : ∀ x, (256 : Nat) ^ x = 2 ^ (8 * x) := by
    intro x
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
  have hge : 2 ^ Nat.log 2 n.val ≤ n.val := Nat.pow_log_le_self 2 (by omega)
  have hsucc : n.val < 2 ^ (Nat.log 2 n.val + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlen : (Asn1Spec.base256 n.val).length = w.val := by
    apply base256_length_of w.val n.val (by omega)
    · rw [h256]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hge
    · rw [h256]
      exact lt_of_lt_of_le hsucc (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨i2, w, hi2, hw, hlen.symm, by omega, ?_⟩
  rw [← hlen]
  exact base256_eq_beDigits n.val

theorem lengthOctets_toNat (n : Nat) (hn : (Asn1Spec.base256 n).length ≤ 127) :
    (Asn1Spec.lengthOctets n).map UInt8.toNat =
      if n ≤ 127 then [n] else (128 + (Asn1Spec.base256 n).length) :: Asn1Spec.base256 n := by
  unfold Asn1Spec.lengthOctets
  split
  · simp [Asn1Spec.uint8_ofNat_toNat_of_lt n (by omega)]
  · simp only [List.map_cons, List.map_map]
    rw [Asn1Spec.uint8_ofNat_toNat_of_lt _ (by omega)]
    congr 1
    conv => rhs; rw [← List.map_id (Asn1Spec.base256 n)]
    apply List.map_congr_left
    intro d hd
    exact Asn1Spec.uint8_ofNat_toNat_of_lt d (Asn1Spec.base256_lt n d hd)

/-! ## The tag number in base 128 -/

/-- The last `r` base-128 digits of `n`, most significant first. -/
def b7Digits (n : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => n / 128 ^ r % 128 :: b7Digits n r

/-- The groups `put_tag_number` writes for the last `r` base-128 digits of
`v`: bit 8 set on every group but the last. -/
def tagGroups (v : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => (v / 128 ^ r % 128 + if r = 0 then 0 else 128) :: tagGroups v r

theorem b7Digits_succ : ∀ (r n : Nat), b7Digits n (r + 1) = b7Digits (n / 128) r ++ [n % 128] := by
  intro r
  induction r with
  | zero => intro n; simp [b7Digits]
  | succ r ih =>
    intro n
    have h : n / 128 ^ (r + 1) = n / 128 / 128 ^ r := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    show n / 128 ^ (r + 1) % 128 :: b7Digits n (r + 1) =
      (n / 128 / 128 ^ r % 128 :: b7Digits (n / 128) r) ++ [n % 128]
    rw [ih, h]
    rfl

theorem base128_split (n : Nat) (h : ¬ n < 128) :
    Asn1Spec.base128 n = Asn1Spec.base128 (n / 128) ++ [n % 128] := by
  rw [Asn1Spec.base128]
  simp [h]

theorem base128_one (n : Nat) (h : n < 128) : Asn1Spec.base128 n = [n] := by
  rw [Asn1Spec.base128]
  simp [h]

theorem base128_eq_b7Digits (n : Nat) :
    Asn1Spec.base128 n = b7Digits n (Asn1Spec.base128 n).length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 128
    · rw [base128_one _ h]
      simp [b7Digits, Nat.mod_eq_of_lt h]
    · have ih' := ih (n / 128) (by omega)
      rw [base128_split n h, List.length_append, List.length_singleton, b7Digits_succ, ← ih']

/-- A number from `128 ^ (L - 1)` to below `128 ^ L` has `L` base-128 digits. -/
theorem base128_length_of : ∀ (L n : Nat), 1 ≤ L → 128 ^ (L - 1) ≤ n → n < 128 ^ L →
    (Asn1Spec.base128 n).length = L := by
  intro L
  induction L with
  | zero => intro n h; omega
  | succ L ih =>
    intro n _ hlo hhi
    by_cases hL : L = 0
    · subst hL
      simp at hhi
      rw [base128_one _ hhi]
      rfl
    · simp only [Nat.add_sub_cancel] at hlo
      have h128 : 128 ≤ 128 ^ L := by
        calc 128 = 128 ^ 1 := rfl
          _ ≤ 128 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      rw [base128_split n (by omega), List.length_append, List.length_singleton]
      have hpow : 128 ^ (L - 1) * 128 = 128 ^ L := by
        rw [← pow_succ]
        congr 1
        omega
      rw [ih (n / 128) (by omega) ?_ ?_]
      · rw [Nat.le_div_iff_mul_le (by decide), hpow]
        exact hlo
      · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hhi

theorem b7Digits_ne_nil (n r : Nat) (hr : 1 ≤ r) : b7Digits n r ≠ [] := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp [b7Digits]

theorem b7Digits_lt (n : Nat) : ∀ r, ∀ d, d ∈ b7Digits n r → d < 128 := by
  intro r
  induction r with
  | zero => intro d h; simp [b7Digits] at h
  | succ r ih =>
    intro d h
    simp only [b7Digits, List.mem_cons] at h
    rcases h with h | h
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · exact ih d h

/-- The spec's continuation marks on `r` base-128 digits are the groups the
writer computes. -/
theorem markContinuation_b7 (n : Nat) : ∀ r, 1 ≤ r →
    (Asn1Spec.markContinuation (b7Digits n r)).map UInt8.toNat = tagGroups n r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    by_cases hr : r = 0
    · subst hr
      have hd : n / 128 ^ 0 % 128 < 128 := Nat.mod_lt _ (by decide)
      simp only [b7Digits, tagGroups, Asn1Spec.markContinuation, List.map_cons, List.map_nil,
        ↓reduceIte, Nat.add_zero]
      rw [Asn1Spec.uint8_ofNat_toNat_of_lt _ (by omega)]
    · have hne := b7Digits_ne_nil n r (by omega)
      obtain ⟨e, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
      have hd : n / 128 ^ r % 128 < 128 := Nat.mod_lt _ (by decide)
      have hstep : b7Digits n (r + 1) = n / 128 ^ r % 128 :: b7Digits n r := rfl
      rw [hstep, hcons, Asn1Spec.markContinuation_cons_cons, ← hcons, List.map_cons,
        ih (by omega), Asn1Spec.uint8_ofNat_toNat_of_lt _ (by omega)]
      simp [tagGroups, hr]

private theorem and127 (b : U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

/-- The tag-number loop writes the last `k` groups of `number`. -/
theorem tag_loop_spec : ∀ (k : Nat) (s : Slice U8) (used : Usize) (number r : U32),
    r.val = k → k ≤ 5 → used.val + k ≤ s.val.length →
    ∃ s' : Slice U8, ∃ u' : Usize,
      asn1.put_tag_number_loop s used number r = ok (.Ok (), s', u') ∧
      u'.val = used.val + k ∧ s'.val.length = s.val.length ∧
      (s'.val.take u'.val).map (·.val) =
        (s.val.take used.val).map (·.val) ++ tagGroups number.val k := by
  intro k
  induction k with
  | zero =>
    intro s used number r hr _ _
    have : r = 0#u32 := UScalar.eq_of_val_eq (by simp [hr])
    subst this
    refine ⟨s, used, ?_, rfl, rfl, by simp [tagGroups]⟩
    rw [asn1.put_tag_number_loop]
    simp
  | succ k ih =>
    intro s used number r hr hk hu
    have hr0 : r ≠ 0#u32 := by intro h; subst h; simp at hr
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : U32, r - 1#u32 = ok r1 ∧ r1.val = k := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.sub_spec (x := r) (y := 1#u32) (by simp; omega))
      exact ⟨z, hz, by simp at hzv; omega⟩
    obtain ⟨i, hi, hiv⟩ : ∃ i : U32, r1 * 7#u32 = ok i ∧ i.val = 7 * k := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.mul_spec (x := r1) (y := 7#u32) (by
        rw [hr1v]; simp [U32.max_eq]; omega))
      exact ⟨z, hz, by rw [hzv, hr1v]; norm_num [Nat.mul_comm]⟩
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : U32, number >>> i = ok i1 ∧ i1.val = number.val / 128 ^ k := by
      have hb : i.val < UScalarTy.U32.numBits := by
        simp only [UScalarTy.numBits]
        omega
      obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (UScalar.ShiftRight_spec number i hb)
      refine ⟨z, hz, ?_⟩
      rw [hzv, hiv, Nat.shiftRight_eq_div_pow, pow_mul]
      norm_num
    have hg : (UScalar.cast .U8 i1 &&& 127#u8).val = number.val / 128 ^ k % 128 := by
      rw [and127, UScalar.cast_val_eq, hi1v]
      simp only [UScalarTy.numBits]
      omega
    have hglt : (UScalar.cast .U8 i1 &&& 127#u8).val < 128 := by rw [hg]; omega
    have key : ∀ g, g < 128 → (g ||| 128) = g + 128 := by decide
    have hz : (r1 = 0#u32) ↔ k = 0 := by
      constructor
      · intro h; rw [h] at hr1v; simp at hr1v; omega
      · intro h; exact UScalar.eq_of_val_eq (by simp [hr1v, h])
    let octet : U8 := if r1 = 0#u32 then UScalar.cast .U8 i1 &&& 127#u8
      else (UScalar.cast .U8 i1 &&& 127#u8) ||| 128#u8
    have hoct : octet.val = number.val / 128 ^ k % 128 + if k = 0 then 0 else 128 := by
      by_cases hk0 : k = 0
      · have : r1 = 0#u32 := hz.mpr hk0
        simp only [octet, this, ↓reduceIte, hk0, hg]
        simp
      · have : r1 ≠ 0#u32 := fun h => hk0 (hz.mp h)
        have e128 : (128#u8 : U8).val = 128 := by simp
        simp only [octet, this, ↓reduceIte, hk0, UScalar.val_or, e128]
        rw [key _ hglt, hg]
    obtain ⟨u1, hput, hu1⟩ := put_ok s used octet (by omega)
    have hlen1 : (Slice.set s used octet).val.length = s.val.length := by
      simp [Slice.set_val_eq]
    obtain ⟨s', u', hrun, hu', hlen', hval⟩ := ih (Slice.set s used octet) u1 number r1 hr1v
      (by omega) (by rw [hlen1]; omega)
    refine ⟨s', u', ?_, by omega, by rw [hlen', hlen1], ?_⟩
    · rw [asn1.put_tag_number_loop]
      have hoctet : (if r1 = 0#u32 then ok (UScalar.cast .U8 i1 &&& 127#u8)
          else ok ((UScalar.cast .U8 i1 &&& 127#u8) ||| 128#u8) : Result U8) = ok octet := by
        simp only [octet]
        split <;> rfl
      simp [hr0, hr1, hi, hi1, lift, hoctet, hput, Library.result_branch_ok]
      exact hrun
    · rw [hval, Slice.set_val_eq, hu1, Library.take_set_succ _ _ _ (by omega)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, tagGroups, hoct]

/-- `put_tag_number` for a tag number from 31 up writes the spec's
subsequent identifier octets (X.690 8.1.2.4.2), at most five of them. -/
theorem put_tag_number_spec (s : Slice U8) (used : Usize) (number : U32)
    (h31 : 31 ≤ number.val) (hu : used.val + 5 ≤ s.val.length) :
    ∃ s' : Slice U8, ∃ u' : Usize,
      asn1.put_tag_number s used number = ok (.Ok (), s', u') ∧
      u'.val = used.val + (Asn1Spec.base128 number.val).length ∧
      (Asn1Spec.base128 number.val).length ≤ 5 ∧ s'.val.length = s.val.length ∧
      (s'.val.take u'.val).map (·.val) = (s.val.take used.val).map (·.val) ++
        (Asn1Spec.markContinuation (Asn1Spec.base128 number.val)).map UInt8.toNat := by
  have hnb : number.bv.toNat = number.val := rfl
  have hn0 : number.bv ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [hnb] at this
    simp at this
    omega
  have hlt : number.val < 2 ^ 32 := number.bv.isLt
  have hLhi : Nat.log 2 number.val < 32 := Nat.log_lt_of_lt_pow (by omega) hlt
  have hLlo : 4 ≤ Nat.log 2 number.val := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlz : (core.num.U32.leading_zeros number).val = 32 - Nat.log 2 number.val - 1 := by
    simp only [core.num.U32.leading_zeros, BitVec.leadingZeros, hn0, ↓reduceIte, hnb]
    change (BitVec.ofNat 32 (32 - Nat.log 2 number.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hBITS : core.num.U32.BITS.val = 32 := by simp [core.num.U32.BITS]
  obtain ⟨i2, hi2, hi2v⟩ : ∃ i2 : U32,
      core.num.U32.BITS - core.num.U32.leading_zeros number = ok i2 ∧
        i2.val = Nat.log 2 number.val + 1 := by
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.sub_spec
      (x := core.num.U32.BITS) (y := core.num.U32.leading_zeros number) (by omega))
    exact ⟨z, hz, by omega⟩
  obtain ⟨w, hw, hwv⟩ : ∃ w : U32, core.num.U32.div_ceil i2 7#u32 = ok w ∧
      w.val = (Nat.log 2 number.val + 1 + 6) / 7 := by
    obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (UScalar.div_ceil.spec i2 7#u32 (by simp))
    refine ⟨z, hz, ?_⟩
    rw [hzv, Nat.ceilDiv_eq_add_pred_div, hi2v]
    simp only [UScalar.val]
    norm_num
    omega
  have h128 : ∀ x, (128 : Nat) ^ x = 2 ^ (7 * x) := by
    intro x
    rw [show (128 : Nat) = 2 ^ 7 by rfl, ← pow_mul]
  have hge : 2 ^ Nat.log 2 number.val ≤ number.val := Nat.pow_log_le_self 2 (by omega)
  have hsucc : number.val < 2 ^ (Nat.log 2 number.val + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlen : (Asn1Spec.base128 number.val).length = w.val := by
    apply base128_length_of w.val number.val (by omega)
    · rw [h128]
      exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hge
    · rw [h128]
      exact lt_of_lt_of_le hsucc (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨s', u', hrun, hu', hlen', hval⟩ := tag_loop_spec w.val s used number w rfl (by omega)
    (by omega)
  refine ⟨s', u', ?_, by rw [hu', hlen], by omega, hlen', ?_⟩
  · simp only [asn1.put_tag_number, lift, bind_ok, hi2, hw]
    exact hrun
  · rw [hval, base128_eq_b7Digits number.val, hlen, markContinuation_b7 _ _ (by omega)]

/-- The length half of the writer: after an identifier of up to seven
octets, it writes the DER length octets of any definite length. -/
theorem finish_spec (h : asn1.Header) (bytes : Array U8 16#usize) (used n : Usize)
    (hl : h.length = .Definite n) (hu : used.val ≤ 7) :
    ∃ p : asn1.PutHeader, asn1.Header.finish_emitter h bytes used = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (·.val) =
        (bytes.val.take used.val).map (·.val) ++ (Asn1Spec.lengthOctets n.val).map UInt8.toNat := by
  have hlen : bytes.val.length = 16 := by simp
  have h8 := usize_base256_len n
  rw [lengthOctets_toNat n.val (by omega)]
  by_cases hs : n.val ≤ 127
  · have hs' : n < 128#usize := by scalar_tac
    obtain ⟨u1, hput, hu1⟩ := put_ok (Array.to_slice bytes) used (UScalar.cast .U8 n)
      (by simp [Array.to_slice]; omega)
    refine ⟨⟨Array.from_slice bytes (Slice.set (Array.to_slice bytes) used (UScalar.cast .U8 n)),
      u1, 0#usize⟩, ?_, ?_⟩
    · simp [asn1.Header.finish_emitter, hl, hs', lift, Array.to_slice_mut, hput,
        Library.result_branch_ok]
    · simp only [hs, ↓reduceIte]
      have hb1 : (Array.from_slice bytes (Slice.set (Array.to_slice bytes) used
          (UScalar.cast .U8 n))).val = bytes.val.set used.val (UScalar.cast .U8 n) := by
        simp [Array.to_slice, Slice.set_val_eq]
      rw [hb1, hu1, Library.take_set_succ _ _ _ (by omega)]
      simp only [List.map_append, List.map_cons, List.map_nil]
      congr 2
      rw [UScalar.cast_val_eq]
      simp
      omega
  · have hs' : ¬ n < 128#usize := by scalar_tac
    obtain ⟨i2, width, hi2, hw, hwv, hwbits, hdig⟩ := width_spec n (by omega)
    have hw8 : width.val ≤ 8 := by
      rw [hwv]
      exact h8
    have hw1 : 1 ≤ width.val := by
      rw [hwv]
      have := Asn1Spec.base256_ne_nil n.val
      cases hb : Asn1Spec.base256 n.val with
      | nil => exact absurd hb this
      | cons _ _ => simp
    have hcast : (UScalar.cast .U8 width).val = width.val := by
      rw [UScalar.cast_val_eq]; simp; omega
    have hor : (128#u8 ||| UScalar.cast .U8 width).val = 128 + width.val := by
      rw [UScalar.val_or, hcast]
      have key : ∀ w, w < 16 → (128 ||| w) = 128 + w := by decide
      exact key _ (by omega)
    obtain ⟨u1, hput, hu1⟩ := put_ok (Array.to_slice bytes) used (128#u8 ||| UScalar.cast .U8 width)
      (by simp [Array.to_slice]; omega)
    let bytes1 := Array.from_slice bytes
      (Slice.set (Array.to_slice bytes) used (128#u8 ||| UScalar.cast .U8 width))
    have hb1 : bytes1.val = bytes.val.set used.val (128#u8 ||| UScalar.cast .U8 width) := by
      simp [bytes1, Array.to_slice, Slice.set_val_eq]
    obtain ⟨p, hrun, hplen, hval⟩ := loop_spec width.val bytes1 u1 n width rfl hwbits (by omega)
    refine ⟨p, ?_, ?_⟩
    · simp [asn1.Header.finish_emitter, hl, hs', lift, Array.to_slice_mut, hi2, hw,
        hput, Library.result_branch_ok]
      exact hrun
    · rw [hval, hb1, hu1, Library.take_set_succ _ _ _ (by omega)]
      simp only [hs, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, hor, ← hwv, ← hdig]

/-- The bytes the writer builds, as the spec's octets. -/
theorem octets_of_nat (l : List U8) (spec : List UInt8)
    (h : l.map (·.val) = spec.map UInt8.toNat) :
    l.map (fun b => UInt8.ofNat b.val) = spec := by
  have e : l.map (fun b => UInt8.ofNat b.val) = (l.map (·.val)).map UInt8.ofNat := by
    simp [List.map_map, Function.comp_def]
  rw [e, h, List.map_map]
  conv => rhs; rw [← List.map_id spec]
  apply List.map_congr_left
  intro x _
  exact Asn1Spec.uint8_eq_ofNat x

/-- The writer for a tag number from 0 to 30. -/
theorem header_encode_low (tag : asn1.Tag) (n : Usize) (hnum : tag.number.val ≤ 30) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter ⟨tag, .Definite n⟩ .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  obtain ⟨b0, hb0, hid⟩ := Asn1Codec.short_identifier_emit ⟨tag, .Definite n⟩ (by simp; omega)
  have hb0' : Asn1Spec.identifierOctets
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
        tag.number.val⟩ tag.constructed = [UInt8.ofNat b0.val] := by
    rw [← tagClass_ofBits]
    exact hid
  obtain ⟨u1, hput, hu1⟩ := put_ok (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0
    (by simp [Array.to_slice])
  have hb1 : (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)).val =
        (Array.repeat 16#usize 0#u8).val.set 0 b0 := by
    simp [Array.to_slice, Slice.set_val_eq]
  obtain ⟨p, hrun, hval⟩ := finish_spec ⟨tag, .Definite n⟩ (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) u1 n rfl
    (by simp at hu1; omega)
  have hlow : ¬ tag.number ≥ 31#u32 := by scalar_tac
  refine ⟨p, ?_, ?_⟩
  · simp [asn1.Header.emitter, ber.Extent.Insts.CoreCmpPartialEqExtent.eq, ber.Extent.read_discriminant,
      lift, Array.to_slice_mut, hb0, hput, Library.result_branch_ok, hlow]
    exact hrun
  · apply octets_of_nat
    rw [hval, hb1, hu1, hb0']
    simp [Array.repeat_val]

/-- The writer for a tag number from 31 up. -/
theorem header_encode_high (tag : asn1.Tag) (n : Usize) (hnum : 31 ≤ tag.number.val) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter ⟨tag, .Definite n⟩ .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  obtain ⟨b0, hb0, hid⟩ := Asn1Codec.high_identifier_first ⟨tag, .Definite n⟩ hnum
  have hb0' : Asn1Spec.identifierOctets
      ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
        tag.number.val⟩ tag.constructed =
        UInt8.ofNat b0.val :: Asn1Spec.markContinuation (Asn1Spec.base128 tag.number.val) := by
    rw [← tagClass_ofBits]
    exact hid
  obtain ⟨u1, hput, hu1⟩ := put_ok (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0
    (by simp [Array.to_slice])
  have hu1' : u1.val = 1 := by simp at hu1; exact hu1
  have hb1 : (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)).val =
        (Array.repeat 16#usize 0#u8).val.set 0 b0 := by
    simp [Array.to_slice, Slice.set_val_eq]
  obtain ⟨s3, used1, htag, hused1, hL, hlen3, hval3⟩ := put_tag_number_spec
    (Array.to_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0))) u1 tag.number hnum
    (by simp [Array.to_slice]; omega)
  have hb2 : (Array.from_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) s3).val = s3.val :=
    Array.from_slice_val _ _ (by rw [hlen3]; simp [Array.to_slice])
  obtain ⟨p, hrun, hval⟩ := finish_spec ⟨tag, .Definite n⟩
    (Array.from_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
      (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) s3) used1 n rfl
    (by omega)
  have hhigh : tag.number ≥ 31#u32 := by scalar_tac
  refine ⟨p, ?_, ?_⟩
  · simp [asn1.Header.emitter, ber.Extent.Insts.CoreCmpPartialEqExtent.eq, ber.Extent.read_discriminant,
      lift, Array.to_slice_mut, hb0, hput, Library.result_branch_ok, hhigh, htag]
    exact hrun
  · apply octets_of_nat
    rw [hval, hb2, hval3, hu1']
    simp only [Array.to_slice, hb1, Array.repeat_val, hb0', List.map_cons, List.cons_append,
      List.map_append, List.append_assoc]
    simp

/-- X.690 8.1.2.2, 8.1.2.4, 8.1.3, 10.1, sender side. For every tag number
and every definite length, the translated DER header writer builds exactly
the identifier octets and the length octets the spec writes. -/
theorem header_encode_rfc (tag : asn1.Tag) (n : Usize) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter ⟨tag, .Definite n⟩ .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  by_cases hnum : tag.number.val ≤ 30
  · exact header_encode_low tag n hnum
  · exact header_encode_high tag n (by omega)

/-- X.690 8.1.3.5 and 10.1: every definite length the translated DER writer
takes is one the long form can express (`LengthEncodable`), and the header
it writes carries exactly the spec's length octets. -/
theorem header_encode_length_rfc (tag : asn1.Tag) (n : Usize) :
    ∃ p : asn1.PutHeader, asn1.Header.emitter ⟨tag, .Definite n⟩ .Der = ok (.Ok p) ∧
      Asn1Spec.LengthEncodable n.val ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val := by
  obtain ⟨p, hp, hb⟩ := header_encode_rfc tag n
  refine ⟨p, hp, ?_, hb⟩
  unfold Asn1Spec.LengthEncodable
  have := usize_base256_len n
  omega

theorem class_of_bits_inj (a b : asn1.Class)
    (h : Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant a).val.toNat =
      Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant b).val.toNat) : a = b := by
  rw [← tagClass_ofBits, ← tagClass_ofBits] at h
  cases a <;> cases b <;> first | rfl | (simp [Asn1Codec.tagClass] at h)

/-- X.690 8.1.2, 8.1.3, 10.1, the round trip. For every tag number and
every definite length, the translated DER writer
builds the spec's identifier and length octets, and the translated DER
reader, fed those octets and anything after them, gives back the same
header having taken exactly the written octets. -/
theorem header_round_trip (tag : asn1.Tag) (n : Usize) (rest : List U8) :
    ∃ (p : asn1.PutHeader) (s s' : asn1.GetHeader),
      asn1.Header.emitter ⟨tag, .Definite n⟩ .Der = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        Asn1Spec.identifierOctets
          ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat,
            tag.number.val⟩ tag.constructed ++
        Asn1Spec.lengthOctets n.val ∧
      (do let q ← asn1.Header.parser .Der
          (p.bytes.val.take p.len.val ++ rest).foldlM
            asn1.GetHeader.Insts.Fictionet_codecParseBytewise.byte q) = ok s ∧
      asn1.GetHeader.Insts.Fictionet_codecMachineSourceResultFedHeaderError.next s =
        ok (some (.Ok (.Last ⟨tag, .Definite n⟩)), s') ∧
      ((p.bytes.val.take p.len.val ++ rest).drop s.octets.val).map (fun b => UInt8.ofNat b.val) =
        rest.map (fun b => UInt8.ofNat b.val) := by
  obtain ⟨p, hp, hbytes⟩ := header_encode_rfc tag n
  let t : Asn1Spec.Tag :=
    ⟨Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant tag.class).val.toNat, tag.number.val⟩
  have henc : Asn1Spec.LengthEncodable n.val := by
    unfold Asn1Spec.LengthEncodable
    have := usize_base256_len n
    omega
  have hmap : (p.bytes.val.take p.len.val ++ rest).map (fun b => UInt8.ofNat b.val) =
      Asn1Spec.identifierOctets t tag.constructed ++
        (Asn1Spec.lengthOctets n.val ++ rest.map (fun b => UInt8.ofNat b.val)) := by
    rw [List.map_append, hbytes, List.append_assoc]
  have hid : Asn1Spec.readIdentifier ((p.bytes.val.take p.len.val ++ rest).map
      (fun b => UInt8.ofNat b.val)) =
      .ok (t, tag.constructed, Asn1Spec.lengthOctets n.val ++ rest.map (fun b => UInt8.ofNat b.val)) := by
    rw [hmap, Asn1Spec.readIdentifier_build]
  have hlen := Asn1Spec.readLength_build n.val henc (rest.map (fun b => UInt8.ofNat b.val))
  obtain ⟨s, s', h, hrun, hnext, ht, hc, ⟨m, hm, hmv⟩, hdrop⟩ :=
    Asn1Header.header_decode_complete _ t tag.constructed _ _ n.val hid hlen
      (by simp [t]; scalar_tac) (by scalar_tac)
  have hclass : h.tag.class = tag.class := by
    have := congrArg Asn1Spec.Tag.cls ht
    exact (class_of_bits_inj _ _ this).symm
  have hnumber : h.tag.number = tag.number := by
    have := congrArg Asn1Spec.Tag.number ht
    exact (UScalar.eq_of_val_eq this).symm
  have hh : h = ⟨tag, .Definite n⟩ := by
    obtain ⟨⟨hc', hco, hnu⟩, hl⟩ := h
    simp only at hclass hnumber hc hm
    subst hclass hnumber hm
    have : m = n := UScalar.eq_of_val_eq hmv
    subst this
    rw [← hc]
  subst hh
  exact ⟨p, s, s', hp, hbytes, hrun, hnext, hdrop⟩

end Asn1Encode
