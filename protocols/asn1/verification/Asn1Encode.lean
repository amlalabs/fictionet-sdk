import Asn1Codec
import Asn1Header
import Asn1Properties.Header

/-!
# The translated DER header writer meets X.690

`Header::emitter(Der)` for any definite length and a tag number from 0 to
30 builds exactly `Asn1Spec.identifierOctets` followed by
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

/-- X.690 8.1.2.2, 8.1.3, 10.1, sender side. For a tag number from 0 to 30
and any definite length, the translated DER header writer builds exactly
the identifier octets and the length octets the spec writes. -/
theorem header_encode_rfc (tag : asn1.Tag) (n : Usize) (hnum : tag.number.val ≤ 30) :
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
  · have hnat : (p.bytes.val.take p.len.val).map (·.val) = b0.val ::
        (Asn1Spec.lengthOctets n.val).map UInt8.toNat := by
      rw [hval, hb1, hu1]
      simp [Array.repeat_val]
    have e : (p.bytes.val.take p.len.val).map (fun b => UInt8.ofNat b.val) =
        ((p.bytes.val.take p.len.val).map (·.val)).map UInt8.ofNat := by
      simp [List.map_map, Function.comp_def]
    rw [e, hnat, hb0']
    simp only [List.map_cons, List.map_map, List.singleton_append, List.cons.injEq, true_and]
    conv => rhs; rw [← List.map_id (Asn1Spec.lengthOctets n.val)]
    apply List.map_congr_left
    intro x _
    exact Asn1Spec.uint8_eq_ofNat x

theorem class_of_bits_inj (a b : asn1.Class)
    (h : Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant a).val.toNat =
      Asn1Spec.TagClass.ofBits (asn1.Class.read_discriminant b).val.toNat) : a = b := by
  rw [← tagClass_ofBits, ← tagClass_ofBits] at h
  cases a <;> cases b <;> first | rfl | (simp [Asn1Codec.tagClass] at h)

/-- X.690 8.1.2, 8.1.3, 10.1, the round trip. For a tag number from 0 to
30 and any definite length, the translated DER writer
builds the spec's identifier and length octets, and the translated DER
reader, fed those octets and anything after them, gives back the same
header having taken exactly the written octets. -/
theorem header_round_trip (tag : asn1.Tag) (n : Usize) (hnum : tag.number.val ≤ 30)
    (rest : List U8) :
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
      asn1.GetHeader.Insts.Fictionet_coreSourceResultFedHeaderError.next s =
        ok (some (.Ok (.Last ⟨tag, .Definite n⟩)), s') ∧
      ((p.bytes.val.take p.len.val ++ rest).drop s.octets.val).map (fun b => UInt8.ofNat b.val) =
        rest.map (fun b => UInt8.ofNat b.val) := by
  obtain ⟨p, hp, hbytes⟩ := header_encode_rfc tag n hnum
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
      (by simp [t]; omega) (by scalar_tac)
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
