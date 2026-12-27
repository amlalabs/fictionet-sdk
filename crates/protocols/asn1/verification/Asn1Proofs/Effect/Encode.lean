import Library
import FictionetProtoAsn1
import Asn1Proofs.Effect.Base

/-! # Effect lemmas for the DER header emitter

Pure effect lemmas for `put`, `put_tag_number_loop`, `put_tag_number`,
`Header::finish_emitter_loop`, `Header::finish_emitter`, and
`Header::emitter`, with no RFC spec imports. -/

open Aeneas Aeneas.Std Result fictionet_proto_asn1 fictionet_codec
open Asn1Proofs.Effect

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Asn1Proofs.Effect

private theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α),
    List.set_opt l i (some x) = l.set i x
  | [], _, _ => by simp [List.set_opt]
  | _ :: _, 0, _ => by simp [List.set_opt]
  | _ :: tl, i + 1, x => by simp [List.set_opt, set_opt_some tl i x]

theorem put_effect (s : Slice U8) (used : Usize) (b : U8) (h : used.val < s.val.length) :
    ∃ u' : Usize, asn1.put s used b = ok (.Ok (), Slice.set s used b, u') ∧
      u'.val = used.val + 1 := by
  have hadd := Usize.checked_add_bv_spec used 1#usize
  obtain ⟨u', hu', hv⟩ : ∃ u' : Usize, Usize.checked_add used 1#usize = some u' ∧
      u'.val = used.val + 1 := by
    split at hadd
    · rename_i z hz; exact ⟨z, hz, hadd.2.1⟩
    · simp at hadd; have := s.property; omega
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

/-- The groups `put_tag_number` writes for the last `r` base-128 digits of
`v`: bit 8 set on every group but the last. -/
def tagGroups (v : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => (v / 128 ^ r % 128 + if r = 0 then 0 else 128) :: tagGroups v r

private theorem and127_u8 (b : U8) : (b &&& 127#u8).val = b.val % 128 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

theorem finish_emitter_loop_effect : ∀ (k : Nat) (bytes : Array U8 16#usize) (used n : Usize) (r : U32),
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
    refine ⟨asn1.PutHeader.mk bytes used 0#usize, ?_, rfl, by simp [beDigits]⟩
    rw [asn1.Header.finish_emitter_loop]
    simp
  | succ k ih =>
    intro bytes used n r hr hk hu
    have hr0 : r ≠ 0#u32 := by intro h; subst h; simp at hr
    obtain ⟨r1, hr1, hr1v⟩ : ∃ r1 : U32, r - 1#u32 = ok r1 ∧ r1.val = k := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.sub_spec (x := r) (y := 1#u32) (by simp; omega))
      exact ⟨z, hz, by simp at hzv; omega⟩
    obtain ⟨i, hi, hiv⟩ : ∃ i : U32, r1 * 8#u32 = ok i ∧ i.val = 8 * k := by
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U32.mul_spec (x := r1) (y := 8#u32) (by
        rw [hr1v]; simp [U32.max_eq]; omega))
      exact ⟨z, hz, by rw [hzv, hr1v]; norm_num [Nat.mul_comm]⟩
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, n >>> i = ok i1 ∧ i1.val = n.val / 256 ^ k := by
      have hb : i.val < UScalarTy.Usize.numBits := by omega
      obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (UScalar.ShiftRight_spec n i hb)
      refine ⟨z, hz, ?_⟩
      rw [hzv, hiv, Nat.shiftRight_eq_div_pow, pow_mul]
      norm_num
    have hlen : bytes.val.length = 16 := by simp
    obtain ⟨u1, hput, hu1⟩ := put_effect (Array.to_slice bytes) used (UScalar.cast .U8 i1)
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

/-- Outcome of `put_tag_number_loop`. -/
structure TagLoopOut (s : Slice U8) (used : Usize) (number : U32) (k : Nat) where
  s' : Slice U8
  u' : Usize
  call : ∀ r : U32, r.val = k → asn1.put_tag_number_loop s used number r = ok (.Ok (), s', u')
  uVal : u'.val = used.val + k
  lenEq : s'.val.length = s.val.length
  bytesEq : (s'.val.take u'.val).map (·.val) =
    (s.val.take used.val).map (·.val) ++ tagGroups number.val k

/-- Outcome of `put_tag_number_loop`. -/
structure PutTagLoopOut (k : Nat) (s : Slice U8) (used : Usize) (number r : U32) where
  s' : Slice U8
  u' : Usize
  call : asn1.put_tag_number_loop s used number r = ok (.Ok (), s', u')
  uVal : u'.val = used.val + k
  lenEq : s'.val.length = s.val.length
  bytesEq : (s'.val.take u'.val).map (·.val) =
    (s.val.take used.val).map (·.val) ++ tagGroups number.val k

theorem put_tag_number_loop_effect : ∀ (k : Nat) (s : Slice U8) (used : Usize) (number r : U32),
    r.val = k → k ≤ 5 → used.val + k ≤ s.val.length →
    Nonempty (PutTagLoopOut k s used number r) := by
  intro k
  induction k with
  | zero =>
    intro s used number r hr _ _
    have : r = 0#u32 := UScalar.eq_of_val_eq (by simp [hr])
    subst this
    exact ⟨{
      s' := s
      u' := used
      call := by rw [asn1.put_tag_number_loop]; simp
      uVal := rfl
      lenEq := rfl
      bytesEq := by simp [tagGroups]
    }⟩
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
      have hb : i.val < UScalarTy.U32.numBits := by simp only [UScalarTy.numBits]; omega
      obtain ⟨z, hz, hzv, _⟩ := Library.ok_of_spec (UScalar.ShiftRight_spec number i hb)
      refine ⟨z, hz, ?_⟩
      rw [hzv, hiv, Nat.shiftRight_eq_div_pow, pow_mul]; norm_num
    have hg : (UScalar.cast .U8 i1 &&& 127#u8).val = number.val / 128 ^ k % 128 := by
      rw [and127_u8, UScalar.cast_val_eq, hi1v]; simp only [UScalarTy.numBits]; omega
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
        simp only [octet, this, ↓reduceIte, hk0, hg]; simp
      · have : r1 ≠ 0#u32 := fun h => hk0 (hz.mp h)
        have e128 : (128#u8 : U8).val = 128 := by simp
        simp only [octet, this, ↓reduceIte, hk0, UScalar.val_or, e128]
        rw [key _ hglt, hg]
    obtain ⟨u1, hput, hu1⟩ := put_effect s used octet (by omega)
    have hlen1 : (Slice.set s used octet).val.length = s.val.length := by simp [Slice.set_val_eq]
    obtain ⟨hrun⟩ := ih (Slice.set s used octet) u1 number r1 hr1v (by omega) (by rw [hlen1]; omega)
    exact ⟨{
      s' := hrun.s'
      u' := hrun.u'
      call := by
        rw [asn1.put_tag_number_loop]
        have hoctet : (if r1 = 0#u32 then ok (UScalar.cast .U8 i1 &&& 127#u8)
            else ok ((UScalar.cast .U8 i1 &&& 127#u8) ||| 128#u8) : Result U8) = ok octet := by
          simp only [octet]; split <;> rfl
        simp [hr0, hr1, hi, hi1, lift, hoctet, hput, Library.result_branch_ok]
        exact hrun.call
      uVal := by have := hrun.uVal; omega
      lenEq := by rw [hrun.lenEq, hlen1]
      bytesEq := by
        rw [hrun.bytesEq, Slice.set_val_eq, hu1, Library.take_set_succ _ _ _ (by omega)]
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append, tagGroups, hoct]
    }⟩

/-- Outcome of `put_tag_number` for a tag number from 31 up. -/
structure PutTagOut (s : Slice U8) (used : Usize) (number : U32) where
  s' : Slice U8
  u' : Usize
  w : Nat
  call : asn1.put_tag_number s used number = ok (.Ok (), s', u')
  wEq : w = (Nat.log 2 number.val + 1 + 6) / 7
  wLo : 1 ≤ w
  wHi : w ≤ 5
  uVal : u'.val = used.val + w
  lenEq : s'.val.length = s.val.length
  bytesEq : (s'.val.take u'.val).map (·.val) =
    (s.val.take used.val).map (·.val) ++ tagGroups number.val w

theorem put_tag_number_effect (s : Slice U8) (used : Usize) (number : U32)
    (h31 : 31 ≤ number.val) (hu : used.val + 5 ≤ s.val.length) :
    Nonempty (PutTagOut s used number) := by
  have hnb : number.bv.toNat = number.val := rfl
  have hn0 : number.bv ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; rw [hnb] at this; simp at this; omega
  have hlt : number.val < 2 ^ 32 := number.bv.isLt
  have hLhi : Nat.log 2 number.val < 32 := Nat.log_lt_of_lt_pow (by omega) hlt
  have hLlo : 4 ≤ Nat.log 2 number.val := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlz : (core.num.U32.leading_zeros number).val = 32 - Nat.log 2 number.val - 1 := by
    simp only [core.num.U32.leading_zeros, BitVec.leadingZeros, hn0, ↓reduceIte, hnb]
    change (BitVec.ofNat 32 (32 - Nat.log 2 number.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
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
    rw [hzv, Nat.ceilDiv_eq_add_pred_div, hi2v]; simp only [UScalar.val]; norm_num; omega
  obtain ⟨hloop⟩ := put_tag_number_loop_effect w.val s used number w rfl
    (by omega) (by omega)
  exact ⟨{
    s' := hloop.s'
    u' := hloop.u'
    w := w.val
    call := by simp only [asn1.put_tag_number, lift, bind_ok, hi2, hw]; exact hloop.call
    wEq := hwv
    wLo := by omega
    wHi := by omega
    uVal := hloop.uVal
    lenEq := hloop.lenEq
    bytesEq := hloop.bytesEq
  }⟩

theorem finish_emitter_short_effect (h : asn1.Header) (bytes : Array U8 16#usize) (used n : Usize)
    (hl : h.length = .Definite n) (hu : used.val ≤ 7) (hs : n.val ≤ 127) :
    ∃ p : asn1.PutHeader, asn1.Header.finish_emitter h bytes used = ok (.Ok p) ∧
      (p.bytes.val.take p.len.val).map (·.val) =
        (bytes.val.take used.val).map (·.val) ++ [n.val] := by
  have hs' : n < 128#usize := by scalar_tac
  obtain ⟨u1, hput, hu1⟩ := put_effect (Array.to_slice bytes) used (UScalar.cast .U8 n)
    (by simp [Array.to_slice]; omega)
  refine ⟨asn1.PutHeader.mk
    (Array.from_slice bytes (Slice.set (Array.to_slice bytes) used (UScalar.cast .U8 n)))
    u1 0#usize, ?_, ?_⟩
  · simp [asn1.Header.finish_emitter, hl, hs', lift, Array.to_slice_mut, hput,
      Library.result_branch_ok]
  · have hb1 : (Array.from_slice bytes (Slice.set (Array.to_slice bytes) used
        (UScalar.cast .U8 n))).val = bytes.val.set used.val (UScalar.cast .U8 n) := by
      simp [Array.to_slice, Slice.set_val_eq]
    rw [hb1, hu1, Library.take_set_succ _ _ _ (by simp; omega)]
    simp only [List.map_append, List.map_cons, List.map_nil]
    congr 2
    rw [UScalar.cast_val_eq]; simp; omega

/-- Outcome of `Header::finish_emitter` for a definite length ≥ 128. -/
structure FinishLongOut (h : asn1.Header) (bytes : Array U8 16#usize) (used n : Usize) where
  p : asn1.PutHeader
  w : Nat
  call : asn1.Header.finish_emitter h bytes used = ok (.Ok p)
  wEq : w = (Nat.log 2 n.val + 1 + 7) / 8
  wLo : 1 ≤ w
  wHi : w ≤ 8
  bytesEq : (p.bytes.val.take p.len.val).map (·.val) =
    (bytes.val.take used.val).map (·.val) ++ (128 + w) :: beDigits n.val w

theorem finish_emitter_long_effect (h : asn1.Header) (bytes : Array U8 16#usize) (used n : Usize)
    (hl : h.length = .Definite n) (hu : used.val ≤ 7) (hlo : 128 ≤ n.val) :
    Nonempty (FinishLongOut h bytes used n) := by
  have hs' : ¬ n < 128#usize := by scalar_tac
  have hnb : n.bv.toNat = n.val := rfl
  have hn0 : n.bv ≠ 0 := by
    intro h'; have := congrArg BitVec.toNat h'; rw [hnb] at this; simp at this; omega
  have hbits : UScalarTy.Usize.numBits = 32 ∨ UScalarTy.Usize.numBits = 64 := by
    simp only [UScalarTy.numBits]; exact System.Platform.numBits_eq
  have hlt : n.val < 2 ^ UScalarTy.Usize.numBits := n.bv.isLt
  have hLhi : Nat.log 2 n.val < UScalarTy.Usize.numBits := Nat.log_lt_of_lt_pow (by omega) hlt
  have hLlo : 7 ≤ Nat.log 2 n.val := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hlz : (core.num.Usize.leading_zeros n).val =
      UScalarTy.Usize.numBits - Nat.log 2 n.val - 1 := by
    simp only [core.num.Usize.leading_zeros, BitVec.leadingZeros, hn0, ↓reduceIte, hnb]
    change (BitVec.ofNat 32 (UScalarTy.Usize.numBits - Nat.log 2 n.val - 1)).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hBITS : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by simp [core.num.Usize.BITS]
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
    rw [hzv, Nat.ceilDiv_eq_add_pred_div, hi2v]; simp only [UScalar.val]; norm_num; omega
  have hw8 : w.val ≤ 8 := by rcases hbits with hb | hb <;> omega
  have hw1 : 1 ≤ w.val := by omega
  have hwb : 8 * w.val ≤ UScalarTy.Usize.numBits := by rcases hbits with hb | hb <;> omega
  have hcast : (UScalar.cast .U8 w).val = w.val := by rw [UScalar.cast_val_eq]; simp; omega
  have hor : (128#u8 ||| UScalar.cast .U8 w).val = 128 + w.val := by
    rw [UScalar.val_or, hcast]
    have key : ∀ x, x < 16 → (128 ||| x) = 128 + x := by decide
    exact key _ (by omega)
  obtain ⟨u1, hput, hu1⟩ := put_effect (Array.to_slice bytes) used (128#u8 ||| UScalar.cast .U8 w)
    (by simp [Array.to_slice]; omega)
  let bytes1 := Array.from_slice bytes
    (Slice.set (Array.to_slice bytes) used (128#u8 ||| UScalar.cast .U8 w))
  have hb1 : bytes1.val = bytes.val.set used.val (128#u8 ||| UScalar.cast .U8 w) := by
    simp [bytes1, Array.to_slice, Slice.set_val_eq]
  obtain ⟨p, hrun, _, hval⟩ := finish_emitter_loop_effect w.val bytes1 u1 n w rfl hwb (by omega)
  exact ⟨{
    p := p
    w := w.val
    call := by
      simp [asn1.Header.finish_emitter, hl, hs', lift, Array.to_slice_mut, hi2, hw,
        hput, Library.result_branch_ok]
      exact hrun
    wEq := hwv
    wLo := hw1
    wHi := hw8
    bytesEq := by
      rw [hval, hb1, hu1, Library.take_set_succ _ _ _ (by simp; omega)]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, hor]
  }⟩

theorem header_emitter_low_effect (tag : asn1.Tag) (n : Usize) (b0 : U8) (u1 : Usize)
    (p : asn1.PutHeader) (hnum : tag.number.val ≤ 30)
    (hb0 : (asn1.Header.mk tag (.Definite n)).first_octet = ok b0)
    (hput : asn1.put (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0 =
      ok (.Ok (), Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0, u1))
    (hfin : asn1.Header.finish_emitter (asn1.Header.mk tag (.Definite n))
      (Array.from_slice (Array.repeat 16#usize 0#u8)
        (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) u1 = ok (.Ok p)) :
    asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) := by
  have hlow : ¬ tag.number ≥ 31#u32 := by scalar_tac
  simp [asn1.Header.emitter, extent_eq_effect, lift, Array.to_slice_mut, hb0, hput,
    Library.result_branch_ok, hlow]
  exact hfin

theorem header_emitter_high_effect (tag : asn1.Tag) (n : Usize) (b0 : U8) (u1 : Usize)
    (s3 : Slice U8) (used1 : Usize) (p : asn1.PutHeader) (hnum : 31 ≤ tag.number.val)
    (hb0 : (asn1.Header.mk tag (.Definite n)).first_octet = ok b0)
    (hput : asn1.put (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0 =
      ok (.Ok (), Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0, u1))
    (htag : asn1.put_tag_number
      (Array.to_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
        (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)))
      u1 tag.number = ok (.Ok (), s3, used1))
    (hfin : asn1.Header.finish_emitter (asn1.Header.mk tag (.Definite n))
      (Array.from_slice (Array.from_slice (Array.repeat 16#usize 0#u8)
        (Slice.set (Array.to_slice (Array.repeat 16#usize 0#u8)) 0#usize b0)) s3) used1 =
      ok (.Ok p)) :
    asn1.Header.emitter (asn1.Header.mk tag (.Definite n)) .Der = ok (.Ok p) := by
  have hhigh : tag.number ≥ 31#u32 := by scalar_tac
  simp [asn1.Header.emitter, extent_eq_effect, lift, Array.to_slice_mut, hb0, hput,
    Library.result_branch_ok, hhigh, htag]
  exact hfin

end Asn1Proofs.Effect
