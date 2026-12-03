import IpLayerWire

/-! # Small facts the IP path MTU proofs share

Values of the native constants and saturating operations `layers/ip`'s path
MTU code uses, the write-back law of a `SliceLawful` arena, casts between
`usize` and `u128`, and `List.getD` after `List.set`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerPmtu

theorem u32_sat_sub_val (a b : U32) :
    (core.num.U32.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U32.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U32.numBits
  scalar_tac


theorem u64_sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  change (max 0 (a.val - b.val)) % 2 ^ UScalarTy.U64.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := a.hmax
  have := Nat.two_pow_pos UScalarTy.U64.numBits
  scalar_tac

/-- A caller arena that is `SliceLawful`: `as_mut` shows what `as_ref` shows,
and a slice of the same length written back is what `as_ref` then shows. -/
theorem lawful_mut {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (law : Machines.Storage.SliceLawful r m) {x : X}
    {s : Slice T} (href : r.as_ref x = ok s) :
    ∃ back, m.as_mut x = ok (s, back) ∧
      ∀ s', s'.length = s.length → r.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, hr0, hm0, hwb⟩ := law x
  have : s0 = s := by
    have := hr0.symm.trans href
    simpa using this
  subst this
  exact ⟨back, hm0, hwb⟩

theorem ordU16_max_val (x y : U16) : (core.cmp.impls.OrdU16.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU16.max
  split
  · rename_i hlt
    have : y.val < x.val := hlt
    omega
  · rename_i hlt
    have : ¬ y.val < x.val := hlt
    omega

theorem min_forward_val : fictionet_proto_ip.ipv4.MIN_FORWARD_MTU.val = 68 := by
  unfold fictionet_proto_ip.ipv4.MIN_FORWARD_MTU; rfl

theorem v4_header_val : v4.HEADER.val = 20 := by
  unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl

theorem v6_header_val : v6.HEADER.val = 40 := by
  unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl

theorem usize_bits_le : UScalarTy.Usize.numBits ≤ 64 := by
  cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]

theorem usize_cast_u128 (x : Usize) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_lt_of_le x.hBounds
    (Nat.pow_le_pow_right (by decide) (le_trans usize_bits_le (by decide)))

/-- The index a remainder below a slice's length casts to. -/
theorem u128_cast_usize_of_lt {α : Type} (t : Slice α) (x : U128) (hx : x.val < t.length) :
    (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
  have := t.length_ineq
  scalar_tac

theorem getD_set_self' {α : Type} (l : List α) {i : Nat} (hi : i < l.length) (x d : α) :
    (l.set i x).getD i d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hi)]
  rfl

theorem getD_set_ne' {α : Type} (l : List α) {i j : Nat} (hij : i ≠ j) (x d : α) :
    (l.set i x).getD j d = l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]

theorem getD_mem_or {α : Type} (l : List α) (j : Nat) (d : α) : l.getD j d ∈ l ∨ l.getD j d = d := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hj : j < l.length
  · rw [List.getElem?_eq_getElem hj]
    exact Or.inl (List.getElem_mem hj)
  · rw [List.getElem?_eq_none (by omega)]
    exact Or.inr rfl

end IpLayerPmtu
