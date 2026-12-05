module

public import HpackProofs.Lemmas.Integer

@[expose] public section

set_option autoImplicit false

/-! # The static table

`hpack::static_entry` reads row `index - 1` of `STATIC_ROWS` (a name start
and length, a value start and length) and slices `STATIC_BYTES` with it.
`static_entry_some`: for indices 1 to 61 it gives the octets of RFC 7541
Appendix A's entry, `Hpack.lookup` of the index; `static_entry_none`: for 0
and above 61 it gives nothing. The rows are checked against
`Hpack.staticTable` once, as pure lists (`rows_ok`). -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack

namespace HpackRefines

/-- Row `k` of `STATIC_ROWS` stays inside `STATIC_BYTES` and slices out the
name and value of Appendix A's entry `k + 1`. -/
def rowOk (k : Nat) : Bool :=
  match hpack.STATIC_ROWS.val[k]? with
  | some (a, b, c, d) =>
    decide (a.val + b.val ≤ 684) && decide (c.val + d.val ≤ 684) &&
    (octs (hpack.STATIC_BYTES.val.slice a.val (a.val + b.val)) ==
      (Hpack.staticTable.getD k ⟨[], []⟩).name) &&
    (octs (hpack.STATIC_BYTES.val.slice c.val (c.val + d.val)) ==
      (Hpack.staticTable.getD k ⟨[], []⟩).value)
  | none => false

theorem rows_ok : ∀ k < 61, rowOk k = true := by
  unfold rowOk hpack.STATIC_ROWS
  decide +kernel

theorem rows_length : hpack.STATIC_ROWS.val.length = 61 := by
  unfold hpack.STATIC_ROWS
  decide +kernel

theorem bytes_length : hpack.STATIC_BYTES.val.length = 684 := by
  unfold hpack.STATIC_BYTES
  decide +kernel

theorem to_slice_val {α : Type} {n : Usize} (a : Array α n) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

theorem usize_numBits_ge : 32 ≤ UScalarTy.Usize.numBits := by
  rw [UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp_all

theorem usize_max_big : 2 ^ 32 - 1 ≤ Usize.max := by
  have h := usize_numBits_ge
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) h
  rw [← UScalar.max_USize_eq]
  simp only [UScalar.max]
  omega

theorem rows_len_cast :
    (UScalar.cast UScalarTy.U64 hpack.STATIC_ROWS.to_slice.len).val = 61 := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  · rw [Slice.len_val, Slice.length, to_slice_val]; exact rows_length
  · rw [Slice.len_val, Slice.length, to_slice_val, rows_length]; decide

theorem checked_add_some (x y : Usize) (h : x.val + y.val ≤ 684) :
    ∃ z, Usize.checked_add x y = some z ∧ z.val = x.val + y.val := by
  have spec := Usize.checked_add_bv_spec x y
  cases e : Usize.checked_add x y with
  | none =>
    rw [e] at spec
    have := usize_max_big
    simp only at spec
    omega
  | some z =>
    rw [e] at spec
    exact ⟨z, rfl, spec.2.1⟩

theorem static_entry_none (i : U64) (h : i.val = 0 ∨ 61 < i.val) : hpack.static_entry i = ok none := by
  unfold hpack.static_entry
  rcases h with h | h
  · have : i = 0#u64 := by apply UScalar.val_eq_imp; simp [h]
    simp [this]
  · have : ¬ i = 0#u64 := by intro e; rw [e] at h; simp at h
    have big : i > UScalar.cast UScalarTy.U64 hpack.STATIC_ROWS.to_slice.len := by
      apply (UScalar.lt_equiv _ _).mpr
      rw [rows_len_cast]; exact h
    simp only [this, ↓reduceIte, lift, bind_ok, big]

theorem static_entry_some (i : U64) (h1 : 1 ≤ i.val) (h2 : i.val ≤ 61) :
    ∃ n v : Slice U8, hpack.static_entry i = ok (some (n, v)) ∧
      Hpack.lookup [] i.val = some ⟨octs n.val, octs v.val⟩ := by
  have nz : ¬ i = 0#u64 := by intro e; rw [e] at h1; simp at h1
  have small : ¬ i > UScalar.cast UScalarTy.U64 hpack.STATIC_ROWS.to_slice.len := by
    intro c
    have := (UScalar.lt_equiv _ _).mp c
    rw [rows_len_cast] at this
    omega
  obtain ⟨j, hj, hjv⟩ := ok_of_spec (U64.sub_spec (x := i) (y := 1#u64) (by simp; omega))
  have hj' : (UScalar.cast UScalarTy.Usize j).val = i.val - 1 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    · rw [hjv.1]; simp
    · rw [hjv.1]
      have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
        Nat.pow_le_pow_right (by decide) usize_numBits_ge
      have : (1#u64).val = 1 := rfl
      omega
  have hk := rows_ok (i.val - 1) (by omega)
  unfold rowOk at hk
  cases hrow : hpack.STATIC_ROWS.val[i.val - 1]? with
  | none => rw [hrow] at hk; cases hk
  | some row =>
    obtain ⟨a, b, c, d⟩ := row
    rw [hrow] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
    obtain ⟨⟨⟨hab, hcd⟩, hname⟩, hvalue⟩ := hk
    have ha := core.convert.num.FromUsizeU16.from_val_eq a
    have hb := core.convert.num.FromUsizeU16.from_val_eq b
    have hc := core.convert.num.FromUsizeU16.from_val_eq c
    have hd := core.convert.num.FromUsizeU16.from_val_eq d
    obtain ⟨e1, he1, he1v⟩ := checked_add_some (core.convert.num.FromUsizeU16.from a)
      (core.convert.num.FromUsizeU16.from b) (by rw [ha, hb]; exact hab)
    obtain ⟨e2, he2, he2v⟩ := checked_add_some (core.convert.num.FromUsizeU16.from c)
      (core.convert.num.FromUsizeU16.from d) (by rw [hc, hd]; exact hcd)
    have get : (hpack.STATIC_ROWS.to_slice)[UScalar.cast UScalarTy.Usize j]? =
        some (a, b, c, d) := by
      rw [Slice.getElem?_Usize_eq, hj', to_slice_val, hrow]
    have r1 : core.convert.num.FromUsizeU16.from a ≤ e1 ∧
        e1 ≤ (hpack.STATIC_BYTES.to_slice).length := by
      constructor
      · apply (UScalar.le_equiv _ _).mpr; omega
      · rw [Slice.length, to_slice_val, bytes_length]; omega
    have r2 : core.convert.num.FromUsizeU16.from c ≤ e2 ∧
        e2 ≤ (hpack.STATIC_BYTES.to_slice).length := by
      constructor
      · apply (UScalar.le_equiv _ _).mpr; omega
      · rw [Slice.length, to_slice_val, bytes_length]; omega
    have eq : hpack.static_entry i = ok (some (
        Slice.from (hpack.STATIC_BYTES.to_slice.val.slice
          (core.convert.num.FromUsizeU16.from a).val e1.val)
          ((List.slice_length_le _ _ _).trans (Slice.length_ineq _)),
        Slice.from (hpack.STATIC_BYTES.to_slice.val.slice
          (core.convert.num.FromUsizeU16.from c).val e2.val)
          ((List.slice_length_le _ _ _).trans (Slice.length_ineq _)))) := by
      unfold hpack.static_entry
      simp only [nz, small, ↓reduceIte, lift, bind_ok, hj, core.slice.Slice.get,
        core.slice.index.Usize.get, get, core.slice.index.SliceIndexRangeUsizeSlice.get,
        uncurry_apply_pair, he1, he2, r1, r2, and_self]
    refine ⟨_, _, eq, ?_⟩
    simp only [Slice.from_val, to_slice_val, ha, he1v, hb, hc, he2v, hd, hname, hvalue]
    have hlt : i.val - 1 < Hpack.staticTable.length := by
      rw [Hpack.staticTable_length]; omega
    simp only [Hpack.lookup, show i.val ≠ 0 by omega, ↓reduceIte, List.append_nil,
      List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD, Option.getD_some]

/-- Indices 1 to 61 name the static table whatever the dynamic table holds. -/
theorem lookup_static (dyn : List Hpack.Field) (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ 61) :
    Hpack.lookup dyn i = Hpack.lookup [] i := by
  have hlt : i - 1 < Hpack.staticTable.length := by rw [Hpack.staticTable_length]; omega
  simp only [Hpack.lookup, show i ≠ 0 by omega, ↓reduceIte, List.append_nil,
    List.getElem?_append_left hlt]

/-- Indices above 61 name the dynamic table, newest first. -/
theorem lookup_dynamic (dyn : List Hpack.Field) (i : Nat) (h : 61 < i) :
    Hpack.lookup dyn i = dyn[i - 62]? := by
  have hle : Hpack.staticTable.length ≤ i - 1 := by rw [Hpack.staticTable_length]; omega
  simp only [Hpack.lookup, show i ≠ 0 by omega, ↓reduceIte, List.getElem?_append_right hle,
    Hpack.staticTable_length]
  congr 1

end HpackRefines
