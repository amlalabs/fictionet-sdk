import StackProofs.Lemmas.EffectSupport

/-! # Writing into parts of a frame buffer

The emits write a transport's octets into `out[hdr..total]`, IP's header
over `out[..total]`, the link's over the same, and zeros after `total`.

* `range_write`: `index_mut` of `out[a..b]`, and what putting back octets of
  its length leaves: `out` before `a`, the octets, `out` from `b`.
* `prefix_write`: `index_mut` of `out[..b]`: the first `b` octets, and what
  putting back octets of that length leaves. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackDriven

private theorem set_slice_eq {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  simp only [List.setSlice!]
  have : min s'.length (s.length - i) = s'.length := by omega
  rw [this, List.take_of_length_le (le_refl _)]

/-- A sum that returned is the sum of the values. -/
theorem add_ok_val {ty : UScalarTy} {a b c : UScalar ty} (h : a + b = ok c) :
    c.val = a.val + b.val := by
  have e := UScalar.add_equiv a b
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

/-- **`out[a..b]`.** -/
theorem range_write (out : Slice U8) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ out.length) :
    ∃ body back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start := a, «end» := b } = ok (body, back) ∧ body.val = (out.val.drop a.val).take (b.val - a.val) ∧
      ∀ x : Slice U8, x.length = b.val - a.val →
        (back x).val = out.val.take a.val ++ x.val ++ out.val.drop b.val := by
  obtain ⟨⟨body, back⟩, idx, bodyVal, bodyLen, backEq⟩ := StackDifftest.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      ({ start := a, «end» := b } : core.ops.range.Range Usize) out hab hb)
  refine ⟨body, back, idx, ?_, fun x hx => ?_⟩
  · change body.val = out.val.slice a.val b.val at bodyVal
    rw [bodyVal, List.slice]
  · have hx' : x.val.length = b.val - a.val := hx
    have hout : out.val.length = out.length := rfl
    have hle : a.val + x.val.length ≤ out.val.length := by rw [hx', hout]; omega
    rw [backEq, Slice.setSlice!_val, set_slice_eq _ _ _ hle]
    have : a.val + x.val.length = b.val := by omega
    rw [this]

/-- **`out[..b]`.** -/
theorem prefix_write (out : Slice U8) (b : Usize) (hb : b.val ≤ out.length) :
    ∃ pre back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
        { «end» := b } = ok (pre, back) ∧ pre.val = out.val.take b.val ∧
      ∀ y : Slice U8, y.length = b.val → (back y).val = y.val ++ out.val.drop b.val := by
  obtain ⟨⟨pre, back⟩, idx, preVal, preLen, backEq⟩ := StackDifftest.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := b } : core.ops.range.RangeTo Usize) out hb)
  refine ⟨pre, back, idx, ?_, fun y hy => ?_⟩
  · change pre.val = out.val.slice 0 b.val at preVal
    rw [preVal, List.slice, List.drop_zero, Nat.sub_zero]
  · have hy' : y.val.length = b.val := hy
    have hout : out.val.length = out.length := rfl
    have hle : 0 + y.val.length ≤ out.val.length := by rw [hy', hout]; omega
    rw [backEq, set_slice_eq _ _ _ hle]
    simp [hy']

end StackDriven
