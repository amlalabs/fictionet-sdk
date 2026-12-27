import Library

/-! # A range of a slice, borrowed mutably

`range_mut_spec` restates Aeneas's `index_mut` spec for a `Range` of a slice
as a named structure: the window it gives, its length, and what writing the
window back makes of the slice. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpLayerRfc

/-- What `index_mut` of the range `r` of `s` gives: the window `w` and its
write-back `wb`. -/
structure RangeMut {α : Type} (r : core.ops.range.Range Usize) (s : Slice α) (w : Slice α)
    (wb : Slice α → Slice α) : Prop where
  /-- The window holds the range's elements. -/
  val : w.val = s.val.slice r.start r.end
  /-- Its length is the range's. -/
  length : w.length = r.end - r.start
  /-- Writing a window back sets those elements of `s`. -/
  write : ∀ s2, wb s2 = s.setSlice! r.start.val s2

theorem range_mut_spec {α : Type} (r : core.ops.range.Range Usize) (s : Slice α)
    (h0 : r.start ≤ r.end) (h1 : r.end ≤ s.length) :
    ∃ w wb, core.slice.index.SliceIndexRangeUsizeSlice.index_mut r s = ok (w, wb) ∧
      RangeMut r s w wb := by
  obtain ⟨⟨w, wb⟩, hw, hval, hlen, hwb⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec r s h0 h1)
  exact ⟨w, wb, hw, { val := hval, length := hlen, write := hwb }⟩

end UdpLayerRfc
