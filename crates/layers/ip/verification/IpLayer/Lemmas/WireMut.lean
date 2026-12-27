import IpLayer.Lemmas.Wire

/-! # Mutable windows into slices and arrays, by name

What `index_mut` of a range gives on a slice or an array: the window, its
contents and length, and the write-back. Each structure is the post of the
matching Aeneas step lemma (or the inline post the IP proofs used), one named
field per conjunct, with the same text; each theorem runs the step and returns
the window by name. -/

open Aeneas Aeneas.Std Result
set_option autoImplicit false

namespace IpLayerWire

variable {α : Type}

/-- The window `s[..stop]` and its write-back, by name. -/
structure SliceToMut (s : Slice α) (stop : Nat) (part : Slice α) (back : Slice α → Slice α) :
    Prop where
  val_eq : part.val = s.val.slice 0 stop
  length_eq : part.length = stop
  back_eq : ∀ s', (back s').val = s.val.setSlice! 0 s'.val

/-- `s[..r.end]` as a mutable window. -/
theorem slice_to_mut_ok (s : Slice α) (r : core.ops.range.RangeTo Usize)
    (h : r.end.val ≤ s.length) :
    ∃ part back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice α)
        s r = ok (part, back) ∧ SliceToMut s r.end.val part back := by
  have hs : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice α) s r
      ⦃ p => SliceToMut s r.end.val p.1 p.2 ⦄ := by
    step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  obtain ⟨⟨part, back⟩, run, post⟩ := ok_of_spec hs
  exact ⟨part, back, run, post⟩

/-- The window `s[start..]` and its write-back, by name. -/
structure SliceFromMut (s : Slice α) (start : Nat) (part : Slice α) (back : Slice α → Slice α) :
    Prop where
  val_eq : part.val = s.val.drop start
  length_eq : part.length = s.length - start
  back_eq : ∀ s', (back s').val = s.val.setSlice! start s'.val

/-- `s[r.start..]` as a mutable window. -/
theorem slice_from_mut_ok (s : Slice α) (r : core.ops.range.RangeFrom Usize)
    (h : r.start.val ≤ s.length) :
    ∃ part back, core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice α) s r = ok (part, back) ∧
      SliceFromMut s r.start.val part back := by
  have hs : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice α) s r
      ⦃ p => SliceFromMut s r.start.val p.1 p.2 ⦄ := by
    step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  obtain ⟨⟨part, back⟩, run, post⟩ := ok_of_spec hs
  exact ⟨part, back, run, post⟩

/-- The window `s[start..stop]` and its write-back, by name. -/
structure SliceRangeMut (s : Slice α) (start stop : Nat) (part : Slice α)
    (back : Slice α → Slice α) : Prop where
  val_eq : part.val = s.val.slice start stop
  length_eq : part.length = stop - start
  back_eq : ∀ t, (back t).val = s.val.setSlice! start t.val

/-- `s[r.start..r.end]` as a mutable window. -/
theorem slice_range_mut_ok (s : Slice α) (r : core.ops.range.Range Usize)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ s.length) :
    ∃ part back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α)
        s r = ok (part, back) ∧ SliceRangeMut s r.start.val r.end.val part back := by
  have hs : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s r
      ⦃ p => SliceRangeMut s r.start.val r.end.val p.1 p.2 ⦄ := by
    step as ⟨p, hp, hpl, hbk⟩
    exact ⟨hp, hpl, fun t => by rw [hbk t, Slice.setSlice!_val]⟩
  obtain ⟨⟨part, back⟩, run, post⟩ := ok_of_spec hs
  exact ⟨part, back, run, post⟩

/-- `s[r.start..r.end]` as a mutable window, through the range's own `index_mut`. -/
theorem range_index_mut_ok (s : Slice α) (r : core.ops.range.Range Usize)
    (h0 : r.start.val ≤ r.end.val) (h1 : r.end.val ≤ s.length) :
    ∃ part back, core.slice.index.SliceIndexRangeUsizeSlice.index_mut r s = ok (part, back) ∧
      SliceRangeMut s r.start.val r.end.val part back := by
  rw [← Slice.index_mut_SliceIndexRangeUsizeSliceInst]
  exact slice_range_mut_ok s r h0 h1

/-- `s[..r.end]` as a mutable window, through the range's own `index_mut`. -/
theorem range_to_index_mut_ok (s : Slice α) (r : core.ops.range.RangeTo Usize)
    (h : r.end.val ≤ s.length) :
    ∃ part back, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut r s = ok (part, back) ∧
      SliceToMut s r.end.val part back := by
  obtain ⟨⟨part, back⟩, run, val, len, wb⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec r s h)
  exact ⟨part, back, run, val, len, wb⟩

/-- `s[r.start..]` as a mutable window, through the range's own `index_mut`. -/
theorem range_from_index_mut_ok (s : Slice α) (r : core.ops.range.RangeFrom Usize)
    (h : r.start.val ≤ s.length) :
    ∃ part back, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut r s = ok (part, back) ∧
      SliceFromMut s r.start.val part back := by
  obtain ⟨⟨part, back⟩, run, val, len, wb⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec r s h)
  exact ⟨part, back, run, val, len, wb⟩

/-- The window `a[..stop]` of an array and its write-back, by name. -/
structure ArrayToMut {N : Usize} (a : Array α N) (stop : Nat) (part : Slice α)
    (back : Slice α → Array α N) : Prop where
  val_eq : part.val = a.val.slice 0 stop
  length_eq : part.length = stop
  back_eq : ∀ s', (back s').val = a.val.setSlice! 0 s'.val

/-- `a[..r.end]` as a mutable window (`Array.index_mut_SliceIndexRangeToUsizeSlice`). -/
theorem array_to_mut_ok {N : Usize} (a : Array α N) (r : core.ops.range.RangeTo Usize)
    (h : r.end ≤ N) :
    ∃ part back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a r = ok (part, back) ∧
      ArrayToMut a r.end.val part back := by
  obtain ⟨⟨part, back⟩, run, val, len, wb⟩ :=
    ok_of_spec (Array.index_mut_SliceIndexRangeToUsizeSlice a r h)
  exact ⟨part, back, run, val, len, wb⟩

/-- The window `a[start..stop]` of an array and its write-back, by name. -/
structure ArrayRangeMut {N : Usize} (a : Array α N) (start stop : Nat) (part : Slice α)
    (back : Slice α → Array α N) : Prop where
  val_eq : part.val = a.val.slice start stop
  length_eq : part.length = stop - start
  back_eq : ∀ s', (back s').val = a.val.setSlice! start s'.val

/-- `a[r.start..r.end]` as a mutable window (`Array.index_mut_SliceIndexRangeUsizeSlice.step`). -/
theorem array_range_mut_ok {N : Usize} [Inhabited α] (a : Array α N)
    (r : core.ops.range.Range Usize) (h0 : r.start ≤ r.end) (h1 : r.end ≤ N) :
    ∃ part back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice α)) a r = ok (part, back) ∧
      ArrayRangeMut a r.start.val r.end.val part back := by
  obtain ⟨⟨part, back⟩, run, val, len, wb⟩ :=
    ok_of_spec (Array.index_mut_SliceIndexRangeUsizeSlice.step a r h0 h1)
  exact ⟨part, back, run, val, len, wb⟩

end IpLayerWire
