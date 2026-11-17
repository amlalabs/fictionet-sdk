import FictionetProtoLink
import Library

open Aeneas Aeneas.Std Result
open fictionet_proto_link

namespace LinkEthDerived

theorem header_clone (h : ethernet.Header) : ethernet.Header.Insts.CoreCloneClone.clone h = ok h := rfl
theorem tag_clone (h : ethernet.Tag) : ethernet.Tag.Insts.CoreCloneClone.clone h = ok h := rfl
theorem header_seen_clone (s : ethernet.Header.CODEC.Seen) :
    ethernet.Header.CODEC.Seen.Insts.CoreCloneClone.clone s = ok s := rfl
theorem tag_seen_clone (s : ethernet.Tag.CODEC.Seen) :
    ethernet.Tag.CODEC.Seen.Insts.CoreCloneClone.clone s = ok s := rfl
theorem header_assert_fields (h : ethernet.Header) :
    ethernet.Header.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl
theorem tag_assert_fields (h : ethernet.Tag) :
    ethernet.Tag.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl

theorem tag_eq (a b : ethernet.Tag) :
    ∃ same, ethernet.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok same ∧ (same = true ↔ a = b) := by
  cases a
  cases b
  unfold ethernet.Tag.Insts.CoreCmpPartialEqTag.eq
  split <;> exact ⟨_, rfl, by simp_all⟩

theorem header_eq (a b : ethernet.Header) :
    ∃ same, ethernet.Header.Insts.CoreCmpPartialEqHeader.eq a b = ok same ∧ (same = true ↔ a = b) := by
  have arrayEq (x y : Array U8 6#usize) :
      ∃ r, core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y = ok r ∧
        (r = true ↔ x = y) := by
    obtain ⟨v, hv, he⟩ := Library.ok_of_spec
      (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x.to_slice y.to_slice
        (by intro u v; simp [WP.spec_ok]))
    have harr : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x y =
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x.to_slice y.to_slice := by
      simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice]
    refine ⟨v, harr.trans hv, ?_⟩
    rw [he]
    constructor
    · intro h
      apply Aeneas.Std.Array.ext x y
      simpa [Array.to_slice] using congrArg Slice.val h
    · intro h
      rw [h]
  obtain ⟨d, hd, hdv⟩ := arrayEq a.destination b.destination
  obtain ⟨s, hs, hsv⟩ := arrayEq a.source b.source
  simp only [ethernet.Header.Insts.CoreCmpPartialEqHeader.eq, hd, hs, bind_ok]
  cases d <;> cases s
  all_goals exact ⟨_, rfl, by cases a; cases b; simp_all⟩

#print axioms header_eq
#print axioms tag_eq

end LinkEthDerived
