import FictionetLayerLink
import Library
import LinkLayer.Inv.State.Memory

/-! # `Link::has_ipv4_broadcasts`, the one place proofs read it

It returns on every list, and tells yes exactly for the broadcast addresses the
link holds, in their order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem has_ipv4_broadcasts_loop_spec (count : Usize) (broadcasts held : Slice U32) :
    ∀ (left : Nat) (at_ : Usize), count.val - at_.val ≤ left → at_.val ≤ count.val →
      at_.val ≤ broadcasts.val.length → at_.val ≤ held.val.length →
      ∃ same, Link.has_ipv4_broadcasts_loop count broadcasts held at_ = ok same ∧
        (same = true ↔ count.val ≤ held.val.length ∧
          broadcasts.val.drop at_.val = (held.val.take count.val).drop at_.val) := by
  intro left
  induction left with
  | zero =>
    intro at_ bound inCount inGiven inHeld
    have last : at_.val = count.val := by omega
    rw [Link.has_ipv4_broadcasts_loop.eq_1]
    have stop : ¬ (((at_ < Slice.len broadcasts) && (at_ < count)) && (at_ < Slice.len held)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro more
      have : at_.val < count.val := more.1.2
      omega
    dsimp only
    rw [ite_eq_right stop]
    refine ⟨_, rfl, ?_⟩
    have none : (held.val.take count.val).drop at_.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, none, List.drop_eq_nil_iff, UScalar.eq_equiv, Slice.len_val, Slice.length]
    constructor <;> intro facts <;> omega
  | succ left ih =>
    intro at_ bound inCount inGiven inHeld
    rw [Link.has_ipv4_broadcasts_loop.eq_1]
    dsimp only
    by_cases more : at_.val < broadcasts.val.length ∧ at_.val < count.val ∧ at_.val < held.val.length
    · obtain ⟨given, inside, holds⟩ := more
      have goes : (((at_ < Slice.len broadcasts) && (at_ < count)) && (at_ < Slice.len held)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by simpa using given, inside⟩, by simpa using holds⟩
      rw [ite_eq_left goes]
      obtain ⟨ours, readOurs, oursIs⟩ := Library.ok_of_spec (Slice.index_usize_spec held at_ holds)
      obtain ⟨theirs, readTheirs, theirsIs⟩ := Library.ok_of_spec (Slice.index_usize_spec broadcasts at_ given)
      have front : broadcasts.val.drop at_.val = theirs :: broadcasts.val.drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons given, theirsIs]
      have back : (held.val.take count.val).drop at_.val =
          ours :: (held.val.take count.val).drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take, oursIs]
      rw [readOurs, Std.bind_ok, readTheirs, Std.bind_ok, front, back]
      by_cases equal : ours = theirs
      · subst equal
        obtain ⟨next, step, value⟩ := Library.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        have one : next.val = at_.val + 1 := value
        obtain ⟨same, run, tells⟩ := ih next (by omega) (by omega) (by omega) (by omega)
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, step, Std.bind_ok]
        refine ⟨same, run, tells.trans ?_⟩
        rw [one, List.cons.injEq]
        simp only [true_and]
      · have differs : (ours != theirs) = true := bne_iff_ne.mpr equal
        rw [ite_eq_left differs]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_and, List.cons.injEq]
        exact fun _ heads => absurd heads.symm equal
    · have stop : ¬ (((at_ < Slice.len broadcasts) && (at_ < count)) && (at_ < Slice.len held)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨⟨given, inside⟩, holds⟩
        exact more ⟨by simpa using (show at_.val < (Slice.len broadcasts).val from given), inside,
          by simpa using (show at_.val < (Slice.len held).val from holds)⟩
      rw [ite_eq_right stop]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv, Slice.len_val, Slice.length]
      constructor
      · rintro ⟨given, inside⟩
        refine ⟨by omega, ?_⟩
        rw [List.drop_eq_nil_iff.mpr (by omega), List.drop_eq_nil_iff.mpr (by rw [List.length_take]; omega)]
      · rintro ⟨fits, equal⟩
        have sizes := congrArg List.length equal
        rw [List.length_drop, List.length_drop, List.length_take] at sizes
        omega

/-- `Link::has_ipv4_broadcasts` tells yes exactly for the list the link holds. -/
theorem has_ipv4_broadcasts_spec (s : lm.State) (broadcasts : Slice U32) :
    ∃ same, Link.has_ipv4_broadcasts lm.mem s broadcasts = ok same ∧
      (same = true ↔ s.broadcasts_len.val ≤ 4 ∧
        broadcasts.val = s.ipv4_broadcasts.val.take s.broadcasts_len.val) := by
  have four : s.ipv4_broadcasts.to_slice.val.length = 4 := by
    rw [Array.val_to_slice]; exact s.ipv4_broadcasts.property
  obtain ⟨same, run, tells⟩ := has_ipv4_broadcasts_loop_spec s.broadcasts_len broadcasts
    s.ipv4_broadcasts.to_slice _ 0#usize (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨same, ?_, ?_⟩
  · unfold Link.has_ipv4_broadcasts
    simp only [link_places, Std.bind_ok]
    exact run
  · rw [tells, four]
    simp

#print axioms has_ipv4_broadcasts_spec

end LinkEffect
