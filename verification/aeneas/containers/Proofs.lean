import Seq

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP
open ContainersSeq

namespace SequenceProofs

/-- The visible prefix represents a list. Spare cells are not observable through these calls. -/
def Represents {T : Type} {N : Usize} (s : fixed.Seq T N) (xs : List T) : Prop :=
  s.len.val = xs.length ∧ xs.length ≤ N.val ∧
    s.items.val.take xs.length = xs.map some

theorem push_state {T : Type} {N : Usize} (s : fixed.Seq T N) (x : T)
    (room : s.len.val < N.val) :
    fixed.Seq.push s x ⦃ out =>
      out.items.val = s.items.val.set s.len.val (some x) ∧
      out.len.val = s.len.val + 1 ⦄ := by
  unfold fixed.Seq.push
  step
  step
  step
  step
  step
  simp_all

theorem length_matches {T : Type} {N : Usize} (s : fixed.Seq T N)
    (xs : List T) (h : Represents s xs) :
    fixed.Seq.impl.len s ⦃ length => length.val = xs.length ⦄ := by
  simpa [fixed.Seq.impl.len] using h.1

private theorem take_updated {T : Type} (xs : List T) (i : Nat) (x : T)
    (bound : i < xs.length) :
    (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  induction xs generalizing i with
  | nil => simp at bound
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ i => simpa using congrArg (List.cons y) (ih i (by simpa using bound))

theorem push_matches {T : Type} {N : Usize} (s : fixed.Seq T N)
    (xs : List T) (x : T) (h : Represents s xs) (room : xs.length < N.val) :
    fixed.Seq.push s x ⦃ out => Represents out (xs ++ [x]) ⦄ := by
  rcases h with ⟨hlen, hbound, hitems⟩
  apply spec_mono (push_state s x (by omega))
  intro out hout
  refine ⟨by simp [hout.2, hlen], by simp; omega, ?_⟩
  simp only [List.length_append, List.length_singleton, List.map_append,
    List.map_cons, List.map_nil]
  rw [hout.1, ← hlen, take_updated _ _ _ (by simpa [hlen] using room)]
  simpa [hlen] using congrArg (· ++ [some x]) hitems

theorem pop_state {T : Type} {N : Usize} (s : fixed.Seq T N)
    (nonempty : 0 < s.len.val) (bound : s.len.val ≤ N.val) :
    fixed.Seq.pop s ⦃ value out =>
      s.items.val[s.len.val - 1]? = some value ∧
      out.items.val = s.items.val.set (s.len.val - 1) none ∧
      out.len.val = s.len.val - 1 ⦄ := by
  unfold fixed.Seq.pop
  split
  · scalar_tac
  · step
    step
    simp_all

theorem pop_matches {T : Type} {N : Usize} (s : fixed.Seq T N)
    (xs : List T) (x : T) (h : Represents s (xs ++ [x])) :
    fixed.Seq.pop s ⦃ value out => value = some x ∧ Represents out xs ⦄ := by
  rcases h with ⟨hlen, hbound, hitems⟩
  simp only [List.length_append, List.length_singleton] at hlen hbound hitems
  apply spec_mono (pop_state s (by omega) (by omega))
  intro result hout
  rcases hout with ⟨hvalue, hstate, hlength⟩
  have hlast := congrArg (fun l => l[xs.length]?) hitems
  simp at hlast
  have hprefix := congrArg (List.take xs.length) hitems
  simp [List.take_take] at hprefix
  constructor
  · simpa [hlen, hlast] using hvalue.symm
  · refine ⟨by omega, by omega, ?_⟩
    rw [hstate, hlen]
    simp only [Nat.add_sub_cancel, List.take_set]
    rw [List.set_eq_of_length_le (by simp)]
    exact hprefix

theorem pop_empty {T : Type} {N : Usize} (s : fixed.Seq T N)
    (h : Represents s []) :
    fixed.Seq.pop s = ok (none, s) := by
  have hlen : s.len.val = 0 := by simpa using h.1
  have empty : s.len = 0#usize := by scalar_tac
  simp [fixed.Seq.pop, empty]

private theorem as_ref_eq {T : Type} (value : Option T) :
    ContainersSeq.core.option.Option.as_ref value = ok value := by
  cases value <;> rfl

theorem get_matches {T : Type} {N : Usize} (s : fixed.Seq T N)
    (xs : List T) (index : Usize) (h : Represents s xs) :
    fixed.Seq.get s index ⦃ value => value = xs[index.val]? ⦄ := by
  rcases h with ⟨hlen, hbound, hitems⟩
  unfold fixed.Seq.get
  split
  · rename_i inrange
    have hi : index.val < xs.length := by scalar_tac
    have hlookup := congrArg (fun l => l[index.val]?) hitems
    simp [hi] at hlookup
    have arraybound : index.val < s.items.val.length := by scalar_tac
    rw [List.getElem?_eq_getElem arraybound] at hlookup
    step
    simp only [as_ref_eq, spec_ok]
    simp_all
  · rename_i outside
    have hi : xs.length ≤ index.val := by scalar_tac
    simp [List.getElem?_eq_none hi]

theorem empty_matches {T : Type} {N : Usize} (s : fixed.Seq T N)
    (xs : List T) (h : Represents s xs) :
    fixed.Seq.is_empty s ⦃ empty => empty = xs.isEmpty ⦄ := by
  unfold fixed.Seq.is_empty
  simp only [spec_ok]
  have hlen := h.1
  cases xs <;> simp_all
  scalar_tac

#print axioms push_state
#print axioms length_matches
#print axioms push_matches
#print axioms pop_state
#print axioms pop_matches
#print axioms pop_empty
#print axioms get_matches
#print axioms empty_matches

end SequenceProofs
