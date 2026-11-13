import GrownSeq
import Proofs

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.WP
open ContainersGrownSeq

namespace GrownSequenceProofs

theorem new_matches (T : Type) (N : Usize) :
    store.grown.Seq.new T N ⦃ s => s.val = [] ⦄ := by
  simp [store.grown.Seq.new, alloc.vec.Vec.new]

theorem push_matches {T : Type} {N : Usize} (s : store.grown.Seq T N)
    (xs : List T) (x : T) (h : s.val = xs) (room : xs.length < Usize.max) :
    store.grown.Seq.push (N := N) s x ⦃ out => out.val = xs ++ [x] ⦄ := by
  unfold store.grown.Seq.push
  step
  simp_all

theorem length_matches {T : Type} {N : Usize} (s : store.grown.Seq T N)
    (xs : List T) (h : s.val = xs) :
    store.grown.Seq.len (N := N) s ⦃ length => length.val = xs.length ⦄ := by
  simp [store.grown.Seq.len, h]

theorem get_matches {T : Type} {N : Usize} (s : store.grown.Seq T N)
    (xs : List T) (index : Usize) (h : s.val = xs) :
    store.grown.Seq.get (N := N) s index ⦃ value => value = xs[index.val]? ⦄ := by
  unfold store.grown.Seq.get
  simp [core.slice.Slice.get, alloc.vec.Vec.deref, h]

theorem empty_matches {T : Type} {N : Usize} (s : store.grown.Seq T N)
    (xs : List T) (h : s.val = xs) :
    store.grown.Seq.is_empty (N := N) s ⦃ empty => empty = xs.isEmpty ⦄ := by
  unfold store.grown.Seq.is_empty
  step
  cases xs <;> simp_all

theorem get_agrees {T : Type} {N : Usize}
    (fixed : ContainersSeq.fixed.Seq T N) (grown : store.grown.Seq T N)
    (xs : List T) (index : Usize)
    (hf : SequenceProofs.Represents fixed xs) (hg : grown.val = xs) :
    (do
      let left ← ContainersSeq.fixed.Seq.get fixed index
      let right ← store.grown.Seq.get (N := N) grown index
      ok (left, right)) ⦃ left right => left = right ⦄ := by
  apply spec_bind (SequenceProofs.get_matches fixed xs index hf)
  intro left hleft
  apply spec_bind (get_matches grown xs index hg)
  intro right hright
  simp_all

theorem push_agrees {T : Type} {N : Usize}
    (fixed : ContainersSeq.fixed.Seq T N) (grown : store.grown.Seq T N)
    (xs : List T) (x : T) (hf : SequenceProofs.Represents fixed xs)
    (hg : grown.val = xs) (room : xs.length < N.val) :
    (do
      let left ← ContainersSeq.fixed.Seq.push fixed x
      let right ← store.grown.Seq.push (N := N) grown x
      ok (left, right)) ⦃ left right =>
      SequenceProofs.Represents left (xs ++ [x]) ∧ right.val = xs ++ [x] ⦄ := by
  apply spec_bind (SequenceProofs.push_matches fixed xs x hf room)
  intro left hleft
  apply spec_bind (push_matches grown xs x hg (by scalar_tac))
  intro right hright
  simp_all

#print axioms new_matches
#print axioms push_matches
#print axioms length_matches
#print axioms get_matches
#print axioms empty_matches
#print axioms get_agrees
#print axioms push_agrees

end GrownSequenceProofs
