import FictionetLayerTcp
import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # The halving search of `find_run_covering`, the one place proofs read it

The search keeps `lo..hi`, looks at the run in the middle, and keeps the lower
half when that run ends past `pos`, else the upper half (`Halving`, via
`Loop.LoopWhile`); it stops at `lo` once the range is empty.

`find_run_covering_loop_effect` states a run as `Halving`. It is the only proof
that unfolds `output.find_run_covering_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open Library (bind_ok_inv ok_inj)

/-- One halving round of `output::find_run_covering`'s search loop. -/
inductive FindRunCoveringStep (rows : Slice assemble.Run) (pos : U64) :
    (Usize × Usize) → (Usize × Usize) → Prop
  /-- The run in the middle ends past `pos`: keep the lower half. -/
  | lower {lo hi width half mid : Usize} {run : assemble.Run}
      (range : lo < hi)
      (span : hi - lo = ok width)
      (halve : width / 2#usize = ok half)
      (middle : lo + half = ok mid)
      (index : Slice.index_usize rows mid = ok run)
      (endsPast : run.«end» > pos) :
      FindRunCoveringStep rows pos (lo, hi) (lo, mid)
  /-- The run in the middle ends at or before `pos`: keep the upper half. -/
  | upper {lo hi width half mid lo1 : Usize} {run : assemble.Run}
      (range : lo < hi)
      (span : hi - lo = ok width)
      (halve : width / 2#usize = ok half)
      (middle : lo + half = ok mid)
      (index : Slice.index_usize rows mid = ok run)
      (endsBefore : ¬ run.«end» > pos)
      (next : mid + 1#usize = ok lo1) :
      FindRunCoveringStep rows pos (lo, hi) (lo1, hi)

/-- Termination of `output::find_run_covering`'s search loop: the range is empty. -/
inductive FindRunCoveringDone : (Usize × Usize) → Usize → Prop
  | mk {lo hi : Usize} (empty : ¬ lo < hi) : FindRunCoveringDone (lo, hi) lo

/-- The halving search over `lo..hi` that stopped at `r`. -/
abbrev Halving (rows : Slice assemble.Run) (pos : U64) (lo hi r : Usize) : Prop :=
  Loop.LoopWhile (FindRunCoveringStep rows pos) FindRunCoveringDone (lo, hi) r

/-- The search, stated once: it stops at `r` exactly when `Halving` says so. -/
theorem find_run_covering_loop_effect (rows : Slice assemble.Run) (pos : U64)
    (lo hi r : Usize) :
    output.find_run_covering_loop rows pos lo hi = ok r ↔ Halving rows pos lo hi r := by
  constructor
  · revert lo hi r
    apply output.find_run_covering_loop.fixpoint_induct rows pos
      (motive := fun f => ∀ lo hi r, f lo hi = ok r → Halving rows pos lo hi r)
    · exact Loop.answers_admissible2 (fun lo hi r => Halving rows pos lo hi r)
    · intro f ih lo hi r h
      dsimp only at h
      split at h
      · rename_i range
        obtain ⟨width, span, h⟩ := bind_ok_inv h
        obtain ⟨half, halve, h⟩ := bind_ok_inv h
        obtain ⟨mid, middle, h⟩ := bind_ok_inv h
        obtain ⟨run, index, h⟩ := bind_ok_inv h
        split at h
        · rename_i endsPast
          exact .step (.lower range span halve middle index endsPast) (ih lo mid r h)
        · rename_i endsBefore
          obtain ⟨lo1, next, h⟩ := bind_ok_inv h
          exact .step (.upper range span halve middle index endsBefore next) (ih lo1 hi r h)
      · rename_i empty
        cases ok_inj h
        exact .done (.mk empty)
  · intro run
    have hloop : ∀ (p : Usize × Usize) (out : Usize),
        Loop.LoopWhile (FindRunCoveringStep rows pos) FindRunCoveringDone p out →
        output.find_run_covering_loop rows pos p.1 p.2 = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .mk (empty := empty) .. =>
          rw [output.find_run_covering_loop]
          simp only [empty, ↓reduceIte]
      | step next _ ih =>
        match next with
        | .lower (range := range) (span := span) (halve := halve) (middle := middle)
            (index := index) (endsPast := endsPast) .. =>
          rw [output.find_run_covering_loop]
          simp only [range, ↓reduceIte, span, halve, middle, index, bind_ok, endsPast, ih]
        | .upper (range := range) (span := span) (halve := halve) (middle := middle)
            (index := index) (endsBefore := endsBefore) (next := next) .. =>
          rw [output.find_run_covering_loop]
          simp only [range, ↓reduceIte, span, halve, middle, index, bind_ok, endsBefore, next, ih]
    exact hloop (lo, hi) r run

end TcpEffect
