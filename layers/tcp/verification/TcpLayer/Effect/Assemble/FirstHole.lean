module

public import FictionetLayerTcp.Groups.assemble_first_hole_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_first_hole
import all FictionetLayerTcp.Groups.assemble_first_hole_loop

@[expose] public section

/-! # `assemble::first_hole`, the one place proofs read it

`first_hole` returns `(from, from)` when `from ≥ max`; otherwise it scans
`rows[0..len]` from `cur = from` skipping runs ending at or below `cur`,
stopping at the first gap `(cur, min(run.start, max))` or at `(max, max)` once
a run reaches `max`, or returning `(cur, max)` after the last run.

`first_hole_effect` states a run as `FirstHoleRun`, with its scan loop stated
as `FirstHoleLoopRun` (`Loop.LoopWhile`). This is the only file that unfolds
`assemble.first_hole` or names `assemble.first_hole_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One continuing step of `assemble::first_hole`'s scan loop. -/
inductive FirstHoleStep (rows : Slice assemble.Run) (len : Usize) (max : U64) :
    (U64 × Usize) → (U64 × Usize) → Prop
  | skip {cur : U64} {i i1 : Usize} {run : assemble.Run}
      (below : i < len)
      (read : Slice.index_usize rows i = ok run)
      (behind : run.end ≤ cur)
      (inc : i + 1#usize = ok i1) :
      FirstHoleStep rows len max (cur, i) (cur, i1)
  | advance {cur : U64} {i i1 : Usize} {run : assemble.Run}
      (below : i < len)
      (read : Slice.index_usize rows i = ok run)
      (reaches : ¬ (run.end ≤ cur))
      (covers : ¬ (run.start > cur))
      (underMax : ¬ (run.end ≥ max))
      (inc : i + 1#usize = ok i1) :
      FirstHoleStep rows len max (cur, i) (run.end, i1)

/-- Termination of `assemble::first_hole`'s scan loop. -/
inductive FirstHoleDone (rows : Slice assemble.Run) (len : Usize) (max : U64) :
    (U64 × Usize) → (U64 × U64) → Prop
  | past {cur : U64} {i : Usize}
      (atEnd : ¬ (i < len)) :
      FirstHoleDone rows len max (cur, i) (cur, max)
  | gap {cur hi : U64} {i : Usize} {run : assemble.Run}
      (below : i < len)
      (read : Slice.index_usize rows i = ok run)
      (reaches : ¬ (run.end ≤ cur))
      (ahead : run.start > cur)
      (clamped : seq.min64 run.start max = ok hi) :
      FirstHoleDone rows len max (cur, i) (cur, hi)
  | covered {cur : U64} {i : Usize} {run : assemble.Run}
      (below : i < len)
      (read : Slice.index_usize rows i = ok run)
      (reaches : ¬ (run.end ≤ cur))
      (covers : ¬ (run.start > cur))
      (atMax : run.end ≥ max) :
      FirstHoleDone rows len max (cur, i) (max, max)

/-- A run of `assemble::first_hole`'s scan loop from `(cur, i)` to `out`. -/
abbrev FirstHoleLoopRun (rows : Slice assemble.Run) (len : Usize) (max : U64)
    (state : U64 × Usize) (out : U64 × U64) : Prop :=
  Loop.LoopWhile (FirstHoleStep rows len max) (FirstHoleDone rows len max) state out

private theorem first_hole_loop_iff (rows : Slice assemble.Run) (len : Usize) (max : U64)
    (cur : U64) (i : Usize) (out : U64 × U64) :
    assemble.first_hole_loop rows len max cur i = ok out ↔
      FirstHoleLoopRun rows len max (cur, i) out := by
  constructor
  · revert cur i out
    apply assemble.first_hole_loop.fixpoint_induct rows len max
      (motive := fun f => ∀ cur i out, f cur i = ok out →
        FirstHoleLoopRun rows len max (cur, i) out)
    · exact Loop.answers_admissible2
        (fun cur i out => FirstHoleLoopRun rows len max (cur, i) out)
    · intro f ih cur i out h
      dsimp only at h
      by_cases hlt : i < len
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨run, hread, h1⟩ := Library.bind_ok_inv h
        by_cases hbeh : run.end ≤ cur
        · simp only [hbeh, ↓reduceIte] at h1
          obtain ⟨i1, hinc, hrest⟩ := Library.bind_ok_inv h1
          exact .step (.skip hlt hread hbeh hinc) (ih cur i1 out hrest)
        · simp only [hbeh, ↓reduceIte] at h1
          by_cases hgap : run.start > cur
          · simp only [hgap, ↓reduceIte] at h1
            obtain ⟨hi, hmin, hok⟩ := Library.bind_ok_inv h1
            cases Library.ok_inj hok
            exact .done (.gap hlt hread hbeh hgap hmin)
          · simp only [hgap, ↓reduceIte] at h1
            by_cases hmax : run.end ≥ max
            · simp only [hmax, ↓reduceIte] at h1
              cases Library.ok_inj h1
              exact .done (.covered hlt hread hbeh hgap hmax)
            · simp only [hmax, ↓reduceIte] at h1
              obtain ⟨i1, hinc, hrest⟩ := Library.bind_ok_inv h1
              exact .step (.advance hlt hread hbeh hgap hmax hinc) (ih run.end i1 out hrest)
      · simp only [hlt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.past hlt)
  · intro run
    have hloop : ∀ (p : U64 × Usize) (out : U64 × U64),
        FirstHoleLoopRun rows len max p out →
        assemble.first_hole_loop rows len max p.1 p.2 = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .past (atEnd := hge) =>
          rw [assemble.first_hole_loop]
          simp only [hge, ↓reduceIte]
        | .gap (below := hlt) (read := hread) (reaches := hbeh) (ahead := hgap) (clamped := hmin) =>
          rw [assemble.first_hole_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hbeh, hgap, hmin]
        | .covered (below := hlt) (read := hread) (reaches := hbeh) (covers := hcov) (atMax := hmax) =>
          rw [assemble.first_hole_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hbeh, hcov, hmax]
      | step next _ ih =>
        match next with
        | .skip (below := hlt) (read := hread) (behind := hbeh) (inc := hinc) =>
          rw [assemble.first_hole_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hbeh, hinc]
          exact ih
        | .advance (below := hlt) (read := hread) (reaches := hbeh) (covers := hcov)
            (underMax := hmax) (inc := hinc) =>
          rw [assemble.first_hole_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hbeh, hcov, hmax, hinc]
          exact ih
    exact hloop (cur, i) out run

/-- What a run of `assemble::first_hole` answers. -/
inductive FirstHoleRun (rows : Slice assemble.Run) (len : Usize) (from_ max : U64) :
    (U64 × U64) → Prop
  | empty (ge : from_ ≥ max) :
      FirstHoleRun rows len from_ max (from_, from_)
  | scan {out : U64 × U64}
      (lt : ¬ (from_ ≥ max))
      (loop : FirstHoleLoopRun rows len max (from_, 0#usize) out) :
      FirstHoleRun rows len from_ max out

/-- `assemble::first_hole` answers `out` exactly when `FirstHoleRun` says so. -/
theorem first_hole_effect (rows : Slice assemble.Run) (len : Usize) (from_ max : U64)
    (out : U64 × U64) :
    assemble.first_hole rows len from_ max = ok out ↔
      FirstHoleRun rows len from_ max out := by
  unfold assemble.first_hole
  constructor
  · intro h
    by_cases hge : from_ ≥ max
    · simp only [hge, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .empty hge
    · simp only [hge, ↓reduceIte] at h
      exact .scan hge ((first_hole_loop_iff rows len max from_ 0#usize out).mp h)
  · intro run
    match run with
    | .empty (ge := hge) =>
      simp only [hge, ↓reduceIte]
    | .scan (lt := hlt) (loop := hloop) =>
      simp only [hlt, ↓reduceIte]
      exact (first_hole_loop_iff rows len max from_ 0#usize out).mpr hloop

end TcpEffect
