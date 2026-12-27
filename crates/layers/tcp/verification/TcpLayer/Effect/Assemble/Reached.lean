module

public import FictionetLayerTcp.Groups.assemble_reached_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_reached
import all FictionetLayerTcp.Groups.assemble_reached_loop

@[expose] public section

/-! # `assemble::reached`, the one place proofs read it

`reached` walks `rows[0..len]` from `0` while each run starts at or before the
contiguous frontier `cur`, advancing `cur` to `max(cur, run.end)`, and then
removes the `gone` absorbed runs from the front of the table.

`reached_effect` states a run as `ReachedRun`, with its scan loop stated as
`ReachedLoopRun` (`Loop.LoopWhile`). This is the only file that unfolds
`assemble.reached` or names `assemble.reached_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One absorption round of `assemble::reached`'s scan loop. -/
inductive ReachedStep (rows : Slice assemble.Run) (len : Usize) :
    (U64 × Usize) → (U64 × Usize) → Prop
  | mk {cur : U64} {gone gone1 : Usize} {run : assemble.Run}
      (below : gone < len)
      (read : Slice.index_usize rows gone = ok run)
      (contiguous : ¬ (run.start > cur))
      (inc : gone + 1#usize = ok gone1) :
      ReachedStep rows len (cur, gone) (if run.end > cur then run.end else cur, gone1)

/-- Termination of `assemble::reached`'s scan loop: past `len` or at a gap. -/
inductive ReachedDone (rows : Slice assemble.Run) (len : Usize) :
    (U64 × Usize) → (U64 × Usize) → Prop
  | past {cur : U64} {gone : Usize}
      (atEnd : ¬ (gone < len)) :
      ReachedDone rows len (cur, gone) (cur, gone)
  | gap {cur : U64} {gone : Usize} {run : assemble.Run}
      (below : gone < len)
      (read : Slice.index_usize rows gone = ok run)
      (ahead : run.start > cur) :
      ReachedDone rows len (cur, gone) (cur, gone)

/-- A run of `assemble::reached`'s scan loop from `(cur, gone)` to `out`. -/
abbrev ReachedLoopRun (rows : Slice assemble.Run) (len : Usize)
    (state out : U64 × Usize) : Prop :=
  Loop.LoopWhile (ReachedStep rows len) (ReachedDone rows len) state out

private theorem reached_loop_iff (rows : Slice assemble.Run) (len : Usize)
    (cur : U64) (gone : Usize) (out : U64 × Usize) :
    assemble.reached_loop rows len cur gone = ok out ↔
      ReachedLoopRun rows len (cur, gone) out := by
  constructor
  · revert cur gone out
    apply assemble.reached_loop.fixpoint_induct rows len
      (motive := fun f => ∀ cur gone out, f cur gone = ok out →
        ReachedLoopRun rows len (cur, gone) out)
    · exact Loop.answers_admissible2 (fun cur gone out => ReachedLoopRun rows len (cur, gone) out)
    · intro f ih cur gone out h
      dsimp only at h
      by_cases hlt : gone < len
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨run, hread, h1⟩ := Library.bind_ok_inv h
        by_cases hgap : run.start > cur
        · simp only [hgap, ↓reduceIte] at h1
          cases Library.ok_inj h1
          exact .done (.gap hlt hread hgap)
        · simp only [hgap, ↓reduceIte] at h1
          have hcur1 : (if run.end > cur then ok run.end else ok cur) =
              ok (if run.end > cur then run.end else cur) := by
            split <;> rfl
          rw [hcur1, bind_ok] at h1
          obtain ⟨gone1, hinc, hrest⟩ := Library.bind_ok_inv h1
          exact .step (.mk hlt hread hgap hinc) (ih _ gone1 out hrest)
      · simp only [hlt, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.past hlt)
  · intro run
    have hloop : ∀ (p out : U64 × Usize),
        ReachedLoopRun rows len p out →
        assemble.reached_loop rows len p.1 p.2 = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .past (atEnd := hge) =>
          rw [assemble.reached_loop]
          simp only [hge, ↓reduceIte]
        | .gap (below := hlt) (read := hread) (ahead := hgap) =>
          rw [assemble.reached_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hgap]
      | step next _ ih =>
        match next with
        | .mk (cur := cur) (run := run) (below := hlt) (read := hread) (contiguous := hcont)
            (inc := hinc) =>
          rw [assemble.reached_loop]
          simp only [hlt, ↓reduceIte, hread, bind_ok, hcont]
          have hcur1 : (if run.end > cur then ok run.end else ok cur) =
              ok (if run.end > cur then run.end else cur) := by
            split <;> rfl
          rw [hcur1, bind_ok, hinc, bind_ok]
          exact ih
    exact hloop (cur, gone) out run

/-- What a run of `assemble::reached` answers. -/
inductive ReachedRun (rows : Slice assemble.Run) (len : Usize) (next : U64) :
    ((U64 × Usize) × Slice assemble.Run) → Prop
  | mk {cur : U64} {gone left : Usize} {rows1 : Slice assemble.Run}
      (loop : ReachedLoopRun rows len (next, 0#usize) (cur, gone))
      (removed : assemble.remove rows len 0#usize gone = ok (left, rows1)) :
      ReachedRun rows len next ((cur, left), rows1)

/-- `assemble::reached` answers `out` exactly when `ReachedRun` says so. -/
theorem reached_effect (rows : Slice assemble.Run) (len : Usize) (next : U64)
    (out : (U64 × Usize) × Slice assemble.Run) :
    assemble.reached rows len next = ok out ↔ ReachedRun rows len next out := by
  unfold assemble.reached
  constructor
  · intro h
    obtain ⟨⟨cur, gone⟩, hloop, h1⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h1
    obtain ⟨⟨left, rows1⟩, hrem, hok⟩ := Library.bind_ok_inv h1
    simp only [uncurry_apply_pair] at hok
    cases Library.ok_inj hok
    exact .mk ((reached_loop_iff rows len next 0#usize (cur, gone)).mp hloop) hrem
  · intro run
    match run with
    | .mk (loop := hloop) (removed := hrem) =>
      rw [(reached_loop_iff rows len next 0#usize _).mpr hloop, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hrem, bind_ok]
      simp only [uncurry_apply_pair]

end TcpEffect
