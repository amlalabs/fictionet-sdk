module

public import FictionetLayerTcp.Groups.assemble_lost_edge_loop
public import CoreProofs.Lemmas.Loop.While
import CoreProofs.Lemmas.Loop.Admissible
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_lost_edge
import all FictionetLayerTcp.Groups.assemble_lost_edge_loop

@[expose] public section

/-! # `assemble::lost_edge`, the one place proofs read it

`lost_edge` walks `rows[0..len]` backwards from `len` accumulating SACKed bytes
and (for runs at or above `dropped`) SACKed run count, returning the first
`run.start` where either `above_runs ≥ 3` or `mss > 0 ∧ above_bytes > 2 * mss`,
or `0` when no run reaches the threshold.

`lost_edge_effect` states a run as `LostEdgeRun` (via `Loop.LoopWhile`). This
is the only file that unfolds `assemble.lost_edge` or names
`assemble.lost_edge_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The updated count of runs at or above `dropped` after examining `run`. -/
inductive LostEdgeCount (dropped aboveRuns : U64) (run : assemble.Run) : U64 → Prop
  | counted {aboveRuns1 : U64}
      (atOrAbove : run.start ≥ dropped)
      (inc : aboveRuns + 1#u64 = ok aboveRuns1) :
      LostEdgeCount dropped aboveRuns run aboveRuns1
  | skipped (below : ¬ (run.start ≥ dropped)) :
      LostEdgeCount dropped aboveRuns run aboveRuns

/-- One continuing backward step of `assemble::lost_edge`. -/
inductive LostEdgeStep (rows : Slice assemble.Run) (mss dropped : U64) :
    (U64 × U64 × Usize) → (U64 × U64 × Usize) → Prop
  | mk {ab ar ab1 ar1 span twoMss : U64} {i i1 : Usize} {run : assemble.Run}
      (pos : i > 0#usize)
      (dec : i - 1#usize = ok i1)
      (read : Slice.index_usize rows i1 = ok run)
      (width : run.end - run.start = ok span)
      (addBytes : ab + span = ok ab1)
      (countRuns : LostEdgeCount dropped ar run ar1)
      (underRuns : ¬ (ar1 ≥ 3#u64))
      (dblMss : 2#u64 * mss = ok twoMss)
      (underBytes : ¬ ((mss > 0#u64) ∧ (ab1 > twoMss))) :
      LostEdgeStep rows mss dropped (ab, ar, i) (ab1, ar1, i1)

/-- Termination of `assemble::lost_edge`: reached zero, or hit the run or byte threshold. -/
inductive LostEdgeDone (rows : Slice assemble.Run) (mss dropped : U64) :
    (U64 × U64 × Usize) → U64 → Prop
  | none {ab ar : U64} {i : Usize}
      (atZero : ¬ (i > 0#usize)) :
      LostEdgeDone rows mss dropped (ab, ar, i) 0#u64
  | byRuns {ab ar ab1 ar1 span : U64} {i i1 : Usize} {run : assemble.Run}
      (pos : i > 0#usize)
      (dec : i - 1#usize = ok i1)
      (read : Slice.index_usize rows i1 = ok run)
      (width : run.end - run.start = ok span)
      (addBytes : ab + span = ok ab1)
      (countRuns : LostEdgeCount dropped ar run ar1)
      (hitRuns : ar1 ≥ 3#u64) :
      LostEdgeDone rows mss dropped (ab, ar, i) run.start
  | byBytes {ab ar ab1 ar1 span twoMss : U64} {i i1 : Usize} {run : assemble.Run}
      (pos : i > 0#usize)
      (dec : i - 1#usize = ok i1)
      (read : Slice.index_usize rows i1 = ok run)
      (width : run.end - run.start = ok span)
      (addBytes : ab + span = ok ab1)
      (countRuns : LostEdgeCount dropped ar run ar1)
      (underRuns : ¬ (ar1 ≥ 3#u64))
      (dblMss : 2#u64 * mss = ok twoMss)
      (hitBytes : (mss > 0#u64) ∧ (ab1 > twoMss)) :
      LostEdgeDone rows mss dropped (ab, ar, i) run.start

/-- A run of `assemble::lost_edge`'s backward scan from `(ab, ar, i)` to `out`. -/
abbrev LostEdgeLoopRun (rows : Slice assemble.Run) (mss dropped : U64)
    (state : U64 × U64 × Usize) (out : U64) : Prop :=
  Loop.LoopWhile (LostEdgeStep rows mss dropped) (LostEdgeDone rows mss dropped) state out

/-- What a run of `assemble::lost_edge` answers. -/
abbrev LostEdgeRun (rows : Slice assemble.Run) (len : Usize) (mss dropped out : U64) : Prop :=
  LostEdgeLoopRun rows mss dropped (0#u64, 0#u64, len) out

private theorem lost_edge_count_eval {dropped ar ar1 : U64} {run : assemble.Run}
    (h : LostEdgeCount dropped ar run ar1) :
    (if run.start ≥ dropped then ar + 1#u64 else ok ar) = ok ar1 := by
  match h with
  | .counted (atOrAbove := hge) (inc := hinc) =>
    simp only [hge, ↓reduceIte]
    exact hinc
  | .skipped (below := hlt) =>
    simp only [hlt, ↓reduceIte]

private theorem lost_edge_loop_iff (rows : Slice assemble.Run) (mss dropped : U64)
    (ab ar : U64) (i : Usize) (out : U64) :
    assemble.lost_edge_loop rows mss dropped ab ar i = ok out ↔
      LostEdgeLoopRun rows mss dropped (ab, ar, i) out := by
  constructor
  · revert ab ar i out
    apply assemble.lost_edge_loop.fixpoint_induct rows mss dropped
      (motive := fun f => ∀ ab ar i out, f ab ar i = ok out →
        LostEdgeLoopRun rows mss dropped (ab, ar, i) out)
    · exact Loop.answers_admissible3
        (fun ab ar i out => LostEdgeLoopRun rows mss dropped (ab, ar, i) out)
    · intro f ih ab ar i out h
      dsimp only at h
      by_cases hpos : i > 0#usize
      · simp only [hpos, ↓reduceIte] at h
        obtain ⟨i1, hdec, h1⟩ := Library.bind_ok_inv h
        obtain ⟨run, hread, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨span, hwidth, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨ab1, hab1, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨ar1, har1, h5⟩ := Library.bind_ok_inv h4
        have hcount : LostEdgeCount dropped ar run ar1 := by
          by_cases hge : run.start ≥ dropped
          · simp only [hge, ↓reduceIte] at har1
            exact .counted hge har1
          · simp only [hge, ↓reduceIte] at har1
            cases Library.ok_inj har1
            exact .skipped hge
        by_cases hruns : ar1 ≥ 3#u64
        · simp only [hruns, ↓reduceIte] at h5
          cases Library.ok_inj h5
          exact .done (.byRuns hpos hdec hread hwidth hab1 hcount hruns)
        · simp only [hruns, ↓reduceIte] at h5
          obtain ⟨twoMss, htwo, h6⟩ := Library.bind_ok_inv h5
          by_cases hbytes : (mss > 0#u64) ∧ (ab1 > twoMss)
          · have hbool : (decide (mss > 0#u64) && decide (ab1 > twoMss)) = true := by
              simp [hbytes.1, hbytes.2]
            simp only [hbool, ↓reduceIte] at h6
            cases Library.ok_inj h6
            exact .done (.byBytes hpos hdec hread hwidth hab1 hcount hruns htwo hbytes)
          · have hbool : (decide (mss > 0#u64) && decide (ab1 > twoMss)) = false :=
              Bool.and_eq_false_iff.mpr (by
                by_cases hm : mss > 0#u64
                · right; exact decide_eq_false fun ha => hbytes ⟨hm, ha⟩
                · left; exact decide_eq_false hm)
            simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h6
            exact .step (.mk hpos hdec hread hwidth hab1 hcount hruns htwo hbytes)
              (ih ab1 ar1 i1 out h6)
      · simp only [hpos, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .done (.none hpos)
  · intro run
    have hloop : ∀ (p : U64 × U64 × Usize) (out : U64),
        LostEdgeLoopRun rows mss dropped p out →
        let (ab, ar, i) := p
        assemble.lost_edge_loop rows mss dropped ab ar i = ok out := by
      intro p out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .none (atZero := h0) =>
          dsimp only
          rw [assemble.lost_edge_loop]
          simp only [h0, ↓reduceIte]
        | .byRuns (pos := hpos) (dec := hdec) (read := hread) (width := hwidth)
            (addBytes := hab1) (countRuns := hcount) (hitRuns := hruns) =>
          dsimp only
          rw [assemble.lost_edge_loop]
          simp only [hpos, ↓reduceIte, hdec, bind_ok, hread, hwidth, hab1,
            lost_edge_count_eval hcount, hruns]
        | .byBytes (ab1 := ab1) (twoMss := twoMss) (pos := hpos) (dec := hdec) (read := hread)
            (width := hwidth) (addBytes := hab1) (countRuns := hcount) (underRuns := hruns)
            (dblMss := htwo) (hitBytes := hbytes) =>
          have hbool : (decide (mss > 0#u64) && decide (ab1 > twoMss)) = true := by
            simp [hbytes.1, hbytes.2]
          dsimp only
          rw [assemble.lost_edge_loop]
          simp only [hpos, ↓reduceIte, hdec, bind_ok, hread, hwidth, hab1,
            lost_edge_count_eval hcount, hruns, htwo, hbool]
      | step next _ ih =>
        match next with
        | .mk (ab1 := ab1) (twoMss := twoMss) (pos := hpos) (dec := hdec) (read := hread)
            (width := hwidth) (addBytes := hab1) (countRuns := hcount) (underRuns := hruns)
            (dblMss := htwo) (underBytes := hbytes) =>
          have hbool : (decide (mss > 0#u64) && decide (ab1 > twoMss)) = false :=
            Bool.and_eq_false_iff.mpr (by
              by_cases hm : mss > 0#u64
              · right; exact decide_eq_false fun ha => hbytes ⟨hm, ha⟩
              · left; exact decide_eq_false hm)
          dsimp only
          rw [assemble.lost_edge_loop]
          simp only [hpos, ↓reduceIte, hdec, bind_ok, hread, hwidth, hab1,
            lost_edge_count_eval hcount, hruns, htwo, hbool, Bool.false_eq_true]
          exact ih
    exact hloop (ab, ar, i) out run

/-- `assemble::lost_edge` answers `out` exactly when `LostEdgeRun` says so. -/
theorem lost_edge_effect (rows : Slice assemble.Run) (len : Usize) (mss dropped out : U64) :
    assemble.lost_edge rows len mss dropped = ok out ↔
      LostEdgeRun rows len mss dropped out := by
  unfold assemble.lost_edge
  exact lost_edge_loop_iff rows mss dropped 0#u64 0#u64 len out

end TcpEffect
