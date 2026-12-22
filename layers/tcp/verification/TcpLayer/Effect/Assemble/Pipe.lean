module

public import FictionetLayerTcp.Groups.assemble_hole_pipe
public import CoreProofs.Lemmas.Loop.For
import Library
public import FictionetLayerTcp.Groups.assemble_Runs_pipe
public import FictionetLayerTcp.Groups.assemble_pipe_loop
import all FictionetLayerTcp.Groups.assemble_pipe_loop

@[expose] public section

/-! # `assemble::pipe`, the one place proofs read it

`pipe` folds `hole_pipe` over the unsacked gaps between `una` and each run in
`rows[0..len]`, then adds `hole_pipe` for the trailing gap up to `max`.

`pipe_effect` states a run as `PipeRun`, with its scan loop stated as
`PipeLoopRun` (`Loop.LoopFold`). This is the only file that unfolds
`assemble.pipe` or names `assemble.pipe_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- One fold step of `assemble::pipe` over run `i`. -/
inductive PipeStep (rows : Slice assemble.Run) (edge rxt : U64)
    (i : Usize) (acc : U64 × U64) : (U64 × U64) → Prop
  | mk {run : assemble.Run} {hole pipe1 : U64}
      (read : Slice.index_usize rows i = ok run)
      (holeBytes : assemble.hole_pipe acc.2 run.start edge rxt = ok hole)
      (add : acc.1 + hole = ok pipe1) :
      PipeStep rows edge rxt i acc (pipe1, run.end)

/-- A run of `assemble::pipe`'s fold loop over `rows[i..len]`. -/
abbrev PipeLoopRun (rows : Slice assemble.Run) (len : Usize) (edge rxt : U64)
    (i : Usize) (acc out : U64 × U64) : Prop :=
  Loop.LoopFold len (PipeStep rows edge rxt) i acc out

private theorem pipe_loop_iff (rows : Slice assemble.Run) (len : Usize) (edge rxt : U64)
    (i : Usize) (acc out : U64 × U64) :
    assemble.pipe_loop rows len edge rxt acc.1 acc.2 i = ok out ↔
      PipeLoopRun rows len edge rxt i acc out := by
  refine Loop.loopFold_iff (fun a idx => assemble.pipe_loop rows len edge rxt a.1 a.2 idx) len
    (PipeStep rows edge rxt) ?_ ?_ i acc out
  · intro a idx r hge
    rcases a with ⟨pipeAcc, from_⟩
    dsimp only
    have hnot : ¬ (idx < len) := fun h => hge (by scalar_tac)
    conv_lhs => rw [assemble.pipe_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro a idx idx1 r hlt hinc
    rcases a with ⟨pipeAcc, from_⟩
    dsimp only
    have hlt' : idx < len := by scalar_tac
    conv_lhs => rw [assemble.pipe_loop]
    simp only [hlt', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨run, hread, h1⟩ := Library.bind_ok_inv h
      obtain ⟨hole, hhole, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨pipe1, hadd, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨idx1', hinc', hrest⟩ := Library.bind_ok_inv h3
      rw [hinc] at hinc'
      cases Library.ok_inj hinc'
      exact ⟨(pipe1, run.end), .mk hread hhole hadd, hrest⟩
    · rintro ⟨acc1, hstep, hrest⟩
      match hstep with
      | .mk (read := hread) (holeBytes := hhole) (add := hadd) =>
        rw [hread, bind_ok, hhole, bind_ok, hadd, bind_ok, hinc, bind_ok]
        exact hrest

/-- What a run of `assemble::pipe` answers. -/
inductive PipeRun (rows : Slice assemble.Run) (len : Usize) (una max edge rxt : U64) :
    U64 → Prop
  | mk {pipeAcc fromEnd tail out : U64}
      (loop : PipeLoopRun rows len edge rxt 0#usize (0#u64, una) (pipeAcc, fromEnd))
      (tailBytes : assemble.hole_pipe fromEnd max edge rxt = ok tail)
      (add : pipeAcc + tail = ok out) :
      PipeRun rows len una max edge rxt out

/-- `assemble::pipe` answers `out` exactly when `PipeRun` says so. -/
theorem pipe_effect (rows : Slice assemble.Run) (len : Usize) (una max edge rxt out : U64) :
    assemble.pipe rows len una max edge rxt = ok out ↔
      PipeRun rows len una max edge rxt out := by
  unfold assemble.pipe
  constructor
  · intro h
    obtain ⟨⟨pipeAcc, fromEnd⟩, hloop, h1⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h1
    obtain ⟨tail, htail, hadd⟩ := Library.bind_ok_inv h1
    exact .mk ((pipe_loop_iff rows len edge rxt 0#usize (0#u64, una) (pipeAcc, fromEnd)).mp hloop)
      htail hadd
  · intro run
    match run with
    | .mk (loop := hloop) (tailBytes := htail) (add := hadd) =>
      rw [(pipe_loop_iff rows len edge rxt 0#usize (0#u64, una) _).mpr hloop, bind_ok]
      simp only [uncurry_apply_pair]
      rw [htail, bind_ok, hadd]

end TcpEffect
