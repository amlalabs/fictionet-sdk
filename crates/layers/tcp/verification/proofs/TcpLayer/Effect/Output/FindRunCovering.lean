import FictionetLayerTcp
import Library
import TcpLayer.Effect.Output.FindRunCoveringLoop

/-! # `find_run_covering`, the one place proofs read it

The index of the run covering `pos` among the first `len` runs, found by
halving (`Halving`): the run at `lo` is the answer when `lo` is below `len` and
the run starts at or before `pos` (`found`); else the answer is `len`
(`missing`, `outside`).

`find_run_covering_effect` states a run as `FindRunCoveringRun`. It is the only
proof that unfolds `output.find_run_covering`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

open Library (bind_ok_inv ok_inj)

/-- What `find_run_covering` answered. -/
inductive FindRunCoveringRun (rows : Slice assemble.Run) (len : Usize) (pos : U64) : Usize → Prop
  /-- The search stops at `lo`, a run that starts at or before `pos`. -/
  | found {lo : Usize} {run : assemble.Run}
      (search : Halving rows pos 0#usize len lo)
      (below : lo < len)
      (index : Slice.index_usize rows lo = ok run)
      (startsBefore : run.start ≤ pos) :
      FindRunCoveringRun rows len pos lo
  /-- The search stops at `lo`, a run that starts past `pos`. -/
  | outside {lo : Usize} {run : assemble.Run}
      (search : Halving rows pos 0#usize len lo)
      (below : lo < len)
      (index : Slice.index_usize rows lo = ok run)
      (startsPast : ¬ run.start ≤ pos) :
      FindRunCoveringRun rows len pos len
  /-- The search stops at or past `len`. -/
  | missing {lo : Usize}
      (search : Halving rows pos 0#usize len lo)
      (atOrPast : ¬ lo < len) :
      FindRunCoveringRun rows len pos len

/-- `find_run_covering`, stated once. -/
theorem find_run_covering_effect (rows : Slice assemble.Run) (len : Usize) (pos : U64)
    (r : Usize) :
    output.find_run_covering rows len pos = ok r ↔ FindRunCoveringRun rows len pos r := by
  constructor
  · intro h
    unfold output.find_run_covering at h
    obtain ⟨lo, search, h⟩ := bind_ok_inv h
    have search := (find_run_covering_loop_effect rows pos _ _ lo).mp search
    split at h
    · rename_i below
      obtain ⟨run, index, h⟩ := bind_ok_inv h
      split at h
      · rename_i startsBefore
        cases ok_inj h
        exact .found search below index startsBefore
      · rename_i startsPast
        cases ok_inj h
        exact .outside search below index startsPast
    · rename_i atOrPast
      cases ok_inj h
      exact .missing search atOrPast
  · intro run
    unfold output.find_run_covering
    match run with
    | .found (search := search) (below := below) (index := index) (startsBefore := startsBefore) .. =>
      simp only [(find_run_covering_loop_effect rows pos _ _ _).mpr search, bind_ok, below,
        ↓reduceIte, index, startsBefore]
    | .outside (search := search) (below := below) (index := index) (startsPast := startsPast) .. =>
      simp only [(find_run_covering_loop_effect rows pos _ _ _).mpr search, bind_ok, below,
        ↓reduceIte, index, startsPast]
    | .missing (search := search) (atOrPast := atOrPast) .. =>
      simp only [(find_run_covering_loop_effect rows pos _ _ _).mpr search, bind_ok, atOrPast,
        ↓reduceIte]

end TcpEffect
