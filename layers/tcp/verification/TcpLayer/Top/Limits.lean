import FictionetLayerTcp
import Library

/-! # The sizes TCP picks when the user gives none

The one place proofs read `memory::runs_for` and `RESETS`. And the mark of what waits is a mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

/-- A scoreboard has a run for each two segments of 536 octets of the send buffer, and one more. -/
theorem runs_for_val (send : Usize) : ∃ runs, memory.runs_for send = ok runs ∧ runs.val = send.val / 1072 + 1 := by
  obtain ⟨two, twoRun, twoVal⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 536#usize) (by scalar_tac))
  replace twoVal : two.val = 1072 := twoVal
  obtain ⟨some, someRun, someVal⟩ := Library.ok_of_spec (Usize.div_spec send (y := two) (by omega))
  replace someVal : some.val = send.val / two.val := someVal
  obtain ⟨runs, run, val⟩ := Library.ok_of_spec (Usize.add_spec (x := some) (y := 1#usize) (by scalar_tac))
  refine ⟨runs, ?_, ?_⟩
  · unfold memory.runs_for
    rw [twoRun, bind_ok, someRun, bind_ok, run]
  · rw [show runs.val = some.val + 1 from val, someVal, twoVal]

/-- A new network owes resets in more than no place. -/
theorem resets_some : RESETS.val ≠ 0 := by
  unfold RESETS
  decide

/-- The mark for a report or a reset that waits is not the empty mark. -/
theorem deferred_owed_some : DEFERRED_OWED ≠ 0#u8 := by
  unfold DEFERRED_OWED
  decide

end TcpLayerTop
