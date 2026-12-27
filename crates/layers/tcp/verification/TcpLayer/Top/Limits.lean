import FictionetLayerTcp
import Library
import TcpLayer.Effect.Flight.SmallestMss

/-! # The sizes TCP picks when the user gives none

The one place proofs read `memory::runs_for`, `flight::flight_runs_for`, and `RESETS`. And the mark of what waits is a mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- `flight_runs_for(b)` is `b / 17 + 2`: one sent packet's boundary per
smallest segment (16 octets) and two more. -/
theorem flight_runs_for_val (b : Usize) :
    ∃ f, fictionet_layer_tcp.flight.flight_runs_for b = ok f ∧ f.val = b.val / 17 + 2 := by
  unfold fictionet_layer_tcp.flight.flight_runs_for
  rw [TcpEffect.flight_smallest_mss_eq, bind_ok]
  have hc : (UScalar.cast UScalarTy.Usize 16#u64).val = 16 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  simp only [lift, bind_ok]
  obtain ⟨i2, h2, h2v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := UScalar.cast UScalarTy.Usize 16#u64) (y := 1#usize) (by scalar_tac))
  rw [h2, bind_ok]
  have hnz : i2.val ≠ 0 := by scalar_tac
  obtain ⟨i3, h3, h3v⟩ := Library.ok_of_spec (Usize.div_spec b hnz)
  rw [h3, bind_ok]
  have hle : i3.val + (2#usize : Usize).val ≤ Usize.max := by
    have : i2.val = 17 := by scalar_tac
    rw [this] at h3v
    have : b.val ≤ Usize.max := by scalar_tac
    simp only [h3v]
    have : b.val / 17 ≤ b.val := Nat.div_le_self _ _
    scalar_tac
  obtain ⟨i4, h4, h4v⟩ := Library.ok_of_spec (Usize.add_spec hle)
  refine ⟨i4, h4, ?_⟩
  have : i2.val = 17 := by scalar_tac
  rw [h4v, h3v, this]
  simp

end TcpTop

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
