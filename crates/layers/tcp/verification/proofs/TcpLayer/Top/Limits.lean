import FictionetLayerTcp
import Library
import TcpLayer.Effect.Flight.SmallestMss
import TcpLayer.Effect.Flight.SmallestPathMss

/-! # The sizes TCP picks when the user gives none

The one place proofs read `memory::runs_for`, `flight::flight_runs_for`, `flight::first_flight_runs_for`, and `RESETS`. And the mark of what waits is a mark. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpTop

/-- `flight_runs_for(b)` is `2 * (b / 17 + 2)`: two runs for each packet longer than the
smallest segment (16 octets) that the buffer holds, and for two more. -/
theorem flight_runs_for_val (b : Usize) :
    ∃ f, fictionet_layer_tcp.flight.flight_runs_for b = ok f ∧ f.val = 2 * (b.val / 17 + 2) := by
  unfold fictionet_layer_tcp.flight.flight_runs_for
  rw [TcpEffect.flight_smallest_mss_eq, bind_ok]
  have hc : (UScalar.cast UScalarTy.Usize 16#u64).val = 16 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  simp only [lift, bind_ok]
  obtain ⟨segment, h2, h2v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := UScalar.cast UScalarTy.Usize 16#u64) (y := 1#usize) (by scalar_tac))
  replace h2v : segment.val = 17 := by scalar_tac
  rw [h2, bind_ok]
  obtain ⟨packets, h3, h3v⟩ := Library.ok_of_spec (Usize.div_spec b (y := segment) (by omega))
  replace h3v : packets.val = b.val / 17 := by rw [h3v, h2v]
  rw [h3, bind_ok]
  obtain ⟨places, h4, h4v⟩ := Library.ok_of_spec
    (Usize.add_spec (x := packets) (y := 2#usize) (by scalar_tac))
  replace h4v : places.val = b.val / 17 + 2 := by rw [h4v, h3v]; rfl
  rw [h4, bind_ok]
  obtain ⟨runs, h5, h5v⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := 2#usize) (y := places) (by scalar_tac))
  exact ⟨runs, h5, by rw [h5v, h4v]; rfl⟩

/-- `first_flight_runs_for(b)` is `2 * (b / 501 + 7)`: two runs for each packet longer than any path asks to have cut
that the buffer holds, for two more, and for the five that one segment may add; or `flight_runs_for(b)`, where that is
less. -/
theorem first_flight_runs_for_val (b : Usize) : ∃ f, fictionet_layer_tcp.flight.first_flight_runs_for b = ok f ∧
    f.val = min (2 * (b.val / 501 + 7)) (2 * (b.val / 17 + 2)) := by
  obtain ⟨most, mostRun, mostIs⟩ := flight_runs_for_val b
  have cast : (UScalar.cast UScalarTy.Usize 500#u64).val = 500 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  obtain ⟨long, longRun, longIs⟩ := Library.add_ok (UScalar.cast UScalarTy.Usize 500#u64) 1#usize (by scalar_tac)
  replace longIs : long.val = 501 := by scalar_tac
  obtain ⟨packets, packetsRun, packetsIs⟩ := Library.ok_of_spec (Usize.div_spec b (y := long) (by omega))
  obtain ⟨held, heldRun, heldIs⟩ := Library.add_ok packets 2#usize (by scalar_tac)
  obtain ⟨places, placesRun, placesIs⟩ := Library.add_ok held flight.MOST_ADDED (by unfold flight.MOST_ADDED; scalar_tac)
  obtain ⟨first, firstRun, firstIs⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := places) (by
    unfold flight.MOST_ADDED at placesIs; scalar_tac))
  replace firstIs : first.val = 2 * (b.val / 501 + 7) := by
    rw [firstIs, placesIs, heldIs, packetsIs, longIs]; unfold flight.MOST_ADDED; rfl
  simp only [flight.first_flight_runs_for, TcpEffect.flight_smallest_path_mss_eq, lift, longRun, packetsRun, heldRun, placesRun,
    firstRun, mostRun, bind_ok]
  split
  · exact ⟨first, rfl, by scalar_tac⟩
  · exact ⟨most, rfl, by scalar_tac⟩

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

/-- The mark for a report or a reset that waits is not the empty mark. -/
theorem deferred_owed_some : DEFERRED_OWED ≠ 0#u8 := by
  unfold DEFERRED_OWED
  decide

end TcpLayerTop
