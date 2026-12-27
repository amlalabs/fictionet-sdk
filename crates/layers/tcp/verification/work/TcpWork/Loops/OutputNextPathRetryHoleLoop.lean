import TcpWork.Runs.FirstHole
import TcpWork.Runs.FlightOversizedAdvances
import FictionetLayerTcpCounted.output_next_path_retry_hole_loop

/-! # Rounds of `output.next_path_retry_hole_loop`

While it scans, each round asks the flight for the next oversized packet
from `cursor`, whose end lies past `cursor`
(`flight.Flight.oversized_advances`), and moves `cursor`
to that end; it scans on only while that end is below `edge`. So it runs at
most `edge - cursor + 1` rounds, each one `Flight.oversized` (its work `R`,
the flight's: a premise here) and one `Runs.first_hole` over the `SACKed`
runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _} (i1 : core.convert.AsRef E (Slice assemble.Run))
  (i2 : core.convert.AsMut E (Slice assemble.Run)) (flights : flight.Flight E)
  (sacked : assemble.Runs E) (una edge mss : Std.U64)

theorem output.next_path_retry_hole_loop_stopped (cursor : Std.U64)
    (found : Option (Std.U64 × Std.U64)) :
    Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss cursor false found)
      0 := by
  rw [output.next_path_retry_hole_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]
  bound_done

theorem output.next_path_retry_hole_loop_rounds_le (R : Nat)
    (oversizedWork : ∀ cursor, Bounded (flight.Flight.oversized i1 i2 flights cursor una mss) R)
    (cursor : Std.U64) (scanning : Bool) (found : Option (Std.U64 × Std.U64)) :
    Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss cursor scanning
        found)
      ((edge.val - cursor.val + 1) * (4 + R + seq.min64.cost + 2 * sacked.len.val)) := by
  generalize hk : edge.val - cursor.val = k
  induction k using Nat.strong_induction_on generalizing cursor scanning found with
  | _ k ih =>
  have advances := fun cursor => flight.Flight.oversized_advances i1 i2 flights cursor una mss
  have stop := output.next_path_retry_hole_loop_stopped i1 i2 flights sacked una edge mss
  have next : ∀ (c : Std.U64) f, cursor.val < c.val →
      Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss c
        (decide (c < edge)) f) (k * (4 + R + seq.min64.cost + 2 * sacked.len.val)) := by
    intro c f past
    by_cases below : c < edge
    · simp only [below, decide_true]
      exact (ih (edge.val - c.val) (by scalar_tac) c true f rfl).mono
        (Nat.mul_le_mul_right _ (by scalar_tac))
    · simp only [below, decide_false]
      exact (stop c f).mono (Nat.zero_le _)
  clear ih
  rw [Nat.add_mul, Nat.one_mul, output.next_path_retry_hole_loop]
  bound_done

end

end fictionet_layer_tcp.Counted
