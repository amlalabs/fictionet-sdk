import TcpWork.Runs.NextPathRetryHoleUna
import TcpWork.Flight.FlightOversized

/-! # Work of `output.next_path_retry_hole`

The cursor read, then the walk from it: at most `edge - una + 1` rounds
(`next_path_retry_hole_loop_rounds_le_una`), each a `Flight.oversized` over
the flight's `len` groups and a `Runs.first_hole` over the SACKed runs. The
bound takes any `top` at or above `edge` (SND.MAX for the planner). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.next_path_retry_hole.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run))
    (i2 : core.convert.AsMut E (Slice assemble.Run)) (flights : flight.Flight E)
    (sacked : assemble.Runs E) (una edge mss : Std.U64) (top : Nat) (h : edge.val ≤ top) :
    Bounded (output.next_path_retry_hole i1 i2 flights sacked una edge mss)
      (2 + (top - una.val + 1) * (13 + 15 * flights.len.val + 2 * sacked.len.val)) := by
  have loop := output.next_path_retry_hole_loop_rounds_le_una i1 i2 flights sacked una edge mss _
    (fun c => flight.Flight.oversized.work i1 i2 flights c una mss)
  have rounds : (edge.val - una.val + 1) * (4 + (3 + (Nat.log2 flights.len.val + 1) * 5 +
      flights.len.val * 10) + seq.min64.cost + 2 * sacked.len.val) ≤
      (top - una.val + 1) * (13 + 15 * flights.len.val + 2 * sacked.len.val) := by
    have hl := Nat.log2_le_self flights.len.val
    refine Nat.mul_le_mul ?_ ?_
    · omega
    · cost_norm
      omega
  unfold output.next_path_retry_hole
  refine Bounded.mono (K := 1 + (flight.Flight.impl.retry_at.cost + (edge.val - una.val + 1) *
    (4 + (3 + (Nat.log2 flights.len.val + 1) * 5 + flights.len.val * 10) + seq.min64.cost +
      2 * sacked.len.val))) ?_ ?_
  · exact Bounded.bind_tick (Bounded.bind (flight.Flight.impl.retry_at.bounded flights)
      fun cursor => loop cursor true none)
  · have hc : flight.Flight.impl.retry_at.cost = 1 := rfl
    omega

end fictionet_layer_tcp.Counted
