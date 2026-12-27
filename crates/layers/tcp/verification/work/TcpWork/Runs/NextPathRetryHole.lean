import TcpWork.Loops.OutputNextPathRetryHoleLoop
import TcpWork.Flight.FlightOversized

/-! # Rounds of `output.next_path_retry_hole_loop`, the flight's work given

`next_path_retry_hole_loop_rounds_le` with its premise met by
`flight.Flight.oversized.work`: a round's `Flight.oversized` walks the
flight's `len` groups. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.next_path_retry_hole_loop_rounds_le_flight {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (flights : flight.Flight E) (sacked : assemble.Runs E) (una edge mss : Std.U64)
    (cursor : Std.U64) (scanning : Bool) (found : Option (Std.U64 × Std.U64)) :
    Bounded (output.next_path_retry_hole_loop i1 i2 flights sacked una edge mss cursor scanning
        found)
      ((edge.val - cursor.val + 1) * (4 + (3 + (Nat.log2 flights.len.val + 1) * 5 +
        flights.len.val * 10) + seq.min64.cost + 2 * sacked.len.val)) :=
  output.next_path_retry_hole_loop_rounds_le i1 i2 flights sacked una edge mss _
    (fun cursor => flight.Flight.oversized.work i1 i2 flights cursor una mss) cursor scanning found

end fictionet_layer_tcp.Counted
