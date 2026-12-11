import TcpWork.Loops.FlightWritePartsLoop

/-! # Work of `flight.write_parts`

One round a part (`5` steps). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.write_parts.work (groups : Slice assemble.Run) (head capacity first : Std.Usize)
    (parts : Slice flight.PacketRun) (una : Std.U64) :
    Bounded (flight.write_parts groups head capacity first parts una) (1 + 5 * parts.length) := by
  unfold flight.write_parts
  bound_done

end fictionet_layer_tcp.Counted
