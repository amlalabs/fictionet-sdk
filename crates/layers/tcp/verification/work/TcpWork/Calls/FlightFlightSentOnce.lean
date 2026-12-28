import TcpWork.Flight.FlightOversized
import TcpWork.Loops.FlightFlightWentOnceLoop
import FictionetLayerTcpCounted.flight_Flight_sent_once

/-! # Work of `flight.Flight.sent_once`

`first_after` finds the group of SND.UNA, and `went_once` walks the groups
from there. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.went_once.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (offset : Std.Usize) («at» «end» : Std.U64) :
    Bounded (flight.Flight.went_once i1 i2 self offset «at» «end»)
      (2 + (self.len.val - offset.val) * 10) := by
  unfold flight.Flight.went_once
  bound_done

theorem flight.Flight.sent_once.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una ack fin_at : Std.U64) :
    Bounded (flight.Flight.sent_once i1 i2 self una ack fin_at) (30 + 15 * self.len.val) := by
  have rounds := Nat.log2_le_self self.len.val
  unfold flight.Flight.sent_once
  bound_done

end fictionet_layer_tcp.Counted
