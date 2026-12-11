import TcpWork.Keeps.FlightFlightDiscardAckedGroupsLoop
import TcpWork.Keeps.FlightFlightClearGroups

/-! # `flight.Flight.discard_acked_groups` keeps at most the groups it had -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.discard_acked_groups.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) (out : flight.Flight E) (c : Nat)
    (h : (flight.Flight.discard_acked_groups i1 i2 self una).run = ok (out, c)) :
    FlightGrows self out 0 := by
  unfold flight.Flight.discard_acked_groups at h
  explore_keep h

end fictionet_layer_tcp.Counted
