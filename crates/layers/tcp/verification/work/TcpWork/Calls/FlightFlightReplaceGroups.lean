import TcpWork.Calls.FlightCountNonEmpty
import TcpWork.Calls.FlightWriteParts
import TcpWork.Calls.FlightShiftGroups
import TcpWork.Calls.FlightLen
import TcpWork.Calls.FlightFlightDropSmall
import FictionetLayerTcpCounted.flight_Flight_replace_groups

/-! # Work of `flight.Flight.replace_groups`

The parts counted, small groups dropped when the table has no room for them
(`drop_small`), the groups after the replaced ones shifted (`5` steps a group)
and the parts written (`5` steps a part); the table grows by at most the parts
written. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.replace_groups.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after1 : Std.Usize) (parts : Slice flight.PacketRun) :
    Bounded (flight.Flight.replace_groups i1 i2 self first after1 parts)
      (17 + flight.Flight.clear_groups.cost + flight.Flight.cancel_retry.cost +
        11 * self.len.val + 6 * parts.length) := by
  have dropped := @flight.Flight.drop_small_len E i1 i2
  unfold flight.Flight.replace_groups
  bound_done_split

theorem flight.Flight.replace_groups_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (first after1 : Std.Usize) (parts : Slice flight.PacketRun)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.replace_groups i1 i2 self first after1 parts).run = ok (r, c)) :
    r.len.val ≤ self.len.val + parts.length := by
  have counted := flight.count_non_empty_le
  have cleared := @flight.Flight.clear_groups_len E
  have cancelled := @flight.Flight.cancel_retry_len E
  have dropped := @flight.Flight.drop_small_len E i1 i2
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.replace_groups at h
  run_walk_split h
  all_goals run_leaf h

end fictionet_layer_tcp.Counted
