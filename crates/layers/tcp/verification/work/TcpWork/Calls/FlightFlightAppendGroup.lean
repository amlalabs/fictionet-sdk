import TcpWork.Calls.FlightFlightDiscardAckedGroups
import TcpWork.Calls.FlightFlightDropSmall
import FictionetLayerTcp.Groups.flight_Flight_append_group
import FictionetLayerTcpCounted.flight_Flight_append_group

/-! # Work of `flight.Flight.append_group`

The acknowledged groups dropped (`discard_acked_groups`), small ones of a
full table (`drop_small`, twice at most), then one group written: the table grows by at most
one group. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))

theorem flight.Flight.append_group.work (self : flight.Flight E) (packet : flight.PacketRun)
    (una : Std.U64) :
    Bounded (flight.Flight.append_group i1 i2 self packet una)
      (33 + flight.Flight.initialize_capacity.cost + 15 * self.len.val) := by
  have initialized := @flight.Flight.initialize_capacity_len E i1 i2
  have discarded := @flight.Flight.discard_acked_groups_len E i1 i2
  have dropped := @flight.Flight.drop_small_len E i1 i2
  unfold flight.Flight.append_group
  bound_done_split

theorem flight.Flight.append_group_len (self : flight.Flight E) (packet : flight.PacketRun)
    (una : Std.U64)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.append_group i1 i2 self packet una).run = ok (r, c)) :
    r.len.val ≤ self.len.val + 1 := by
  have initialized := @flight.Flight.initialize_capacity_len E i1 i2
  have discarded := @flight.Flight.discard_acked_groups_len E i1 i2
  have dropped := @flight.Flight.drop_small_len E i1 i2
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.append_group at h
  run_walk_split h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
