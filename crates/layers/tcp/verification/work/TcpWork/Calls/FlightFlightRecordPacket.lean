import TcpWork.Calls.FlightFlightAppendGroup
import FictionetLayerTcp.Groups.flight_Flight_record_packet
import FictionetLayerTcpCounted.flight_Flight_record_packet
import FictionetLayerTcpCounted.flight_PacketRun_pack

/-! # Work of `flight.Flight.record_packet`

The tail group grown in place, or a group appended (`append_group`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))

theorem flight.Flight.record_packet.work (self : flight.Flight E) (start «end» una packet_len : Std.U64) :
    Bounded (flight.Flight.record_packet i1 i2 self start «end» una packet_len)
      (5 + flight.Flight.initialize_capacity.cost + flight.PacketRun.pack.cost +
        flight.index.cost + 3 * self.len.val) := by
  unfold flight.Flight.record_packet
  bound_done

theorem flight.Flight.record_packet_len (self : flight.Flight E) (start «end» una packet_len : Std.U64)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.record_packet i1 i2 self start «end» una packet_len).run = ok (r, c)) :
    r.len.val ≤ self.len.val + 1 := by
  have appended := flight.Flight.append_group_len i1 i2
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.record_packet at h
  run_walk h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
