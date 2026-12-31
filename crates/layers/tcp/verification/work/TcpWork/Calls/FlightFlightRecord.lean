import TcpWork.Calls.FlightFlightAppendGroup
import FictionetLayerTcp.Groups.flight_Flight_record
import FictionetLayerTcpCounted.flight_Flight_record

/-! # Work of `flight.Flight.record`

The tail group grown in place, or a group appended (`append_group`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))

theorem flight.Flight.record.work (self : flight.Flight E) (start «end» una sent_at : Std.U64) :
    Bounded (flight.Flight.record i1 i2 self start «end» una sent_at)
      (34 + flight.Flight.initialize_capacity.cost + 15 * self.len.val) := by
  unfold flight.Flight.record
  bound_done

theorem flight.Flight.record_len (self : flight.Flight E) (start «end» una sent_at : Std.U64)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.record i1 i2 self start «end» una sent_at).run = ok (r, c)) :
    r.len.val ≤ self.len.val + 1 := by
  have appended := flight.Flight.append_group_len i1 i2
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.record at h
  run_walk h
  all_goals run_leaf h

end

end fictionet_layer_tcp.Counted
