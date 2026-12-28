import FictionetLayerTcpCounted.flight_Flight_initialize_capacity
import FictionetLayerTcpCounted.flight_Flight_clear_groups
import FictionetLayerTcpCounted.flight_Flight_cancel_retry
import TcpWork.RunSplit
import FictionetLayerTcpCounted.flight_Flight_record_fin

/-! # The group count of the flight's fixed-work calls

`initialize_capacity`, `cancel_retry` and `record_fin` keep the flight's
group count; `clear_groups` empties it. The work bounds of the calls that
come after them read these. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.initialize_capacity_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.initialize_capacity i1 i2 self).run = ok (r, c)) :
    r.len.val = self.len.val := by
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.initialize_capacity at h
  run_walk h
  all_goals
    obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
    subst he
    rfl

theorem flight.Flight.clear_groups_len {E : Type _} (self : flight.Flight E)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.clear_groups self).run = ok (r, c)) : r.len.val = 0 := by
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.clear_groups at h
  run_walk h
  obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
  subst he
  rfl

theorem flight.Flight.cancel_retry_len {E : Type _} (self : flight.Flight E)
    {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.cancel_retry self).run = ok (r, c)) : r.len.val = self.len.val := by
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.cancel_retry at h
  run_walk h
  obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
  subst he
  rfl

theorem flight.Flight.record_fin_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (packet_len : Std.U64) (repaired resent : Bool) {r : flight.Flight E}
    {c : Nat} (h : (flight.Flight.record_fin i1 i2 self packet_len repaired resent).run = ok (r, c)) :
    r.len.val = self.len.val := by
  have initialized := @flight.Flight.initialize_capacity_len E i1 i2
  have cancelled := @flight.Flight.cancel_retry_len E
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.record_fin at h
  run_walk_split h
  all_goals run_leaf h

end fictionet_layer_tcp.Counted
