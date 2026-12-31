import TcpWork.Calls.FlightCountNonEmpty
import TcpWork.Calls.FlightWriteParts
import TcpWork.Calls.FlightShiftGroups
import TcpWork.Calls.FlightLen
import TcpWork.Calls.FlightFlightDropSmall
import FictionetLayerTcpCounted.flight_Flight_replace_groups

/-! # Work of `flight.Flight.replace_groups`

The parts counted, small groups dropped, twice at most, when the table has no room for them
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
      (33 + flight.Flight.clear_groups.cost + flight.Flight.cancel_retry.cost +
        17 * self.len.val + 6 * parts.length) := by
  have dropped := @flight.Flight.drop_small_len E i1 i2
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.replace_groups
  iterate 8 bound_step
  · bound_walk
  · rename_i freed _ run
    have less : freed.1.len.val ≤ self.len.val := by
      run_walk_split run
      all_goals run_leaf run
    clear run
    iterate 4 bound_step
    · bound_walk
    · rename_i freed _ run
      have less : freed.1.len.val ≤ self.len.val := by
        run_walk_split run
        all_goals run_leaf run
      clear run
      bound_done_split
    all_goals bound_prep; all_goals scalar_tac
  all_goals bound_prep; all_goals scalar_tac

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
  replace ⟨_, _, _, _, h, _⟩ := Counted.run_bind_inv_explicit h
  replace ⟨count, _, _, count_run, h, _⟩ := Counted.run_bind_inv_explicit h
  have counted := counted _ count_run
  iterate 3 replace ⟨_, _, _, _, h, _⟩ := Counted.run_bind_inv_explicit h
  replace ⟨freed, _, _, run, h, _⟩ := Counted.run_bind_inv_explicit h
  have less : freed.1.len.val ≤ self.len.val := by
    run_walk_split run
    all_goals run_leaf run
  clear run
  iterate 2 replace ⟨_, _, _, _, h, _⟩ := Counted.run_bind_inv_explicit h
  replace ⟨freed', _, _, run, h, _⟩ := Counted.run_bind_inv_explicit h
  have less' : freed'.1.len.val ≤ freed.1.len.val := by
    run_walk_split run
    all_goals run_leaf run
  clear run
  run_walk h
  all_goals run_leaf h

end fictionet_layer_tcp.Counted
