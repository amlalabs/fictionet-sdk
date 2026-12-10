import TcpWork.Loops.FlightFlightDiscardAckedGroupsLoop
import TcpWork.Calls.FlightLen

/-! # Work of `flight.Flight.discard_acked_groups`

One round a group dropped (`3` steps), at most the `len` groups; it never
adds a group. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.discard_acked_groups.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) :
    Bounded (flight.Flight.discard_acked_groups i1 i2 self una) (2 + 3 * self.len.val) := by
  unfold flight.Flight.discard_acked_groups
  bound_done

theorem flight.Flight.discard_acked_groups_loop_len (i j k0 : Std.Usize) (una : Std.U64)
    (groups : Slice assemble.Run) {r : Std.Usize × Std.Usize} {c : Nat}
    (h : (flight.Flight.discard_acked_groups_loop i j k0 una groups).run = ok (r, c)) :
    r.2.val ≤ k0.val := by
  generalize hk : k0.val = k
  induction k using Nat.strong_induction_on generalizing j k0 c with
  | _ k ih =>
  have lifted := @Counted.result_monadLift_ok
  rw [flight.Flight.discard_acked_groups_loop] at h
  run_walk h
  all_goals
    first
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
       subst he
       dsimp only
       omega)
    | (bound_sat3
       have := ih _ (by scalar_tac) _ _ h rfl
       scalar_tac)

theorem flight.Flight.discard_acked_groups_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una : Std.U64) {r : flight.Flight E} {c : Nat}
    (h : (flight.Flight.discard_acked_groups i1 i2 self una).run = ok (r, c)) :
    r.len.val ≤ self.len.val := by
  have looped := flight.Flight.discard_acked_groups_loop_len
  have cleared := @flight.Flight.clear_groups_len E
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.discard_acked_groups at h
  run_walk h
  all_goals run_leaf h

end fictionet_layer_tcp.Counted
