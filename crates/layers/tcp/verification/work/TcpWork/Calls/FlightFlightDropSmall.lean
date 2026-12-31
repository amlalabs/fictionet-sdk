import TcpWork.Loops.FlightFlightDropSmallLoop
import TcpWork.RunSplit

/-! # Work of `flight.Flight.drop_small`

The tail group written, then one round a group (`6` steps): linear in the
groups, and no group is added. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.Flight.drop_small.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (count first after1 : Std.Usize) (small : Std.U64) :
    Bounded (flight.Flight.drop_small i1 i2 self count first after1 small) (8 + 6 * self.len.val) := by
  unfold flight.Flight.drop_small
  bound_done

theorem flight.Flight.drop_small_loop_len (i i1 i2 : Std.Usize) (pr : flight.PacketRun)
    (i3 : Std.U64) (count first after1 : Std.Usize) (small : Std.U64) (kept before : Std.Usize) (groups : Slice assemble.Run)
    («at» : Std.Usize) (below : kept.val ≤ «at».val) (inside : «at».val ≤ i2.val)
    {r : flight.PacketRun × Std.Usize × Std.Usize × Slice assemble.Run} {c : Nat}
    (h : (flight.Flight.drop_small_loop i i1 i2 pr i3 count first after1 small kept before groups
      «at»).run = ok (r, c)) :
    r.2.1.val ≤ i2.val := by
  generalize hk : i2.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing pr kept before groups «at» c with
  | _ k ih =>
  have lifted := @Counted.result_monadLift_ok
  rw [flight.Flight.drop_small_loop] at h
  run_walk_split h
  all_goals
    first
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
       subst he
       dsimp only
       omega)
    | (bound_sat3
       exact ih _ (by scalar_tac) _ _ _ _ _ (by scalar_tac) (by scalar_tac) h rfl)

theorem flight.Flight.drop_small_len {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (count first after1 : Std.Usize) (small : Std.U64) {r : Std.Usize × flight.Flight E}
    {c : Nat} (h : (flight.Flight.drop_small i1 i2 self count first after1 small).run = ok (r, c)) :
    r.2.len.val ≤ self.len.val := by
  have looped := fun pr groups r c => flight.Flight.drop_small_loop_len (r := r) (c := c)
    self.capacity self.head self.len pr self.pending_packet_end count first after1 small 0#usize 0#usize
    groups 0#usize (Nat.le_refl _) (Nat.zero_le _)
  have lifted := @Counted.result_monadLift_ok
  unfold flight.Flight.drop_small at h
  run_walk h
  all_goals run_leaf h

end fictionet_layer_tcp.Counted
