import TcpWork.Loops.FlightCountNonEmptyLoop
import TcpWork.RunSplit

/-! # Work of `flight.count_non_empty`

One round a part: at most `1 + parts` steps. It counts at most the parts. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.count_non_empty.work (parts : Slice flight.PacketRun) :
    Bounded (flight.count_non_empty parts) (1 + parts.length) := by
  unfold flight.count_non_empty
  bound_done

theorem flight.count_non_empty_loop_le (parts : Slice flight.PacketRun) (count i : Std.Usize)
    {r : Std.Usize} {c : Nat} (h : (flight.count_non_empty_loop parts count i).run = ok (r, c)) :
    r.val ≤ count.val + (parts.length - i.val) := by
  generalize hk : parts.length - i.val = k
  induction k using Nat.strong_induction_on generalizing count i c with
  | _ k ih =>
  have lifted := @Counted.result_monadLift_ok
  rw [flight.count_non_empty_loop] at h
  run_walk_split h
  all_goals
    first
    | (obtain ⟨he, -⟩ := Counted.run_pure_value_ok h
       subst he
       omega)
    | (bound_sat3
       have := ih _ (by scalar_tac) _ _ h rfl
       scalar_tac)

theorem flight.count_non_empty_le (parts : Slice flight.PacketRun) {r : Std.Usize} {c : Nat}
    (h : (flight.count_non_empty parts).run = ok (r, c)) : r.val ≤ parts.length := by
  have lifted := @Counted.result_monadLift_ok
  unfold flight.count_non_empty at h
  run_walk h
  have := flight.count_non_empty_loop_le parts _ _ h
  simpa using this

end fictionet_layer_tcp.Counted
