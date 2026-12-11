import Mathlib.Util.CountHeartbeats
import TcpWork.Calls.PlanRow

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type}

set_option maxHeartbeats 0 in
set_option warningAsError false in
theorem scratch_walk (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array Std.U8 32#usize) (built : output.Built) (now : Std.U64) {R E' F S : Nat}
    (hrow : RowWork R E' F S row) :
    Bounded (plan_row i1 i2 i3 i4 row key built now) (planRowWorkOf R E' F S) := by
  unfold planRowWorkOf
  have hplan := fun r => output.Conn.plan.rowWork i1 i2 i3 i4 (R := R) (E' := E') (F := F) (S := S) r
  unfold plan_row
  generalize output.Conn.plan i1 i2 i3 i4 = planF at hplan ⊢
  #count_heartbeats bound_walk
  #count_heartbeats bound_prep
  #count_heartbeats all_goals keep_walk_all
  #count_heartbeats all_goals keep_saturate
  all_goals sorry

end fictionet_layer_tcp.Counted
