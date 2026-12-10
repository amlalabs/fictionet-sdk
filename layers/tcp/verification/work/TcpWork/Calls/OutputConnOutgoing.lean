import TcpWork.Calls.OutputConnOptions

/-! # Work of `output.Conn.outgoing`

A fixed number of steps and `options`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.outgoing.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (plan : output.Plan) (window : Std.U16) :
    Bounded (output.Conn.outgoing i1 i2 i3 i4 self plan window) (50 + 8 * self.early.len.val) := by
  unfold output.Conn.outgoing
  bound_walk
  bound_prep
  all_goals (try dsimp only at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
