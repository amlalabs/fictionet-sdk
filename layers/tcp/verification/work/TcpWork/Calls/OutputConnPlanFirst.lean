import TcpWork.Runs.FirstHole
import FictionetLayerTcpCounted.output_Conn_data_mss

/-! # Work of `output.Conn.plan_first`

A fixed number of steps and one walk over the SACKed runs for the first
hole. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.plan_first.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.plan_first i1 i2 i3 i4 self) (30 + 2 * self.sacked.len.val) := by
  unfold output.Conn.plan_first
  bound_walk
  bound_prep
  all_goals (try dsimp only at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
