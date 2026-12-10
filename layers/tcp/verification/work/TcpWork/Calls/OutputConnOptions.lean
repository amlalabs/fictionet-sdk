import TcpWork.Calls.OutputConnFillSack
import FictionetLayerTcpCounted.output_Conn_sack_blocks_cap

/-! # Work of `output.Conn.options`

A fixed number of steps and, on an ACK with early runs, `fill_sack`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.options.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (flags : Std.U8) (has_text : Bool) :
    Bounded (output.Conn.options i1 i2 i3 i4 self flags has_text) (40 + 8 * self.early.len.val) := by
  unfold output.Conn.options
  bound_walk
  bound_prep
  all_goals (try dsimp only at *)
  all_goals scalar_tac

end fictionet_layer_tcp.Counted
