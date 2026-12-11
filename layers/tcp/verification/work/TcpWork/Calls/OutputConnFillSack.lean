import TcpWork.Loops.OutputConnFillSackLoop0
import TcpWork.Loops.OutputConnFillSackLoop1

/-! # Work of `output.Conn.fill_sack`

A fixed number of steps, at most four searches of the early runs (each
`log2 len` rounds), and one walk over them. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.fill_sack.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E)
    (options : fictionet_proto_tcp.segment.Summary) (max_blocks : Std.Usize) :
    Bounded (output.Conn.fill_sack i1 i2 i3 i4 self options max_blocks) (30 + 8 * self.early.len.val) := by
  have hl := Nat.log2_le_self self.early.len.val
  unfold output.Conn.fill_sack
  bound_done

end fictionet_layer_tcp.Counted
