import TcpWork.Runs.FirstHole
import FictionetLayerTcpCounted.output_Conn_skip_sacked

/-! # Work of `output.Conn.skip_sacked`

One walk over the SACKed runs for the first hole. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.skip_sacked.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) :
    Bounded (output.Conn.skip_sacked i1 i2 i3 i4 self) (4 + 2 * self.sacked.len.val) := by
  unfold output.Conn.skip_sacked
  bound_done

end fictionet_layer_tcp.Counted
