import TcpWork.Calls.RingRingRunAt
import CodecWork.Copy

/-! # Work of `output.Conn.copy_text`

The text found in the send buffer (`run_at`, in at most two runs) and each
run copied into `out` while summed (`Internet.copy`, twice its length at
most): linear in `out`'s length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.copy_text.work {B : Type _} {E : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (sum : fictionet_codec.checksum.Internet) (offset : Std.Usize)
    (out : Slice Std.U8) :
    Bounded (output.Conn.copy_text i1 i2 i3 i4 self sum offset out)
      (700 + ring.Ring.run_at.cost + 4 * out.length) := by
  have first := ring.Ring.run_at_first_len i1 i2
  have second := ring.Ring.run_at_second_len i1 i2
  unfold output.Conn.copy_text
  bound_done

end fictionet_layer_tcp.Counted
