import TcpWork.Calls.EmptySlice
import ProtoTcpWork.Calls.SegmentWrite
import FictionetLayerTcpCounted.Tcp_take_owed
import FictionetLayerTcpCounted.Tcp_write_reset

/-! # Work of `Tcp.write_reset`

The owed reset taken from the ring and written into `out` (`segment.write`,
no bytes after the header): linear in `out`'s length. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.write_reset.work {M : Type _} {Buffer Runs Rows Owed : Type _}
    (mem : memory.Memory M Buffer Runs Rows Owed) (self : Tcp M Buffer Runs Rows Owed)
    (out : Slice Std.U8) :
    Bounded (Tcp.write_reset mem self out) (6100 + Tcp.take_owed.cost + 100 * out.length) := by
  have empty := @empty_slice_length
  unfold Tcp.write_reset
  bound_done

end fictionet_layer_tcp.Counted
