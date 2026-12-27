import ProtoTcpWork.Loops.SegmentPutHeaderLoop
import ProtoTcpWork.Calls.SegmentPutOptions
import ProtoTcpWork.Put32

/-! # Work of `segment.put_header`

The fixed header in a fixed number of steps, the options (`put_options`),
and one round an octet of `extra`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put_header.work (bytes : Slice Std.U8) (outgoing : segment.Outgoing)
    (extra : Slice Std.U8) (header_len : Std.Usize) :
    Bounded (segment.put_header bytes outgoing extra header_len) (3500 + extra.length) := by
  have put32 := segment.put32_work
  unfold segment.put_header
  bound_done

end fictionet_proto_tcp.Counted
