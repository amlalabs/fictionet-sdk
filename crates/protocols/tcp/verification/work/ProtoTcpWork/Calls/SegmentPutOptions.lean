import FictionetProtoTcpCounted.segment_put_options_loop
import ProtoTcpWork.Loops.SegmentPutOptionsLoop
import ProtoTcpWork.Calls.SegmentPut16
import ProtoTcpWork.Calls.SegmentPut64
import ProtoTcpWork.Calls.SackCount

/-! # Work of `segment.put_options`

Each option written in a fixed number of steps, and the SACK blocks one
round a block (`13` steps), at most `255` blocks. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.put_options.work (bytes : Slice Std.U8) (options : segment.Summary) :
    Bounded (segment.put_options bytes options) 3400 := by
  have count := segment.sack_count_le
  unfold segment.put_options
  bound_done

end fictionet_proto_tcp.Counted
