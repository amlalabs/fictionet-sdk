import ProtoTcpWork.Calls.SegmentSackSum
import ProtoTcpWork.Calls.SackCount
import FictionetProtoTcpCounted.segment_options_sum

/-! # Work of `segment.options_sum`

Each option's sum a fixed number of steps, and the SACK blocks' sum one
round a block: a summary holds at most `255` blocks (its count is an octet). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.options_sum.work (options : segment.Summary) :
    Bounded (segment.options_sum options) 600 := by
  have count := segment.sack_count_le
  unfold segment.options_sum
  bound_done

end fictionet_proto_tcp.Counted
