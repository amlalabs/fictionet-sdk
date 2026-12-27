import FictionetProtoTcpCounted.segment_begin_established
import ProtoTcpWork.Calls.SegmentPut64
import ProtoTcpWork.Put32

/-! # Work of `segment.begin_established`

The fixed header written in place (`put64`, `put32`) and, with timestamps,
their option: a fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.begin_established.work (base_sum : Std.U64) (max_len : Std.Usize)
    (source_port destination_port : Std.U16) (sequence acknowledgment : Std.U32)
    (flags : Std.U8) (window : Std.U16) (timestamps : Option (Std.U32 × Std.U32))
    (header : Slice Std.U8) (payload : Std.Usize) :
    Bounded (segment.begin_established base_sum max_len source_port destination_port sequence
      acknowledgment flags window timestamps header payload) 50 := by
  have put32 := segment.put32_work
  unfold segment.begin_established
  bound_done

end fictionet_proto_tcp.Counted
