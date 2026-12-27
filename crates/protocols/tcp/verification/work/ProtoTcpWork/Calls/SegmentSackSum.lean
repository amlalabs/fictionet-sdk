import ProtoTcpWork.Loops.SegmentSackSumLoop

/-! # Work of `segment.sack_sum`

The call and one round a SACK block: at most `1 + count` steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.sack_sum.work (options : segment.Summary) (count : Std.Usize) :
    Bounded (segment.sack_sum options count) (1 + count.val) := by
  unfold segment.sack_sum
  bound_done

end fictionet_proto_tcp.Counted
