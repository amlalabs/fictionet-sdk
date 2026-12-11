import FictionetProtoTcpCounted.segment_sack_sum_loop
import ProtoTcpWork.Calls.SegmentOptionsSum
import CodecWork.Blocks

/-! # Work of `segment.header_sum`

The options' sum (`options_sum`), the sum of `extra`, and the pseudo-header
and fixed header sums, each a fixed number of steps. -/

counted_work fictionet_proto_tcp.Counted.segment.header_sum
