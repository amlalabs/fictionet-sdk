import FictionetProtoTcpCounted.segment_sack_sum_loop
import ProtoTcpWork.Calls.SegmentOptionsSum
import CodecWork.Blocks
import FictionetProtoTcpCounted.segment_header_sum
import FictionetProtoTcpCounted.segment_options_sum

/-! # Work of `segment.header_sum`

The options' sum (`options_sum`), the sum of `extra`, and the pseudo-header
and fixed header sums, each a fixed number of steps. -/

counted_work fictionet_proto_tcp.Counted.segment.header_sum
