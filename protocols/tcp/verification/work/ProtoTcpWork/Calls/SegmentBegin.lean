import ProtoTcpWork.Calls.SegmentHeaderSum
import ProtoTcpWork.Calls.SegmentPutHeader

/-! # Work of `segment.begin`

The header's length checked, then the header written (`put_header`) and
summed (`header_sum`). -/

counted_work fictionet_proto_tcp.Counted.segment.begin
