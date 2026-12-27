import ProtoTcpWork.Calls.SegmentBegin
import ProtoTcpWork.Calls.SegmentSeal
import IpWork.ChecksumV6
import FictionetProtoTcp.Groups.segment_write
import FictionetProtoTcpCounted.segment_write

/-! # Work of `segment.write`

The header begun (`begin`), the payload summed (one pass over the octets
after the header) and the header sealed. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.write.work (network : segment.Network) (outgoing : segment.Outgoing)
    (extra : Slice Std.U8) (length : Std.Usize) (octets : Slice Std.U8) :
    Bounded (segment.write network outgoing extra length octets)
      (6000 + 2 * extra.length + 100 * octets.length) := by
  unfold segment.write
  bound_done

end fictionet_proto_tcp.Counted
