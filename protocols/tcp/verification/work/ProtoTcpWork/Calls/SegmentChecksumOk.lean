import FictionetProtoTcpCounted.segment_quads
import CodecWork.Blocks
import FictionetProtoTcpCounted.segment_checksum_ok

/-! # The work of `segment.checksum_ok`

The pseudo-header's sum, then the Internet checksum of the segment's octets
(`checksum.internet`): about a step for every four octets. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.checksum_ok.work (network : segment.Network) (bytes : Slice Std.U8) :
    Bounded (segment.checksum_ok network bytes) (bytes.length + 400) := by
  unfold segment.checksum_ok
  bound_done

end fictionet_proto_tcp.Counted
