import ProtoTcpWork.Calls.SegmentOptionsReceivedGeneral
import FictionetProtoTcpCounted.segment_be16
import FictionetProtoTcpCounted.segment_be32
import FictionetProtoTcpCounted.segment_options_received

/-! # The work of `segment.options_received`

The Timestamps-only areas of 12 octets are read at once; any other area is
walked (`options_received_general`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.options_received.work (area : Slice Std.U8) :
    Bounded (segment.options_received area)
      (2 + segment.Summary.absent.cost + segment.be16.cost + segment.be32.cost +
        segment.be64_in.cost + area.length * (4 + segment.wrong_length.cost +
          segment.be16_in.cost + 2 * segment.be64_in.cost)) := by
  have general := segment.options_received_general.work
  unfold segment.options_received
  bound_done

end fictionet_proto_tcp.Counted
