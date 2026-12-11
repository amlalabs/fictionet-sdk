import FictionetProtoTcpCounted.segment_options_received_general_loop
import ProtoTcpWork.Loops.SegmentOptionsReceivedGeneralLoop

/-! # The work of `segment.options_received_general`

One walk over the option area: each octet charged the loop's per-octet
work. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

theorem segment.options_received_general.work (area : Slice Std.U8) :
    Bounded (segment.options_received_general area)
      (1 + segment.Summary.absent.cost + area.length * (4 + segment.wrong_length.cost +
        segment.be16_in.cost + 2 * segment.be64_in.cost)) := by
  have loop := segment.options_received_general_loop_rounds_le
  unfold segment.options_received_general
  bound_done

end fictionet_proto_tcp.Counted
