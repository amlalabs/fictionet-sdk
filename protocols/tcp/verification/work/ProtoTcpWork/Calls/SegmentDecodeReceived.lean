import FictionetProtoTcpCounted.segment_decode_received
import ProtoTcpWork.Calls.SegmentChecksumOk
import ProtoTcpWork.Calls.SegmentOptionsReceived

/-! # The work of `segment.decode_received`

The checksum over the segment's `L` octets, its fixed fields, and the walk of
its option area (at most `L` octets). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_tcp.Counted

/-- `decode_received`'s work over a segment of `L` octets. -/
noncomputable abbrev segment.decodeWork (L : Nat) : Nat :=
  L * (5 + segment.wrong_length.cost + segment.be16_in.cost + 2 * segment.be64_in.cost) + 410 +
    segment.max_segment_len.cost + segment.fields.cost +
    segment.Summary.absent.cost + segment.be16.cost + segment.be32.cost + segment.be64_in.cost

theorem segment.decode_received.work (network : segment.Network) (bytes : Slice Std.U8) :
    Bounded (segment.decode_received network bytes) (segment.decodeWork bytes.length) := by
  have sum := segment.checksum_ok.work
  have options := segment.options_received.work
  unfold segment.decode_received segment.decodeWork
  bound_done

end fictionet_proto_tcp.Counted
