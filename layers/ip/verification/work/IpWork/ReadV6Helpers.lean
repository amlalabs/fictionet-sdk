import IpWork.ProtocolHelpers
import IpWork.Loops.HeaderScan
import IpWork.Loops.VariableScan
import IpWork.ChecksumV6
import FictionetLayerIpCounted.v6_transport
import FictionetLayerIpCounted.v4_Host_acquired4_loop

/-! # Work of independent read helpers -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.ipv6.fixed
counted_work fictionet_layer_ip.Counted.v6.has_fragment_header
counted_work fictionet_layer_ip.Counted.v6.packet_payload_len
counted_work fictionet_layer_ip.Counted.v4.source_routed

namespace fictionet_layer_ip.Counted

theorem v6.quoted.work
  (h : fictionet_proto_ip.ipv6.Packet) («at» : Std.Usize) (fragments : Bool)
  (d : Slice Std.U8) :
    Bounded (v6.quoted h «at» fragments d) (1000 + 100 * d.length) := by
  unfold v6.quoted
  bound_done_split

end fictionet_layer_ip.Counted
