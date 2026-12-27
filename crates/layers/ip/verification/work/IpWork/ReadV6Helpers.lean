import IpWork.ProtocolHelpers
import IpWork.Loops.HeaderScan
import IpWork.Loops.VariableScan
import IpWork.ChecksumV6
import FictionetLayerIpCounted.v6_transport
import FictionetLayerIpCounted.v4_Host_acquired4_loop
import FictionetLayerIp.Groups.v6_quoted
import FictionetLayerIpCounted.v6_quoted
import FictionetProtoIpCounted.ipv6_fixed

/-! # Work of independent read helpers -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.ipv6.fixed
counted_work fictionet_layer_ip.Counted.v6.has_fragment_header

namespace fictionet_layer_ip.Counted

theorem v4.source_routed.work
  (h : fictionet_proto_ip.ipv4.Header) (p : Slice Std.U8) :
    Bounded (v4.source_routed h p) (10 + p.length) := by
  unfold v4.source_routed
  bound_done_split

theorem v6.packet_payload_len.work
  (p : Slice Std.U8) (fixed_next : Std.U8) (fixed_pl : Std.U16) :
    Bounded (v6.packet_payload_len p fixed_next fixed_pl) (10 + 2 * p.length) := by
  unfold v6.packet_payload_len
  bound_done_split

theorem v6.quoted.work
  (h : fictionet_proto_ip.ipv6.Packet) («at» : Std.Usize) (fragments : Bool)
  (d : Slice Std.U8) :
    Bounded (v6.quoted h «at» fragments d) (1000 + 100 * d.length) := by
  unfold v6.quoted
  bound_done_split

end fictionet_layer_ip.Counted
