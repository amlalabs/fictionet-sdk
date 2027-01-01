import FictionetProtoIpCounted.icmp_quads
import FictionetLayerIpCounted.v6_asks_echo
import FictionetLayerIpCounted.v6_message_of
import CodecWork.Bytewise
import FictionetProtoIpCounted.icmp_checksum6

/-! # Work of composed byte folds -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.icmp.checksum6
namespace fictionet_layer_ip.Counted

theorem v6.message_of.work
  (h : fictionet_proto_ip.ipv6.Packet) («at» : Std.Usize) (d : Slice Std.U8) :
    Bounded (v6.message_of h «at» d) (2000 + 200 * d.length) := by
  unfold v6.message_of
  bound_done_split

theorem v6.asks_echo.work
  (h : fictionet_proto_ip.ipv6.Packet) («at» : Std.Usize) (d : Slice Std.U8) :
    Bounded (v6.asks_echo h «at» d) (3000 + 200 * d.length) := by
  unfold v6.asks_echo
  bound_done_split

end fictionet_layer_ip.Counted
