import IpWork.Loops.OptionScans
import IpWork.Loops.ChainScans
import IpWork.Loops.FixedBytes
import FictionetProtoIpCounted.ipv6_extension
import FictionetProtoIpCounted.ipv4_options_checked
import CodecWork.Blocks
import FictionetProtoIpCounted.ipv6_find_jumbo_loop
import FictionetProtoIpCounted.ipv6_jumbo_field
import FictionetProtoIpCounted.ipv6_payload_length

/-! # Work of the byte-list helper calls -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.ipv6.be128
counted_work fictionet_proto_ip.Counted.ipv6.find_jumbo
counted_work fictionet_proto_ip.Counted.ipv6.options
counted_work fictionet_proto_ip.Counted.ipv6.chain_complete
counted_work fictionet_proto_ip.Counted.ipv6.walk_to_upper
counted_work fictionet_proto_ip.Counted.ipv6.upper
counted_work fictionet_proto_ip.Counted.ipv6.upper_skipping_ah
namespace fictionet_proto_ip.Counted

theorem ipv6.jumbo_field.work (p : Slice Std.U8) :
    Bounded (ipv6.jumbo_field p) (20 * p.length + 20) := by
  unfold ipv6.jumbo_field
  bound_done_split

theorem ipv6.payload_length.work
  (p : Slice Std.U8) (base : Std.Usize) :
    Bounded (ipv6.payload_length p base) (20 * p.length + 30) := by
  unfold ipv6.payload_length
  bound_done_split

theorem ipv6.missing_jumbo.work
  {R : Type _} (RecognizesInst : ipv6.Recognizes R) (p : Slice Std.U8) :
    Bounded (ipv6.missing_jumbo RecognizesInst p) (20 * p.length + 30) := by
  unfold ipv6.missing_jumbo
  bound_done_split

theorem ip.check_v4_option_contents.work
  (header : Array Std.U8 60#usize) (length : Std.Usize)
  (direction : ip.Direction) (hLen : length.val ≤ 60) :
    Bounded (ip.check_v4_option_contents header length direction) (1 + length.val * 20) := by
  unfold ip.check_v4_option_contents
  bound_done_split

end fictionet_proto_ip.Counted
