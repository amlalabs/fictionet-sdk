import IpWork.Loops.OptionScans
import IpWork.Loops.ChainScans
import IpWork.Loops.FixedBytes
import FictionetProtoIpCounted.ipv6_extension
import FictionetProtoIpCounted.ipv4_options_checked
import CodecWork.Blocks

/-! # Work of the byte-list helper calls -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.ipv6.be128
counted_work fictionet_proto_ip.Counted.ipv6.find_jumbo
counted_work fictionet_proto_ip.Counted.ipv6.options
counted_work fictionet_proto_ip.Counted.ipv6.chain_complete
counted_work fictionet_proto_ip.Counted.ipv6.upper
counted_work fictionet_proto_ip.Counted.ipv6.jumbo_field
counted_work fictionet_proto_ip.Counted.ipv6.payload_length
counted_work fictionet_proto_ip.Counted.ipv6.missing_jumbo
counted_work fictionet_proto_ip.Counted.ip.check_v4_option_contents
  (hLen : length.val ≤ 60)
