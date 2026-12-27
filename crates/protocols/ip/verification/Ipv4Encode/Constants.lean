import FictionetProtoIp.Groups.ip_protocol_TCP
import FictionetProtoIp.Groups.ipv4_HEADER_MAX
import FictionetProtoIp.Groups.ipv4_HEADER_MIN
import FictionetProtoIp.Groups.ipv4_TOTAL_MAX

/-! # The values of the IPv4 header's constants

The one place that reads their definitions. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip

set_option autoImplicit false

namespace ProtoIp

theorem ip_protocol_TCP_eq : ip.protocol.TCP = 6#u8 := by unfold ip.protocol.TCP; rfl

theorem ipv4_HEADER_MAX_eq : ipv4.HEADER_MAX = 60#usize := by unfold ipv4.HEADER_MAX; rfl

theorem ipv4_HEADER_MIN_eq : ipv4.HEADER_MIN = 20#usize := by unfold ipv4.HEADER_MIN; rfl

theorem ipv4_TOTAL_MAX_eq : ipv4.TOTAL_MAX = 65535#usize := by unfold ipv4.TOTAL_MAX; rfl

end ProtoIp
