import IpLayer.Effect.Constants

/-! # The parts of the message arena, the IPv4 header and the longest datagram

What the stack may read of three constants when it cuts its arenas: IP keeps
four ICMP messages, an IPv4 header without options has 20 octets, and a
datagram has at most 65,535 (RFC 791 section 3.1). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

theorem icmp_queue_eq : icmp.QUEUE = 4#usize := IpEffect.icmp_QUEUE_eq

theorem v4_header_eq : v4.HEADER = 20#usize := IpEffect.v4_HEADER_eq

theorem length_max_eq : LENGTH_MAX = 65535#usize := IpEffect.LENGTH_MAX_eq

end IpLayerTop
