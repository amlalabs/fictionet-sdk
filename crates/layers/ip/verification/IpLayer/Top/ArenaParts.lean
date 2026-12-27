import IpLayer.Effect.Constants

/-! # The parts of the message arena, and the IPv4 header

What the stack may read of two constants when it cuts its arenas: IP keeps
four ICMP messages, and an IPv4 header without options has 20 octets
(RFC 791 section 3.1). -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

theorem icmp_queue_eq : icmp.QUEUE = 4#usize := IpEffect.icmp_QUEUE_eq

theorem v4_header_eq : v4.HEADER = 20#usize := IpEffect.v4_HEADER_eq

end IpLayerTop
