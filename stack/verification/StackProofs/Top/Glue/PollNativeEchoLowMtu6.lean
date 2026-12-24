import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeEchoReply6
import StackProofs.Top.Glue.PollNativeQuietError6

/-! # An Echo Request on a link too small for IPv6

The host holds no IPv6 address there, so what it accepts is to a group, and it has no address to reply from. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}

theorem noEchoReply6_of_lt_1280 (configured : RoutedConfigOk c e4 e6 g4 g6) (small : c.mtu.val < 1280) {p : Bytes}
    (long : 40 ≤ p.length) (addressed : Addressed6 (hostOf c e4 e6 g4 g6) p) : NoEchoReply6 c e4 e6 g4 g6 p := by
  refine .inr (.inr ⟨addressed6_multicast_of_lt_1280 configured small long addressed, ?_⟩)
  rw [configured.e6_nil_of_lt_1280 small]
  exact no_own_unicast6 c e4 g4 g6

end StackGlue.Poll
