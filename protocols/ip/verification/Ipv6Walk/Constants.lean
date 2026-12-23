import FictionetProtoIp.Groups.address_ALL_NODES_INTERFACE
import FictionetProtoIp.Groups.address_ALL_NODES_LINK
import FictionetProtoIp.Groups.icmp_ICMPV6
import FictionetProtoIp.Groups.ipv6_AH
import FictionetProtoIp.Groups.ipv6_ALERT_RSVP
import FictionetProtoIp.Groups.ipv6_DESTINATION
import FictionetProtoIp.Groups.ipv6_ESP
import FictionetProtoIp.Groups.ipv6_EXTENSION_MAX
import FictionetProtoIp.Groups.ipv6_FRAGMENT
import FictionetProtoIp.Groups.ipv6_HEADER
import FictionetProtoIp.Groups.ipv6_HOP_BY_HOP
import FictionetProtoIp.Groups.ipv6_ICMPV6
import FictionetProtoIp.Groups.ipv6_JUMBO
import FictionetProtoIp.Groups.ipv6_NO_NEXT
import FictionetProtoIp.Groups.ipv6_OPTIONS_MOST
import FictionetProtoIp.Groups.ipv6_PACKET_PAYLOAD_MAX
import FictionetProtoIp.Groups.ipv6_PADDING_MOST
import FictionetProtoIp.Groups.ipv6_PAD_N
import FictionetProtoIp.Groups.ipv6_PAYLOAD_MAX
import FictionetProtoIp.Groups.ipv6_ROUTER_ALERT
import FictionetProtoIp.Groups.ipv6_ROUTING
import FictionetProtoIp.Groups.ipv6_RSVP

/-! # The values of the IPv6 header's constants

The one place that reads their definitions. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip

set_option autoImplicit false

namespace ProtoIp

theorem address_ALL_NODES_INTERFACE_eq : address.ALL_NODES_INTERFACE = 338958331222012082418099330867817086977#u128 := by
  unfold address.ALL_NODES_INTERFACE; rfl

theorem address_ALL_NODES_LINK_eq : address.ALL_NODES_LINK = 338963523518870617245727861364146307073#u128 := by
  unfold address.ALL_NODES_LINK; rfl

theorem icmp_ICMPV6_eq : icmp.ICMPV6 = 58#u8 := by unfold icmp.ICMPV6; rfl

theorem ipv6_AH_eq : ipv6.AH = 51#u8 := by unfold ipv6.AH; rfl

theorem ipv6_ALERT_RSVP_eq : ipv6.ALERT_RSVP = 1#u16 := by unfold ipv6.ALERT_RSVP; rfl

theorem ipv6_DESTINATION_eq : ipv6.DESTINATION = 60#u8 := by unfold ipv6.DESTINATION; rfl

theorem ipv6_ESP_eq : ipv6.ESP = 50#u8 := by unfold ipv6.ESP; rfl

theorem ipv6_EXTENSION_MAX_eq : ipv6.EXTENSION_MAX = 2048#usize := by
  unfold ipv6.EXTENSION_MAX; rfl

theorem ipv6_FRAGMENT_eq : ipv6.FRAGMENT = 44#u8 := by unfold ipv6.FRAGMENT; rfl

theorem ipv6_HEADER_eq : ipv6.HEADER = 40#usize := by unfold ipv6.HEADER; rfl

theorem ipv6_HOP_BY_HOP_eq : ipv6.HOP_BY_HOP = 0#u8 := by unfold ipv6.HOP_BY_HOP; rfl

theorem ipv6_ICMPV6_eq : ipv6.ICMPV6 = 58#u8 := by unfold ipv6.ICMPV6; rfl

theorem ipv6_JUMBO_eq : ipv6.JUMBO = 194#u8 := by unfold ipv6.JUMBO; rfl

theorem ipv6_NO_NEXT_eq : ipv6.NO_NEXT = 59#u8 := by unfold ipv6.NO_NEXT; rfl

theorem ipv6_OPTIONS_MOST_eq : ipv6.OPTIONS_MOST = 8#usize := by unfold ipv6.OPTIONS_MOST; rfl

theorem ipv6_PACKET_PAYLOAD_MAX_eq : ipv6.PACKET_PAYLOAD_MAX = 4294967295#usize := by
  unfold ipv6.PACKET_PAYLOAD_MAX; rfl

theorem ipv6_PADDING_MOST_eq : ipv6.PADDING_MOST = 7#usize := by unfold ipv6.PADDING_MOST; rfl

theorem ipv6_PAD_N_eq : ipv6.PAD_N = 1#u8 := by unfold ipv6.PAD_N; rfl

theorem ipv6_PAYLOAD_MAX_eq : ipv6.PAYLOAD_MAX = 65535#usize := by unfold ipv6.PAYLOAD_MAX; rfl

theorem ipv6_ROUTER_ALERT_eq : ipv6.ROUTER_ALERT = 5#u8 := by unfold ipv6.ROUTER_ALERT; rfl

theorem ipv6_ROUTING_eq : ipv6.ROUTING = 43#u8 := by unfold ipv6.ROUTING; rfl

theorem ipv6_RSVP_eq : ipv6.RSVP = 46#u8 := by unfold ipv6.RSVP; rfl

end ProtoIp
