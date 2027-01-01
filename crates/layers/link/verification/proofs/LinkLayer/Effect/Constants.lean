import FictionetLayerLink

/-! # The values of the link layer's constants -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

theorem header_eq : HEADER = 14#usize := by unfold HEADER; rfl

theorem min_frame_eq : MIN_FRAME = 60#usize := by unfold MIN_FRAME; rfl

theorem min_link_mtu_eq : nd.MIN_LINK_MTU = 1280#u32 := by unfold nd.MIN_LINK_MTU; rfl

theorem no_neighbour6_eq : nd.NO_NEIGHBOUR6 = {
      address := 0#u128
      entry := { reach := .Incomplete, link := Array.repeat 6#usize 0#u8, router := .No }
      since := 0#u64, deadline := core.num.U64.MAX, sent := 0#u8, failed := false
      want_ns := .Nothing, ns_spaced_from := .Never, confirmed := .Never } := by
  unfold nd.NO_NEIGHBOUR6; rfl

theorem retry_ms_eq : RETRY_MS = 1000#u64 := by unfold RETRY_MS; rfl

theorem max_rtr_solicitation_delay_ms_eq : nd.MAX_RTR_SOLICITATION_DELAY_MS = 1000#u64 := by
  unfold nd.MAX_RTR_SOLICITATION_DELAY_MS; rfl

theorem no_neighbour_eq : NO_NEIGHBOUR = {
      kept := .Empty, address := 0#u32, link := Array.repeat 6#usize 0#u8, «until» := 0#u64
      updated := 0#u64, changed := 0#u64, confirmed := false, sent := 0#u8, want := .No, asked := .Never, origin := .Peer
      failed := { address := 0#u32, «until» := 0#u64 } } := by
  unfold NO_NEIGHBOUR; rfl

theorem ipv4_eq : IPV4 = 2048#u16 := by unfold IPV4; rfl

theorem arp_attempts_eq : ARP_ATTEMPTS = 3#u8 := by unfold ARP_ATTEMPTS; rfl

theorem delay_first_probe_time_ms_eq : nd.DELAY_FIRST_PROBE_TIME_MS = 5000#u64 := by
  unfold nd.DELAY_FIRST_PROBE_TIME_MS; rfl

theorem no_router6_eq : nd.NO_ROUTER6 =
    { address := 0#u128, since := 0#u64, lifetime_ms := 0#u64, «until» := 0#u64 } := by
  unfold nd.NO_ROUTER6; rfl

theorem ipv6_eq : IPV6 = 34525#u16 := by unfold IPV6; rfl

theorem broadcast_eq : BROADCAST = Array.repeat 6#usize 255#u8 := by unfold BROADCAST; rfl

/-- 169.254.255.255. -/
theorem link_local_broadcast_eq : LINK_LOCAL_BROADCAST = 2852061183#u32 := by unfold LINK_LOCAL_BROADCAST; rfl

theorem keep_ms_eq : KEEP_MS = 60000#u64 := by unfold KEEP_MS; rfl

theorem ipv6_header_eq : ndwire.IPV6_HEADER = 40#usize := by unfold ndwire.IPV6_HEADER; rfl

theorem max_unicast_solicit_eq : nd.MAX_UNICAST_SOLICIT = 3#u8 := by
  unfold nd.MAX_UNICAST_SOLICIT; rfl

theorem no_dest6_eq : nd.NO_DEST6 = { destination := 0#u128, hop := 0#u128 } := by
  unfold nd.NO_DEST6; rfl

theorem max_multicast_solicit_eq : nd.MAX_MULTICAST_SOLICIT = 3#u8 := by
  unfold nd.MAX_MULTICAST_SOLICIT; rfl

theorem reachable_time_ms_eq : nd.REACHABLE_TIME_MS = 30000#u64 := by
  unfold nd.REACHABLE_TIME_MS; rfl

theorem arp_eq : ARP = 2054#u16 := by unfold ARP; rfl

theorem no_own_eq : nd.NO_OWN = {
      address := 0#u128, anycast := false, state := .Duplicate, dad := { sent := 0#u32 }
      deadline := core.num.U64.MAX, last := 0#u64, refused := .Never, nonce := 0#u64 } := by
  unfold nd.NO_OWN; rfl

theorem routers6_eq : nd.ROUTERS6 = 2#usize := by unfold nd.ROUTERS6; rfl

theorem empty_hint_eq : NeighbourHint.EMPTY = {
      «at» := 0#usize, address := 0#u32, link := Array.repeat 6#usize 0#u8
      «until» := 0#u64 } := by
  unfold NeighbourHint.EMPTY; rfl

theorem no_actions_eq :
    nd.NO_ACTIONS = { routers := .Keep, solicit := .Nothing, queued := .Keep } := by
  unfold nd.NO_ACTIONS; rfl

theorem all_nodes_eq : nd.ALL_NODES = fictionet_proto_link.ndp.ALL_NODES := by
  unfold nd.ALL_NODES; rfl

theorem rtr_solicitation_interval_ms_eq : nd.RTR_SOLICITATION_INTERVAL_MS = 4000#u64 := by
  unfold nd.RTR_SOLICITATION_INTERVAL_MS; rfl

theorem max_rtr_solicitations_eq : nd.MAX_RTR_SOLICITATIONS = 3#u8 := by
  unfold nd.MAX_RTR_SOLICITATIONS; rfl

theorem envelope_eq : ENVELOPE = 1996#usize := by unfold ENVELOPE; rfl

theorem draw_octets_eq : nd.DRAW_OCTETS = 8#u64 := by unfold nd.DRAW_OCTETS; rfl

theorem retrans_timer_ms_eq : nd.RETRANS_TIMER_MS = 1000#u64 := by unfold nd.RETRANS_TIMER_MS; rfl

theorem hop_by_hop_eq : ndwire.HOP_BY_HOP = 0#u8 := by unfold ndwire.HOP_BY_HOP; rfl

theorem destination_eq : ndwire.DESTINATION = 60#u8 := by unfold ndwire.DESTINATION; rfl

theorem routing_eq : ndwire.ROUTING = 43#u8 := by unfold ndwire.ROUTING; rfl

theorem icmp6_eq : ndwire.ICMP6 = 58#u8 := by unfold ndwire.ICMP6; rfl

theorem default_config_eq : memory.Config.DEFAULT = {
      addresses := ADDRESSES, neighbours := NEIGHBOURS, addresses6 := nd.ADDRESSES6
      neighbours6 := nd.NEIGHBOURS6, routers6 := nd.ROUTERS6, destinations6 := nd.DESTS6
      owed := OWED, unreachable_ms := UNREACHABLE_DEFAULT_MS, upward_notices := OWED_UP } := by
  unfold memory.Config.DEFAULT; rfl

theorem unreachable_default_ms_eq : UNREACHABLE_DEFAULT_MS = 3000#u64 := by
  unfold UNREACHABLE_DEFAULT_MS; rfl

theorem addresses6_eq : nd.ADDRESSES6 = 4#usize := by unfold nd.ADDRESSES6; rfl

theorem dests6_eq : nd.DESTS6 = 8#usize := by unfold nd.DESTS6; rfl

theorem owed_up_eq : OWED_UP = 16#usize := by unfold OWED_UP; rfl

theorem neighbours6_eq : nd.NEIGHBOURS6 = 8#usize := by unfold nd.NEIGHBOURS6; rfl

theorem owed_eq : OWED = 8#usize := by unfold OWED; rfl

theorem neighbours_eq : NEIGHBOURS = 8#usize := by unfold NEIGHBOURS; rfl

theorem addresses_eq : ADDRESSES = 4#usize := by unfold ADDRESSES; rfl

end LinkEffect
