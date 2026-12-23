import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup

/-! # Routed bare-IP loopback: configure again on the configured stack

`Stack.configure` on the configured routed loopback stack: the link holds the
one address asked for, `192.0.2.1`, so it withdraws and installs none, and the
rest of the configure runs as on the fresh stack, with the new routes. The
returned stack keeps the link, the clock, the reassembly state and the IP
clock, and advances the IPv6 change count by one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem link_frame (L : LinkLayerState.ArrayLink) (linkPlaces : Array U32 4#usize)
    (one : L.addresses_len = 1#usize) (arp : L.arp_due = core.num.U64.MAX) :
    ({ L with addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX } :
      LinkLayerState.ArrayLink) = { L with addresses := linkPlaces } := by
  obtain ⟨⟩ := L
  simp only at one arp
  subst one arp
  rfl

private theorem held_loopback {L : LinkLayerState.ArrayLink} (one : L.addresses_len = 1#usize)
    (head : L.addresses.val[0]? = some bareIpLoopbackCidr.address) :
    LinkAddress4.held4 L = [bareIpLoopbackCidr.address] := by
  rw [LinkAddress4.held4, one]
  change L.addresses.val.take (0 + 1) = _
  rw [List.take_add_one, head]
  rfl

/-- A link that holds the loopback address alone keeps it. -/
private theorem keeps_loopback {L : LinkLayerState.ArrayLink} (one : L.addresses_len = 1#usize)
    (head : L.addresses.val[0]? = some bareIpLoopbackCidr.address) :
    kept_addrs4 L bareIpLoopbackAddressing.v4 1#usize = ok 1#usize := by
  obtain ⟨kept, keeps⟩ := StackEffect.kept_addrs4_spec (link := L) (by rw [one]; decide)
    bareIpLoopbackAddressing.v4 (len := 1#usize) (by decide)
  rw [keeps.run, keeps.all ((held_loopback one head).trans (by decide)), one]

/-- Asked for the address it holds, such a link stays as it is. -/
private theorem takes_loopback_held {L : LinkLayerState.ArrayLink} (one : L.addresses_len = 1#usize)
    (head : L.addresses.val[0]? = some bareIpLoopbackCidr.address) (arp : L.arp_due = core.num.U64.MAX) :
    TakesLoopback L := by
  obtain ⟨next, done⟩ := LinkAddress4.install_answers L bareIpLoopbackCidr.address (by rw [one]; decide)
  have same := done.same (.inl (by rw [held_loopback one head]; simp))
  subst same
  exact ⟨next.addresses, by rw [link_frame next _ one arp]; exact done.run, head⟩

/-- The routed configure run again on a configured routed loopback stack, with
two new rows: the configured readbacks for the new rows, the readbacks a
further configure reads, and the parts it keeps. -/
theorem routed_loopback_restack (r0 r1 r0' r1' : routes.Route4) (s : Stack R0 MB0)
    (ready : RoutedLoopbackReady r0 r1 s) (restack : RoutedRestackReady s) :
    ∃ next linkPlaces, Stack.configure s (routedLoopbackAddressing r0' r1').v4
      (routedLoopbackAddressing r0' r1').n4 (routedLoopbackAddressing r0' r1').v6
      (routedLoopbackAddressing r0' r1').n6 (routedLoopbackAddressing r0' r1').routing = ok (true, next) ∧
      RoutedLoopbackReady r0' r1' next ∧ RoutedRestackReady next ∧
      next.link = { s.link with addresses := linkPlaces } ∧
      next.last_now = s.last_now ∧ next.ip.reasm = s.ip.reasm ∧ next.ip.host.now = s.ip.host.now ∧
      next.ip.host.payload_max = (1480#u32, 1460#u32) ∧
      next.ip.host.six.changes = core.num.U64.wrapping_add s.ip.host.six.changes 1#u64 := by
  have input : RoutedConfigureInput s s.link := {
    loop0 := ⟨1#usize, keeps_loopback restack.linkCount restack.linkHead, by
      rw [StackEffect.configure_loop0_eq]; simp [restack.linkCount]⟩
    medium := ready.medium
    deviceMtu := restack.deviceMtu
    noNotices := ready.noNotices
    linkOwed := ready.linkOwed
    receiveLimit := ready.receiveLimit
    linkClock := ready.linkClock
    ipClock := ready.ipClock
    idleLink := restack.linkIdle
    linkTakes := takes_loopback_held restack.linkCount restack.linkHead restack.arpDue
    noBroadcasts := restack.noBroadcasts
    neighbours := restack.neighbours
    neighboursUsed := restack.neighboursUsed
    ndEmpty := restack.ndEmpty
    turn := ready.turn
    identRetry := ready.identRetry
    reassembly := ready.reassembly
    resolution := ready.resolution
    noPmtu4 := ready.noPmtu4
    noRedirect := ready.noRedirect
    noPmtu6 := ready.noPmtu6
    clockBound := ready.clockBound
    host6Empty := ready.v6Len
    addressLimit := restack.addressLimit
    routeLimit := restack.routeLimit
    config := by rw [ready.config]
    linkMtu6 := restack.linkMtu6
    icmpEmpty := ready.icmpEmpty
    sixEmpty := restack.sixEmpty
    sixGateway := restack.sixGateway
    sixRouter := restack.sixRouter }
  obtain ⟨next, linkPlaces, run, ready', restack', frameLink, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges⟩ := routed_loopback_stack_configure_from r0' r1' s s.link input
  refine ⟨next, linkPlaces, run, ready', restack', ?_, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges⟩
  rw [frameLink]
  exact link_frame s.link linkPlaces restack.linkCount restack.arpDue

#print axioms routed_loopback_restack

end StackGlue.Poll
