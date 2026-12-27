import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.Glue.PollPublicRoutedNonemptyExampleSetup
import StackProofs.Lemmas.StandardMessages

/-! # Routed bare-IP loopback: configure again on the configured stack

`Stack.configure` on the configured routed loopback stack: `configure_loop0` leaves the one link address
`192.0.2.1`, which `configure_loop1` finds in its place, and the rest of the
configure runs as on the fresh stack, with the new routes. The returned stack keeps the link apart from its
address array, the clock, the reassembly state and the IP clock, and advances the IPv6 change count by one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => standardMessages

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

/-- `configure_loop0` leaves a link that holds the loopback address alone as it is. -/
theorem routed_configure_loop0_one (L : LinkLayerState.ArrayLink)
    (one : L.addresses_len = 1#usize) (head : L.addresses.val[0]? = some bareIpLoopbackCidr.address) :
    Stack.configure_loop0 bareIpLoopbackAddressing.v4 1#usize L 0#usize = ok
      (L.medium, L.receive_limit, L.device_mtu, L.address, L.addresses,
       L.addresses_len, L.ipv4_broadcasts, L.broadcasts_capacity, L.broadcasts_len,
       L.neighbours, L.neighbours_used, L.neighbour_hint, L.keep_ms,
       L.unreachable_ms, L.nd, L.owed, L.owed_start,
       L.owed_len, L.owed_up, L.owed_up_start, L.owed_up_len,
       L.upward_notices, L.now, L.due, L.arp_due, L.deferred,
       L.last_deferral, L.prior_deferral) := by
  have get : Array.index_usize L.addresses 0#usize = ok bareIpLoopbackCidr.address := by
    have size : 0 < L.addresses.val.length := by rw [L.addresses.property]; decide
    obtain ⟨v, run, read⟩ := Library.ok_of_spec
      (Array.index_usize_spec L.addresses 0#usize (by rw [Std.Array.length, L.addresses.property]; decide))
    have at0 : L.addresses.val[0]? = some v := by
      rw [List.getElem?_eq_getElem size]; exact congrArg some read.symm
    rw [head] at at0
    rw [run, ← Option.some.inj at0]
  obtain ⟨asked, scan, reads⟩ :=
    contains_addr4_answers bareIpLoopbackAddressing.v4 1#usize bareIpLoopbackCidr.address
  obtain rfl : asked = true := reads.mpr (List.mem_singleton.mpr rfl)
  rw [StackEffect.configure_loop0_eq, ite_eq_left (by rw [one]; decide)]
  apply thenOk get
  apply thenOk scan
  simp only [↓reduceIte]
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  rw [StackEffect.configure_loop0_eq, ite_eq_right (by rw [one]; decide)]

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
      next.last_now = s.last_now ∧ next.ip.reasm = s.ip.reasm ∧ next.ip.host.now = (clocked s).ip.host.now ∧
      next.ip.host.payload_max = (1480#u32, 1460#u32) ∧
      next.ip.host.six.changes = core.num.U64.wrapping_add s.ip.host.six.changes 1#u64 ∧
      next.ip.host.config.ipv4_id_key = s.ip.host.config.ipv4_id_key := by
  have input : RoutedConfigureInput s s.link := {
    loop0 := routed_configure_loop0_one s.link restack.linkCount restack.linkHead
    medium := ready.medium
    deviceMtu := restack.deviceMtu
    noNotices := ready.noNotices
    linkOwed := ready.linkOwed
    receiveLimit := ready.receiveLimit
    linkClock := ready.linkClock
    ipClock := ready.ipClock
    idleLink := restack.linkIdle
    linkFits := .inr ⟨restack.linkCount, restack.linkHead, restack.arpDue⟩
    noBroadcasts := restack.noBroadcasts
    neighbours := restack.neighbours
    neighboursUsed := restack.neighboursUsed
    ndEmpty := restack.ndEmpty
    turn := ready.turn
    lookups := ready.lookups
    reassembly := ready.reassembly
    resolution := ready.resolution
    noPmtu4 := ready.noPmtu4
    noRedirect := ready.noRedirect
    noPmtu6 := ready.noPmtu6
    clockBound := ready.clockBound
    host6Empty := ready.v6Len
    addressLimit := restack.addressLimit
    routeLimit := restack.routeLimit
    config := congrArg (fun c : Config => { c with gateway4 := routedDefault4 }) ready.config
    linkMtu6 := restack.linkMtu6
    icmpEmpty := ready.icmpEmpty
    sixEmpty := restack.sixEmpty
    sixGateway := restack.sixGateway
    sixRouter := restack.sixRouter }
  obtain ⟨next, linkPlaces, run, ready', restack', frameLink, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges, frameKey⟩ := routed_loopback_stack_configure_from r0' r1' s s.link input
  refine ⟨next, linkPlaces, run, ready', restack', ?_, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges, frameKey⟩
  rw [frameLink, ← restack.linkCount, ← restack.arpDue]

end StackGlue.Poll
