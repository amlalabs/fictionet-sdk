import StackProofs.Top.Glue.PollRoutedLoopbackReaddressReadback
import StackProofs.Top.Glue.PollRoutedLoopbackRestack
import StackProofs.Top.Glue.PollRoutedLoopbackGeneration
import StackProofs.Top.Glue.PollNativeIpv4RouteOrderSpec

/-! # Routed bare-IP loopback: reversing the equal-prefix rows

From the reached tie state (builder, configure with
`[198.51.100.0/24 via 203.0.113.1, 198.51.100.0/24 via 203.0.113.3]` and the
first poll), the actual `InterfaceOf.set_addressing` with the reversed rows
records the change, and the next actual `InterfaceOf.poll` at the same clock
runs `routes_due`: `Stack.configure` on the reached stack withdraws and
reinstalls `192.0.2.1` and installs the reversed rows. The IPv6 change count
moves by one, so the generation changes, and the poll runs the slow socket
synchronization, the empty receive, the pull phase and the frame cycle and
answers `PollResult.None`. Before, the native lookup for `198.51.100.7` picks
`203.0.113.1`; after, at the same IP clock, `203.0.113.3`; outside the rows,
the default gateway both times. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem ready_polled (r0 r1 : routes.Route4) (s : iface.InterfaceOf R0 MB0)
    (ready : RoutedLoopbackReady r0 r1 s.stack) : RoutedLoopbackReady r0 r1 (routedPolled s).stack := by
  have due : Stack.sync_link_due (routedPolled s).stack = ok (routedPolled s).stack := by
    have h := ready.linkDue
    rw [StackEffect.sync_link_due_eq] at h ⊢
    show (if s.stack.link.due < s.stack.link.arp_due
      then ok { (routedPolled s).stack with link_due := s.stack.link.due }
      else ok { (routedPolled s).stack with link_due := s.stack.link.arp_due }) = ok (routedPolled s).stack
    by_cases c : s.stack.link.due < s.stack.link.arp_due
    · simp only [c, ↓reduceIte] at h ⊢
      have e : s.stack.link.due = s.stack.link_due := congrArg Stack.link_due (Library.ok_inj h)
      rw [e]
    · simp only [c, ↓reduceIte] at h ⊢
      have e : s.stack.link.arp_due = s.stack.link_due := congrArg Stack.link_due (Library.ok_inj h)
      rw [e]
  exact { ready with linkDue := due, ipClock := le_refl _ }

private theorem restack_polled (s : iface.InterfaceOf R0 MB0) (restack : RoutedRestackReady s.stack) :
    RoutedRestackReady (routedPolled s).stack :=
  { restack with }

section Hops

open IpLayerWire IpLayerHost FictionetSpec.Ip FictionetSpec.Ip.Host

private theorem hops_of_ready (r0 r1 : routes.Route4) (hop : U32) (nonzero : hop ≠ 0#u32)
    (which0 : r0 = routedRowWide ∨ r0 = routedRowNarrow ∨ r0 = routedRowTwin)
    (which1 : r1 = routedRowWide ∨ r1 = routedRowNarrow ∨ r1 = routedRowTwin)
    (order : ∀ now : Nat, now < 18446744073709551615 →
      OrderedRoute4Match [r0, r1] routedPeer4.bv now (some hop))
    (chosen : hop4WithStatic routedHopConfig [bareIpLoopbackCidr] none (some hop) bareIpLoopbackCidr.address
      routedPeer4 0#u8 = some hop)
    (s : iface.InterfaceOf R0 MB0) (ready : RoutedLoopbackReady r0 r1 s.stack) :
    RoutedHops [r0, r1] hop (routedPolled s).stack.ip.host := by
  have early := routed_loopback_now_lt s
  obtain ⟨peerLookup, peerNext⟩ := routed_loopback_next_hop r0 r1 s ready routedPeer4 _ (order _ early)
  obtain ⟨_, offNext⟩ := routed_loopback_next_hop r0 r1 s ready routedOffTable4 _
    (routed_off_table r0 r1 _ which0 which1)
  refine ⟨order _ early, peerLookup, ?_, ?_, nonzero⟩
  · rw [peerNext, chosen]
  · rw [offNext, routed_default_hop]

end Hops

private theorem bv_and_mask_mask (a b : BitVec 64) : (a &&& b) &&& b = a &&& b := by
  ext i hi; cases hb : b[i] <;> simp [hb]

private theorem u64_and_mask_mask (a b : U64) : (a &&& b) &&& b = a &&& b := by
  have bits : ((a &&& b) &&& b).bv = (a &&& b).bv := bv_and_mask_mask a.bv b.bv
  cases h : (a &&& b) &&& b; cases h' : a &&& b
  rw [h, h'] at bits
  simp only [UScalar.mk.injEq]
  exact bits

private theorem aux_gen_set_masked (raw : U64) :
    facade.aux_gen_set ((raw ||| 1#u64) &&& ~~~9223372036854775808#u64) false =
      ok ((raw ||| 1#u64) &&& ~~~9223372036854775808#u64) := by
  unfold facade.aux_gen_set
  simp only [Bool.false_eq_true, ↓reduceIte, aux_gen_bit_ok, Std.bind_ok, lift]
  rw [u64_and_mask_mask]

private theorem addresses_ext (a b : fictionet_layer_udp.memory.Addresses (Array U32 4#usize) (Array U128 4#usize))
    (v4 : a.v4.val = b.v4.val) (v6 : a.v6.val = b.v6.val) (any : a.any_ip = b.any_ip) : a = b := by
  obtain ⟨a4, a6, aa⟩ := a
  obtain ⟨b4, b6, ba⟩ := b
  simp only at v4 v6 any
  subst any
  congr 1
  · exact Std.Array.ext _ _ v4
  · exact Std.Array.ext _ _ v6

/-- The equal-prefix replacement: the reached first poll, the actual
`set_addressing` with the reversed rows, the next actual poll at the same
clock, the native hops and generations before and after it, and everything
the two keep. -/
def RoutedReaddressTie (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource)
    (stamp : time.Instant) (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32)
    (fresh configured restaged reconfigured : iface.InterfaceOf R0 MB0) (ss out out' : AppVecSockets) : Prop :=
  RoutedFirstPoll routedRowWide routedRowTwin sources ports stamp id tcpKey udpKey initialTcpMtu
    fresh configured ss out ∧
  RoutedHops [routedRowWide, routedRowTwin] routedHopWide (routedPolled configured).stack.ip.host ∧
  iface.InterfaceOf.set_addressing (routedPolled configured)
    (routedLoopbackAddressing routedRowTwin routedRowWide) = ok restaged ∧
  restaged.changed = true ∧ restaged.stack = (routedPolled configured).stack ∧
  iface.InterfaceOf.routes_due restaged = ok reconfigured ∧
  iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      restaged stamp ⟨[], none⟩ out = ok (.None, reconfigured, ⟨[], none⟩, out') ∧
  reconfigured.stack.ip.host.routes4_len = 2#usize ∧
  reconfigured.stack.ip.host.routes4.val.take 2 = [routedRowTwin, routedRowWide] ∧
  RoutedHops [routedRowTwin, routedRowWide] routedHopTwin reconfigured.stack.ip.host ∧
  reconfigured.stack.ip.host.now = (routedPolled configured).stack.ip.host.now ∧
  reconfigured.changed = false ∧ reconfigured.now = stamp ∧
  reconfigured.cx = { configured.cx with addressing := routedLoopbackAddressing routedRowTwin routedRowWide } ∧
  reconfigured.stack.last_now = configured.stack.last_now ∧ reconfigured.stack.turn = configured.stack.turn ∧
  reconfigured.stack.sources = configured.stack.sources ∧ reconfigured.stack.sizes = configured.stack.sizes ∧
  reconfigured.stack.link = { configured.stack.link with addresses := reconfigured.stack.link.addresses } ∧
  reconfigured.stack.link.addresses.val[0]? = some bareIpLoopbackCidr.address ∧
  reconfigured.stack.ip.reasm = configured.stack.ip.reasm ∧
  reconfigured.stack.ip.host.v4_len = 1#usize ∧
  reconfigured.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr ∧
  reconfigured.stack.ip.host.config = configured.stack.ip.host.config ∧
  reconfigured.stack.ip.host.payload_max = configured.stack.ip.host.payload_max ∧
  reconfigured.stack.config_gen ≠ configured.stack.config_gen ∧
  facade.aux_gen_set reconfigured.stack.config_gen false = ok out'.config_gen ∧
  out'.udp.entries = out.udp.entries ∧ out'.udp.udp.rows = out.udp.udp.rows ∧
  out'.tcp.host = out.tcp.host

/-- The replacement with the returned interface and socket set ready for
further calls: the configured readbacks for the reversed rows, the settled
and synchronized socket set with its unused UDP storage, and the one
generation both now carry. -/
theorem routed_loopback_readdress_tie_settled
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured restaged reconfigured : iface.InterfaceOf R0 MB0) (ss out out' : AppVecSockets),
      RoutedReaddressTie sources ports stamp id tcpKey udpKey initialTcpMtu
        fresh configured restaged reconfigured ss out out' ∧
      RoutedLoopbackReady routedRowTwin routedRowWide reconfigured.stack ∧
      routedPolled reconfigured = reconfigured ∧ RoutedSettledSockets out' ∧
      RoutedSyncedSockets out' ∧ RoutedUnusedUdp out' ∧
      out'.config_gen = reconfigured.stack.config_gen := by
  obtain ⟨fresh, configured, ss, out, first, ready, restack, settled⟩ :=
    routed_first_poll_ready routedRowWide routedRowTwin sources ports stamp id tcpKey udpKey initialTcpMtu
  have first' := first
  obtain ⟨_, _, _, _, mtu, now, _, medium, _, _, _, _, _, _, _, _, _, _, ⟨raw, generation⟩, _, genFirst,
    _⟩ := first'
  let reached := routedPolled configured
  let addressing := routedLoopbackAddressing routedRowTwin routedRowWide
  obtain ⟨next, linkPlaces, run, ready', restack', frameLink, frameNow, frameReasm, frameIpNow, framePayload,
    frameChanges⟩ := routed_loopback_restack routedRowWide routedRowTwin routedRowTwin routedRowWide
      reached.stack (ready_polled _ _ configured ready) (restack_polled configured restack)
  let restaged : iface.InterfaceOf R0 MB0 := { reached with cx := { reached.cx with addressing }, changed := true }
  let reconfigured : iface.InterfaceOf R0 MB0 := { restaged with changed := false, stack := next }
  have setRun : iface.InterfaceOf.set_addressing reached addressing = ok restaged := rfl
  have dueRun : iface.InterfaceOf.routes_due restaged = ok reconfigured := by
    unfold iface.InterfaceOf.routes_due
    exact thenOk run rfl
  have polledSame : routedPolled reconfigured = reconfigured := by
    have clock : Machines.callNow next.last_now = next.ip.host.now := by
      rw [frameIpNow, frameNow]
    show ({ reconfigured with stack := { next with ip := { next.ip with
      host := { next.ip.host with now := Machines.callNow next.last_now } } } } : iface.InterfaceOf R0 MB0) = _
    rw [clock]
  have hopsAfter : RoutedHops [routedRowTwin, routedRowWide] routedHopTwin reconfigured.stack.ip.host := by
    have hops := hops_of_ready routedRowTwin routedRowWide routedHopTwin (by decide) (Or.inr (Or.inr rfl))
      (Or.inl rfl) routed_tie_reversed_order (routed_static_hop _ (Or.inr (Or.inr rfl))) reconfigured ready'
    rwa [polledSame] at hops
  have outGen : out.config_gen = configured.stack.config_gen := by
    rw [generation, aux_gen_set_masked] at genFirst
    rw [generation]
    exact (Library.ok_inj genFirst).symm
  obtain ⟨t, t', tConfig, tCopied, tGen, tSources, tSizes, tAddresses, tGeneration⟩ := restack.copiedFrom
  obtain ⟨u, u', uConfig, uCopied, uGen, uSources, uSizes, uAddresses, uGeneration⟩ := restack'.copiedFrom
  have configs : u.ip.host.config = t.ip.host.config := by
    rw [uConfig, tConfig, ready'.config, ready.config]
  have moved : next.config_gen ≠ configured.stack.config_gen := by
    rw [← uGen, ← tGen]
    apply routed_copied_generation_moves t t' u u' tCopied uCopied
    · rw [uSources, tSources, ready'.sources, ready.sources]
    · rw [uSizes, tSizes, ready'.sizes, ready.sizes]
    · rw [uAddresses, tAddresses]
      apply addresses_ext
      · rw [restack'.addresses4, restack.addresses4]
      · rw [restack'.addresses6, restack.addresses6]
      · rw [restack'.anyIp, restack.anyIp, ready'.config, ready.config]
    · rw [configs]
    · rw [configs]
    · rw [uGeneration, tGeneration, ← ready'.sixCurrent, frameChanges, ← ready.sixCurrent]
  obtain ⟨out', pollRun, settled', genCall, entries, rows, host, synced, count⟩ :=
    routed_readdress_poll_synced restaged reconfigured routedRowTwin routedRowWide out stamp now rfl medium dueRun
      ready' mtu settled (by rw [outGen]; exact Ne.symm moved)
  rw [polledSame] at pollRun
  have unused := routed_first_poll_unused_udp first ready
  have unused' : RoutedUnusedUdp out' :=
    ⟨by rw [entries]; exact unused.entries, count.trans unused.count, by rw [rows]; exact unused.rows⟩
  have sameGen : out'.config_gen = reconfigured.stack.config_gen := by
    obtain ⟨raw', generation'⟩ := ready'.generation
    have gen : reconfigured.stack.config_gen = (raw' ||| 1#u64) &&& ~~~9223372036854775808#u64 := generation'
    rw [gen, aux_gen_set_masked] at genCall
    rw [gen]
    exact (Library.ok_inj genCall).symm
  refine ⟨fresh, configured, restaged, reconfigured, ss, out, out', ⟨first,
    hops_of_ready routedRowWide routedRowTwin routedHopWide (by decide) (Or.inl rfl) (Or.inr (Or.inr rfl))
      routed_tie_order (routed_static_hop _ (Or.inl rfl)) configured ready,
    setRun, rfl, rfl, dueRun, pollRun, ready'.routes4Len, ready'.routes4, hopsAfter, frameIpNow, rfl, now, rfl,
    frameNow, ready'.turn.trans ready.turn.symm, ready'.sources.trans ready.sources.symm,
    ready'.sizes.trans ready.sizes.symm, ?_, restack'.linkHead, frameReasm, ready'.v4Len, ready'.v4Head,
    ready'.config.trans ready.config.symm, framePayload.trans restack.payload.symm, moved, genCall, entries,
    rows, host⟩, ready', polledSame, settled', synced, unused', sameGen⟩
  change next.link = { configured.stack.link with addresses := next.link.addresses }
  rw [frameLink]

/-- From the reached tie state, the actual `set_addressing` with the reversed
rows and the next actual poll at the reached clock: `routes_due` installs
`[198.51.100.0/24 via 203.0.113.3, 198.51.100.0/24 via 203.0.113.1]`, the
native next hop for `198.51.100.7` moves from `203.0.113.1` to
`203.0.113.3`, the default gateway stays, and the rest of the interface and
the socket set stay. -/
theorem routed_loopback_readdress_tie
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (stamp : time.Instant)
    (id : U32) (tcpKey udpKey : Array U8 32#usize) (initialTcpMtu : U32) :
    ∃ (fresh configured restaged reconfigured : iface.InterfaceOf R0 MB0) (ss out out' : AppVecSockets),
      RoutedFirstPoll routedRowWide routedRowTwin sources ports stamp id tcpKey udpKey initialTcpMtu
        fresh configured ss out ∧
      RoutedHops [routedRowWide, routedRowTwin] routedHopWide (routedPolled configured).stack.ip.host ∧
      iface.InterfaceOf.set_addressing (routedPolled configured)
        (routedLoopbackAddressing routedRowTwin routedRowWide) = ok restaged ∧
      restaged.changed = true ∧ restaged.stack = (routedPolled configured).stack ∧
      iface.InterfaceOf.routes_due restaged = ok reconfigured ∧
      iface.InterfaceOf.poll bareIpLoopbackDevice vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          restaged stamp ⟨[], none⟩ out = ok (.None, reconfigured, ⟨[], none⟩, out') ∧
      reconfigured.stack.ip.host.routes4_len = 2#usize ∧
      reconfigured.stack.ip.host.routes4.val.take 2 = [routedRowTwin, routedRowWide] ∧
      RoutedHops [routedRowTwin, routedRowWide] routedHopTwin reconfigured.stack.ip.host ∧
      reconfigured.stack.ip.host.now = (routedPolled configured).stack.ip.host.now ∧
      reconfigured.changed = false ∧ reconfigured.now = stamp ∧
      reconfigured.cx = { configured.cx with addressing := routedLoopbackAddressing routedRowTwin routedRowWide } ∧
      reconfigured.stack.last_now = configured.stack.last_now ∧ reconfigured.stack.turn = configured.stack.turn ∧
      reconfigured.stack.sources = configured.stack.sources ∧ reconfigured.stack.sizes = configured.stack.sizes ∧
      reconfigured.stack.link = { configured.stack.link with addresses := reconfigured.stack.link.addresses } ∧
      reconfigured.stack.link.addresses.val[0]? = some bareIpLoopbackCidr.address ∧
      reconfigured.stack.ip.reasm = configured.stack.ip.reasm ∧
      reconfigured.stack.ip.host.v4_len = 1#usize ∧
      reconfigured.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr ∧
      reconfigured.stack.ip.host.config = configured.stack.ip.host.config ∧
      reconfigured.stack.ip.host.payload_max = configured.stack.ip.host.payload_max ∧
      reconfigured.stack.config_gen ≠ configured.stack.config_gen ∧
      facade.aux_gen_set reconfigured.stack.config_gen false = ok out'.config_gen ∧
      out'.udp.entries = out.udp.entries ∧ out'.udp.udp.rows = out.udp.udp.rows ∧
      out'.tcp.host = out.tcp.host := by
  obtain ⟨fresh, configured, restaged, reconfigured, ss, out, out', tie, _⟩ :=
    routed_loopback_readdress_tie_settled sources ports stamp id tcpKey udpKey initialTcpMtu
  exact ⟨fresh, configured, restaged, reconfigured, ss, out, out', tie⟩

#print axioms routed_loopback_readdress_tie_settled
#print axioms routed_loopback_readdress_tie

end StackGlue.Poll
