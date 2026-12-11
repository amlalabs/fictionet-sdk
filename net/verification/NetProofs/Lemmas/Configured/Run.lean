import NetProofs.Lemmas.Configured.Defs
import StackProofs.Effect.Stack.Configure
import LinkLayer.Inv.State.Memory
import Library

/-! # One accepted `Stack::configure`, call by call

`ConfigureRun` names each call an accepted `Stack::configure` makes and what
it answered (`StackEffect.configure_eq`): the two address counts, the link's
IPv4 withdrawals (`loop0`), the IPv4 loop over IP and the link (`loop1`),
the directed broadcasts, the link's IPv6 installs and withdrawals (`loop2`,
`loop3`), the routes, `Ip::configured`, `configure6`, the drain of the
link's notices and `sync_link_due`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

/-- The calls of one accepted `Stack::configure`, by name. -/
structure ConfigureRun {R MB : Usize} (st₀ : Stack R MB) (addrs4 : Std.Array Cidr4 8#usize) (n4 : Usize)
    (addrs6 : Std.Array Cidr6 8#usize) (n6 : Usize) (routing : Routing) (st : Stack R MB)
    (len4 len6 : Usize) (l1 : LinkLayerState.ArrayLink) (host : StackHost R MB) (l2 : LinkLayerState.ArrayLink)
    (bcasts : Std.Array U32 4#usize) (count : Usize) (s2 : Slice U32) (l3 l4 l5 : LinkLayerState.ArrayLink)
    (host1 : StackHost R MB) (i45 : StackEffect.StackIp R MB) (self1 self2 : Stack R MB) : Prop where
  count4 : address_count n4 = ok len4
  count6 : address_count n6 = ok len6
  loop0 : Stack.configure_loop0 st₀.link = ok (l1.medium, l1.receive_limit, l1.device_mtu, l1.address,
    l1.addresses, l1.addresses_len, l1.ipv4_broadcasts, l1.broadcasts_capacity, l1.broadcasts_len,
    l1.neighbours, l1.neighbours_used, l1.neighbour_hint, l1.keep_ms, l1.unreachable_ms, l1.nd,
    l1.owed, l1.owed_start, l1.owed_len, l1.owed_up, l1.owed_up_start, l1.owed_up_len,
    l1.upward_notices, l1.now, l1.due, l1.arp_due,
    l1.deferred, l1.last_deferral, l1.prior_deferral)
  loop1 : Stack.configure_loop1 addrs4 len4 { st₀.ip.host with v4_len := 0#usize } l1
    (Std.Array.repeat 4#usize 0#u32) 0#usize 0#usize = ok (host, l2, bcasts, count)
  bslice : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U32)) bcasts { «end» := count } = ok s2
  broadcasts : fictionet_layer_link.Link.set_ipv4_broadcasts LinkLayerState.Mem l2 s2 = ok l3
  loop2 : Stack.configure_loop2 addrs6 st₀.last_now len6 l3 0#usize = ok l4
  loop3 : Stack.configure_loop3 addrs6 st₀.last_now len6 l4 0#usize = ok (l5.medium,
    l5.receive_limit, l5.device_mtu, l5.address, l5.addresses, l5.addresses_len, l5.ipv4_broadcasts,
    l5.broadcasts_capacity, l5.broadcasts_len, l5.neighbours, l5.neighbours_used, l5.neighbour_hint,
    l5.keep_ms, l5.unreachable_ms, l5.nd.own, l5.nd.own_len, l5.nd.cache, l5.nd.routers,
    l5.nd.base_reachable_ms, l5.nd.reachable_ms, l5.nd.retrans_ms, l5.nd.cur_hop_limit,
    l5.nd.link_mtu, l5.nd.dad_transmits, l5.nd.solicitations, l5.nd.solicit_at, l5.nd.random,
    l5.nd.nonces, l5.nd.generation, l5.nd.dests, l5.nd.enabled, l5.nd.enabled_at, l5.nd.rs_delay,
    l5.nd.last_rs, l5.nd.ns_unheld, l5.nd.dest_next, l5.owed, l5.owed_start, l5.owed_len,
    l5.owed_up, l5.owed_up_start, l5.owed_up_len, l5.upward_notices, l5.now, l5.due, l5.arp_due,
    l5.deferred, l5.last_deferral, l5.prior_deferral)
  routes : install_routes { host with config := { host.config with gateway4 := routing.gateway4 } }
    routing = ok host1
  configured : Ip.configured (StackEffect.stackMem R MB) { st₀.ip with host := host1 } = ok i45
  configure6 : Stack.configure6
    { st₀ with addrs6 := addrs6, addrs6_len := len6, gateway6 := routing.gateway6, link := l5, ip := i45 } = ok self1
  drained : (if self1.link.owed_up_len > 0#usize then Stack.drain_link_up self1 else ok self1) = ok self2
  synced : Stack.sync_link_due self2 = ok st

/-- An accepted `Stack::configure` made these calls. -/
theorem configure_run {R MB : Usize} {st₀ st : Stack R MB} {addrs4 : Std.Array Cidr4 8#usize} {n4 : Usize}
    {addrs6 : Std.Array Cidr6 8#usize} {n6 : Usize} {routing : Routing}
    (configured : Stack.configure st₀ addrs4 n4 addrs6 n6 routing = ok (true, st)) :
    ∃ len4 len6 l1 host l2 bcasts count s2 l3 l4 l5 host1 i45 self1 self2,
      ConfigureRun st₀ addrs4 n4 addrs6 n6 routing st len4 len6 l1 host l2 bcasts count s2 l3 l4 l5
        host1 i45 self1 self2 := by
  rw [StackEffect.configure_eq] at configured
  obtain ⟨len4, c4, run⟩ := Library.bind_ok_inv configured
  obtain ⟨len6, c6, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨b, -, run⟩ := Library.bind_ok_inv run
  cases b with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, n, a4, i8, i9, a5, i10, i11, i12,
      i13, i14, i15, deferred0, lastDeferral0, priorDeferral0⟩, h0, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨host, l2, bcasts, count⟩, h1, run⟩ := Library.bind_ok_inv run
    obtain ⟨s2, hs2, run⟩ := Library.bind_ok_inv run
    obtain ⟨l3, h3, run⟩ := Library.bind_ok_inv run
    obtain ⟨l4, h4, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨m1, i16, i17, a6, a7, i18, a8, i19, i20, a9, i21, nh1, i22, i23, a10, i24, a11, a12, i25,
      i26, i27, i28, i29, i30, i31, i32, s3, s4, i33, a13, e, i34, i35, w, w1, i36, a14, i37, i38,
      a15, i39, i40, i41, i42, i43, i44, deferred1, lastDeferral1, priorDeferral1⟩, h5, run⟩ := Library.bind_ok_inv run
    obtain ⟨host1, hr, run⟩ := Library.bind_ok_inv run
    obtain ⟨i45, hc, run⟩ := Library.bind_ok_inv run
    obtain ⟨self1, h6, run⟩ := Library.bind_ok_inv run
    obtain ⟨self2, hd, run⟩ := Library.bind_ok_inv run
    obtain ⟨self3, hs, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨len4, len6,
      { medium := m, receive_limit := i, device_mtu := i1, address := a, addresses := a1, addresses_len := i2, ipv4_broadcasts := a2, broadcasts_capacity := i3, broadcasts_len := i4, neighbours := a3, neighbours_used := i5, neighbour_hint := nh, keep_ms := i6, unreachable_ms := i7, nd := n, owed := a4, owed_start := i8, owed_len := i9, owed_up := a5, owed_up_start := i10, owed_up_len := i11, upward_notices := i12, now := i13, due := i14, arp_due := i15, deferred := deferred0, last_deferral := lastDeferral0, prior_deferral := priorDeferral0 },
      host, l2, bcasts, count, s2, l3, l4,
      { medium := m1, receive_limit := i16, device_mtu := i17, address := a6, addresses := a7, addresses_len := i18, ipv4_broadcasts := a8, broadcasts_capacity := i19, broadcasts_len := i20, neighbours := a9, neighbours_used := i21, neighbour_hint := nh1, keep_ms := i22, unreachable_ms := i23, nd := { own := a10, own_len := i24, cache := a11, routers := a12, base_reachable_ms := i25, reachable_ms := i26, retrans_ms := i27, cur_hop_limit := i28, link_mtu := i29, dad_transmits := i30, solicitations := i31, solicit_at := i32, random := s3, nonces := s4, generation := i33, dests := a13, enabled := e, enabled_at := i34, rs_delay := i35, last_rs := w, ns_unheld := w1, dest_next := i36 }, owed := a14, owed_start := i37, owed_len := i38, owed_up := a15, owed_up_start := i39, owed_up_len := i40, upward_notices := i41, now := i42, due := i43, arp_due := i44, deferred := deferred1, last_deferral := lastDeferral1, prior_deferral := priorDeferral1 },
      host1, i45, self1, self2,
      { count4 := c4, count6 := c6, loop0 := h0, loop1 := h1, bslice := hs2, broadcasts := h3, loop2 := h4, loop3 := h5, routes := hr, configured := hc, configure6 := h6, drained := hd, synced := hs }⟩

end NetConfigured
