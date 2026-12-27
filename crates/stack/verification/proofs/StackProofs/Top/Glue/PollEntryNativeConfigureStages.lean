import FictionetStack.Groups.Stack_configure_loop0
import IpLayer.Top.SetNow
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import Library

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev ConfigureLink :=
  Link memory.Arrays (Array U32 4#usize) (Array Neighbour 8#usize) (Array nd.Own 4#usize)
    (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize) (Array nd.Dest6 8#usize)
    (Array Owed 8#usize) (Array OwedUp 32#usize)

private abbrev ConfigureHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize)
    (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB) (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

def unpackConfigureKept4
    (t : Medium × Usize × U32 × (Array U8 6#usize) × (Array U32 4#usize) × Usize ×
      (Array U32 4#usize) × Usize × Usize × (Array Neighbour 8#usize) × Usize × NeighbourHint ×
      U64 × U64 × (nd.Nd memory.Arrays (Array U32 4#usize) (Array Neighbour 8#usize)
        (Array nd.Own 4#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
        (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize)) ×
      (Array Owed 8#usize) × Usize × Usize × (Array OwedUp 32#usize) × Usize × Usize ×
      Usize × U64 × U64 × U64 × When × When × When) : ConfigureLink :=
  match t with
  | (m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, n, a4, i9, i10,
     a5, i11, i12, i13, i14, i15, i16, w, w1, w2) =>
    { medium := m, receive_limit := i, device_mtu := i1, address := a,
      addresses := a1, addresses_len := i2, ipv4_broadcasts := a2,
      broadcasts_capacity := i3, broadcasts_len := i4, neighbours := a3,
      neighbours_used := i5, neighbour_hint := nh, keep_ms := i6,
      unreachable_ms := i7, nd := n, owed := a4,
      owed_start := i9, owed_len := i10, owed_up := a5, owed_up_start := i11,
      owed_up_len := i12, upward_notices := i13, now := i14, due := i15,
      arp_due := i16, deferred := w, last_deferral := w1, prior_deferral := w2 }

/-- Read the Link state returned by the native IPv6 withdrawal loop. -/
def unpackConfigureWithdrawals
    (t : Medium × Usize × U32 × (Array U8 6#usize) × (Array U32 4#usize) × Usize ×
      (Array U32 4#usize) × Usize × Usize × (Array Neighbour 8#usize) × Usize × NeighbourHint ×
      U64 × U64 × (Array nd.Own 4#usize) × Usize × (Array nd.Neighbour6 8#usize) ×
      (Array nd.Router6 2#usize) × U64 × U64 × U64 × U8 × U32 × U8 × U8 × U64 ×
      (entropy.Stream entropy.ChaCha20) × (entropy.Stream entropy.ChaCha20) × U64 × U128 ×
      Usize × (Array nd.Dest6 8#usize) × nd.Enabled × U64 × U64 × When × unheld.Unheld × Usize ×
      (Array Owed 8#usize) × Usize × Usize × (Array OwedUp 32#usize) × Usize × Usize ×
      Usize × U64 × U64 × U64 × When × When × When) : ConfigureLink :=
  match t with
  | (m1, i17, i18, a6, a7, i19, a8, i20, i21, a9, i22, nh1, i23, i24,
     a10, i26, a11, a12, i27, i28, i29, i30, i31, i32, i33, i34, s3, s4, i35,
     i36, i37, a13, e, i38, i39, w3, w4, i40, a14, i41, i42, a15, i43, i44,
     i45, i46, i47, i48, w5, w6, w7) =>
    { medium := m1, receive_limit := i17, device_mtu := i18, address := a6,
      addresses := a7, addresses_len := i19, ipv4_broadcasts := a8,
      broadcasts_capacity := i20, broadcasts_len := i21, neighbours := a9,
      neighbours_used := i22, neighbour_hint := nh1, keep_ms := i23,
      unreachable_ms := i24, 
      nd := nd.Nd.mk a10 i26 a11 a12 i27 i28 i29 i30 i31 i32 i33 i34 s3 s4 i35 i36 i37 a13 e i38
        i39 w3 w4 i40,
      owed := a14, owed_start := i41, owed_len := i42, owed_up := a15,
      owed_up_start := i43, owed_up_len := i44, upward_notices := i45,
      now := i46, due := i47, arp_due := i48, deferred := w5,
      last_deferral := w6, prior_deferral := w7 }

variable {R MB : Usize}

/-- The stack once IP's clock has reached the stack's own time (`Host.set_now`): the first hops cached until then
are gone, and nothing else changes. An accepted `configure` begins with it. -/
abbrev clocked (s : Stack R MB) : Stack R MB :=
  { s with ip := { s.ip with host := { s.ip.host with
      now := if Machines.callNow s.last_now > s.ip.host.now then Machines.callNow s.last_now else s.ip.host.now
      last4 := if s.ip.host.last4_until ≤ s.last_now then (0#u32, none) else s.ip.host.last4
      last4_until := if s.ip.host.last4_until ≤ s.last_now then core.num.U64.MAX else s.ip.host.last4_until
      last6 := if s.ip.host.last6_until ≤ s.last_now then (0#u128, 0#u128, none) else s.ip.host.last6
      last6_until := if s.ip.host.last6_until ≤ s.last_now then core.num.U64.MAX else s.ip.host.last6_until } } }

theorem clocked_now (s : Stack R MB) :
    (clocked s).ip.host.now.val = max s.ip.host.now.val (Machines.callNow s.last_now).val :=
  IpLayerHost.set_now_now_val (ipMem R MB) _ _ _ (IpLayerHost.set_now_route_cache_eq _ _ _)

/-- The actual native configuration stages from a stack whose IP clock is not behind, and the values passed between
them. The IPv6 withdrawal and installation are two distinct native calls. -/
structure NativeStackConfigureStages (before : Stack R MB)
    (v4 : Array Cidr4 8#usize) (n4 : Usize) (v6 : Array Cidr6 8#usize) (n6 : Usize)
    (routing : fictionet_layer_ip.given.Routing) (out : Stack R MB) where
  reached : (Machines.callNow before.last_now).val ≤ before.ip.host.now.val
  len4 : Usize
  len6 : Usize
  valid4 : Slice Cidr4
  valid6 : Slice Cidr6
  redirect : Option Redirect4
  hostTaken : ConfigureHost R MB
  linkKept4 : ConfigureLink
  kept : Usize
  hostV4 : ConfigureHost R MB
  linkV4 : ConfigureLink
  broadcasts : Array U32 4#usize
  broadcastCount : Usize
  broadcastSlice : Slice U32
  sameBroadcasts : Bool
  withBroadcasts : ConfigureLink
  linkWithdrawn : ConfigureLink
  linkInstalled : ConfigureLink
  routed : ConfigureHost R MB
  configured : StackEffect.StackIp R MB
  gatewaySet : StackEffect.StackIp R MB
  configuredV6 : StackEffect.StackIp R MB
  copied : Stack R MB
  length4 : address_count n4 = ok len4
  length6 : address_count n6 = ok len6
  prefix4 : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) v4 { «end» := len4 } = ok valid4
  prefix6 : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6)) v6 { «end» := len6 } = ok valid6
  valid : Ip.addrs_valid (ipMem R MB) valid4 valid6 = ok true
  takeRedirect : Host.take_redirect4 (ipMem R MB) before.ip.host before.last_now = ok (redirect, hostTaken)
  withdraw4 : ∃ native, Stack.configure_loop0 v4 len4 before.link 0#usize = ok native ∧
    linkKept4 = unpackConfigureKept4 native
  keeps4 : kept_addrs4 linkKept4 v4 len4 = ok kept
  address4 : Stack.configure_loop1 v4 len4 { hostTaken with v4_len := 0#usize }
    linkKept4 kept (Array.repeat 4#usize 0#u32) 0#usize 0#usize = ok (hostV4, linkV4, broadcasts, broadcastCount)
  broadcastPrefix : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice U32)) broadcasts { «end» := broadcastCount } = ok broadcastSlice
  asksBroadcasts : Link.has_ipv4_broadcasts linkMem linkV4 broadcastSlice = ok sameBroadcasts
  setBroadcasts : (if sameBroadcasts then ok linkV4 else Link.set_ipv4_broadcasts linkMem linkV4 broadcastSlice) =
    ok withBroadcasts
  withdraw6 : ∃ native, Stack.configure_loop2 v6 before.last_now len6 withBroadcasts 0#usize = ok native ∧
    linkWithdrawn = unpackConfigureWithdrawals native
  install6 : Stack.configure_loop3 v6 before.last_now len6 linkWithdrawn 0#usize = ok linkInstalled
  routes : install_routes hostV4 before.last_now routing = ok routed
  configureIp : Ip.configured (ipMem R MB) { before.ip with host := routed } = ok configured
  setGateway : Ip.set_gateway4 (ipMem R MB) configured before.last_now routing.gateway4 redirect = ok gatewaySet
  configure6 : Ip.configure6 (ipMem R MB) gatewaySet before.last_now valid6 routing.gateway6 = ok configuredV6
  copy : Stack.copied { before with link := linkInstalled, ip := configuredV6 } = ok copied
  deadline : Stack.sync_link_due copied = ok out

/-- The accepted native call moves IP's clock and then produces the ordered stages. -/
theorem Stack_configure_native_stages {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (true, out)) :
    Nonempty (NativeStackConfigureStages (clocked before) v4 n4 v6 n6 routing out) := by
  unfold Stack.configure at ran
  obtain ⟨len4, length4, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨len6, length6, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid4, prefix4, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid6, prefix6, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid, addressValid, ran⟩ := Library.bind_ok_inv ran
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    cases ran.1
  | true =>
    simp only [↓reduceIte] at ran
    rw [IpLayerHost.set_now_route_cache_eq, bind_ok] at ran
    obtain ⟨⟨redirect, hostTaken⟩, takeRedirect, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨cleared, withdraw4, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨kept, keeps4, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨hostV4, linkV4, broadcasts, broadcastCount⟩, address4, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨broadcastSlice, broadcastPrefix, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨sameBroadcasts, asksBroadcasts, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨withBroadcasts, setBroadcasts, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨withdrawn, withdraw6, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨linkInstalled, install6, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨routed, routes, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨configured, configureIp, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨gatewaySet, setGateway, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨s6, samePrefix, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj (prefix6.symm.trans samePrefix)
    obtain ⟨configuredV6, configure6, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨copied, copy, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨actual, deadline, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨{
      reached := clocked_now before ▸ Nat.le_max_right _ _
      len4, len6, valid4, valid6, redirect, hostTaken, linkKept4 := unpackConfigureKept4 cleared, kept,
      hostV4, linkV4, broadcasts, broadcastCount, broadcastSlice, sameBroadcasts, withBroadcasts,
      linkWithdrawn := unpackConfigureWithdrawals withdrawn, linkInstalled, routed, configured,
      gatewaySet, configuredV6, copied, length4, length6, prefix4, prefix6,
      valid := addressValid, takeRedirect, withdraw4 := ⟨cleared, withdraw4, rfl⟩,
      keeps4, address4, broadcastPrefix, asksBroadcasts, setBroadcasts, withdraw6 := ⟨withdrawn, withdraw6, rfl⟩,
      install6, routes, configureIp, setGateway, configure6, copy, deadline }⟩

/-- The Link after the broadcasts is the one before them, which held them, or the one that took them. -/
theorem NativeStackConfigureStages.from_broadcasts {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) {P : ConfigureLink → Prop}
    (same : P stages.linkV4)
    (set : ∀ next, Link.set_ipv4_broadcasts linkMem stages.linkV4 stages.broadcastSlice = ok next → P next) :
    P stages.withBroadcasts := by
  have ran := stages.setBroadcasts
  split at ran
  · exact Library.ok_inj ran ▸ same
  · exact set _ ran

/-- A native refusal did not enter the configuration stages: it counted the two lists, took the
addresses asked for, and IP answered that a host may not hold them. -/
theorem stack_configure_native_refused {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (false, out)) :
    out = before ∧
    ∃ len4 len6 valid4 valid6, address_count n4 = ok len4 ∧ address_count n6 = ok len6 ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) v4 { «end» := len4 } = ok valid4 ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6)) v6 { «end» := len6 } = ok valid6 ∧
      Ip.addrs_valid (ipMem R MB) valid4 valid6 = ok false := by
  unfold Stack.configure at ran
  obtain ⟨len4, length4, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨len6, length6, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid4, prefix4, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid6, prefix6, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid, addressValid, ran⟩ := Library.bind_ok_inv ran
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    exact ⟨(Library.ok_pair_inj ran).2.symm, len4, len6, valid4, valid6, length4, length6, prefix4, prefix6, addressValid⟩
  | true =>
    simp only [↓reduceIte] at ran
    iterate 17 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact False.elim (by cases (Library.ok_pair_inj ran).1)

/-- A native refusal is IP's: it does not take the addresses. -/
theorem stack_configure_refused_addresses {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (ran : Stack.configure before v4 n4 v6 n6 routing = ok (false, out)) :
    ∃ len4 len6 asked4 asked6, address_count n4 = ok len4 ∧ address_count n6 = ok len6 ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) v4 { «end» := len4 } = ok asked4 ∧
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Cidr6)) v6 { «end» := len6 } = ok asked6 ∧
      Ip.addrs_valid (ipMem R MB) asked4 asked6 = ok false := by
  unfold Stack.configure at ran
  obtain ⟨len4, length4, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨len6, length6, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨asked4, prefix4, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨asked6, prefix6, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨valid, takes, ran⟩ := Library.bind_ok_inv ran
  cases valid with
  | false => exact ⟨len4, len6, asked4, asked6, length4, length6, prefix4, prefix6, takes⟩
  | true =>
    simp only [↓reduceIte] at ran
    iterate 17 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    exact False.elim (by cases (Library.ok_pair_inj ran).1)

/-- The final cache and deadline calls retain the actual installed layers
and the input clock and lower turn. -/
theorem NativeStackConfigureStages.returned_layers {before out : Stack R MB}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    out.link = stages.linkInstalled ∧ out.ip = stages.configuredV6 ∧
      out.last_now = before.last_now ∧ out.turn = before.turn := by
  have copied : stages.copied.link = stages.linkInstalled ∧ stages.copied.ip = stages.configuredV6 ∧
      stages.copied.last_now = before.last_now ∧ stages.copied.turn = before.turn := by
    have ran := stages.copy
    unfold Stack.copied at ran
    iterate 8 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    rw [← Library.ok_inj ran]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have due := stages.deadline
  unfold Stack.sync_link_due at due
  have keeps : out.link = stages.copied.link ∧ out.ip = stages.copied.ip ∧
      out.last_now = stages.copied.last_now ∧ out.turn = stages.copied.turn := by
    split at due <;>
      (have same := (Library.ok_inj due).symm
       have linkEq := congrArg Stack.link same
       have ipEq := congrArg Stack.ip same
       have timeEq := congrArg Stack.last_now same
       have turnEq := congrArg Stack.turn same
       exact ⟨linkEq, ipEq, timeEq, turnEq⟩)
  exact ⟨keeps.1.trans copied.1, keeps.2.1.trans copied.2.1,
    keeps.2.2.1.trans copied.2.2.1, keeps.2.2.2.trans copied.2.2.2⟩


#print axioms NativeStackConfigureStages.returned_layers
#print axioms Stack_configure_native_stages
#print axioms NativeStackConfigureStages.from_broadcasts
#print axioms stack_configure_native_refused

end StackGlue.Poll
