import LinkLayer.Top.HasIpv4Broadcasts
import StackProofs.Lemmas.ArenaData
import StackProofs.Top.Glue.PollBareIpLoopbackConfigure
import StackProofs.Effect.Stack.FreshIp

/-! # Full field readback for the configured bare-IP loopback interface

Composes `bare_ip_loopback_interface` (`InterfaceOf.new` on memory for packets of 1500 octets,
with `bareIpLoopbackDevice`) and `InterfaceOf.give_ip_addrs` installing `192.0.2.1/32`
(`bareIpLoopbackCidrs`, made into `bareIpLoopbackAddressing`), exposing every link, IP, clock, address, size, and
generation field needed to execute actual `InterfaceOf.poll` egress and ingress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll


private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem aux_gen_bit_eq : AUX_GEN_BIT = ok 9223372036854775808#u64 := by
  unfold AUX_GEN_BIT
  obtain ⟨v, hRun, hVal, _⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 63#i32) (by decide) (by decide))
  have hEq : v = 9223372036854775808#u64 := UScalar.eq_of_val_eq (by
    rw [hVal]; simp [U64.size, U64.numBits])
  rwa [hEq] at hRun

/-- `facade.has_aux_flag 0#u64 = ok false`. -/
theorem borrowed_has_aux_flag_zero : facade.has_aux_flag 0#u64 = ok false := by
  unfold facade.has_aux_flag
  simp only [aux_gen_bit_eq, lift, Std.bind_ok]
  exact congrArg ok (by decide)

private theorem copied_stack_extra {im : IpMemory} (s next : stackOn! lm im)
    (hCopied : Stack.copied lm.mem im.mem s = ok next)
    (hMtu : s.ip.host.config.mtu = 1500#usize)
    (hDevMtu : s.link.device_mtu = 1500#u32) :
    next.sizes = (1480#usize, 1460#usize) ∧
    next.config_gen ≠ 0#u64 ∧
    facade.aux_gen_set next.config_gen false = ok next.config_gen ∧
    next.generation = next.ip.host.six.changes := by
  have marked := stack_copied_config_gen_marked hCopied
  unfold Stack.copied at hCopied
  rw [fictionet_layer_ip.Host.configured6, Std.bind_ok] at hCopied
  obtain ⟨p, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain ⟨a, _, hCopied⟩ := Library.bind_ok_inv hCopied
  simp only [fictionet_layer_ip.Ip.mtu, lift, Std.bind_ok, hMtu, LinkEffect.ipv6_disabled_eq, hDevMtu] at hCopied
  have hNotLt : decide (1500#u32 < fictionet_layer_link.nd.MIN_LINK_MTU) = false := by
    unfold fictionet_layer_link.nd.MIN_LINK_MTU; decide
  simp only [hNotLt, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at hCopied
  obtain ⟨_, _, hCopied⟩ := Library.bind_ok_inv hCopied
  obtain rfl := Library.ok_inj hCopied
  have hS4 : core.num.Usize.saturating_sub 1500#usize fictionet_layer_ip.v4.HEADER = 1480#usize := by
    apply UScalar.eq_of_val_eq
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
    change (max 0 ((1500#usize : Usize).val - (20#usize : Usize).val)) % 2 ^ UScalarTy.Usize.numBits = _
    rw [Nat.zero_max, Nat.mod_eq_of_lt (by have := (1500#usize : Usize).hmax; omega)]; rfl
  have hS6 : core.num.Usize.saturating_sub 1500#usize fictionet_layer_ip.v6.HEADER = 1460#usize := by
    apply UScalar.eq_of_val_eq
    unfold fictionet_layer_ip.v6.HEADER fictionet_proto_ip.ipv6.HEADER
    change (max 0 ((1500#usize : Usize).val - (40#usize : Usize).val)) % 2 ^ UScalarTy.Usize.numBits = _
    rw [Nat.zero_max, Nat.mod_eq_of_lt (by have := (1500#usize : Usize).hmax; omega)]; rfl
  exact ⟨by rw [hS4, hS6], marked.1, aux_gen_set_marked marked, rfl⟩

/-- Complete state readback of the bare-IP loopback interface after public
`InterfaceOf.new` and `InterfaceOf.give_ip_addrs` installing `192.0.2.1/32`. -/
structure BareIpLoopbackConfigured (arenas : lm.Arenas) (ipArenas : im.Arenas) (s0 next : ifaceOn! lm im)
    (sources : fictionet_layer_link.Sources) (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : fictionet_core.Time) : Prop where
  ifaceNew : iface.InterfaceOf.new lm.mem im.mem bareIpLoopbackDevice arenas ipArenas none sources ports ipv4Ids 1500#usize ⟨[], none⟩ stamp =
    ok (some s0, ⟨[], none⟩)
  ifaceSetIpAddrs : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s0 bareIpLoopbackCidrs = ok (true, next)
  nowEq : next.now = stamp
  changedFalse : next.changed = false
  addressingEq : next.cx.asked = bareIpLoopbackAddressing
  deviceMtu : next.cx.device_ip_mtu = 1500#u32
  mediumIp : next.stack.link.medium = .Ip
  receiveLimit : next.stack.link.receive_limit = core.num.Usize.MAX
  deviceLinkMtu : next.stack.link.device_mtu = 1500#u32
  linkOwedLen : next.stack.link.owed_len = 0#usize
  linkOwedUpLen : next.stack.link.owed_up_len = 0#usize
  linkDue : next.stack.link.due = core.num.U64.MAX
  linkArpDue : next.stack.link.arp_due = core.num.U64.MAX
  stackLinkDue : next.stack.link_due = core.num.U64.MAX
  lastNowLeMax : next.stack.last_now.val ≤ U64.max / 1000
  sourcesEq : next.stack.sources = (bareIpLoopbackCidr.address, 0#u128)
  addressesV4 : next.stack.addresses.v4.val = [bareIpLoopbackCidr.address, 0#u32, 0#u32, 0#u32]
  addressesV6 : next.stack.addresses.v6.val = [0#u128, 0#u128, 0#u128, 0#u128]
  addressesAnyIp : next.stack.addresses.any_ip = false
  sizesEq : next.stack.sizes = (1480#usize, 1460#usize)
  configGenNz : next.stack.config_gen ≠ 0#u64
  configGenNoAux : facade.aux_gen_set next.stack.config_gen false = ok next.stack.config_gen
  generationEq : next.stack.generation = next.stack.ip.host.six.changes
  turnEq : next.stack.turn = .First
  lookupsEq : next.stack.lookups = .Last
  own : next.stack.own_last = false
  ipConfig : next.stack.ip.host.config = initStackIpConfig 1500#usize true next.stack.ip.host.config.ipv4_id_key
  ipV4Len : next.stack.ip.host.v4_len = 1#usize
  ipV4Head : next.stack.ip.host.v4.val[0]? = some bareIpLoopbackCidr
  ipV6Len : next.stack.ip.host.v6_len = 0#usize
  ipOwesNone : IpEffect.OwesNone next.stack.ip.host
  ipRoutes4Len : next.stack.ip.host.routes4_len = 0#usize
  ipRoutes6Len : next.stack.ip.host.routes6_len = 0#usize
  ipLast4 : next.stack.ip.host.last4 = (0#u32, none)
  ipRedirect4 : next.stack.ip.host.redirect4_set = false
  ipHasPmtu4 : next.stack.ip.host.has_pmtu4 = false
  ipHasPmtu6 : next.stack.ip.host.has_pmtu6 = false
  ipWantWake : next.stack.ip.host.want_wake = core.num.U64.MAX
  ipGroups4Len : next.stack.ip.host.groups4_len = 0#usize
  ipAcquiring4 : next.stack.ip.host.acquiring4 = .No
  ipPayloadMax4 : next.stack.ip.host.payload_max.1 = 1480#u32
  ipReasmEarliest : next.stack.ip.reasm.earliest = core.num.U64.MAX

private theorem count_within_8 (count : Usize) (small : count < 8#usize) :
    address_count count = ok count := by
  have maximum : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT ADDRESSES
    obtain ⟨v, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run, ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using value)
  unfold address_count
  simp only [maximum, Std.bind_ok, small, ↓reduceIte]

private theorem empty_prefix_arr {α : Type} {n : Usize} (a : Array α n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
      ok (initEmptySlice α) := by
  obtain ⟨part, run, value⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      a.to_slice (by simp [Slice.length, Array.val_to_slice]))
  change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice = _
  rw [run]; congr 1; apply Slice.ext; rw [value.1]; simp [initEmptySlice, List.slice]

/-- Constructive witness of `BareIpLoopbackConfigured` from actual public
`InterfaceOf.new` and `InterfaceOf.give_ip_addrs`. -/
theorem bare_ip_loopback_configured (room : StackEffect.LinkRoom arenas) (ipRoom : StackDifftest.ArenasSuit ipArenas 1500) (sources : fictionet_layer_link.Sources)
    (ports : entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (stamp : fictionet_core.Time) :
    ∃ s0 next, BareIpLoopbackConfigured arenas ipArenas s0 next sources ports ipv4Ids stamp := by
  obtain ⟨s0, make, mtu⟩ := bare_ip_loopback_interface room ipRoom sources ports ipv4Ids stamp
  have f := iface_new_initial_facts bareIpLoopbackDevice none sources ports ipv4Ids _ _ stamp s0 make
  obtain ⟨caps, medium, mac, n, link, limits, ip0, ipCfg, capRead, linkOf,
    linkNew, linkEq, _, _, mtuVal, limitsRead, _, ipNew, cfgRun, ipEq, cfgEq, _⟩ := f.readback
  have capEq : caps = ⟨.Ip, 1500#usize, true⟩ := (Result.ok_injective capRead).symm
  subst caps
  have nEq : n = 1500#usize := UScalar.eq_of_val_eq (mtuVal.symm.trans (congrArg UScalar.val mtu))
  subst n
  obtain ⟨_, linkCall⟩ := linkOf
  have mediumEq : medium = .Ip := (link_of_picks linkCall).1
  subst medium
  obtain ⟨linkMedium, linkDevMtu, _, noAddrs, noBroadcasts, noNeighbours, noUsed, noOwn, _, linkDue0, linkArp0⟩ :=
    link_new_initial_fields arenas .Ip mac sources s0.cx.device_ip_mtu link linkNew
  have linkExtra : link.receive_limit = core.num.Usize.MAX ∧ link.owed_len = 0#usize ∧
      link.owed_up_len = 0#usize := by
    match LinkEffect.link_new_to_run lm.mem _
        arenas .Ip mac sources s0.cx.device_ip_mtu (some link) linkNew with
    | .created (fields := lf) .. => exact ⟨lf.receiveLimitEq, lf.owedLenEq, lf.owedUpLenEq⟩
  obtain ⟨_, configured⟩ := IpEffect.configured_to_run (ipMem im) ip0 ipCfg cfgRun
  have ipFields : (clocked s0.stack).ip.host.v4_len = 0#usize ∧ (clocked s0.stack).ip.host.v6_len = 0#usize ∧
      (clocked s0.stack).ip.host.address_limits.1 = 4#usize ∧ (clocked s0.stack).ip.host.link_mtu6 = 0#u32 ∧
      IpEffect.OwesNone (clocked s0.stack).ip.host ∧ (clocked s0.stack).ip.host.routes4_len = 0#usize ∧
      (clocked s0.stack).ip.host.routes6_len = 0#usize ∧ (clocked s0.stack).ip.host.six.len = 0#usize ∧
      (clocked s0.stack).ip.host.six.gateway = 0#u128 ∧ (clocked s0.stack).ip.host.six.router = 0#u128 ∧
      (clocked s0.stack).ip.host.last6 = (0#u128, 0#u128, none) ∧
      (clocked s0.stack).ip.host.last6_until = core.num.U64.MAX ∧
      (clocked s0.stack).ip.host.has_pmtu4 = false ∧ (clocked s0.stack).ip.host.redirect4_set = false ∧
      (clocked s0.stack).ip.host.has_pmtu6 = false ∧ (clocked s0.stack).ip.host.want_wake = core.num.U64.MAX ∧
      (clocked s0.stack).ip.host.groups4_len = 0#usize ∧
      (clocked s0.stack).ip.host.acquiring4 = .No ∧ (clocked s0.stack).ip.reasm.earliest = core.num.U64.MAX := by
    have limit4 := limitsRead.addresses4
    cases (IpEffect.ip_new_effect (ipMem im) _ _ _ _).mp ipNew with
    | created _ layoutCall _ icmpNew hostNew reasmNew hostEq reasmEq =>
      obtain ⟨_, layout⟩ := IpEffect.layout_to_run _ _ layoutCall
      obtain ⟨_, host⟩ := (IpEffect.host_new_effect (ipMem im) _ _ _ _ _ _ _ _).mp hostNew
      obtain ⟨_, owed⟩ := (IpEffect.icmp_new_effect (ipMem im) _ _ _ _).mp icmpNew
      have hReasmEarliest : ip0.reasm.earliest = core.num.U64.MAX := by
        rw [reasmEq]
        unfold reasm.Reassembly.new at reasmNew
        obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
        obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
        obtain ⟨_, _, reasmNew⟩ := Library.bind_ok_inv reasmNew
        rw [← Library.ok_inj reasmNew]
      dsimp only
      rw [ipEq, configured.outEq, hostEq, host.outEq]
      simp [IpEffect.OwesNone, reports.GroupReports.NONE, IpEffect.clearedHost, IpEffect.hostNewState, owed.lenEq, NO_CONFIGURED6,
        initStackIpConfig, layout.addresses4Eq, limit4]
      exact hReasmEarliest
  obtain ⟨has4, has6, cap4, mtu6, quietIcmp, r4, r6, sixLen, sixGw, sixRouter,
    l6, l6u, hPmtu4, hRedirect4, hPmtu6, hWantWake, hGrp4, hAcq4, hReasmE⟩ := ipFields
  have hLinkAdv : s0.stack.link.medium = .Ip ∧ s0.stack.link.receive_limit = core.num.Usize.MAX ∧
      s0.stack.link.device_mtu = 1500#u32 ∧ s0.stack.link.owed_len = 0#usize ∧
      s0.stack.link.owed_up_len = 0#usize ∧ s0.stack.link.due = core.num.U64.MAX ∧
      s0.stack.link.arp_due = core.num.U64.MAX ∧ s0.stack.link.addresses_len = 0#usize ∧
      s0.stack.link.broadcasts_len = 0#usize ∧
      s0.stack.link.neighbours.val = List.replicate s0.stack.link.neighbours.val.length fictionet_layer_link.NO_NEIGHBOUR ∧
      s0.stack.link.neighbours_used = 0#usize ∧ s0.stack.link.nd.own_len = 0#usize := by
    rw [linkEq]
    exact ⟨linkMedium, linkExtra.1, by change link.device_mtu = _; rw [linkDevMtu, mtu],
      linkExtra.2.1, linkExtra.2.2, linkDue0, linkArp0, noAddrs, noBroadcasts, noNeighbours,
      noUsed, noOwn⟩
  -- Execute `Stack.configure` on `s0.stack` with `bareIpLoopbackAddressing`.
  have n4 : bareIpLoopbackAddressing.n4 = 1#usize := rfl
  have n6 : bareIpLoopbackAddressing.n6 = 0#usize := by unfold bareIpLoopbackAddressing StackEffect.noAddressing; rfl
  have routing : bareIpLoopbackAddressing.routing = fictionet_layer_ip.given.Routing.NONE := by
    unfold bareIpLoopbackAddressing StackEffect.noAddressing; rfl
  have hostReset : ({ (clocked s0.stack).ip.host with v4_len := 0#usize } : StackHost im) = (clocked s0.stack).ip.host := by
    rw [← has4]
  let broadcasts := Array.repeat 4#usize 0#u32
  obtain ⟨kept, hostPlaces, linkPlaces, keeps, installed, hostHead, _⟩ :=
    bare_ip_loopback_install_address (clocked s0.stack).ip.host s0.stack.link broadcasts has4
      (by rw [cap4]; decide) (.inl hLinkAdv.2.2.2.2.2.2.2.1)
      (by rw [linkEq]; exact (LinkLayerState.new_places linkNew).room.neighbour) hLinkAdv.2.2.2.2.2.2.2.2.2.1
  let h : StackHost im := { (clocked s0.stack).ip.host with
    v4 := hostPlaces, v4_len := 1#usize, last4 := (0#u32, none), last4_until := core.num.U64.MAX }
  let link1 : lm.State := { s0.stack.link with
    addresses := linkPlaces, addresses_len := 1#usize, arp_due := core.num.U64.MAX }
  have firstDefaults : s0.stack.ip.host.default4 = 0#usize ∧ s0.stack.ip.host.default6 = 0#usize := by
    rw [ipEq, configured.outEq]
    exact (ip_new_first_defaults ipNew :)
  have emptyRoutes := install_routes_none_id h s0.stack.last_now r4 r6 firstDefaults rfl rfl l6 l6u
  let ip1 : StackEffect.StackIp im := { (clocked s0.stack).ip with host := h }
  obtain ⟨wCfg, configuredIp, applyConfig⟩ := fresh_ip_configured ip1 (mtu := 1500#usize) (by decide)
    (by change s0.stack.ip.host.config.mtu = _; rw [cfgEq]; rfl) mtu6
  have hPayMax4 : configuredIp.host.payload_max.1 = 1480#u32 := by
    have hM : ip1.host.config.mtu = 1500#usize := by change s0.stack.ip.host.config.mtu = _; rw [cfgEq]; rfl
    have hRun4 := applyConfig.payload4Call
    rw [hM] at hRun4
    obtain ⟨p, hP, hPV⟩ := Library.ok_of_spec (IpLayerHost.payload_limits_spec 1500#usize (by decide))
    have hEq := Library.ok_inj (hRun4.symm.trans hP)
    rw [applyConfig.outEq]
    change wCfg.p4 = 1480#u32
    have h1 : wCfg.p4 = p.1 := congrArg Prod.fst hEq
    rw [h1]; exact UScalar.eq_of_val_eq hPV.1
  have configuredRun := IpEffect.configured_of_run _ _ _ applyConfig
  have ip6 : Ip.configure6 (ipMem im) configuredIp s0.stack.last_now (initEmptySlice Cidr6) fictionet_layer_ip.given.Routing.NONE.gateway6 =
      ok { configuredIp with host := { configuredIp.host with six := { configuredIp.host.six with
        changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } } := by
    rw [show fictionet_layer_ip.given.Routing.NONE.gateway6 = 0#u128 from by unfold fictionet_layer_ip.given.Routing.NONE; rfl]
    apply ip_configure6_empty_on_empty
    · rw [applyConfig.outEq]; exact has6
    · rw [applyConfig.outEq]; exact quietIcmp
    · rw [applyConfig.outEq]; change s0.stack.ip.host.config.gateway6 = _; rw [cfgEq]; rfl
    · rw [applyConfig.outEq]; rfl
    · rw [applyConfig.outEq]; rfl
    · rw [applyConfig.outEq]; exact sixLen
    · rw [applyConfig.outEq]; exact sixGw
    · rw [applyConfig.outEq]; exact sixRouter
  let ip6Out : StackEffect.StackIp im := { configuredIp with host := { configuredIp.host with six :=
    { configuredIp.host.six with changes := core.num.U64.wrapping_add configuredIp.host.six.changes 1#u64 } } }
  let beforeCopy : stackOn! lm im := { s0.stack with ip := ip6Out, link := link1 }
  have one : beforeCopy.ip.host.v4_len = 1#usize := by change configuredIp.host.v4_len = _; rw [applyConfig.outEq]; rfl
  have sixEmpty : beforeCopy.ip.host.v6_len = 0#usize := by
    change configuredIp.host.v6_len = _; rw [applyConfig.outEq]; exact has6
  have head : beforeCopy.ip.host.v4.val[0]? = some bareIpLoopbackCidr := by
    change configuredIp.host.v4.val[0]? = _; rw [applyConfig.outEq]; exact hostHead
  obtain ⟨outStack, copied, source4, copiedV4, copiedV6, copiedAny, copyIp, copyLink, copyTurn,
    copyNow, _, _, _⟩ :=
    bare_ip_loopback_copy_address beforeCopy one sixEmpty head
  have hCfgIp : beforeCopy.ip.host.config = initStackIpConfig 1500#usize true ipv4Ids.seed := by
    change configuredIp.host.config = _; rw [applyConfig.outEq]; exact cfgEq
  have hLinkDev : beforeCopy.link.device_mtu = 1500#u32 := hLinkAdv.2.2.1
  obtain ⟨hSizes, hGenNz, hGenNoAux, hGenEq⟩ := copied_stack_extra beforeCopy outStack copied
    (by rw [hCfgIp]; rfl) hLinkDev
  have hDueEq : outStack.link.due = core.num.U64.MAX ∧ outStack.link.arp_due = core.num.U64.MAX := by
    rw [copyLink]; exact ⟨hLinkAdv.2.2.2.2.2.1, rfl⟩
  let nextStack : stackOn! lm im := { outStack with link_due := core.num.U64.MAX }
  have sync : Stack.sync_link_due lm.mem im.mem outStack = ok nextStack := by
    rw [StackEffect.sync_link_due_eq, hDueEq.1, hDueEq.2]
    simp [nextStack]
  have hc0 : ∀ v4 n4, Stack.configure_loop0 lm.mem im.mem v4 n4 s0.stack.link 0#usize = ok
      (s0.stack.link.medium, s0.stack.link.receive_limit, s0.stack.link.device_mtu, s0.stack.link.address,
       s0.stack.link.addresses, s0.stack.link.addresses_len, s0.stack.link.ipv4_broadcasts,
       s0.stack.link.broadcasts_capacity, s0.stack.link.broadcasts_len, s0.stack.link.neighbours,
       s0.stack.link.neighbours_used, s0.stack.link.neighbour_hint, s0.stack.link.keep_ms,
       s0.stack.link.unreachable_ms, s0.stack.link.nd,
       s0.stack.link.owed, s0.stack.link.owed_start, s0.stack.link.owed_len, s0.stack.link.owed_up,
       s0.stack.link.owed_up_start, s0.stack.link.owed_up_len, s0.stack.link.upward_notices,
       s0.stack.link.now, s0.stack.link.due, s0.stack.link.arp_due, s0.stack.link.deferred,
       s0.stack.link.last_deferral, s0.stack.link.prior_deferral) := by
    intro v4 n4
    rw [StackEffect.configure_loop0_eq]; simp [hLinkAdv.2.2.2.2.2.2.2.1]
  have hc2 : Stack.configure_loop2 lm.mem bareIpLoopbackAddressing.v6 s0.stack.last_now 0#usize link1 0#usize = ok
      (link1.medium, link1.receive_limit, link1.device_mtu, link1.address, link1.addresses,
       link1.addresses_len, link1.ipv4_broadcasts, link1.broadcasts_capacity, link1.broadcasts_len,
       link1.neighbours, link1.neighbours_used, link1.neighbour_hint, link1.keep_ms,
       link1.unreachable_ms, link1.nd.own, link1.nd.own_len,
       link1.nd.cache, link1.nd.routers, link1.nd.base_reachable_ms, link1.nd.reachable_ms,
       link1.nd.retrans_ms, link1.nd.cur_hop_limit, link1.nd.link_mtu, link1.nd.dad_transmits,
       link1.nd.solicitations, link1.nd.solicit_at, link1.nd.random, link1.nd.nonces,
       link1.nd.generation, link1.nd.router_told, link1.nd.router_next, link1.nd.dests,
       link1.nd.enabled, link1.nd.enabled_at, link1.nd.rs_delay, link1.nd.last_rs,
       link1.nd.ns_unheld, link1.nd.dest_next, link1.owed, link1.owed_start, link1.owed_len,
       link1.owed_up, link1.owed_up_start, link1.owed_up_len, link1.upward_notices, link1.now,
       link1.due, link1.arp_due, link1.deferred, link1.last_deferral, link1.prior_deferral) := by
    rw [StackEffect.configure_loop2_eq]; simp [link1, hLinkAdv.2.2.2.2.2.2.2.2.2.2.2]
  have hc3 : Stack.configure_loop3 lm.mem bareIpLoopbackAddressing.v6 s0.stack.last_now 0#usize link1 0#usize =
      ok link1 := by rw [StackEffect.configure_loop3_eq]; simp
  obtain ⟨v4, addressPrefix, addressValid⟩ := Library.bind_ok_inv (bare_ip_loopback_address_valid im)
  have addresses4 : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)) bareIpLoopbackAddressing.v4
      { «end» := 1#usize } = ok v4 := by rwa [n4] at addressPrefix
  have stackCfg : Stack.configure lm.mem im.mem s0.stack bareIpLoopbackAddressing.v4 bareIpLoopbackAddressing.n4
      bareIpLoopbackAddressing.v6 bareIpLoopbackAddressing.n6 bareIpLoopbackAddressing.routing =
      ok (true, nextStack) := by
    rw [fictionet_stack.Stack.configure, n4, n6, routing]
    refine thenOk (count_within_8 _ (by decide)) (thenOk (count_within_8 _ (by decide)) ?_)
    refine thenOk addresses4 (thenOk (empty_prefix_arr _) (thenOk addressValid ?_))
    simp only [↓reduceIte]
    refine thenOk (IpLayerHost.set_now_route_cache_eq _ _ _) ?_
    refine thenOk (take_redirect4_unset (clocked s0.stack).ip s0.stack.last_now hRedirect4) ?_
    refine thenOk (hc0 _ _) ?_
    rw [hostReset]
    have installedOne := installed; rw [n4] at installedOne
    refine thenOk keeps (thenOk installedOne ?_)
    refine thenOk (empty_prefix_arr broadcasts) (thenOk (LinkLayerTop.has_no_ipv4_broadcasts link1 hLinkAdv.2.2.2.2.2.2.2.2.1 _ rfl)
      (thenOk (a := link1) rfl (thenOk hc2 (thenOk hc3 ?_))))
    have written : gatewayWritten configuredIp.host fictionet_layer_ip.given.Routing.NONE.gateway4 = configuredIp.host := by
      have zero : fictionet_layer_ip.given.Routing.NONE.gateway4 = 0#u32 := by unfold fictionet_layer_ip.given.Routing.NONE; rfl
      rw [applyConfig.outEq, zero, ← show h.config.gateway4 = 0#u32 by change s0.stack.ip.host.config.gateway4 = _; rw [cfgEq]; rfl]
      rfl
    have unsetCfg : configuredIp.host.redirect4_set = false := by rw [applyConfig.outEq]; rfl
    exact thenOk emptyRoutes (thenOk configuredRun
      (thenOk (set_gateway4_settled unsetCfg (by rw [applyConfig.outEq]; exact quietIcmp.2)
        (by rw [applyConfig.outEq]; change s0.stack.ip.host.icmp.tail = _; rw [ipEq, configured.outEq]; exact (ip_new_tail ipNew :)) written)
      (thenOk (empty_prefix_arr _) (thenOk ip6 (thenOk copied (thenOk sync rfl))))))
  let next : ifaceOn! lm im :=
    { s0 with changed := false, stack := nextStack }
  have ifaceCfg : iface.InterfaceOf.configure lm.mem im.mem s0 bareIpLoopbackAddressing = ok (true, next) := by
    unfold iface.InterfaceOf.configure; exact thenOk stackCfg rfl
  obtain ⟨given, setRun, asked⟩ := bare_ip_loopback_set_ip_addrs (StackEffect.iface_new_addresses make).1
    (iface_new_given_routes make) ifaceCfg
  refine ⟨s0, { next with cx := { next.cx with given_addrs := given } }, make, setRun, f.nowEq, rfl, asked, mtu,
    by change outStack.link.medium = _; rw [copyLink]; exact hLinkAdv.1,
    by change outStack.link.receive_limit = _; rw [copyLink]; exact hLinkAdv.2.1,
    by change outStack.link.device_mtu = _; rw [copyLink]; exact hLinkAdv.2.2.1,
    by change outStack.link.owed_len = _; rw [copyLink]; exact hLinkAdv.2.2.2.1,
    by change outStack.link.owed_up_len = _; rw [copyLink]; exact hLinkAdv.2.2.2.2.1,
    hDueEq.1, hDueEq.2, rfl,
    by change outStack.last_now.val ≤ _; rw [copyNow]; exact f.ifaceInvariants.lastNowLeMax,
    source4, copiedV4, copiedV6, by rw [copiedAny, hCfgIp]; rfl,
    hSizes, hGenNz, hGenNoAux, hGenEq,
    by change outStack.turn = _; rw [copyTurn]; exact f.turnFirst,
    (StackEffect.copied_keeps_turns copied).1.trans (StackEffect.iface_new_turns make).1,
    (StackEffect.copied_keeps_turns copied).2.trans (StackEffect.iface_new_turns make).2,
    by change outStack.ip.host.config = _; rw [copyIp]; exact initStackIpConfig_own hCfgIp,
    by change outStack.ip.host.v4_len = _; rw [copyIp]; exact one,
    by change outStack.ip.host.v4.val[0]? = _; rw [copyIp]; exact head,
    by change outStack.ip.host.v6_len = _; rw [copyIp]; exact sixEmpty,
    by change IpEffect.OwesNone outStack.ip.host; rw [copyIp]; change IpEffect.OwesNone configuredIp.host; rw [applyConfig.outEq]; exact quietIcmp,
    by change outStack.ip.host.routes4_len = _; rw [copyIp]; change configuredIp.host.routes4_len = _; rw [applyConfig.outEq]; exact r4,
    by change outStack.ip.host.routes6_len = _; rw [copyIp]; change configuredIp.host.routes6_len = _; rw [applyConfig.outEq]; exact r6,
    by change outStack.ip.host.last4 = _; rw [copyIp]; change configuredIp.host.last4 = _; rw [applyConfig.outEq]; rfl,
    by change outStack.ip.host.redirect4_set = _; rw [copyIp]; change configuredIp.host.redirect4_set = _; rw [applyConfig.outEq]; rfl,
    by change outStack.ip.host.has_pmtu4 = _; rw [copyIp]; change configuredIp.host.has_pmtu4 = _; rw [applyConfig.outEq]; exact hPmtu4,
    by change outStack.ip.host.has_pmtu6 = _; rw [copyIp]; change configuredIp.host.has_pmtu6 = _; rw [applyConfig.outEq]; exact hPmtu6,
    by change outStack.ip.host.want_wake = _; rw [copyIp]; change configuredIp.host.want_wake = _; rw [applyConfig.outEq]; exact hWantWake,
    by change outStack.ip.host.groups4_len = _; rw [copyIp]; change configuredIp.host.groups4_len = _; rw [applyConfig.outEq]; exact hGrp4,
    by change outStack.ip.host.acquiring4 = _; rw [copyIp]; change configuredIp.host.acquiring4 = _; rw [applyConfig.outEq]; exact hAcq4,
    by change outStack.ip.host.payload_max.1 = _; rw [copyIp]; exact hPayMax4,
    by change outStack.ip.reasm.earliest = _; rw [copyIp]; change configuredIp.reasm.earliest = _; rw [applyConfig.outEq]; exact hReasmE⟩

#print axioms borrowed_has_aux_flag_zero
#print axioms bare_ip_loopback_configured

end StackGlue.Poll
