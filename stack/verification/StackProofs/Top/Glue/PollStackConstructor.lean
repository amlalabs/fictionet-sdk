import LinkLayer.Top.HasIpv4Broadcasts
import StackProofs.Effect.Stack.KeptAddrs4
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollNativeSetGateway4Stages
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Effect.Stack.LinkLayer
import StackProofs.Lemmas.IpLayerAnswers
import IpLayer.Lemmas.Pmtu
import IpLayer.Top.NoAddresses
import IpLayer.Lemmas.Host.IsDirect4Loop

/-! # When `Stack::new` makes a stack

At any starting time, on any arenas: exactly at an MTU of 68 octets or more
that the arenas suit, with a hardware address a station may have. -/

open Aeneas Aeneas.Std Result fictionet_stack
open TableProofs (ok_of_spec)
open IpLayerLimitsValid (RoomsSuit)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R0 MB0 : Usize}

private theorem runThen {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) : (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem initial_address_count :
    address_count 0#usize = ok 0#usize := by
  have maximum : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
    obtain ⟨v, run, value⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run, ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using value)
  unfold address_count
  rw [maximum, Std.bind_ok]
  simp only [show (0#usize < 8#usize) = true by decide, ↓reduceIte]

theorem empty_prefix {α : Type} {n : Usize} (a : Array α n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
      ok (initEmptySlice α) := by
  obtain ⟨part, run, value⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      a.to_slice (by simp [Slice.length, Std.Array.val_to_slice]))
  change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice = _
  rw [run]
  congr 1
  apply Slice.ext
  rw [value.1]
  simp [initEmptySlice, List.slice]

theorem empty_addresses_valid :
    fictionet_layer_ip.Ip.addrs_valid (ipMem R0 MB0)
      (initEmptySlice fictionet_layer_ip.Cidr4) (initEmptySlice fictionet_layer_ip.Cidr6) = ok true :=
  IpLayerTop.no_addresses_valid _ (by simp [initEmptySlice]) (by simp [initEmptySlice])

/-- Configuring a new IP layer succeeds and computes both payload limits, at every MTU a datagram may have. -/
theorem fresh_ip_configured {mtu : Usize} (ip : StackEffect.StackIp R0 MB0) (short : mtu.val ≤ 65535)
    (mtuHeld : ip.host.config.mtu = mtu) (mtu6 : ip.host.link_mtu6 = 0#u32) :
    ∃ w out, IpEffect.ConfiguredRun (ipMem R0 MB0) ip out w := by
  obtain ⟨p4, p6, bounds, _⟩ := StackDifftest.payload_limits_bounds mtu short
  let witness : IpEffect.ConfiguredWitness := ⟨p4, p6, mtu, p4, p6⟩
  refine ⟨witness, { ip with host := { IpEffect.clearedHost ip.host with payload_max := (p4, p6) } }, ?_⟩
  refine ⟨by rw [mtuHeld]; exact bounds, ?_, bounds, rfl⟩
  simp [fictionet_layer_ip.Host.mtu6, IpEffect.clearedHost, witness, mtuHeld, mtu6]

/-- `Stack::new` always answers. It makes a stack exactly at an MTU of 68 octets or more that the message
and the data room of its arenas suit, with a hardware address a station may have; the starting time does not
matter. -/
theorem stack_new_answers (R0 MB0 : Usize) (medium : fictionet_layer_link.Medium) (address : Array U8 6#usize)
    (mtu : Usize) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : U64) :
    ∃ made, Stack.new R0 MB0 medium address mtu sources ipv4Ids now = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ LinkEffect.isInvalidEthAddress medium address = false ∧
        RoomsSuit (MB0.val / 4) (IpEffect.dataIn R0.val) mtu.val) := by
  rw [StackEffect.new_eq, LinkEffect.max_device_mtu_eq, Std.bind_ok]
  have most : (UScalar.cast .Usize 65535#u32 : Usize).val = 65535 := by rw [U32.cast_Usize_val_eq]; rfl
  by_cases long : mtu > (UScalar.cast .Usize 65535#u32 : Usize)
  · have long' : 65535 < mtu.val := by rw [← most]; exact long
    refine ⟨none, by simp only [lift, Std.bind_ok, long, ↓reduceIte], ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun ⟨_, _, rooms⟩ => by have := rooms.holds; have := rooms.message; omega
  have short : mtu.val ≤ 65535 := by
    have : ¬ (UScalar.cast .Usize 65535#u32 : Usize).val < mtu.val := long
    omega
  have cast : (UScalar.cast .U32 mtu : U32).val = mtu.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [lift, Std.bind_ok, long, ↓reduceIte]
  obtain ⟨made, linkRun, linkMade⟩ := StackEffect.link_layer_answers medium address (UScalar.cast .U32 mtu) sources
  rw [cast] at linkMade
  rw [linkRun, Std.bind_ok]
  cases made with
  | none =>
    refine ⟨none, rfl, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at linkMade ⊢
    exact fun ⟨low, station, _⟩ => linkMade ⟨low, short, station⟩
  | some link =>
  obtain ⟨low, _, station⟩ := linkMade.mp rfl
  obtain ⟨made, ipRun, ipMade⟩ := StackDifftest.ip_layer_answers R0 MB0 mtu ipv4Ids.seed
  simp only [ipRun, Std.bind_ok]
  cases made with
  | none =>
    refine ⟨none, rfl, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at ipMade ⊢
    exact fun ⟨_, _, rooms⟩ => ipMade ⟨low, rooms⟩
  | some ip =>
  have rooms := (ipMade.mp rfl).2
  obtain ⟨arenas, _, linkNew⟩ := StackEffect.link_layer_new linkRun
  obtain ⟨_, _, _, noAddrs, noBroadcasts, noNeighbours, noUsed, noOwn, _, _, noArp⟩ :=
    link_new_initial_fields arenas medium address sources _ link linkNew
  obtain ⟨_, config, _, _, _, readConfig, ipNew⟩ := StackDifftest.configuredIpLimits_of_ip_layer ipRun
  have configEq : config = initStackIpConfig mtu false ipv4Ids.seed :=
    Result.ok_injective (readConfig.symm.trans (keyed_ip_config_initial mtu ipv4Ids.seed))
  subst config
  obtain ⟨noV4, noV6, config, _, noOwed, noR4, noR6, last4, until4, last6, until6,
    sixLen, sixGw, sixRouter, sixChanges, linkMtu⟩ := ip_new_initial_fields mtu ip ipNew
  obtain ⟨_, configuredIp, cfg⟩ := fresh_ip_configured ip short (by rw [config]; rfl) linkMtu
  have ipCfgRun := IpEffect.configured_of_run _ _ _ cfg
  have ipCfgV4 : configuredIp.host.v4_len = 0#usize := by rw [cfg.outEq]; exact noV4
  have ipCfgV6 : configuredIp.host.v6_len = 0#usize := by rw [cfg.outEq]; exact noV6
  have ip6Run := ip_configure6_empty_on_fresh configuredIp now ipCfgV6
    (by rw [cfg.outEq]; exact noOwed)
    (by rw [cfg.outEq]; change ip.host.config.gateway6 = 0#u128; rw [config]; rfl)
    (by rw [cfg.outEq]; rfl) (by rw [cfg.outEq]; rfl)
    (by rw [cfg.outEq]; exact sixLen) (by rw [cfg.outEq]; exact sixGw)
    (by rw [cfg.outEq]; exact sixRouter) (by rw [cfg.outEq]; exact sixChanges)
  let active := LinkEffect.advancedLink link now
  let ip6 := { configuredIp with host := { configuredIp.host with six :=
      { configuredIp.host.six with changes := 1#u64 } } }
  let before : Stack R0 MB0 :=
    { last_now := now, link_due := core.num.U64.MAX, config_gen := 1#u64, generation := 0#u64
      sources := (0#u32, 0#u128), addresses := fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
      sizes := (0#usize, 0#usize), link := active, ip := ip, turn := fictionet_core.layer.Turn.First }
  have ip6Step : fictionet_layer_ip.Ip.configure6 (ipMem R0 MB0) configuredIp before.last_now
      (initEmptySlice fictionet_layer_ip.Cidr6) fictionet_layer_ip.given.Routing.NONE.gateway6 = ok ip6 := by
    rw [show fictionet_layer_ip.given.Routing.NONE.gateway6 = 0#u128 from by unfold fictionet_layer_ip.given.Routing.NONE; rfl]
    exact ip6Run
  obtain ⟨copied, copiedRun⟩ := standard_empty_stack_copied ({ before with ip := ip6 } : Stack R0 MB0)
    ipCfgV4 ipCfgV6
  have gateway : gatewayWritten configuredIp.host fictionet_layer_ip.given.Routing.NONE.gateway4 =
      configuredIp.host := by
    have zero : fictionet_layer_ip.given.Routing.NONE.gateway4 = 0#u32 := by
      unfold fictionet_layer_ip.given.Routing.NONE; rfl
    rw [cfg.outEq, zero]
    unfold gatewayWritten
    cases h : ip.host
    simp only [h] at config
    rw [config]
    rfl
  have unsetCfg : configuredIp.host.redirect4_set = false := by rw [cfg.outEq]; rfl
  have host : ({ ip.host with v4_len := 0#usize }) = ip.host := by
    cases h : ip.host
    simp only [h] at noV4
    subst noV4
    rfl
  have hc0 : ∀ v4 n4, Stack.configure_loop0 v4 n4 active 0#usize = ok
      (active.medium, active.receive_limit, active.device_mtu, active.address, active.addresses,
       active.addresses_len, active.ipv4_broadcasts, active.broadcasts_capacity, active.broadcasts_len,
       active.neighbours, active.neighbours_used, active.neighbour_hint, active.keep_ms,
       active.unreachable_ms, active.resolution_serial, active.nd, active.owed, active.owed_start,
       active.owed_len, active.owed_up, active.owed_up_start, active.owed_up_len,
       active.upward_notices, active.now, active.due, active.arp_due, active.deferred,
       active.last_deferral, active.prior_deferral) := by
    intro v4 n4
    rw [StackEffect.configure_loop0_eq]; simp [active, LinkEffect.advancedLink, noAddrs]
  have hc2 : Stack.configure_loop2 (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6)
      now 0#usize active 0#usize = ok
      (active.medium, active.receive_limit, active.device_mtu, active.address, active.addresses,
       active.addresses_len, active.ipv4_broadcasts, active.broadcasts_capacity, active.broadcasts_len,
       active.neighbours, active.neighbours_used, active.neighbour_hint, active.keep_ms,
       active.unreachable_ms, active.resolution_serial, active.nd.own, active.nd.own_len,
       active.nd.cache, active.nd.routers, active.nd.base_reachable_ms, active.nd.reachable_ms,
       active.nd.retrans_ms, active.nd.cur_hop_limit, active.nd.link_mtu, active.nd.dad_transmits,
       active.nd.solicitations, active.nd.solicit_at, active.nd.random, active.nd.nonces,
       active.nd.generation, active.nd.router_told, active.nd.router_next, active.nd.dests,
       active.nd.enabled, active.nd.enabled_at, active.nd.rs_delay, active.nd.last_rs,
       active.nd.ns_unheld, active.nd.dest_next, active.owed, active.owed_start, active.owed_len,
       active.owed_up, active.owed_up_start, active.owed_up_len, active.upward_notices, active.now,
       active.due, active.arp_due, active.deferred, active.last_deferral, active.prior_deferral) := by
    rw [StackEffect.configure_loop2_eq]; simp [active, LinkEffect.advancedLink, noOwn]
  have hc1 : Stack.configure_loop1 (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4)
      0#usize ip.host active 0#usize (Array.repeat 4#usize 0#u32) 0#usize 0#usize =
      ok (ip.host, active, Array.repeat 4#usize 0#u32, 0#usize) := by
    rw [StackEffect.configure_loop1_eq]
    simp
  have hc3 : Stack.configure_loop3 (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6)
      now 0#usize active 0#usize = ok active := by
    rw [StackEffect.configure_loop3_eq]
    simp
  let out := if copied.link.due < copied.link.arp_due then
      { copied with link_due := copied.link.due }
    else { copied with link_due := copied.link.arp_due }
  have sync : Stack.sync_link_due copied = ok out := by
    rw [StackEffect.sync_link_due_eq]
    dsimp only [out]
    split <;> rfl
  have setup : ∃ s, Stack.configure before (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4)
      0#usize (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#usize fictionet_layer_ip.given.Routing.NONE = ok (true, s) := by
    refine ⟨out, ?_⟩
    rw [fictionet_stack.Stack.configure]
    refine runThen initial_address_count (runThen initial_address_count
      (runThen (empty_prefix _) (runThen (empty_prefix _) (runThen empty_addresses_valid ?_))))
    simp only [↓reduceIte]
    refine runThen (take_redirect4_unset ip now (ip_new_redirect_unset ipNew)) ?_
    refine runThen (hc0 _ _) (runThen (StackEffect.kept_addrs4_none (link := active) noAddrs _ _) ?_)
    rw [host]
    refine runThen hc1 ?_
    refine runThen (empty_prefix _) (runThen (LinkLayerTop.has_no_ipv4_broadcasts active noBroadcasts _ rfl)
      (runThen (a := active) rfl (runThen hc2 (runThen hc3 ?_))))
    refine runThen (install_routes_none_id ip.host noR4 noR6 last4 until4 last6 until6)
      (runThen ipCfgRun (runThen (set_gateway4_settled unsetCfg (by rw [cfg.outEq]; exact noOwed) gateway)
        (runThen (empty_prefix _) (runThen ip6Step (runThen copiedRun (runThen sync rfl))))))
  obtain ⟨stack, setupRun⟩ := setup
  refine ⟨some stack, ?_, by simp [low, station, rooms]⟩
  simp only [LinkEffect.advance_eq, Std.bind_ok]
  change (do
    let (_, st) ← Stack.configure before (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4)
      0#usize (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#usize fictionet_layer_ip.given.Routing.NONE
    ok (some st)) = _
  rw [setupRun]
  simp


/-- On the default arenas (7172 octets of reassembly, 6000 of messages) `Stack::new` makes a stack at every MTU
of 68 to 1500 octets, with a hardware address a station may have. -/
theorem standard_stack_constructor (medium : fictionet_layer_link.Medium) (address : Array U8 6#usize)
    {mtu : Usize} (low : 68 ≤ mtu.val) (high : mtu.val ≤ 1500) (sources : fictionet_layer_link.Sources) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (now : U64)
    (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ stack, Stack.new 7172#usize 6000#usize medium address mtu sources ipv4Ids now = ok (some stack) := by
  have message : (6000#usize : Usize).val / 4 = 1500 := by decide
  have data : IpEffect.dataIn (7172#usize : Usize).val = 1480 := by decide
  obtain ⟨made, run, suits⟩ := stack_new_answers 7172#usize 6000#usize medium address mtu sources ipv4Ids now
  rw [message, data] at suits
  obtain ⟨stack, rfl⟩ := Option.isSome_iff_exists.mp
    (suits.mpr ⟨low, valid, high, by decide, by omega, fun _ => by decide⟩)
  exact ⟨stack, run⟩

end StackGlue.Poll
