import StackProofs.Effect.Stack.FreshIp
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Top.Glue.PollNativeSetGateway4Stages
import StackProofs.Top.Glue.PollStandardLinkConstructor
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Lemmas.IpLayerWitness
import StackProofs.Lemmas.IpLayerNew
import IpLayer.Lemmas.Pmtu
import IpLayer.Lemmas.Host.IsDirect4Loop

open Aeneas Aeneas.Std Result fictionet_stack
open TableProofs (ok_of_spec)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private theorem runThen {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) : (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem initial_address_count :
    address_count 0#usize = ok 0#usize := by
  have maximum : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
    unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
    obtain ⟨v, run, value⟩ := ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run, ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using value)
  unfold address_count
  rw [maximum, Std.bind_ok]
  simp only [show (0#usize < 8#usize) = true by decide, ↓reduceIte]

private theorem empty_prefix {α : Type} {n : Usize} (a : Array α n) :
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

private theorem empty_addresses_valid :
    fictionet_layer_ip.Ip.addrs_valid (ipMem R0 MB0)
      (initEmptySlice fictionet_layer_ip.Cidr4) (initEmptySlice fictionet_layer_ip.Cidr6) = ok true := by
  unfold fictionet_layer_ip.Ip.addrs_valid
  have valid4 : fictionet_layer_ip.Ip.addrs_valid_loop0 (initEmptySlice fictionet_layer_ip.Cidr4)
      true 0#usize = ok true := by
    rw [fictionet_layer_ip.Ip.addrs_valid_loop0]
    simp [initEmptySlice, Slice.len]
  have valid6 : fictionet_layer_ip.Ip.addrs_valid_loop1 (initEmptySlice fictionet_layer_ip.Cidr6)
      true 0#usize = ok true := by
    rw [fictionet_layer_ip.Ip.addrs_valid_loop1]
    simp [initEmptySlice, Slice.len]
  rw [valid4, Std.bind_ok, valid6]

/-- At the standard 1500-byte MTU, configuring the IP layer succeeds and
computes both payload limits. -/
theorem standard_ip_configured (ip : StackEffect.StackIp R0 MB0)
    (mtu : ip.host.config.mtu = 1500#usize) (mtu6 : ip.host.link_mtu6 = 0#u32) :
    ∃ w out, IpEffect.ConfiguredRun (ipMem R0 MB0) ip out w := by
  obtain ⟨payload, bounds, _⟩ := ok_of_spec
    (IpLayerHost.payload_limits_spec 1500#usize (by decide) (by decide))
  let cleared := IpEffect.clearedHost ip.host
  let witness : IpEffect.ConfiguredWitness :=
    ⟨payload.1, payload.2, 1500#usize, payload.1, payload.2⟩
  refine ⟨witness, { ip with host := { cleared with payload_max := payload } }, ?_⟩
  refine ⟨by rw [mtu]; exact bounds, ?_, bounds, ?_⟩
  · simp [fictionet_layer_ip.Host.mtu6, IpEffect.clearedHost, witness, mtu, mtu6]
  · cases payload
    rfl

/-- The actual initial stack construction succeeds at the standard MTU for
both supported media when the hardware address meets the link condition. -/
theorem standard_stack_constructor
    (medium : fictionet_layer_link.Medium) (address : Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (now : U64)
    (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ stack, Stack.new R0 MB0 medium address 1500#usize sources now = ok (some stack) := by
  obtain ⟨link, linkRun⟩ := standard_link_constructor medium address sources valid
  obtain ⟨limits, limitsRun, limitsValid⟩ := StackDifftest.standard_limits_valid
  obtain ⟨ip, _, ipRun, _, _⟩ :=
    StackDifftest.ip_layer_some_of_limits_valid R0 MB0 1500#usize 1500#usize 1480#usize limits
      StackDifftest.standard_message StackDifftest.standard_data limitsRun limitsValid
      (by decide)
  have linkFields := linkRun
  unfold link_layer at linkFields
  obtain ⟨arenas, _, linkNew⟩ := Library.bind_ok_inv linkFields
  obtain ⟨_, _, _, noAddrs, noBroadcasts, noNeighbours, noUsed, noOwn, _, _, noArp⟩ :=
    link_new_initial_fields arenas medium address sources 1500#u32 link linkNew
  obtain ⟨_, config, _, _, _, readConfig, ipNew⟩ := StackDifftest.configuredIpLimits_of_ip_layer ipRun
  have configEq : config = initStackIpConfig 1500#usize false :=
    Result.ok_injective (readConfig.symm.trans (show fictionet_layer_ip.Config.new 1500#usize =
      ok (initStackIpConfig 1500#usize false) from rfl))
  subst config
  obtain ⟨noV4, noV6, config, _, noOwed, noR4, noR6, last4, until4, last6, until6,
    sixLen, sixGw, sixRouter, sixChanges, linkMtu⟩ := ip_new_initial_fields 1500#usize ip ipNew
  have mtu : ip.host.config.mtu = 1500#usize := by rw [config]; rfl
  obtain ⟨_, configuredIp, cfg⟩ := standard_ip_configured ip mtu linkMtu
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
  have noBroadcastChange := set_ipv4_broadcasts_noop_on_fresh active noBroadcasts noNeighbours noUsed noArp
    (initEmptySlice U32) rfl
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
  have hc0 : Stack.configure_loop0 active = ok
      (active.medium, active.receive_limit, active.device_mtu, active.address, active.addresses,
       active.addresses_len, active.ipv4_broadcasts, active.broadcasts_capacity, active.broadcasts_len,
       active.neighbours, active.neighbours_used, active.neighbour_hint, active.keep_ms,
       active.unreachable_ms, active.resolution_serial, active.nd, active.owed, active.owed_start,
       active.owed_len, active.owed_up, active.owed_up_start, active.owed_up_len,
       active.upward_notices, active.now, active.due, active.arp_due, active.deferred,
       active.last_deferral, active.prior_deferral) := by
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
      0#usize ip.host active (Array.repeat 4#usize 0#u32) 0#usize 0#usize =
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
    refine runThen hc0 ?_
    rw [host]
    refine runThen hc1 ?_
    refine runThen (empty_prefix _) (runThen noBroadcastChange (runThen hc2 (runThen hc3 ?_)))
    refine runThen (install_routes_none_id ip.host noR4 noR6 last4 until4 last6 until6)
      (runThen ipCfgRun (runThen (set_gateway4_settled unsetCfg (by rw [cfg.outEq]; exact noOwed) gateway)
        (runThen (empty_prefix _) (runThen ip6Step (runThen copiedRun (runThen sync rfl))))))
  obtain ⟨stack, setupRun⟩ := setup
  refine ⟨stack, ?_⟩
  have cast : (UScalar.cast .U32 1500#usize : U32) = 1500#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  have fits : ¬ (1500#usize : Usize) > (UScalar.cast .Usize 65535#u32 : Usize) := by
    change ¬ (UScalar.cast .Usize 65535#u32 : Usize).val < 1500
    rw [U32.cast_Usize_val_eq]
    decide
  rw [StackEffect.new_eq, LinkEffect.max_device_mtu_eq, Std.bind_ok]
  simp only [lift, Std.bind_ok, cast, fits, ↓reduceIte, linkRun, ipRun, LinkEffect.advance_eq]
  change (do
    let (_, st) ← Stack.configure before (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4)
      0#usize (Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#usize fictionet_layer_ip.given.Routing.NONE
    ok (some st)) = _
  rw [setupRun]
  simp

#print axioms standard_stack_constructor

end StackGlue.Poll
