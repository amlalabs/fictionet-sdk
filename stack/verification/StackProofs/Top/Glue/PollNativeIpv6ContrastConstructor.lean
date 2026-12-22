import StackProofs.Top.Glue.PollStandardStackConstructor

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_link
open LinkLayerState
open TableProofs (ok_of_spec)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

private def defaultLinkLayout : memory.Layout :=
  ⟨4#usize, 8#usize, 4#usize, 8#usize, 2#usize, 8#usize, 8#usize, 16#usize, 32#usize⟩

private theorem linkOwedPlaces :
    memory.owed_up_places 16#usize 8#usize 8#usize = ok 32#usize := by
  have places : core.num.Usize.saturating_add
      (core.num.Usize.saturating_add 16#usize 8#usize) 8#usize = 32#usize := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have large : 32 ≤ Usize.max := by scalar_tac
    change min Usize.max (min Usize.max (16 + 8) + 8) = 32
    rw [Nat.min_eq_right (by omega : 16 + 8 ≤ Usize.max), Nat.min_eq_right (by omega : 16 + 8 + 8 ≤ Usize.max)]
  simp only [memory.owed_up_places, lift, Std.bind_ok, places]

private theorem default_link_layout :
    memory.layout memory.Config.DEFAULT = ok defaultLinkLayout := by
  simp only [memory.layout, memory.Config.DEFAULT, ADDRESSES, NEIGHBOURS, nd.ADDRESSES6, nd.NEIGHBOURS6,
    nd.ROUTERS6, nd.DESTS6, OWED, OWED_UP, memory.at_least_one, memory.at_least_two, ↓reduceIte,
    show (8#usize : Usize) ≠ 0#usize by decide, show ¬ (2#usize : Usize) < 2#usize by decide,
    Std.bind_ok, linkOwedPlaces, defaultLinkLayout]

private theorem default_link_arenas_fit (arenas : ArrayArenas) :
    memory.Arenas.fit Mem arenas defaultLinkLayout = ok true := by
  have length {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.len = n := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice, a.property]
  simp only [memory.Arenas.fit, array_as_ref_eq, Std.bind_ok, length, defaultLinkLayout, linkOwedPlaces]
  simp

private theorem default_nd_construction (arenas : ArrayArenas) (sources : Sources) :
    ∃ state, nd.Nd.new Mem sources.nd sources.dad arenas.own arenas.neighbours6 arenas.routers6
      arenas.destinations6 576#u32 = ok state := by
  obtain ⟨random, into, randOk⟩ := LinkEffect.Nd.into_stream_spec sources.nd
  obtain ⟨reachable, next, sample, _⟩ := LinkEffect.Nd.sample_from_spec random nd.REACHABLE_TIME_MS
    (by simp [nd.REACHABLE_TIME_MS, U32.max, U32.numBits, UScalarTy.numBits]) randOk
  obtain ⟨nonce, dad, _⟩ := LinkEffect.Nd.dad_into_stream_spec sources.dad
  obtain ⟨own, ownFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Own.Insts.CoreCloneClone arenas.own.to_slice nd.NO_OWN (own_clone_eq _))
  obtain ⟨cache, cacheFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
      nd.NO_NEIGHBOUR6 (nb6_clone_eq _))
  obtain ⟨routers, routersFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Router6.Insts.CoreCloneClone arenas.routers6.to_slice
      nd.NO_ROUTER6 (router6_clone_eq _))
  obtain ⟨dests, destsFill, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec nd.Dest6.Insts.CoreCloneClone arenas.destinations6.to_slice
      nd.NO_DEST6 (dest6_clone_eq _))
  unfold nd.Nd.new
  simp [into, sample, dad, array_as_mut_eq, ownFill, cacheFill, routersFill, destsFill]

/-- At the 576-byte MTU the array-backed link constructor accepts
bare IP and Ethernet with a valid hardware address. -/
private theorem contrast_link_constructor_576
    (medium : Medium) (address : Array U8 6#usize) (sources : Sources)
    (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ link, fictionet_stack.link_layer medium address 576#u32 sources = ok (some link) := by
  unfold fictionet_stack.link_layer
  unfold memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays
  simp only [Std.bind_ok]
  generalize arenasEq : ({
    addresses := Array.repeat 4#usize 0#u32
    broadcasts := Array.repeat 4#usize 0#u32
    neighbours := Array.repeat 8#usize NO_NEIGHBOUR
    own := Array.repeat 4#usize nd.NO_OWN
    neighbours6 := Array.repeat 8#usize nd.NO_NEIGHBOUR6
    routers6 := Array.repeat 2#usize nd.NO_ROUTER6
    destinations6 := Array.repeat 8#usize nd.NO_DEST6
    owed := Array.repeat 8#usize NOTHING_OWED
    owed_up := Array.repeat 32#usize NOTHING_UP } : ArrayArenas) = arenas
  clear arenasEq
  change ∃ link, Link.new Mem memory.Config.DEFAULT arenas medium address
    sources 576#u32 = ok (some link)
  obtain ⟨nd, madeNd⟩ := default_nd_construction arenas sources
  obtain ⟨neighbours, fillNeighbours, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice NO_NEIGHBOUR (nb_clone_eq _))
  obtain ⟨up, fillUp, _, _⟩ := LinkStationSend.ok_of_spec
    (core.slice.Slice.fill.spec OwedUp.Insts.CoreCloneClone arenas.owed_up.to_slice NOTHING_UP (up_clone_eq _))
  let link := LinkEffect.newLink arenas medium address 576#u32 nd (arrayMutBack arenas.neighbours neighbours)
    (arrayMutBack arenas.owed_up up) memory.Config.DEFAULT.addresses memory.Config.DEFAULT.upward_notices
    memory.Config.DEFAULT.unreachable_ms
  refine ⟨link, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.created (layout := defaultLinkLayout)
    (ndState := nd) (nbSlice := arenas.neighbours.to_slice) (nbBack := arrayMutBack arenas.neighbours)
    (nbFilled := neighbours) (upSlice := arenas.owed_up.to_slice) (upBack := arrayMutBack arenas.owed_up)
    (upFilled := up) default_link_layout (default_link_arenas_fit arenas) ?_ ?_ ?_ valid
    madeNd rfl fillNeighbours rfl fillUp ?_)⟩
  · simp [memory.Config.DEFAULT, UNREACHABLE_DEFAULT_MS]
  · decide
  · decide
  · constructor <;> rfl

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

/-- At the 576-byte MTU, configuring the IP layer succeeds and
computes both payload limits. -/
private theorem contrast_ip_configured_576 (ip : StackEffect.StackIp R0 MB0)
    (mtu : ip.host.config.mtu = 576#usize) (mtu6 : ip.host.link_mtu6 = 0#u32) :
    ∃ w out, IpEffect.ConfiguredRun (ipMem R0 MB0) ip out w := by
  obtain ⟨payload, bounds, _⟩ := ok_of_spec
    (IpLayerHost.payload_limits_spec 576#usize (by decide) (by decide))
  let cleared := IpEffect.clearedHost ip.host
  let witness : IpEffect.ConfiguredWitness :=
    ⟨payload.1, payload.2, 576#usize, payload.1, payload.2⟩
  refine ⟨witness, { ip with host := { cleared with payload_max := payload } }, ?_⟩
  refine ⟨by rw [mtu]; exact bounds, ?_, bounds, ?_⟩
  · simp [fictionet_layer_ip.Host.mtu6, IpEffect.clearedHost, witness, mtu, mtu6]
  · cases payload
    rfl

/-- The actual initial stack construction succeeds at MTU 576 for
both supported media when the hardware address meets the link condition. -/
theorem native_stack_constructor_576
    (medium : fictionet_layer_link.Medium) (address : Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (now : U64)
    (valid : LinkEffect.isInvalidEthAddress medium address = false) :
    ∃ stack, Stack.new R0 MB0 medium address 576#usize sources now = ok (some stack) := by
  obtain ⟨link, linkRun⟩ := contrast_link_constructor_576 medium address sources valid
  obtain ⟨limits, limitsRun, limitsValid1500⟩ := StackDifftest.standard_limits_valid
  obtain ⟨_, _, dataPlusHeader, limits1500⟩ := IpLayerLimitsValid.limits_valid_true.mp limitsValid1500
  have mtuFits : (576#usize : Usize) ≤ limits.message_bytes :=
    (show (576#usize : Usize) ≤ 1500#usize by decide).trans limits1500.msgBytesLo
  have reassemblyFits : IpEffect.buildEmtuR 576#usize ≤ dataPlusHeader := by
    change (IpEffect.buildEmtuR 576#usize).val ≤ dataPlusHeader.val
    rw [IpEffect.buildEmtuR_val]
    have dataFits := limits1500.dataFits
    exact (show max (576#usize : Usize).val 576 ≤ max (1500#usize : Usize).val 576 by decide).trans dataFits
  have limitsValid := IpEffect.limits_valid_of_fields (mtu := 576#usize)
    (by unfold fictionet_layer_ip.LENGTH_MAX; decide) limits1500.halfUsizeCall limits1500.messagesPos limits1500.messagesBound mtuFits
    limits1500.msgBytesHi limits1500.layoutCall limits1500.dataPlusHdrCall limits1500.slotsPos reassemblyFits
    (by show IpLayerReassembles.data6Of 576 ≤ _; unfold IpLayerReassembles.data6Of; simp)
  obtain ⟨ip, _, ipRun, _, _⟩ :=
    StackDifftest.ip_layer_some_of_limits_valid R0 MB0 576#usize 1500#usize 1480#usize limits
        StackDifftest.standard_message StackDifftest.standard_data limitsRun limitsValid
        (by decide)
  have linkFields := linkRun
  unfold link_layer at linkFields
  obtain ⟨arenas, _, linkNew⟩ := Library.bind_ok_inv linkFields
  obtain ⟨_, _, _, noAddrs, noBroadcasts, noNeighbours, noUsed, noOwn, _, _, noArp⟩ :=
    link_new_initial_fields arenas medium address sources 576#u32 link linkNew
  obtain ⟨_, config, _, _, _, readConfig, ipNew⟩ := StackDifftest.configuredIpLimits_of_ip_layer ipRun
  have configEq : config = initStackIpConfig 576#usize false :=
    Result.ok_injective (readConfig.symm.trans (show fictionet_layer_ip.Config.new 576#usize =
      ok (initStackIpConfig 576#usize false) from rfl))
  subst config
  obtain ⟨noV4, noV6, config, _, noOwed, noR4, noR6, last4, until4, last6, until6,
    sixLen, sixGw, sixRouter, sixChanges, linkMtu⟩ := ip_new_initial_fields 576#usize ip ipNew
  have mtu : ip.host.config.mtu = 576#usize := by rw [config]; rfl
  obtain ⟨_, configuredIp, cfg⟩ := contrast_ip_configured_576 ip mtu linkMtu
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
  have cast : (UScalar.cast .U32 576#usize : U32) = 576#u32 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    decide
  have fits : ¬ (576#usize : Usize) > (UScalar.cast .Usize 65535#u32 : Usize) := by
    change ¬ (UScalar.cast .Usize 65535#u32 : Usize).val < 576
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

#print axioms native_stack_constructor_576

end StackGlue.Poll
