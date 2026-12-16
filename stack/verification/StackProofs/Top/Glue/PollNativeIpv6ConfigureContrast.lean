import StackProofs.Top.Glue.PollEntryIpConfigure6StaticOwed
import StackProofs.Top.Glue.PollStandardStackConstructor
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Effect.AddressCount
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixOps
import StackProofs.Top.Glue.PollNativeIpv6AssignedContrast
import StackProofs.Top.Glue.PollNativeIpv6ContrastConstructor
import StackProofs.Top.Glue.PollEntryLinkNoticeReachability
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack
open fictionet_layer_link (Link)
open IpLayerQueue IpLayerSix IpLayerSend IpLayerReconfig
open FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem linkMem)
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem native_validate_ipv6_loop (addrs : Slice Cidr6)
    (valid : ∀ e ∈ addrs.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) :
    ∀ (fuel : Nat) (index : Usize), addrs.length - index.val = fuel →
      Ip.addrs_valid_loop1 addrs true index = ok true := by
  intro fuel
  induction fuel with
  | zero =>
    intro index left
    have past : ¬ index < addrs.len := by
      change ¬ index.val < addrs.length
      omega
    rw [Ip.addrs_valid_loop1]
    simp [past]
  | succ fuel ih =>
    intro index left
    have inside : index < addrs.len := by
      change index.val < addrs.length
      omega
    obtain ⟨cidr, get, cidrEq⟩ := ok_of_spec (Slice.index_usize_spec addrs index inside)
    have member : cidr ∈ addrs.val := by
      rw [cidrEq]
      exact List.getElem_mem _
    obtain ⟨prefixBound, unicast, nonzero, nonloop⟩ := valid cidr member
    obtain ⟨top, readTop, topValue⟩ :=
      ok_of_spec (show cidr.address >>> 120#i32 ⦃ top => top.val = cidr.address.val / 2 ^ 120 ⦄ by
        step as ⟨top, topValue, _⟩
        rw [topValue, Nat.shiftRight_eq_div_pow])
    have checks : ¬ (cidr.«prefix» > 128#u8) ∧ top ≠ 255#u128 ∧
        cidr.address ≠ 0#u128 ∧ cidr.address ≠ 1#u128 := by
      refine ⟨by scalar_tac, ?_, ?_, ?_⟩
      · intro same
        apply unicast
        rw [← topValue, same]
        rfl
      · intro same
        exact nonzero (congrArg UScalar.val same)
      · intro same
        exact nonloop (congrArg UScalar.val same)
    obtain ⟨next, advance, nextValue⟩ :=
      ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    rw [Ip.addrs_valid_loop1]
    simp only [inside, decide_true, Bool.and_true, ↓reduceIte, get, Std.bind_ok,
      readTop, checks.1, checks.2.1, checks.2.2.1, checks.2.2.2, decide_false, Bool.false_or, Bool.false_eq_true, advance]
    have nextIndex : next.val = index.val + 1 := by simpa using nextValue
    exact ih next (by omega)

/-- Native address validation accepts an IPv6-only configuration with valid
configured entries, independent of the effective MTU. -/
theorem native_addrs_valid_ipv6_only {R MB : Usize} (addrs : Slice Cidr6)
    (valid : ∀ e ∈ addrs.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) :
    Ip.addrs_valid (ipMem R MB) (initEmptySlice Cidr4) addrs = ok true := by
  have noV4 : Ip.addrs_valid_loop0 (initEmptySlice Cidr4) true 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0]
    simp [initEmptySlice, Slice.len]
  rw [Ip.addrs_valid, noV4, Std.bind_ok]
  exact native_validate_ipv6_loop addrs valid _ _ rfl

private theorem request_install_without_ipv6 (link : StackDriven.LinkState) (now : U64)
    (disabled : Link.ipv6_disabled linkMem link = ok true) (address : U128) :
    fictionet_layer_link.discovery.Link.request linkMem link now (.Install address false none none) =
      ok link := by
  unfold fictionet_layer_link.discovery.Link.request
  dsimp only
  unfold fictionet_layer_link.discovery.Link.install
  simp [disabled, (LinkLayerNdCore.is_multicast_spec address).1]

/-- All of the native Stack.configure install requests finish at the same
disabled link. The stack still proceeds to its separate IP table update. -/
theorem native_configure_loop2_ipv6_disabled
    (addrs : Array Cidr6 8#usize) (now : U64) (len : Usize)
    (link : StackDriven.LinkState) (disabled : Link.ipv6_disabled linkMem link = ok true)
    (bound : len.val ≤ 8) :
    Stack.configure_loop2 addrs now len link 0#usize = ok link := by
  have indexed : ∀ (fuel : Nat) (index : Usize), len.val - index.val = fuel →
      Stack.configure_loop2 addrs now len link index = ok link := by
    intro fuel
    induction fuel with
    | zero =>
      intro index left
      have done : ¬ index < len := by
        change ¬ index.val < len.val
        omega
      rw [StackEffect.configure_loop2_eq]
      simp [done]
    | succ fuel ih =>
      intro index left
      have more : index < len := by
        change index.val < len.val
        omega
      obtain ⟨cidr, read, _⟩ := ok_of_spec (Array.index_usize_spec addrs index (by scalar_tac))
      obtain ⟨next, advance, nextValue⟩ :=
        ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextIndex : next.val = index.val + 1 := by simpa using nextValue
      rw [StackEffect.configure_loop2_eq]
      simp only [more, ↓reduceIte, read, Std.bind_ok,
        request_install_without_ipv6 link now disabled cidr.address, advance]
      exact ih next (by omega)
  exact indexed _ _ rfl

private theorem native_configure_count {n : Usize} (bound : n.val ≤ 8) :
    address_count n = ok n := by
  unfold address_count
  rw [StackEffect.iface_max_addr_count_eq, Std.bind_ok]
  split
  · rfl
  · congr 1
    apply UScalar.eq_of_val_eq
    scalar_tac

private theorem native_configure_slice {C : Type} (a : Array C 8#usize) {n : Usize} (bound : n.val ≤ 8) :
    ∃ prefixSlice, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice C)) a { «end» := n } = ok prefixSlice ∧
      prefixSlice.val = a.val.take n.val := by
  obtain ⟨prefixSlice, read, value⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n }
      a.to_slice (by simpa [Slice.length, Array.val_to_slice, a.property] using bound))
  refine ⟨prefixSlice, read, ?_⟩
  simpa [Array.val_to_slice, List.slice] using value.1

private theorem native_configure_empty_prefix {C : Type} {n : Usize} (a : Array C n) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice C)) a { «end» := 0#usize } = ok (initEmptySlice C) := by
  obtain ⟨part, run, value⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
      a.to_slice (by simp [Slice.length, Array.val_to_slice]))
  change core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice = _
  rw [run]
  congr 1
  apply Slice.ext
  rw [value.1]
  simp [initEmptySlice, List.slice]

private theorem empty_link4_configure_head (link : StackDriven.LinkState)
    (empty : link.addresses_len = 0#usize) :
    ∃ packed, Stack.configure_loop0 link = ok packed ∧ unpackLoop0 packed = link := by
  let packed :=
    (link.medium, link.receive_limit, link.device_mtu, link.address,
      link.addresses, link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity,
      link.broadcasts_len, link.neighbours, link.neighbours_used, link.neighbour_hint,
      link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd, link.owed,
      link.owed_start, link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
      link.upward_notices, link.now, link.due, link.arp_due, link.deferred, link.last_deferral,
      link.prior_deferral)
  exact ⟨packed, by rw [StackEffect.configure_loop0_eq]; simp [packed, empty], rfl⟩

private theorem empty_link6_configure_tail (link : StackDriven.LinkState)
    (empty : link.nd.own_len = 0#usize) (addrs : Array Cidr6 8#usize) (now : U64) (len : Usize) :
    ∃ packed, Stack.configure_loop3 addrs now len link 0#usize = ok packed ∧ unpackLoop3 packed = link := by
  let packed :=
    (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses,
      link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
      link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms, link.unreachable_ms,
      link.resolution_serial, link.nd.own, link.nd.own_len, link.nd.cache, link.nd.routers,
      link.nd.base_reachable_ms, link.nd.reachable_ms, link.nd.retrans_ms, link.nd.cur_hop_limit,
      link.nd.link_mtu, link.nd.dad_transmits, link.nd.solicitations, link.nd.solicit_at,
      link.nd.random, link.nd.nonces, link.nd.generation, link.nd.router_told, link.nd.router_next,
      link.nd.dests, link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
      link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
      link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now, link.due,
      link.arp_due, link.deferred, link.last_deferral, link.prior_deferral)
  exact ⟨packed, by rw [StackEffect.configure_loop3_eq]; simp [packed, empty], rfl⟩

/-- Exact readback of an IPv6-only native configuration before any synthetic
Assigned input. The address validator and all configure stages have run. -/
structure NativeIpv6OnlyConfigure {R MB : Usize} (before after : Stack R MB)
    (addrs : Array Cidr6 8#usize) (len : Usize) : Prop where
  run : Stack.configure before (Array.repeat 8#usize NO_CIDR4) 0#usize addrs len Routing.NONE =
    ok (true, after)
  bounds : IpLiveBounds after.ip
  tableLength : after.ip.host.six.len = len
  table : after.ip.host.six.addresses.val.take len.val = addrs.val.take len.val
  assigned : after.ip.host.six.assigned.val.take len.val = List.replicate len.val false
  deprecated : after.ip.host.six.deprecated.val.take len.val = List.replicate len.val false
  held : liveAddrs6 after.ip = []
  owed : Owes (ipMem R MB) after.ip.host.icmp []
  limit : after.ip.host.address_limits = before.ip.host.address_limits
  mtu : after.ip.host.config.mtu = before.ip.host.config.mtu

private theorem then_ok {A B : Type} {x : A} {call : Result A} {continuation : A → Result B}
    {out : Result B} (called : call = ok x) (continued : continuation x = out) :
    (do let a ← call; continuation a) = out := by
  rw [called, Std.bind_ok, continued]

/-- A native IPv6-only configuration composes the actual Link install and
retain loops with the independent native IP table commit. -/
theorem native_configure_ipv6_only {R MB : Usize} (before : Stack R MB)
    (addrs : Array Cidr6 8#usize) (len : Usize) (bound : len.val ≤ 8)
    (valid : ∀ e ∈ addrs.val.take len.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (empty4 : before.link.addresses_len = 0#usize) (noV4 : before.ip.host.v4_len = 0#usize)
    (gateway4 : before.ip.host.config.gateway4 = Routing.NONE.gateway4)
    (broadcasts : Link.set_ipv4_broadcasts linkMem before.link (initEmptySlice U32) = ok before.link)
    (routes : install_routes before.ip.host Routing.NONE = ok before.ip.host)
    (bounds : IpLiveBounds before.ip) (owed : Owes (ipMem R MB) before.ip.host.icmp [])
    {linkOut : StackDriven.LinkState}
    (linkStages : ∃ installed retained,
      Stack.configure_loop2 addrs before.last_now len before.link 0#usize = ok installed ∧
      Stack.configure_loop3 addrs before.last_now len installed 0#usize = ok retained ∧
      unpackLoop3 retained = linkOut) :
    ∃ after, NativeIpv6OnlyConfigure before after addrs len ∧ after.link = linkOut := by
  obtain ⟨v6, slice6, prefix6⟩ := native_configure_slice addrs bound
  have v6Len : v6.length = len.val := by
    simp [Slice.length, prefix6, addrs.property, Nat.min_eq_left bound]
  have v6Valid := native_addrs_valid_ipv6_only (R := R) (MB := MB) v6 (by rw [prefix6]; exact valid)
  obtain ⟨cleared, loop0, link0⟩ := empty_link4_configure_head before.link empty4
  obtain ⟨installed, retained, loop2, loop3, linkEq⟩ := linkStages
  obtain ⟨ip1, configured, _, bounds1, _, _, _, _, _, _, _, _, owed1, _⟩ :=
    apply_configured_exact bounds
  have configuredRun : Ip.configured (ipMem R MB) before.ip = ok ip1 := configured
  have firstOwed : Owes (ipMem R MB) ip1.host.icmp [] := owed1.symm ▸ owed
  obtain ⟨ip2, configured6, _, bounds2, length, _, _, _, table, assigned, deprecated, held, _, _, _, _, _, _, _, owed2, _⟩ :=
    apply_configure6_exact_static bounds1 firstOwed before.last_now v6 Routing.NONE.gateway6
  have configure6Run : Ip.configure6 (ipMem R MB) ip1 before.last_now v6 Routing.NONE.gateway6 = ok ip2 :=
    configured6
  have ip2Len : ip2.host.six.len = len := UScalar.eq_of_val_eq (by
    rw [length, v6Len, Nat.min_eq_left bound])
  let next0 : Stack R MB := { before with ip := ip2, link := unpackLoop3 retained }
  have noV4After : ip2.host.v4_len = 0#usize := by
    rw [(ip_configure6_keeps configure6Run).2.2.1, (ip_configured_keeps configuredRun).2.2.1, noV4]
  have noV6After : ip2.host.v6_len = 0#usize := by
    apply UScalar.eq_of_val_eq
    change ip2.host.v6_len.val = 0
    have heldLength := congrArg List.length held
    simpa [liveAddrs6, ip2.host.v6.property, Nat.min_eq_left bounds2.v6Len] using heldLength
  obtain ⟨copied, copiedRun⟩ := standard_empty_stack_copied next0 noV4After noV6After
  let after := if copied.link.due < copied.link.arp_due then
      { copied with link_due := copied.link.due }
    else { copied with link_due := copied.link.arp_due }
  have sync : Stack.sync_link_due copied = ok after := by
    rw [StackEffect.sync_link_due_eq]
    dsimp only [after]
    split <;> rfl
  have afterIp : after.ip = ip2 := by
    have same := (copied_preserves_layers copiedRun).2.1
    dsimp only [after]
    split <;> exact same
  have loop1 (link : StackDriven.LinkState) :
      Stack.configure_loop1 (Array.repeat 8#usize NO_CIDR4) 0#usize before.ip.host link
        (Array.repeat 4#usize 0#u32) 0#usize 0#usize =
      ok (before.ip.host, link, Array.repeat 4#usize 0#u32, 0#usize) := by
    rw [StackEffect.configure_loop1_eq]
    simp
  have reset : { before.ip.host with v4_len := 0#usize } = before.ip.host := by
    cases host : before.ip.host
    simpa [host] using noV4.symm
  have sameGateway : { before.ip.host with config := { before.ip.host.config with gateway4 := Routing.NONE.gateway4 } } =
      before.ip.host := by
    rw [← gateway4]
  have run : Stack.configure before (Array.repeat 8#usize NO_CIDR4) 0#usize addrs len Routing.NONE =
      ok (true, after) := by
    rw [StackEffect.configure_eq]
    refine then_ok (native_configure_count (by decide))
      (then_ok (native_configure_count bound) (then_ok (native_configure_empty_prefix _)
        (then_ok slice6 (then_ok v6Valid ?_))))
    simp only [↓reduceIte]
    refine then_ok loop0 ?_
    change (do
      let (host, link, bcasts, cnt) ← Stack.configure_loop1 (Array.repeat 8#usize NO_CIDR4)
        0#usize { before.ip.host with v4_len := 0#usize } (unpackLoop0 cleared)
        (Array.repeat 4#usize 0#u32) 0#usize 0#usize
      _) = _
    rw [reset, link0]
    refine then_ok (loop1 before.link) ?_
    refine then_ok (native_configure_empty_prefix _) (then_ok broadcasts (then_ok loop2 (then_ok loop3 ?_)))
    rw [sameGateway]
    exact then_ok routes (then_ok configuredRun (then_ok slice6
      (then_ok configure6Run (then_ok copiedRun (then_ok sync rfl)))))
  have configuredKeeps : ip1.host.address_limits = before.ip.host.address_limits ∧
      ip1.host.config.mtu = before.ip.host.config.mtu := by
    obtain ⟨_, call⟩ := IpEffect.configured_to_run _ _ _ configuredRun
    rw [call.outEq]
    exact ⟨rfl, rfl⟩
  have configure6Keeps : ip2.host.address_limits = ip1.host.address_limits ∧
      ip2.host.config.mtu = ip1.host.config.mtu := by
    unfold Ip.configure6 at configure6Run
    obtain ⟨⟨_, _⟩, _, apply⟩ := Library.bind_ok_inv configure6Run
    have same := ip_apply6_keeps_six_fit apply
    exact ⟨same.2.1, same.2.2⟩
  have afterLink : after.link = linkOut := by
    have same := (copied_preserves_layers copiedRun).1
    dsimp only [after]
    split <;> exact same.trans linkEq
  refine ⟨after, ⟨run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, afterLink⟩ <;> rw [afterIp]
  · exact bounds2
  · exact ip2Len
  · rw [← ip2Len, table, prefix6]
    rw [ip2Len, List.take_of_length_le]
    simp [List.length_take, addrs.property]
  · rwa [← ip2Len]
  · rwa [← ip2Len]
  · exact held
  · simpa using owed2
  · exact configure6Keeps.1.trans configuredKeeps.1
  · exact configure6Keeps.2.trans configuredKeeps.2

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "emptyMac" => (Array.repeat 6#usize 0#u8)

/-- Readback needed to configure a freshly constructed IPv6 contrast fixture. -/
structure NativeContrastFreshStack (before : Stack R0 MB0) (mtu : Usize) : Prop where
  noLink4 : before.link.addresses_len = 0#usize
  noLink6 : before.link.nd.own_len = 0#usize
  broadcasts : Link.set_ipv4_broadcasts linkMem before.link (initEmptySlice U32) = ok before.link
  linkMtu : before.link.device_mtu.val = mtu.val
  noIp4 : before.ip.host.v4_len = 0#usize
  gateway4 : before.ip.host.config.gateway4 = Routing.NONE.gateway4
  noRoutes : install_routes before.ip.host Routing.NONE = ok before.ip.host
  bounds : IpLiveBounds before.ip
  capacity : stackV6Cap before.ip = 4
  ipMtu : before.ip.host.config.mtu = mtu
  owed : Owes (ipMem R0 MB0) before.ip.host.icmp []

/-- Read the native Link and IP facts at a successful fresh bare-IP constructor. -/
theorem native_contrast_fresh_stack (sources : fictionet_layer_link.Sources) (now : U64)
    (mtu : Usize) (minMtu : 576 ≤ mtu.val) {before : Stack R0 MB0}
    (start : Stack.new R0 MB0 .Ip emptyMac mtu sources now = ok (some before)) :
    NativeContrastFreshStack before mtu := by
  obtain ⟨⟨arenas, link, _, linkNew, linkEq⟩, _, _, _, _, _, _, linkMtu, _, castMtu,
    ip, ip1, limits, limitsRead, limOk, ipNew, configured, ipEq, cfgEq, _⟩ :=
    stack_new_initial_parts .Ip emptyMac mtu sources now before start
  obtain ⟨_, _, _, noLink4, emptyBcast, noNeighbours, noUsed, noLink6, _, _, noArp⟩ :=
    link_new_initial_fields arenas .Ip emptyMac sources _ link linkNew
  have broadcasts : Link.set_ipv4_broadcasts linkMem before.link (initEmptySlice U32) = ok before.link := by
    rw [linkEq]
    exact set_ipv4_broadcasts_noop_on_fresh (LinkEffect.advancedLink link now)
      emptyBcast noNeighbours noUsed noArp (initEmptySlice U32) rfl
  obtain ⟨noV4, _, _, _, _, noR4, noR6, _, _, _, _, _, _, _, _, zeroMtu6⟩ :=
    ip_new_initial_fields mtu ip ipNew
  obtain ⟨_, configuredProof⟩ := IpEffect.configured_to_run _ _ _ configured
  have noIp4 : before.ip.host.v4_len = 0#usize := by
    rw [ipEq, configuredProof.outEq]; exact noV4
  have routes : install_routes before.ip.host Routing.NONE = ok before.ip.host := by
    apply install_routes_none_id
    · rw [ipEq, configuredProof.outEq]; exact noR4
    · rw [ipEq, configuredProof.outEq]; exact noR6
    · rw [ipEq, configuredProof.outEq]; rfl
    · simp [ipEq, configuredProof.outEq, IpEffect.clearedHost]
    · simp [ipEq, configuredProof.outEq, IpEffect.clearedHost]
    · simp [ipEq, configuredProof.outEq, IpEffect.clearedHost]
  obtain ⟨inv, _, _, _, _, _, _⟩ :=
    ip_native_evolved_inv_of_stack_ip_new mtu false limits ip ip1 (by omega) limOk ipNew configured
  rw [← ipEq] at inv
  have live := inv.nativeBounds
  have mtu6Eq : IpLayerPmtu.hostMtu6 before.ip.host = mtu.val := by
    have h0 : before.ip.host.link_mtu6 = 0#u32 := by rw [ipEq, configuredProof.outEq]; exact zeroMtu6
    simp [IpLayerPmtu.hostMtu6, h0, cfgEq, initStackIpConfig]
  have bounds : IpLiveBounds before.ip :=
    ⟨live.memLaws, live.v4Len, live.v6Len, live.routes4Len, live.routes6Len, live.sixLen,
      by rw [cfgEq]; exact minMtu, live.mtuLe,
      by rw [mtu6Eq]; exact minMtu, live.mtu6Le, live.icmpCountHalf⟩
  obtain ⟨expectedLimits, expectedRead, _⟩ := StackDifftest.standard_limits_valid
  have lua : StackDifftest.configuredIpLimits R0 MB0 = ok expectedLimits := by
    unfold StackDifftest.configuredIpLimits
    rw [StackDifftest.standard_message, Std.bind_ok, StackDifftest.standard_data, Std.bind_ok, expectedRead]
  have limitEq := Result.ok_injective (limitsRead.symm.trans lua)
  have addrLimit : before.ip.host.address_limits.2 = 4#usize := by
    cases (IpEffect.ip_new_effect (ipMem R0 MB0) _ _ _ _).mp ipNew with
    | created _ layoutCall _ _ _ _ hostEq _ =>
      obtain ⟨_, layout⟩ := IpEffect.layout_to_run _ _ layoutCall
      rw [ipEq, configuredProof.outEq, hostEq]
      exact layout.addresses6Eq.trans (by
        rw [limitEq, ← Result.ok_injective expectedRead]
        unfold fictionet_layer_ip.ADDRESSES
        rfl)
  refine ⟨by rw [linkEq]; exact noLink4, by rw [linkEq]; exact noLink6, broadcasts,
    by rw [linkMtu, castMtu], noIp4, by simp [cfgEq, initStackIpConfig, Routing.NONE], routes, bounds, ?_,
    by rw [cfgEq]; rfl, inv.owed⟩
  unfold stackV6Cap
  rw [addrLimit]
  rfl

private def oneIpv6Address : Cidr6 := ⟨2#u128, 128#u8⟩

private def oneIpv6Table : Array Cidr6 8#usize :=
  Array.make 8#usize (oneIpv6Address :: List.replicate 7 NO_CIDR6) (by decide)

private theorem one_ipv6_table_valid :
    ∀ e ∈ oneIpv6Table.val.take (1#usize : Usize).val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
  intro e mem
  change e ∈ [oneIpv6Address] at mem
  simp only [List.mem_singleton] at mem
  subst e
  decide

/-- From a native fresh 576-byte bare-IP stack and accepted IPv6-only configure,
an explicitly injected Assigned input installs the configured address. The
native post-state violates the unguarded IP configuration invariant, and the
input fails the reached Link notice condition at that exact device MTU. -/
theorem native_low_mtu_configure_then_synthetic_assigned
    (sources : fictionet_layer_link.Sources) (now : U64) :
    ∃ (cold configured : Stack R0 MB0) (after : StackDriven.IpState R0 MB0),
      Stack.new R0 MB0 .Ip emptyMac 576#usize sources now = ok (some cold) ∧
      NativeIpv6OnlyConfigure cold configured oneIpv6Table 1#usize ∧
      Ip.address6 (ipMem R0 MB0) configured.ip now (.Assigned 2#u128) = ok after ∧
      configured.link.device_mtu.val = 576 ∧ after.host.config.mtu = 576#usize ∧
      liveAddrs6 after = [oneIpv6Address] ∧
      ¬ NativeConfigOk after.host.config [] (liveAddrs6 after) [] [] ∧
      ¬ linkSixNoticeMtuOk configured.link.device_mtu (.Address (.Assigned 2#u128)) := by
  obtain ⟨cold, start⟩ := native_stack_constructor_576 .Ip emptyMac sources now rfl
  have fresh := native_contrast_fresh_stack sources now 576#usize (by decide) start
  have disabled : Link.ipv6_disabled linkMem cold.link = ok true := by
    rw [LinkEffect.ipv6_disabled_eq]
    have low : cold.link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU := by
      change cold.link.device_mtu.val < _
      rw [fresh.linkMtu]
      unfold fictionet_layer_link.nd.MIN_LINK_MTU
      decide
    rw [decide_eq_true low]
  have install := native_configure_loop2_ipv6_disabled oneIpv6Table cold.last_now 1#usize cold.link
    disabled (by decide)
  obtain ⟨retained, retain, sameLink⟩ := empty_link6_configure_tail cold.link fresh.noLink6 oneIpv6Table cold.last_now 1#usize
  obtain ⟨configured, committed, linkEq⟩ := native_configure_ipv6_only cold oneIpv6Table 1#usize (by decide)
    one_ipv6_table_valid fresh.noLink4 fresh.noIp4 fresh.gateway4 fresh.broadcasts fresh.noRoutes
    fresh.bounds fresh.owed ⟨cold.link, retained, install, retain, sameLink⟩
  have table : configured.ip.host.six.addresses.val.take configured.ip.host.six.len.val = [oneIpv6Address] := by
    rw [committed.tableLength, committed.table]
    rfl
  have index : 0 < configured.ip.host.six.len.val := by rw [committed.tableLength]; decide
  have atZero : configured.ip.host.six.addresses.val[0]? = some oneIpv6Address := by
    rw [← List.getElem?_take_of_lt index, table]
    rfl
  have wasFalse : configured.ip.host.six.assigned.val[0]? = some false := by
    rw [← List.getElem?_take_of_lt index, committed.tableLength, committed.assigned]
    rfl
  have valid : ∀ e ∈ configured.ip.host.six.addresses.val.take configured.ip.host.six.len.val,
      e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
    rw [committed.tableLength, committed.table]
    exact one_ipv6_table_valid
  obtain ⟨assigned, after, called, mark, installed⟩ :=
    native_address6_assigned_changes configured.ip now 2#u128 committed.bounds.memLaws committed.bounds.sixLen
      valid ⟨0, index, by rw [atZero]; rfl, wasFalse⟩ [] committed.owed committed.bounds.icmpCountHalf
  have markZero := mark 0
  rw [atZero] at markZero
  simp only [Option.map_some, index] at markZero
  change assigned.val[0]? = some true at markZero
  have assignedTake : assigned.val.take configured.ip.host.six.len.val = [true] := by
    rw [committed.tableLength]
    apply List.ext_getElem?
    intro index'
    cases index' with
    | zero => rw [List.getElem?_take_of_lt (by decide)]; exact markZero
    | succ _ => simp
  have deprecated : configured.ip.host.six.deprecated.val.take configured.ip.host.six.len.val = [false] := by
    rw [committed.tableLength, committed.deprecated]
    rfl
  let marked := { configured.ip.host.six with assigned }
  have assignedExact : assignedFrom marked 0 = [oneIpv6Address] := by
    unfold assignedFrom holdFrom placesOf
    change
      (((configured.ip.host.six.addresses.val.take configured.ip.host.six.len.val).zip
          ((assigned.val.take configured.ip.host.six.len.val).zip
            (configured.ip.host.six.deprecated.val.take configured.ip.host.six.len.val))).drop 0
        |>.filter (fun e => e.2.1 && decide (e.2.2 = false)) |>.map (·.1)) ++ _ = _
    rw [table, assignedTake, deprecated]
    rfl
  have cap : stackV6Cap configured.ip = 4 := by
    unfold stackV6Cap
    rw [committed.limit]
    exact fresh.capacity
  have installedExact :
      installedAssigned6 { configured.ip with host := { configured.ip.host with six := marked } } marked =
        [oneIpv6Address] := by
    change (assignedFrom marked 0).take (stackV6Cap configured.ip) = _
    rw [assignedExact, cap]
    rfl
  obtain ⟨view, viewRead, _, _, held⟩ := installed.addresses
  have viewEq : view = after.host.v6.to_slice := Result.ok_injective viewRead.symm
  have heldExact : liveAddrs6 after = [oneIpv6Address] := by
    rw [viewEq] at held
    simpa [liveAddrs6, Array.val_to_slice, installedExact, marked] using held
  have ipMtu : after.host.config.mtu = 576#usize := by
    have same : after.host.config.mtu = configured.ip.host.config.mtu := by rw [installed.shape]
    exact same.trans (committed.mtu.trans fresh.ipMtu)
  have linkMtu : configured.link.device_mtu.val = 576 := by
    rw [linkEq]
    exact fresh.linkMtu
  refine ⟨cold, configured, after, start, committed, called, linkMtu, ipMtu, heldExact, ?_, ?_⟩
  · intro ok
    have impossible := ok.mtu_ge
    rw [heldExact, ipMtu] at impossible
    exact (by decide : ¬ 1280 ≤ 576) impossible
  · simp [linkSixNoticeMtuOk, linkMtu]

#print axioms native_addrs_valid_ipv6_only
#print axioms native_configure_loop2_ipv6_disabled
#print axioms native_configure_ipv6_only
#print axioms native_low_mtu_configure_then_synthetic_assigned

end StackGlue.Poll
