import LinkLayer.Top.HasIpv4Broadcasts
import StackProofs.Effect.Stack.KeptAddrs4
import StackProofs.Top.Glue.PollEntryIpConfigNative
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollStandardStackCopy
import StackProofs.Top.Glue.PollInitialIfaceReadback
import StackProofs.Effect.AddressCount
import StackProofs.Effect.Stack.FreshIp
import IpLayer.Lemmas.NativeApply6Owed
import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Lemmas.Host.StaticRouteSelection

/-! # An IPv6-only `Stack::configure` on a stack with no address

The addresses asked for stand in the IP layer's table, none of them reported
unique yet, and the link is what its own withdraw and install loops return. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack
open fictionet_layer_link (Link)
open IpLayerQueue IpLayerSix IpLayerSend IpLayerReconfig
open FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem linkMem)
open TableProofs (ok_of_spec)

set_option autoImplicit false

open LinkLayerForm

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
theorem native_configure_loop3_ipv6_disabled
    (addrs : Array Cidr6 8#usize) (now : U64) (len : Usize)
    (link : StackDriven.LinkState) (disabled : Link.ipv6_disabled linkMem link = ok true)
    (held : link.nd.own_len.val ≤ 4) (bound : len.val ≤ 8) :
    Stack.configure_loop3 addrs now len link 0#usize = ok link := by
  have indexed : ∀ (fuel : Nat) (index : Usize), len.val - index.val = fuel →
      Stack.configure_loop3 addrs now len link index = ok link := by
    intro fuel
    induction fuel with
    | zero =>
      intro index left
      have done : ¬ index < len := by
        change ¬ index.val < len.val
        omega
      rw [StackEffect.configure_loop3_eq]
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
      obtain ⟨place, placed⟩ := LinkLayerNdCore.own_place_spec link.nd cidr.address held
      rw [StackEffect.configure_loop3_eq]
      simp only [more, ↓reduceIte, read, Std.bind_ok, placed.run,
        request_install_without_ipv6 link now disabled cidr.address, ite_self, advance]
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

private theorem empty_link4_configure_head (addrs : Array Cidr4 8#usize) (len : Usize) (link : StackDriven.LinkState)
    (empty : link.addresses_len = 0#usize) :
    ∃ packed, Stack.configure_loop0 addrs len link 0#usize = ok packed ∧ unpackLoop0 packed = link := by
  let packed :=
    (link.medium, link.receive_limit, link.device_mtu, link.address,
      link.addresses, link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity,
      link.broadcasts_len, link.neighbours, link.neighbours_used, link.neighbour_hint,
      link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd, link.owed,
      link.owed_start, link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
      link.upward_notices, link.now, link.due, link.arp_due, link.deferred, link.last_deferral,
      link.prior_deferral)
  exact ⟨packed, by rw [StackEffect.configure_loop0_eq]; simp [packed, empty], rfl⟩

/-- With no IPv6 address held there is none to withdraw. -/
theorem empty_link6_configure_withdraw (link : StackDriven.LinkState)
    (empty : link.nd.own_len = 0#usize) (addrs : Array Cidr6 8#usize) (now : U64) (len : Usize) :
    ∃ packed, Stack.configure_loop2 addrs now len link 0#usize = ok packed ∧ unpackLoop3 packed = link := by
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
  exact ⟨packed, by rw [StackEffect.configure_loop2_eq]; simp [packed, empty], rfl⟩

/-- Exact readback of an IPv6-only native configuration before any synthetic
Assigned input. The address validator and all configure stages have run. -/
structure NativeIpv6OnlyConfigure {R MB : Usize} (before after : Stack R MB)
    (addrs : Array Cidr6 8#usize) (len : Usize) : Prop where
  run : Stack.configure before (Array.repeat 8#usize NO_CIDR4) 0#usize addrs len fictionet_layer_ip.given.Routing.NONE =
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
  anyIp : after.ip.host.config.any_ip = before.ip.host.config.any_ip

private theorem then_ok {A B : Type} {x : A} {call : Result A} {continuation : A → Result B}
    {out : Result B} (called : call = ok x) (continued : continuation x = out) :
    (do let a ← call; continuation a) = out := by
  rw [called, Std.bind_ok, continued]

/-- Taking the Redirect out always has an answer. -/
private theorem take_redirect4_returns {R MB : Usize} (ip : StackDriven.IpState R MB) (now : U64)
    (bound : ip.host.v4_len.val ≤ 4) :
    ∃ learned, Host.take_redirect4 (ipMem R MB) ip.host now =
      ok (learned, { ip.host with redirect4_set := false }) := by
  unfold Host.take_redirect4
  split
  · obtain ⟨router, run⟩ := IpLayerHost.next_hop4_for_at_total (ipMem R MB)
      { ip.host with redirect4_set := false } ip.host.v4.to_slice ip.host.routes4.to_slice rfl
      (by simpa [Slice.length, Array.val_to_slice, ip.host.v4.property] using bound) rfl
      ip.host.redirect4_src ip.host.redirect4_dst ip.host.redirect4_tos now
    rw [run, Std.bind_ok]
    exact ⟨_, rfl⟩
  · rename_i unset
    refine ⟨none, ?_⟩
    rw [← Bool.eq_false_of_not_eq_true unset]

/-- A host that holds no IPv4 address has no connected network, so no Redirect is put back. -/
private theorem keep_redirect4_without_address {R MB : Usize} (ip : StackDriven.IpState R MB) (now : U64)
    (learned : Option Redirect4) (empty : ip.host.v4_len = 0#usize) :
    Host.keep_redirect4 (ipMem R MB) ip.host now learned = ok ip.host := by
  cases learned with
  | none => rfl
  | some r =>
    obtain ⟨sends, source⟩ := IpLayerSendsFrom.sends_from4_total (ipMem R MB) ip.host
      (s4 := ip.host.v4.to_slice) (table := ip.host.routes4.to_slice) rfl (by rw [empty]; simp) rfl r.source
    have off : v4.on_arrival_net (ipMem R MB) ip.host r.gateway = ok false := by
      have read : (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4 =
          ok ip.host.v4.to_slice := rfl
      unfold v4.on_arrival_net
      rw [read, Std.bind_ok]
      rw [v4.on_arrival_net_loop, empty]
      simp
    unfold Host.keep_redirect4
    simp only [source, off, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ite_self]

/-- Installing no routes leaves both tables empty and forgets the last lookups. -/
private theorem install_no_routes {R MB : Usize} (ip : StackDriven.IpState R MB) :
    install_routes ip.host fictionet_layer_ip.given.Routing.NONE = ok { ip.host with
      routes4_len := 0#usize, last4 := (0#u32, none), last4_until := core.num.U64.MAX
      routes6_len := 0#usize, last6 := (0#u128, 0#u128, none), last6_until := core.num.U64.MAX } := by
  unfold install_routes
  simp only [Host.clear_routes4, Std.bind_ok]
  rw [install_routes_loop0]
  simp [fictionet_layer_ip.given.Routing.NONE, Host.clear_routes6]
  rw [install_routes_loop1]
  simp

/-- With no address configured before, the link has reported none of them. -/
private theorem reportedSix_of_empty {six : Configured6} (empty : six.len = 0#usize) (address : U128) :
    reportedSix six address = (false, false) := by
  simp [reportedSix, placesOf, empty]

private theorem no_unique_places (addresses : List Cidr6) (n : Nat) (marks : List Bool) (dep : Bool) :
    (addresses.zip ((List.replicate n false).zip marks)).filter (fun e => e.2.1 && decide (e.2.2 = dep)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro e member
  have unique := (List.of_mem_zip (List.of_mem_zip member).2).1
  simp [List.eq_of_mem_replicate unique]

/-- A native IPv6-only configuration composes the actual Link withdraw and
install loops with the independent native IP table commit. -/
theorem native_configure_ipv6_only {R MB : Usize} (before : Stack R MB)
    (addrs : Array Cidr6 8#usize) (len : Usize) (bound : len.val ≤ 8)
    (valid : ∀ e ∈ addrs.val.take len.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (empty4 : before.link.addresses_len = 0#usize) (noV4 : before.ip.host.v4_len = 0#usize)
    (gateway4 : before.ip.host.config.gateway4 = fictionet_layer_ip.given.Routing.NONE.gateway4)
    (noBroadcasts : before.link.broadcasts_len = 0#usize)
    (routes : install_routes before.ip.host fictionet_layer_ip.given.Routing.NONE = ok before.ip.host)
    (bounds : IpLiveBounds before.ip) (owed : Owes (ipMem R MB) before.ip.host.icmp [])
    (noSix : before.ip.host.six.len = 0#usize)
    {linkOut : StackDriven.LinkState}
    (linkStages : ∃ retained,
      Stack.configure_loop2 addrs before.last_now len before.link 0#usize = ok retained ∧
      Stack.configure_loop3 addrs before.last_now len (unpackLoop3 retained) 0#usize = ok linkOut) :
    ∃ after, NativeIpv6OnlyConfigure before after addrs len ∧ after.link = linkOut := by
  obtain ⟨v6, slice6, prefix6⟩ := native_configure_slice addrs bound
  have v6Len : v6.length = len.val := by
    simp [Slice.length, prefix6, addrs.property, Nat.min_eq_left bound]
  have v6Valid := native_addrs_valid_ipv6_only (R := R) (MB := MB) v6 (by rw [prefix6]; exact valid)
  obtain ⟨cleared, loop0, link0⟩ := empty_link4_configure_head _ _ before.link empty4
  obtain ⟨retained, loop2, loop3⟩ := linkStages
  obtain ⟨learned, taken⟩ := take_redirect4_returns before.ip before.last_now bounds.v4Len
  let ip0 : StackDriven.IpState R MB :=
    { before.ip with host := { before.ip.host with redirect4_set := false } }
  have bounds0 : IpLiveBounds ip0 := ⟨bounds.memLaws, bounds.v4Len, bounds.v6Len, bounds.routes4Len,
    bounds.routes6Len, bounds.sixLen, bounds.mtuGe, bounds.mtuLe, bounds.mtu6Ge, bounds.mtu6Le, bounds.icmpCountHalf⟩
  have routes0 : install_routes ip0.host fictionet_layer_ip.given.Routing.NONE = ok ip0.host := by
    have same := Result.ok_injective ((install_no_routes before.ip).symm.trans routes)
    rw [install_no_routes ip0]
    exact congrArg (fun h : StackGlue.Poll.StackHost R MB => ok { h with redirect4_set := false }) same
  obtain ⟨ip1, configured, _, bounds1, _, _, _, _, _, _, _, _, icmp1, _, _, v4Len1, _, _, _, _, _, _, six1⟩ :=
    apply_configured_exact bounds0
  have configuredRun : Ip.configured (ipMem R MB) ip0 = ok ip1 := configured
  have firstOwed : Owes (ipMem R MB) ip1.host.icmp [] := icmp1.symm ▸ owed
  have noneOwed : ip1.host.icmp.len = 0#usize := UScalar.eq_of_val_eq firstOwed.frames_len.symm
  have noV4First : ip1.host.v4_len = 0#usize := v4Len1.trans noV4
  have noSix1 : ip1.host.six.len = 0#usize := by rw [six1]; exact noSix
  obtain ⟨ip2, configured6, _, bounds2, length, _, _, table, assignedRead, deprecatedRead, installedRead,
    _, _, _, _, _, _, owed2⟩ :=
    apply_configure6_exact bounds1 firstOwed before.last_now v6 fictionet_layer_ip.given.Routing.NONE.gateway6
  have configure6Run : Ip.configure6 (ipMem R MB) ip1 before.last_now v6 fictionet_layer_ip.given.Routing.NONE.gateway6 = ok ip2 :=
    configured6
  have count : (v6.val.take ip2.host.six.len.val).length = ip2.host.six.len.val := by
    rw [List.length_take, length]
    simp only [Slice.length]
    omega
  have assigned : ip2.host.six.assigned.val.take ip2.host.six.len.val =
      List.replicate ip2.host.six.len.val false := by
    rw [assignedRead]
    simp only [reportedSix_of_empty noSix1, List.map_const', count]
  have deprecated : ip2.host.six.deprecated.val.take ip2.host.six.len.val =
      List.replicate ip2.host.six.len.val false := by
    rw [deprecatedRead]
    simp only [reportedSix_of_empty noSix1, List.map_const', count]
  have held : liveAddrs6 ip2 = [] := by
    rw [installedRead]
    simp only [installedSix, assignedFrom, holdFrom, placesOf, assigned, List.drop_zero, no_unique_places,
      List.map_nil, List.append_nil, List.filter_nil, List.take_nil]
  have ip2Len : ip2.host.six.len = len := UScalar.eq_of_val_eq (by
    rw [length, v6Len, Nat.min_eq_left bound])
  let next0 : Stack R MB := { before with ip := ip2, link := linkOut }
  have noV4After : ip2.host.v4_len = 0#usize := by
    rw [(ip_configure6_keeps configure6Run).2.2.1, noV4First]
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
      Stack.configure_loop1 (Array.repeat 8#usize NO_CIDR4) 0#usize ip0.host link 0#usize
        (Array.repeat 4#usize 0#u32) 0#usize 0#usize =
      ok (ip0.host, link, Array.repeat 4#usize 0#u32, 0#usize) := by
    rw [StackEffect.configure_loop1_eq]
    simp
  have reset : ({ ip0.host with v4_len := 0#usize } : StackHost R MB) = ip0.host := by
    rw [← show ip0.host.v4_len = 0#usize from noV4]
  have unset1 : ip1.host.redirect4_set = false := by
    obtain ⟨_, call⟩ := IpEffect.configured_to_run _ _ _ configuredRun
    rw [call.outEq]; rfl
  have written : gatewayWritten ip1.host fictionet_layer_ip.given.Routing.NONE.gateway4 = ip1.host := by
    obtain ⟨_, call⟩ := IpEffect.configured_to_run _ _ _ configuredRun
    rw [call.outEq, ← show ip0.host.config.gateway4 = fictionet_layer_ip.given.Routing.NONE.gateway4 from gateway4]
    rfl
  have gatewayRun : Ip.set_gateway4 (ipMem R MB) ip1 before.last_now fictionet_layer_ip.given.Routing.NONE.gateway4 learned = ok ip1 := by
    unfold Ip.set_gateway4
    refine Library.bind_eq_ok.mpr ⟨(none, ip1.host), take_redirect4_unset ip1 _ unset1, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨learned, by cases learned <;> rfl, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨ip1.host, ?_, ?_⟩
    · change Host.keep_redirect4 (ipMem R MB) (gatewayWritten ip1.host fictionet_layer_ip.given.Routing.NONE.gateway4)
        before.last_now learned = _
      rw [written]
      exact keep_redirect4_without_address ip1 before.last_now learned noV4First
    refine Library.bind_eq_ok.mpr ⟨ip1.host, revalidate_empty_owed ip1 before.last_now .V4 noneOwed, ?_⟩
    rfl
  have run : Stack.configure before (Array.repeat 8#usize NO_CIDR4) 0#usize addrs len fictionet_layer_ip.given.Routing.NONE =
      ok (true, after) := by
    rw [fictionet_stack.Stack.configure]
    refine then_ok (native_configure_count (by decide))
      (then_ok (native_configure_count bound) (then_ok (native_configure_empty_prefix _)
        (then_ok slice6 (then_ok v6Valid ?_))))
    simp only [↓reduceIte]
    refine then_ok taken ?_
    refine then_ok loop0 (then_ok (StackEffect.kept_addrs4_none (link := unpackLoop0 cleared) (link0 ▸ empty4) _ _) ?_)
    change (do
      let (host, link, bcasts, cnt) ← Stack.configure_loop1 (Array.repeat 8#usize NO_CIDR4)
        0#usize { ip0.host with v4_len := 0#usize } (unpackLoop0 cleared) 0#usize
        (Array.repeat 4#usize 0#u32) 0#usize 0#usize
      _) = _
    rw [reset, link0]
    refine then_ok (loop1 before.link) ?_
    refine then_ok (native_configure_empty_prefix _) (then_ok (LinkLayerTop.has_no_ipv4_broadcasts before.link noBroadcasts _ rfl)
      (then_ok (x := before.link) rfl (then_ok loop2 (then_ok loop3 ?_))))
    exact then_ok routes0 (then_ok configuredRun
      (then_ok gatewayRun (then_ok slice6
        (then_ok configure6Run (then_ok copiedRun (then_ok sync rfl))))))
  have configuredKeeps : ip1.host.address_limits = before.ip.host.address_limits ∧
      ip1.host.config.mtu = before.ip.host.config.mtu ∧
      ip1.host.config.any_ip = before.ip.host.config.any_ip := by
    obtain ⟨_, call⟩ := IpEffect.configured_to_run _ _ _ configuredRun
    rw [call.outEq]
    exact ⟨rfl, rfl, rfl⟩
  have configure6Keeps : ip2.host.address_limits = ip1.host.address_limits ∧
      ip2.host.config.mtu = ip1.host.config.mtu ∧
      ip2.host.config.any_ip = ip1.host.config.any_ip := by
    unfold Ip.configure6 at configure6Run
    obtain ⟨⟨_, _⟩, _, apply⟩ := Library.bind_ok_inv configure6Run
    rw [IpLayerDropTo.native_apply6_field_frame (ipMem R MB) before.last_now apply]
    exact ⟨rfl, rfl, rfl⟩
  have afterLink : after.link = linkOut := by
    have same := (copied_preserves_layers copiedRun).1
    dsimp only [after]
    split <;> exact same
  refine ⟨after, ⟨run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, afterLink⟩ <;> rw [afterIp]
  · exact bounds2
  · exact ip2Len
  · rw [← ip2Len, table, prefix6]
    rw [ip2Len, List.take_of_length_le]
    simp [List.length_take, addrs.property]
  · rwa [← ip2Len]
  · rwa [← ip2Len]
  · exact held
  · exact owed2
  · exact configure6Keeps.1.trans configuredKeeps.1
  · exact configure6Keeps.2.1.trans configuredKeeps.2.1
  · exact configure6Keeps.2.2.trans configuredKeeps.2.2

#print axioms native_addrs_valid_ipv6_only
#print axioms native_configure_loop3_ipv6_disabled
#print axioms native_configure_ipv6_only

end StackGlue.Poll
