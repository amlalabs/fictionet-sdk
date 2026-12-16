import StackProofs.Top.Glue.PollConfiguredEvolvingLinkPacks
import StackProofs.Top.Glue.PollEntryBareIpConfiguredLink
import StackProofs.Top.Glue.PollNativeIpv6ConfigureContrast

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open fictionet_interface_packets
open LinkLayerState LinkLayerNdCore LinkLayerBareIp
open StackEffect.Tx (linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The addresses in the active prefix of the native Link ownership table. -/
def nativeLinkOwnAddresses (link : StackDriven.LinkState) : List U128 :=
  (link.nd.own.val.take link.nd.own_len.val).map nd.Own.address

/-- A fresh, valid static request at native Link capacity returns the identical
bare-IP Link state. In particular it queues no assignment report. -/
theorem bareIp_static_install_at_capacity
    {c : _root_.Link.Calls.Config} {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64) (addr : U128)
    (mtu : 1280 ≤ s.device_mtu.val) (full : s.nd.own_len = 4#usize)
    (fresh : addr ∉ nativeLinkOwnAddresses s)
    (nonzero : addr ≠ 0#u128) (nonloopback : addr ≠ 1#u128)
    (nonmulticast : addr.val / 2 ^ 120 ≠ 255) :
    discovery.Link.request linkMem s now (.Install addr false none none) = ok s := by
  obtain ⟨slot, place⟩ := own_place_spec s.nd addr inv.own_len_le
  have slotEnd : slot = s.nd.own_len := by
    apply UScalar.eq_of_val_eq
    apply Nat.le_antisymm place.le
    by_contra! lt
    obtain ⟨entry, read, addressEq⟩ := place.found lt
    apply fresh
    exact List.mem_map.mpr ⟨entry, List.mem_of_getElem? (by
      rw [List.getElem?_take_of_lt lt]
      exact read), addressEq⟩
  have withdraw : discovery.Link.withdraw_own linkMem s addr = ok s := by
    unfold discovery.Link.withdraw_own
    rw [place.run, Std.bind_ok, slotEnd]
    simp
  have capacity : nd.Nd.own_capacity linkMem s.nd = ok 4#usize := by
    unfold nd.Nd.own_capacity
    rw [bare_own_ref, Std.bind_ok]
    congr 1
    exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.own.property])
  have enabled : Link.ipv6_disabled linkMem s = ok false := by
    rw [LinkEffect.ipv6_disabled_eq, decide_eq_false]
    change ¬ s.device_mtu.val < nd.MIN_LINK_MTU.val
    simpa [nd.MIN_LINK_MTU] using (Nat.not_lt.mpr mtu)
  have isMulticast : nd.is_multicast addr = ok false := by
    rw [(LinkLayerNdCore.is_multicast_spec addr).1, decide_eq_false nonmulticast]
  unfold discovery.Link.request discovery.Link.install
  simp [enabled, isMulticast, nonzero, nonloopback, place.run, slotEnd,
    bare_drop_owed_na_noop inv addr, withdraw, capacity, full]

/-- At an enabled bare-IP Link with space, a fresh valid request appends
one assigned entry to the actual native ownership table. -/
theorem bareIp_static_install_with_room
    {c : _root_.Link.Calls.Config} {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64) (addr : U128)
    (mtu : 1280 ≤ s.device_mtu.val) (room : s.nd.own_len.val < 4)
    (fresh : addr ∉ nativeLinkOwnAddresses s)
    (nonzero : addr ≠ 0#u128) (nonloopback : addr ≠ 1#u128)
    (nonmulticast : addr.val / 2 ^ 120 ≠ 255) :
    ∃ s' q', discovery.Link.request linkMem s now (.Install addr false none none) = ok s' ∧
      BareIpInv c s' q' ∧ nativeLinkOwnAddresses s' = nativeLinkOwnAddresses s ++ [addr] := by
  have valid : ∃ ip : _root_.Link.Nd.Ip6, ip.toList = bytes16 addr ∧
      _root_.Link.Nd.isUnspecified ip = false ∧ _root_.Link.Nd.isLoopback ip = false ∧
      _root_.Link.Nd.isMulticast ip = false := by
    refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, ?_, ?_, ?_⟩
    · cases h : _root_.Link.Nd.isUnspecified (ip6Of addr)
      · rfl
      · exact (nonzero ((isUnspecified_ip6Of_iff addr).mp h)).elim
    · cases h : _root_.Link.Nd.isLoopback (ip6Of addr)
      · rfl
      · exact (nonloopback ((isLoopback_ip6Of_iff addr).mp h)).elim
    · rw [← (LinkLayerNdCore.is_multicast_spec addr).2, decide_eq_false nonmulticast]
  have heldCount : q.nd.own.length = s.nd.own_len.val := by
    rw [inv.own_eq, List.length_map, List.length_take, s.nd.own.property]
    exact Nat.min_eq_left inv.own_len_le
  obtain ⟨s', own, reports, q', call, step, next, _, _⟩ :=
    bareIp_request_spec_unused inv now (.Install addr false none none)
  simp only [_root_.Link.Calls.Step, readAddressRequest] at step
  obtain ⟨_, _, _, refused | accepted⟩ := step
  · rcases refused.1 with disabled | invalid | lifetime | capacity
    · rw [inv.nd_ipv6_disabled, decide_eq_false (Nat.not_lt.mpr mtu)] at disabled
      cases disabled
    · exact (invalid valid).elim
    · simp at lifetime
    · have full := capacity.1
      simp [inv.maxAddrs6_eq, inv.dups_nil, heldCount, Nat.not_le.mpr room] at full
  obtain ⟨allowed, _, _, _, _, output⟩ := accepted
  simp only [_root_.Link.Nd.Host.AddressRequestAllowed, inv.transmits_zero,
    _root_.Link.Nd.Host.NeedsDad] at allowed
  rcases allowed with ⟨ip, bytes, _, _, _, installed⟩ | ⟨invalid, _, _⟩
  · have ipEq : ip = ip6Of addr := Vector.ext fun i hi => by
      have equal := congrArg (fun l => l[i]?) (bytes.trans (LinkLayerState.ip6Of_toList addr).symm)
      simpa [Vector.getElem?_toList, hi] using equal
    subst ip
    simp at installed
    have keep : _root_.Link.Nd.Host.without q.nd.own (ip6Of addr) = q.nd.own := by
      unfold _root_.Link.Nd.Host.without
      rw [List.filter_eq_self]
      intro entry mem
      rw [inv.own_eq, List.mem_map] at mem
      obtain ⟨old, inTable, rfl⟩ := mem
      simp only [bne_iff_ne]
      intro equal
      exact fresh (List.mem_map.mpr ⟨old, inTable, ip6Of_inj equal⟩)
    have addresses : q'.nd.own.map (·.address) = q.nd.own.map (·.address) ++ [ip6Of addr] := by
      rw [output]
      change own.map (·.address) = _
      rw [installed.1, keep, List.map_append]
      rfl
    have nativeQ : q.nd.own.map (·.address) = (nativeLinkOwnAddresses s).map ip6Of := by
      rw [inv.own_eq, nativeLinkOwnAddresses, List.map_map, List.map_map]
      rfl
    have nativeNext : q'.nd.own.map (·.address) = (nativeLinkOwnAddresses s').map ip6Of := by
      rw [next.own_eq, nativeLinkOwnAddresses, List.map_map, List.map_map]
      rfl
    refine ⟨s', q', call, next, (List.map_injective_iff.mpr (fun _ _ => ip6Of_inj)) ?_⟩
    rw [← nativeNext, addresses, nativeQ, List.map_append]
    rfl
  · exact (invalid valid).elim

private theorem nativeLinkOwnAddresses_length {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    (nativeLinkOwnAddresses s).length = s.nd.own_len.val := by
  rw [nativeLinkOwnAddresses, List.length_map, List.length_take, s.nd.own.property]
  exact Nat.min_eq_left inv.own_len_le

private def staticCidr (address : U128) : Cidr6 := ⟨address, 128#u8⟩

/-- Five distinct static IPv6 addresses in native configuration order. -/
def fiveStaticIpv6Table : Array Cidr6 8#usize :=
  Array.make 8#usize ([staticCidr 2#u128, staticCidr 3#u128, staticCidr 4#u128,
    staticCidr 5#u128, staticCidr 6#u128] ++ List.replicate 3 NO_CIDR6) (by decide)

private theorem fiveStaticIpv6Table_valid :
    ∀ e ∈ fiveStaticIpv6Table.val.take (5#usize : Usize).val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
  intro e member
  change e ∈ [staticCidr 2#u128, staticCidr 3#u128, staticCidr 4#u128,
    staticCidr 5#u128, staticCidr 6#u128] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem staticIpv6_index_succ {i j : Usize} (next : i.val + 1 = j.val) :
    i + 1#usize = ok j := by
  obtain ⟨out, run, value⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := i) (y := 1#usize) (by have := j.hBounds; scalar_tac))
  change out.val = i.val + 1 at value
  have equal : out = j := UScalar.eq_of_val_eq (value.trans next)
  rw [← equal]
  exact run

private theorem fiveStaticIpv6_install_step {now : U64} {before written out : StackDriven.LinkState}
    {i j : Usize} {addr : U128}
    (inside : i < 5#usize) (read : Array.index_usize fiveStaticIpv6Table i = ok (staticCidr addr))
    (advance : (i + 1#usize) = ok j)
    (install : discovery.Link.request linkMem before now (.Install addr false none none) = ok written)
    (rest : Stack.configure_loop2 fiveStaticIpv6Table now 5#usize written j = ok out) :
    Stack.configure_loop2 fiveStaticIpv6Table now 5#usize before i = ok out := by
  rw [StackEffect.configure_loop2_eq]
  simpa only [inside, ↓reduceIte, read, Std.bind_ok, staticCidr, install, advance] using rest

/-- The real configure install loop assigns the first four entries. The fifth
request runs on that returned state and leaves it unchanged. -/
theorem bareIp_five_static_ipv6_install
    {c : _root_.Link.Calls.Config} {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64) (mtu : 1280 ≤ s.device_mtu.val)
    (empty : s.nd.own_len = 0#usize) :
    ∃ written q', Stack.configure_loop2 fiveStaticIpv6Table now 5#usize s 0#usize = ok written ∧
      BareIpInv c written q' ∧
      nativeLinkOwnAddresses written = [2#u128, 3#u128, 4#u128, 5#u128] ∧
      discovery.Link.request linkMem written now (.Install 6#u128 false none none) = ok written := by
  have initial : nativeLinkOwnAddresses s = [] := by simp [nativeLinkOwnAddresses, empty]
  have enabled {current : StackDriven.LinkState} {model : _root_.Link.Calls.State}
      (live : BareIpInv c current model) : 1280 ≤ current.device_mtu.val := by
    rw [← live.device_mtu_eq.1, inv.device_mtu_eq.1]
    exact mtu
  have install {current : StackDriven.LinkState} {model : _root_.Link.Calls.State}
      {seen : List U128} {addr : U128} (live : BareIpInv c current model)
      (owned : nativeLinkOwnAddresses current = seen) (room : seen.length < 4)
      (fresh : addr ∉ seen) (nonzero : addr ≠ 0#u128) (nonloopback : addr ≠ 1#u128)
      (nonmulticast : addr.val / 2 ^ 120 ≠ 255) :
      ∃ next model', discovery.Link.request linkMem current now (.Install addr false none none) = ok next ∧
        BareIpInv c next model' ∧ nativeLinkOwnAddresses next = seen ++ [addr] := by
    have count := nativeLinkOwnAddresses_length live
    rw [owned] at count
    obtain ⟨next, model', called, live', read⟩ :=
      bareIp_static_install_with_room live now addr (enabled live) (count ▸ room)
        (owned.symm ▸ fresh) nonzero nonloopback nonmulticast
    exact ⟨next, model', called, live', read.trans (congrArg (· ++ [addr]) owned)⟩
  obtain ⟨s1, q1, call1, inv1, owned1⟩ :=
    install (addr := 2#u128) inv initial (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2, q2, call2, inv2, owned2⟩ :=
    install (addr := 3#u128) inv1 owned1 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s3, q3, call3, inv3, owned3⟩ :=
    install (addr := 4#u128) inv2 owned2 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s4, q4, call4, inv4, owned4⟩ :=
    install (addr := 5#u128) inv3 owned3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have full : s4.nd.own_len = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [← nativeLinkOwnAddresses_length inv4, owned4]
    rfl
  have call5 := bareIp_static_install_at_capacity inv4 now 6#u128
    (enabled inv4) full (by rw [owned4]; decide) (by decide) (by decide) (by decide)
  have terminal : Stack.configure_loop2 fiveStaticIpv6Table now 5#usize s4 5#usize = ok s4 := by
    rw [StackEffect.configure_loop2_eq]
    simp
  refine ⟨s4, q4, ?_, inv4, owned4, call5⟩
  exact fiveStaticIpv6_install_step (i := 0#usize) (j := 1#usize) (by decide) rfl (staticIpv6_index_succ rfl) call1
    (fiveStaticIpv6_install_step (j := 2#usize) (by decide) rfl (staticIpv6_index_succ rfl) call2
      (fiveStaticIpv6_install_step (j := 3#usize) (by decide) rfl (staticIpv6_index_succ rfl) call3
        (fiveStaticIpv6_install_step (j := 4#usize) (by decide) rfl (staticIpv6_index_succ rfl) call4
          (fiveStaticIpv6_install_step (j := 5#usize) (by decide) rfl (staticIpv6_index_succ rfl) call5 terminal))))

private theorem fiveStaticIpv6_scan_step {want addr : U128} {found : Bool} {i j : Usize}
    (inside : i < 5#usize) (read : Array.index_usize fiveStaticIpv6Table i = ok (staticCidr addr))
    (next : i.val + 1 = j.val) :
    contains_addr6_loop fiveStaticIpv6Table want 5#usize found i =
      contains_addr6_loop fiveStaticIpv6Table want 5#usize (if addr = want then true else found) j := by
  rw [contains_addr6_loop]
  simp only [inside, ↓reduceIte, read, Std.bind_ok, staticCidr]
  split <;> simp [staticIpv6_index_succ next]

private theorem fiveStaticIpv6_contains (addr : U128)
    (member : addr ∈ [2#u128, 3#u128, 4#u128, 5#u128]) :
    contains_addr6 fiveStaticIpv6Table 5#usize addr = ok true := by
  rw [contains_addr6, StackEffect.iface_max_addr_count_eq]
  simp only [Std.bind_ok, show (5#usize : Usize) < 8#usize by decide, ↓reduceIte]
  rw [fiveStaticIpv6_scan_step (i := 0#usize) (j := 1#usize) (addr := 2#u128) (by decide) rfl rfl,
    fiveStaticIpv6_scan_step (j := 2#usize) (addr := 3#u128) (by decide) rfl rfl,
    fiveStaticIpv6_scan_step (j := 3#usize) (addr := 4#u128) (by decide) rfl rfl,
    fiveStaticIpv6_scan_step (j := 4#usize) (addr := 5#u128) (by decide) rfl rfl,
    fiveStaticIpv6_scan_step (j := 5#usize) (addr := 6#u128) (by decide) rfl rfl]
  rw [contains_addr6_loop]
  simp only [show ¬ (5#usize : Usize) < 5#usize by decide, ↓reduceIte]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;>
    (apply congrArg (fun b : Bool => (ok b : Result Bool)); decide)

/-- The native retention loop keeps each of the four owned rows because its
address occurs in the actual configuration array. -/
theorem bareIp_five_static_ipv6_retain (link : StackDriven.LinkState) (now : U64)
    (owned : nativeLinkOwnAddresses link = [2#u128, 3#u128, 4#u128, 5#u128])
    (bound : link.nd.own_len.val ≤ 4) :
    ∃ retained, Stack.configure_loop3 fiveStaticIpv6Table now 5#usize link 0#usize = ok retained ∧
      unpackLoop3 retained = link := by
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
  have run : ∀ (fuel : Nat) (i : Usize), link.nd.own_len.val - i.val = fuel →
      Stack.configure_loop3 fiveStaticIpv6Table now 5#usize link i = ok packed := by
    intro fuel
    induction fuel with
    | zero =>
      intro i remaining
      have done : ¬ i < link.nd.own_len := by change ¬ i.val < link.nd.own_len.val; omega
      rw [StackEffect.configure_loop3_eq]
      simp [done, packed]
    | succ fuel ih =>
      intro i remaining
      have more : i < link.nd.own_len := by change i.val < link.nd.own_len.val; omega
      obtain ⟨entry, read, readValue⟩ :=
        TableProofs.ok_of_spec (Array.index_usize_spec link.nd.own i (by scalar_tac))
      have member : entry.address ∈ nativeLinkOwnAddresses link := by
        apply List.mem_map.mpr
        refine ⟨entry, List.mem_of_getElem? (i := i.val) ?_, rfl⟩
        rw [List.getElem?_take_of_lt (show i.val < link.nd.own_len.val from more)]
        rw [List.getElem?_eq_getElem (by scalar_tac), ← readValue]
      rw [owned] at member
      obtain ⟨j, advance, next⟩ := TableProofs.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      change j.val = i.val + 1 at next
      rw [StackEffect.configure_loop3_eq]
      simp only [more, ↓reduceIte, read, Std.bind_ok, fiveStaticIpv6_contains entry.address member, advance]
      exact ih j (by omega)
  exact ⟨packed, run _ _ rfl, rfl⟩

/-- A fresh bare-IP 1500-byte stack accepts five distinct static IPv6 CIDRs.
The native Link owns the first four in request order. The staged IP table
contains all five CIDRs with no assignment notice consumed. -/
theorem native_1500_configure_five_static_ipv6
    (sources : fictionet_layer_link.Sources) (now : U64) :
    ∃ before after : Stack 7172#usize 6000#usize,
      Stack.new 7172#usize 6000#usize .Ip (Array.repeat 6#usize 0#u8) 1500#usize sources now =
        ok (some before) ∧
      NativeIpv6OnlyConfigure before after fiveStaticIpv6Table 5#usize ∧
      nativeLinkOwnAddresses after.link = [2#u128, 3#u128, 4#u128, 5#u128] ∧
      (∀ i < after.link.nd.own_len.val, ∀ entry, after.link.nd.own.val[i]? = some entry →
        OwnAssignedFacts entry) ∧
      discovery.Link.request linkMem after.link before.last_now (.Install 6#u128 false none none) =
        ok after.link := by
  let mac := Array.repeat 6#usize 0#u8
  obtain ⟨before, started⟩ := standard_stack_constructor .Ip mac sources now rfl
  have fresh := native_contrast_fresh_stack sources now 1500#usize (by decide) started
  obtain ⟨⟨arenas, link, _, linkNew, linkEq⟩, _⟩ :=
    stack_new_initial_parts .Ip mac 1500#usize sources now before started
  obtain ⟨_, _, _, advance⟩ :=
    bareIpConfigBundlePack_of_new memory.Config.DEFAULT arenas mac sources _ link linkNew
  obtain ⟨_, silent⟩ := advance now
  obtain ⟨_, live⟩ := silent.rel
  have reached := linkEq.symm ▸ live.inv
  obtain ⟨written, _, install, inv, owned, fullStutter⟩ :=
    bareIp_five_static_ipv6_install reached before.last_now (by rw [fresh.linkMtu]; decide) fresh.noLink6
  obtain ⟨retained, retain, linkRetained⟩ :=
    bareIp_five_static_ipv6_retain written before.last_now owned inv.own_len_le
  obtain ⟨after, configured, afterLink⟩ :=
    native_configure_ipv6_only before fiveStaticIpv6Table 5#usize (by decide) fiveStaticIpv6Table_valid
      fresh.noLink4 fresh.noIp4 fresh.gateway4 fresh.broadcasts fresh.noRoutes fresh.bounds fresh.owed
      ⟨written, retained, install, retain, linkRetained⟩
  refine ⟨before, after, started, configured, ?_⟩
  rw [afterLink]
  exact ⟨owned, inv.own_assigned, fullStutter⟩

#print axioms bareIp_static_install_at_capacity
#print axioms bareIp_static_install_with_room
#print axioms bareIp_five_static_ipv6_install
#print axioms bareIp_five_static_ipv6_retain
#print axioms native_1500_configure_five_static_ipv6

end StackGlue.Poll
