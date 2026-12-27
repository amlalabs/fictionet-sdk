import LinkLayer.Top.Install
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
        LinkLayerTop.install_disabled disabled, ite_self, advance]
      exact ih next (by omega)
  exact indexed _ _ rfl

/-- With no IPv6 address held there is none to withdraw. -/
theorem empty_link6_configure_withdraw (link : StackDriven.LinkState)
    (empty : link.nd.own_len = 0#usize) (addrs : Array Cidr6 8#usize) (now : U64) (len : Usize) :
    ∃ packed, Stack.configure_loop2 addrs now len link 0#usize = ok packed ∧ unpackLoop3 packed = link := by
  let packed :=
    (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses,
      link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
      link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms, link.unreachable_ms,
      link.nd.own, link.nd.own_len, link.nd.cache, link.nd.routers,
      link.nd.base_reachable_ms, link.nd.reachable_ms, link.nd.retrans_ms, link.nd.cur_hop_limit,
      link.nd.link_mtu, link.nd.dad_transmits, link.nd.solicitations, link.nd.solicit_at,
      link.nd.random, link.nd.nonces, link.nd.generation, link.nd.router_told, link.nd.router_next,
      link.nd.dests, link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
      link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
      link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now, link.due,
      link.arp_due, link.deferred, link.last_deferral, link.prior_deferral)
  exact ⟨packed, by rw [StackEffect.configure_loop2_eq]; simp [packed, empty], rfl⟩

#print axioms native_addrs_valid_ipv6_only
#print axioms native_configure_loop3_ipv6_disabled
end StackGlue.Poll
