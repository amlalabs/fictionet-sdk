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
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link (Link)
open IpLayerQueue IpLayerSix IpLayerSend IpLayerReconfig
open FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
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
theorem native_addrs_valid_ipv6_only {im : IpMemory} (addrs : Slice Cidr6)
    (valid : ∀ e ∈ addrs.val, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) :
    Ip.addrs_valid (ipMem im) (initEmptySlice Cidr4) addrs = ok true := by
  have noV4 : Ip.addrs_valid_loop0 (initEmptySlice Cidr4) true 0#usize = ok true := by
    rw [Ip.addrs_valid_loop0]
    simp [initEmptySlice, Slice.len]
  rw [Ip.addrs_valid, noV4, Std.bind_ok]
  exact native_validate_ipv6_loop addrs valid _ _ rfl

#print axioms native_addrs_valid_ipv6_only
end StackGlue.Poll
