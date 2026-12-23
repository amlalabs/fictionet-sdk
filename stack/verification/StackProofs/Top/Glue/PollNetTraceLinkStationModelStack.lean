import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import LinkLayer.Top.Hardware
import LinkLayer.Top.Form.BareIp.Rel
import LinkLayer.Top.Form.Setters.StationAddress
import StackProofs.Top.Driven.Call

/-! # The stack's address setter on the reached Link history

The relation is on the comparison Link, whose receive limit is the largest. The
actual Link keeps its own limit. On bare IP the setter answers false and changes
nothing; so it does on Ethernet for a zero or group address. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {before after : Stack R MB} {address : Std.Array U8 6#usize} {answer : Bool}
  {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {h : LinkCrossed}

/-- Ethernet with IPv6, at the stack's clock. -/
theorem stack_set_hardware_addr_linkClockRel {targetClock : U64}
    (ran : Stack.set_hardware_addr before (some address) = ok (answer, after))
    (valid : LinkEffect.isInvalidEthAddress .Ethernet address = false)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (rel : LinkClockRel c₀ (unboundedReceive before.link) targetClock l h) :
    answer = true ∧ after = { before with link := withStationAddress before.link address } ∧
      LinkClockRel c₀ (unboundedReceive after.link) targetClock (l ++ [setAddressEv address individual]) h := by
  have medium : before.link.medium = .Ethernet := by
    obtain ⟨_, body⟩ := id rel
    exact body.at_target.inv.medium
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_ethernet_valid _ _ _ medium valid, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, rfl, rel.set_address_step address individual⟩

/-- Ethernet with IPv6, at the Link's own clock. -/
theorem stack_set_hardware_addr_linkConfigRel
    (ran : Stack.set_hardware_addr before (some address) = ok (answer, after))
    (valid : LinkEffect.isInvalidEthAddress .Ethernet address = false)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (rel : LinkConfigRel c₀ (unboundedReceive before.link) l h) :
    answer = true ∧ after = { before with link := withStationAddress before.link address } ∧
      LinkConfigRel c₀ (unboundedReceive after.link) (l ++ [setAddressEv address individual]) h := by
  have medium : before.link.medium = .Ethernet := by
    obtain ⟨_, body⟩ := id rel
    exact body.inv.medium
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_ethernet_valid _ _ _ medium valid, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, rfl, rel.set_address_step address individual⟩

/-- Ethernet with IPv6 off. -/
theorem stack_set_hardware_addr_disabledV6EthConfigRel
    (ran : Stack.set_hardware_addr before (some address) = ok (answer, after))
    (valid : LinkEffect.isInvalidEthAddress .Ethernet address = false)
    (individual : _root_.Link.Eth.isGroup (macOf address) = false)
    (rel : DisabledV6EthConfigRel c₀ (unboundedReceive before.link) l h) :
    answer = true ∧ after = { before with link := withStationAddress before.link address } ∧
      DisabledV6EthConfigRel c₀ (unboundedReceive after.link) (l ++ [setAddressEv address individual]) h := by
  have medium : before.link.medium = .Ethernet := by
    obtain ⟨_, body⟩ := id rel
    exact body.inv.shadow.medium
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_ethernet_valid _ _ _ medium valid, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, rfl, rel.set_address_step address individual⟩

/-- Bare IP: refused, whatever the address, and the history goes on as it was. -/
theorem stack_set_hardware_addr_bareIpConfigRel
    (ran : Stack.set_hardware_addr before (some address) = ok (answer, after))
    (rel : BareIpConfigRel c₀ (unboundedReceive before.link) l h) :
    answer = false ∧ after = before ∧ BareIpConfigRel c₀ (unboundedReceive after.link) l h := by
  have medium : before.link.medium = .Ip := by
    obtain ⟨_, body⟩ := id rel
    exact body.inv.medium
  unfold Stack.set_hardware_addr at ran
  rw [LinkHardware.set_hardware_addr_ip_some _ _ _ medium, Std.bind_ok] at ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  exact ⟨rfl, rfl, rel⟩

#print axioms stack_set_hardware_addr_linkClockRel
#print axioms stack_set_hardware_addr_linkConfigRel
#print axioms stack_set_hardware_addr_disabledV6EthConfigRel
#print axioms stack_set_hardware_addr_bareIpConfigRel

end StackGlue.Poll
