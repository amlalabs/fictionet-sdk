import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import StackProofs.Top.Glue.PollPublicInterfaceSettersHardware
import LinkLayer.Top.Hardware

/-! # The station address setter as a step of a running program, and the constructor's setting

The stack's setter is the link's: on Ethernet it takes an address that is neither zero nor a
group, and it changes nothing in every other case. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The stack's own setter call, given an address. The link's match picks the arm: Ethernet with
an address `station_allowed` takes is the first; bare IP, or a zero or group address on Ethernet, the second. -/
theorem stack_set_hardware_addr_reached {changes : List StationAddressChange}
    {frames : List StationFrame} {before after : Stack R MB} {address : Std.Array U8 6#usize}
    {answer : Bool} (ran : Stack.set_hardware_addr before (some address) = ok (answer, after))
    (reached : StationAddressReached changes frames before.link) :
    (before.link.medium = .Ethernet ∧ LinkEffect.isInvalidEthAddress .Ethernet address = false ∧
        answer = true ∧ after = { before with link := withStationAddress before.link address } ∧
        StationAddressReached (changes ++ [⟨before.link.now, address⟩]) frames after.link) ∨
      ((before.link.medium = .Ip ∨ LinkEffect.isInvalidEthAddress .Ethernet address = true) ∧
        answer = false ∧ after = before) := by
  unfold Stack.set_hardware_addr at ran
  cases medium : before.link.medium
  · cases valid : LinkEffect.isInvalidEthAddress .Ethernet address
    · rw [LinkHardware.set_hardware_addr_ethernet_valid _ _ _ medium valid, Std.bind_ok] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inl ⟨rfl, rfl, rfl, rfl, reached.set address⟩
    · rw [LinkHardware.set_hardware_addr_ethernet_invalid _ _ _ medium valid, Std.bind_ok] at ran
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .inr ⟨.inr rfl, rfl, rfl⟩
  · rw [LinkHardware.set_hardware_addr_ip_some _ _ _ medium, Std.bind_ok] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inr ⟨.inl rfl, rfl, rfl⟩

/-- The same call through the public interface. -/
theorem interface_set_hardware_addr_reached {changes : List StationAddressChange}
    {frames : List StationFrame} (i : iface.InterfaceOf R MB) (address : Std.Array U8 6#usize)
    (medium : i.stack.link.medium = .Ethernet) (valid : LinkEffect.isInvalidEthAddress .Ethernet address = false)
    (reached : StationAddressReached changes frames i.stack.link) :
    (do let (stack, back) ← iface.InterfaceOf.stack_mut i
        let (taken, stack') ← Stack.set_hardware_addr stack (some address)
        ok (taken, back stack')) = ok (true, withEthernetAddress i address) ∧
      StationAddressReached (changes ++ [⟨i.stack.link.now, address⟩]) frames
        (withEthernetAddress i address).stack.link :=
  ⟨interface_set_hardware_addr_ethernet i address medium valid, reached.set address⟩

/-- A Link the constructor made has an allowed address on Ethernet, and no frame. -/
theorem link_new_station {config : memory.Config}
    {arenas : memory.Arenas memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
      (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)}
    {medium : Medium} {address : Std.Array U8 6#usize} {sources : Sources} {mtu : U32}
    {link : ArrayLink} (ran : Link.new Mem config arenas medium address sources mtu = ok (some link)) :
    link.medium = medium ∧ (medium = .Ethernet → LinkEffect.isInvalidEthAddress .Ethernet address = false) ∧
      StationAddressReached [⟨0#u64, address⟩] [] link := by
  cases LinkEffect.link_new_to_run Mem config arenas medium address sources mtu (some link) ran with
  | created _ _ _ _ _ valid _ _ _ _ _ fields =>
    refine ⟨fields.mediumEq, fun ethernet => by rw [← ethernet]; exact valid, ?_⟩
    have start := stationAddressReached_start link
    rwa [fields.nowEq, fields.addressEq] at start

#print axioms stack_set_hardware_addr_reached
#print axioms interface_set_hardware_addr_reached
#print axioms link_new_station

end StackGlue.Poll
