import StackProofs.Top.Glue.PollPublicLinkStationAddressReachedModel
import StackProofs.Top.Glue.PollPublicInterfaceSettersHardware

/-! # The station address setter as a step of a running program, and the constructor's setting

The `net` crate, which has no translation, refuses an address that is not `StationAddressAllowed`
before it calls this one. This one takes any six octets on Ethernet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The stack's own setter call. On bare IP it answers false and changes nothing. -/
theorem stack_set_ethernet_addr_reached {changes : List StationAddressChange}
    {frames : List StationFrame} {before after : Stack R MB} {address : Std.Array U8 6#usize}
    {answer : Bool} (ran : Stack.set_ethernet_addr before address = ok (answer, after))
    (reached : StationAddressReached changes frames before.link) :
    (before.link.medium = .Ethernet ∧ answer = true ∧
        after = { before with link := withStationAddress before.link address } ∧
        StationAddressReached (changes ++ [⟨before.link.now, address⟩]) frames after.link) ∨
      (before.link.medium = .Ip ∧ answer = false ∧ after = before) := by
  unfold Stack.set_ethernet_addr at ran
  cases medium : before.link.medium with
  | Ethernet =>
    simp only [medium, Std.bind_ok, ↓reduceIte] at ran
    obtain ⟨rfl, written⟩ := Library.ok_pair_inj ran
    have same : after = { before with link := withStationAddress before.link address } :=
      written.symm.trans (by simp only [withStationAddress, medium])
    exact .inl ⟨rfl, rfl, same, by rw [same]; exact reached.set address⟩
  | Ip =>
    simp only [medium, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inr ⟨rfl, rfl, rfl⟩

/-- The same call through the public interface. -/
theorem interface_set_ethernet_addr_reached {changes : List StationAddressChange}
    {frames : List StationFrame} (i : iface.InterfaceOf R MB) (address : Std.Array U8 6#usize)
    (medium : i.stack.link.medium = .Ethernet)
    (reached : StationAddressReached changes frames i.stack.link) :
    (do let (stack, back) ← iface.InterfaceOf.stack_mut i
        let (taken, stack') ← Stack.set_ethernet_addr stack address
        ok (taken, back stack')) = ok (true, withEthernetAddress i address) ∧
      StationAddressReached (changes ++ [⟨i.stack.link.now, address⟩]) frames
        (withEthernetAddress i address).stack.link :=
  ⟨interface_set_ethernet_addr_ethernet i address medium, reached.set address⟩

/-- A Link the constructor made has an allowed address on Ethernet, and no frame. -/
theorem link_new_station {config : memory.Config}
    {arenas : memory.Arenas memory.Arrays (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 4#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
      (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)}
    {medium : Medium} {address : Std.Array U8 6#usize} {sources : Sources} {mtu : U32}
    {link : ArrayLink} (ran : Link.new Mem config arenas medium address sources mtu = ok (some link)) :
    link.medium = medium ∧ (medium = .Ethernet → StationAddressAllowed address) ∧
      StationAddressReached [⟨0#u64, address⟩] [] link := by
  cases LinkEffect.link_new_to_run Mem config arenas medium address sources mtu (some link) ran with
  | created _ _ _ _ _ valid _ _ _ _ _ fields =>
    refine ⟨fields.mediumEq, fun ethernet => by unfold StationAddressAllowed; rw [← ethernet]; exact valid, ?_⟩
    have start := stationAddressReached_start link
    rwa [fields.nowEq, fields.addressEq] at start

#print axioms stack_set_ethernet_addr_reached
#print axioms interface_set_ethernet_addr_reached
#print axioms link_new_station

end StackGlue.Poll
