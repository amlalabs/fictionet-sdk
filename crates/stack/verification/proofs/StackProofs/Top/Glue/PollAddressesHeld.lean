import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import StackProofs.Effect.Iface.Addresses
import StackProofs.Top.Glue.PollNativeConfigureInstalls4
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicClockContextObservationsContext
import StackProofs.Top.Glue.PollSetIpAddrsShown

/-! # The addresses the interface answers from are ones a host may hold

`AddressesHeld`: each address the interface was asked for is one a host may hold (`NotForHosts4` and `NotForHosts6` say which are not: a prefix over 32
bits, and so on). It holds of a new interface. `set_ip_addrs` keeps it, for it takes no list that IP refuses,
and so does `set_routes`, which leaves the addresses. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

structure AddressesHeld (cx : iface.context.Context) : Prop where
  valid : ∀ c ∈ requested4 cx.asked, ¬ IpLayerTop.NotForHosts4 (requested4 cx.asked) c
  valid6 : ∀ c ∈ requested6 cx.asked, ¬ IpLayerTop.NotForHosts6 c

theorem AddressesHeld.of_same {cx next : iface.context.Context} {routing : given.Routing} (held : AddressesHeld cx)
    (asked : next.asked = { cx.asked with routing }) : AddressesHeld next where
  valid := by rw [asked]; exact held.valid
  valid6 := by rw [asked]; exact held.valid6

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {before after : ifaceOn! lm im}

theorem AddressesHeld.new {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} (new : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some after, dev')) :
    AddressesHeld after.cx := by
  have none := (StackEffect.iface_new_addresses new).1
  constructor <;> rw [none] <;> simp [requested4, requested6, StackEffect.noAddressing]

theorem AddressesHeld.set_ip_addrs (held : AddressesHeld before.cx) {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    (ran : iface.InterfaceOf.give_ip_addrs lm.mem im.mem before cidrs = ok (answer, after)) : AddressesHeld after.cx := by
  rcases set_ip_addrs_made ran with ⟨-, -, rfl⟩ | ⟨_, _, _, _, _, _, _, listed, split, -, routed, taken, same⟩
  · exact held
  cases answer with
  | false =>
    obtain ⟨-, no, -⟩ | ⟨-, configured⟩ := taken
    · cases no
    obtain ⟨_, -, context⟩ := StackEffect.iface_configure_context configured
    rw [same]; exact context ▸ held
  | true =>
    obtain ⟨shown, native⟩ := set_ip_addrs_shown ran listed split routed
    obtain ⟨⟨-, holds⟩, -, -⟩ | ⟨other, -⟩ := taken
    · exact held.of_same (shown.trans holds)
    · constructor <;> rw [shown]
      · exact native_configure_held4 (native other)
      · exact native_configure_held6 (native other)

theorem AddressesHeld.set_routes (held : AddressesHeld before.cx) {routes : Slice given.GivenRoute} {answer : Bool}
    (ran : iface.InterfaceOf.set_routes lm.mem im.mem before routes = ok (answer, after)) : AddressesHeld after.cx := by
  rcases StackEffect.iface_set_routes_made ran with ⟨-, -, rfl⟩ | ⟨-, list, _, -, -, rfl⟩
  · exact held
  · exact held.of_same (before.cx.asked_routes list)

#print axioms AddressesHeld.new
#print axioms AddressesHeld.set_ip_addrs
#print axioms AddressesHeld.set_routes

end StackGlue.Poll
