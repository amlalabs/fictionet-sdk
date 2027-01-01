import IpLayer.Top.Runs.Addresses
import StackProofs.Effect.ArrayPrefix
import StackProofs.Top.Glue.PollAppliedHeld
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInit
import StackProofs.Top.Glue.PollEntryNativeConfigureStages

/-! # A new interface holds no address

`InterfaceOf::new` leaves the layers and the interface with the addressing `NONE`: `AppliedHeld` holds from the
start. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- No stack refuses to hold no address. -/
private theorem none_taken {before out : stackOn! lm im} {v4 : Array Cidr4 8#usize} {v6 : Array Cidr6 8#usize}
    {routing : given.Routing} {accepted : Bool}
    (ran : Stack.configure lm.mem im.mem before v4 0#usize v6 0#usize routing = ok (accepted, out)) : accepted = true := by
  cases accepted with
  | true => rfl
  | false =>
    obtain ⟨len4, len6, asked4, asked6, count4, count6, front4, front6, refused⟩ :=
      stack_configure_refused_addresses ran
    obtain ⟨_, asks, means⟩ := IpLayerTop.addrs_valid_answers (StackEffect.Tx.ipMem im) asked4 asked6
    obtain rfl := Library.ok_inj (refused.symm.trans asks)
    have none4 : asked4.val = [] := by
      rw [StackEffect.prefix_val front4, StackEffect.address_count_val count4]; simp
    have none6 : asked6.val = [] := by
      rw [StackEffect.prefix_val front6, StackEffect.address_count_val count6]; simp
    simpa [none4, none6] using means.mp rfl

/-- **`InterfaceOf::new`** makes an interface that holds no address. -/
theorem AppliedHeld.start {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (new : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address sources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    AppliedHeld s StackEffect.noAddressing := by
  have facts := iface_new_initial_facts driver address sources ports ipv4Ids dev dev' now s new
  obtain ⟨_, _, _, _, _, _, _, _, _, _, made, link, _⟩ := facts.readback
  obtain ⟨_, _, _, addresses, broadcasts, _, _, own, _⟩ := link_new_initial_fields _ _ _ _ _ _ made
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ip, _⟩ :=
    ip_native_evolved_inv_of_iface_new driver address sources ports ipv4Ids dev dev' now s new
  obtain ⟨_, whole, _, front⟩ := ip.addr4
  exact {
    link := by
      rw [link]
      constructor <;> simp [LinkEffect.advancedLink, LinkAddress4.held4, addresses, broadcasts, own, heldAddrs6, LinkAddress6.held6, directedOf, requested4,
        requested6, StackEffect.noAddressing]
    addrs4 := by
      rw [← Library.ok_inj whole] at front
      simpa [liveAddrs4, requested4, StackEffect.noAddressing, Array.val_to_slice] using front
    configured6 := by
      rw [ipConfiguredCidrs6, ← IpLayerTop.configuredOf_cidrs, ← ip.six.configured]
      simp [IpLayerBuild.initialWholeState, RfcFormIpReading.ipSixOf, requested6, StackEffect.noAddressing]
    gateways := by
      have six : IpLayerSend.routerOf _ = none := ip.six.gateway.symm
      refine Prod.ext (by simp [givenGateways, ip.cfgEq, initStackIpConfig, StackEffect.noAddressing, given.Routing.NONE])
        (UScalar.eq_of_val_eq ?_)
      simpa [IpLayerSend.routerOf, givenGateways, StackEffect.noAddressing, given.Routing.NONE] using six
    context := .new new
    addresses := by rw [facts.addressingNone]
    routing := fun _ => by rw [facts.addressingNone]
    taken := fun ran => none_taken (by simpa only [StackEffect.noAddressing] using ran)
    fits := by constructor <;> simp [StackEffect.noAddressing] }

#print axioms AppliedHeld.start

end StackGlue.Poll
