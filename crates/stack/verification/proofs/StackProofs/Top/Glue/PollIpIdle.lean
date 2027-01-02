import IpLayer.Lemmas.Queue.Emptied
import IpLayer.Top.Given.Routing
import IpLayer.Top.Idle
import IpLayer.Top.OfNew
import IpLayer.Top.PutOff
import IpLayer.Top.Waiting
import StackProofs.Lemmas.ArenaData
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollNativeConfigureOwed
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback

/-! # IP is idle in a new interface, and stays so when it is configured without static routes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {im : IpMemory} {ipArenas : im.Arenas}

/-- `InterfaceOf::new` makes an idle IP. -/
theorem InitialIfaceFacts.ip_idle {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (made : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now s dev') : IpLayerTop.Idle s.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new, configured, same, _⟩ := made.readback
  have idle := (IpLayerTop.Idle.of_new new).configured configured
  rw [same]
  exact { idle with }

/-- An accepted configuration without static routes keeps IP idle. -/
theorem NativeStackConfigureStages.ip_idle {before out : stackOn! lm im}
    {v4 : Array Cidr4 8#usize} {n4 : Usize} {v6 : Array Cidr6 8#usize} {n6 : Usize}
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 given.Routing.NONE out) (idle : IpLayerTop.Idle before.ip) :
    IpLayerTop.Idle out.ip := by
  have taken : IpLayerTop.Idle { before.ip with host := stages.hostTaken } := by
    rcases take_redirect4_host_readback stages.takeRedirect with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;>
      (rw [same]; exact { idle with })
  have addressed : IpLayerTop.Idle { before.ip with host := stages.hostV4 } := by
    have same := configure_loop1_address_frame stages.address4
    dsimp only at same
    rw [same]
    exact { taken with }
  have routed : IpLayerTop.Idle { before.ip with host := stages.routed } := by
    obtain ⟨_, _, _, _, _, run, _, none4, none6, _⟩ :=
      StackEffect.install_routes_readback stages.hostV4 before.last_now given.Routing.NONE
    simp only [given.Routing.NONE, UScalar.ofNatCore_val_eq, Nat.zero_min] at none4 none6
    rw [Library.ok_inj (stages.routes.symm.trans run)]
    exact { addressed with
      routes := ⟨UScalar.eq_of_val_eq none4, UScalar.eq_of_val_eq none6⟩ }
  have configured := routed.configured stages.configureIp
  have gateway : IpLayerTop.Idle stages.gatewaySet := by
    obtain ⟨gw⟩ := set_gateway4_stages stages.setGateway
    have kept : IpLayerTop.Idle { stages.configured with host := gw.kept } := by
      rw [gw.kept_frame]
      exact { configured with }
    have same := Library.ok_inj (gw.recheck.symm.trans
      (IpLayerQueue.revalidate_empty kept.owes.2 before.last_now .V4))
    rw [gw.shape, same]
    exact { kept with }
  rw [stages.returned_layers.2.1]
  exact gateway.configure6 stages.configure6

/-- A new interface's IP puts four datagrams back together at a time. -/
theorem InitialIfaceFacts.ip_slots {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (made : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now s dev') : s.stack.ip.reasm.count = 4#usize := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, limits, _, new, configured, same, _⟩ := made.readback
  rw [same]
  exact (IpLayerTop.slots_of_new new configured).trans limits.slots

/-- A new interface's IP has the places of its memory for ordinary messages, but for four. -/
theorem InitialIfaceFacts.ip_ring {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (made : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now s dev') :
    (_root_.Link.Calls.placesOf im.messagesRef ipArenas.messages).length = s.stack.ip.host.icmp.most.val + 4 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, limits, _, new, configured, same, _⟩ := made.readback
  rw [same]
  have ring := IpLayerTop.ring_of_new new configured
  rw [limits.messages, limits.slots] at ring
  exact ring

/-- A new interface's IP has no Redirect in force and no reassembly open. -/
theorem InitialIfaceFacts.ip_brought_none {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (made : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now s dev') : IpLayerHost.redirOf s.stack.ip.host = none ∧
      ∀ i, ¬ IpLayerMoves.SlotUsed (ipMem im) s.stack.ip.reasm.slots i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new, configured, same, _⟩ := made.readback
  have none_ := IpLayerTop.no_redirect_of_configured configured
  rw [same]
  exact ⟨none_, fun _ ⟨_, here, used⟩ =>
    used (IpLayerTop.free_of_new StackDriven.ipMem_laws new configured here)⟩

/-- A new interface's IP waits for nothing. -/
theorem InitialIfaceFacts.ip_no_wait {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (made : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now s dev') : IpLayerTop.NoWait s.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, configured, same, _⟩ := made.readback
  have waits := IpLayerTop.configured_no_wait configured
  rw [same]
  exact waits

/-- With no route given, taking a list of addresses keeps IP idle, and keeps its reassembly table. -/
theorem set_ip_addrs_ip_idle {s next : ifaceOn! lm im} {cidrs : Slice fictionet_core.addresses.Cidr}
    (run : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (true, next))
    (given : s.cx.given_routes = given.GivenRoutes.NONE) (idle : IpLayerTop.Idle s.stack.ip) :
    IpLayerTop.Idle next.stack.ip ∧ next.stack.ip.reasm = s.stack.ip.reasm := by
  rcases set_ip_addrs_made run with ⟨_, no, _⟩ | ⟨_, _, _, _, _, _, mid, _, _, _, routed, taken, same⟩
  · cases no
  rw [given, IpGiven.routing_none] at routed
  cases Library.ok_inj routed
  rcases taken with ⟨_, _, rfl⟩ | ⟨_, configured⟩
  · subst same; exact ⟨idle, rfl⟩
  unfold iface.InterfaceOf.configure at configured
  obtain ⟨⟨taken, stack⟩, ran, configured⟩ := Library.bind_ok_inv configured
  cases taken with
  | false => cases (Library.ok_pair_inj configured).1
  | true =>
    simp only [Std.uncurry_apply_pair, ↓reduceIte] at configured
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj configured
    subst same
    obtain ⟨⟨stages⟩, _, kept, _⟩ := stack_configure_factor ran
    exact ⟨stages.ip_idle { idle with }, kept.1⟩

#print axioms InitialIfaceFacts.ip_idle
#print axioms InitialIfaceFacts.ip_slots
#print axioms InitialIfaceFacts.ip_ring
#print axioms InitialIfaceFacts.ip_brought_none
#print axioms InitialIfaceFacts.ip_no_wait
#print axioms set_ip_addrs_ip_idle
#print axioms NativeStackConfigureStages.ip_idle

end StackGlue.Poll
