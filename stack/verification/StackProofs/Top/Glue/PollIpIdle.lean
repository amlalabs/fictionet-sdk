import IpLayer.Top.Given.Routing
import IpLayer.Top.Idle
import IpLayer.Top.OfNew
import IpLayer.Top.Waiting
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollIpNoWait
import StackProofs.Top.Glue.PollNativeConfigureOwed
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback

/-! # IP is idle in a new interface, and stays so when it is configured without static routes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `InterfaceOf::new` makes an idle IP. -/
theorem InitialIfaceFacts.ip_idle {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (made : InitialIfaceFacts driver address sources dev now s dev') : IpLayerTop.Idle s.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new, configured, same, _⟩ := made.readback
  have idle := (IpLayerTop.Idle.of_new new).configured configured
  rw [same]
  exact { idle with }

/-- An accepted configuration without static routes keeps IP idle. -/
theorem NativeStackConfigureStages.ip_idle {before out : Stack R MB}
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
    obtain ⟨_, _, _, _, run, none4, none6, _⟩ := StackEffect.install_routes_readback stages.hostV4 given.Routing.NONE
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
      (revalidate_empty_owed { stages.configured with host := gw.kept } before.last_now .V4 kept.icmp))
    rw [gw.shape, same]
    exact kept
  rw [stages.returned_layers.2.1]
  exact gateway.configure6 stages.configure6

/-- A new interface's IP puts four datagrams back together at a time. -/
theorem InitialIfaceFacts.ip_slots {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (made : InitialIfaceFacts driver address sources dev now s dev') : s.stack.ip.reasm.count = 4#usize := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, limits, _, new, configured, same, _⟩ := made.readback
  obtain ⟨_, _, limits⟩ := Library.bind_ok_inv limits
  obtain ⟨_, _, limits⟩ := Library.bind_ok_inv limits
  rw [same]
  exact (IpLayerTop.slots_of_new new configured).trans (IpLayerTop.limits_slots limits)

/-- A new interface's IP has places for four owed messages. -/
theorem InitialIfaceFacts.ip_ring {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (made : InitialIfaceFacts driver address sources dev now s dev') : s.stack.ip.host.icmp.count = 4#usize := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, limits, _, new, configured, same, _⟩ := made.readback
  obtain ⟨_, _, limits⟩ := Library.bind_ok_inv limits
  obtain ⟨_, _, limits⟩ := Library.bind_ok_inv limits
  rw [same]
  exact (IpLayerTop.ring_of_new new configured).trans (IpLayerTop.limits_messages limits)

/-- A new interface's IP has no Redirect in force and no reassembly open. -/
theorem InitialIfaceFacts.ip_brought_none {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (made : InitialIfaceFacts driver address sources dev now s dev') : IpLayerHost.redirOf s.stack.ip.host = none ∧
      ∀ i, ¬ IpLayerMoves.SlotUsed (ipMem R MB) s.stack.ip.reasm.slots i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, new, configured, same, _⟩ := made.readback
  have none_ := IpLayerTop.no_redirect_of_configured configured
  rw [same]
  exact ⟨none_, fun _ ⟨_, here, used⟩ =>
    used (IpLayerTop.free_of_new StackDriven.ipMem_laws new configured here)⟩

/-- A new interface's IP waits for nothing. -/
theorem InitialIfaceFacts.ip_no_wait {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    (made : InitialIfaceFacts driver address sources dev now s dev') : IpNoWait s.stack.ip := by
  obtain ⟨_, _, _, _, _, _, _, ip, _, _, _, _, _, _, _, _, _, _, _, new, configured, same, _⟩ := made.readback
  obtain ⟨_, _, waits⟩ := native_configured_readback (before := { s.stack with ip }) (after := { s.stack with ip := _ }) configured
  cases (IpEffect.ip_new_effect _ _ _ _ _).mp new with
  | created _ _ _ _ _ _ _ _ deferred retry =>
    exact ⟨((congrArg (·.retry) same).trans (congrArg (·.retry) waits)).trans retry,
      ((congrArg (·.deferred_at) same).trans (congrArg (·.deferred_at) waits)).trans deferred⟩

/-- With no route given, taking a list of addresses keeps IP idle, and keeps its reassembly table. -/
theorem set_ip_addrs_ip_idle {s next : iface.InterfaceOf R MB} {cidrs : Slice given.GivenCidr}
    (run : iface.InterfaceOf.set_ip_addrs s cidrs = ok (true, next))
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
    exact ⟨stages.ip_idle idle, kept.1⟩

#print axioms InitialIfaceFacts.ip_idle
#print axioms InitialIfaceFacts.ip_slots
#print axioms InitialIfaceFacts.ip_ring
#print axioms InitialIfaceFacts.ip_brought_none
#print axioms InitialIfaceFacts.ip_no_wait
#print axioms set_ip_addrs_ip_idle
#print axioms NativeStackConfigureStages.ip_idle

end StackGlue.Poll
