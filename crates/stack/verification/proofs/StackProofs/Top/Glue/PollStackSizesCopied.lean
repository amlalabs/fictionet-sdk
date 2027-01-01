import LinkLayer.Top.StationKept
import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollStackConstructorConfigured

/-! # The stack's copy of the payload sizes

`Stack.copied` takes them from IP's MTU, and none for IPv6 where Link's is under 1280 octets. A configuration ends in
such a copy, or is refused and changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- The longest IPv4 and IPv6 payloads at `mtu`. -/
def PayloadsAt (mtu : Nat) (sizes : Usize × Usize) : Prop :=
  sizes.1.val = mtu - 20 ∧ sizes.2.val = if mtu < 1280 then 0 else mtu - 40

theorem stack_copied_sizes {before out : stackOn! lm im} (copied : Stack.copied lm.mem im.mem before = ok out) {mtu : Nat}
    (ip : before.ip.host.config.mtu.val = mtu) (link : before.link.device_mtu.val = mtu) :
    PayloadsAt mtu out.sizes := by
  unfold Stack.copied at copied
  iterate 3 obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  simp only [Ip.mtu, lift, Std.bind_ok, LinkEffect.ipv6_disabled_eq, IpEffect.v4_HEADER_eq, IpLayerTop.v6_header_eq,
    fictionet_layer_link.nd.MIN_LINK_MTU] at copied
  have small : before.link.device_mtu < 1280#u32 ↔ mtu < 1280 := by rw [← link]; rfl
  obtain ⟨_, six, copied⟩ := Library.bind_ok_inv copied
  obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  cases Library.ok_inj copied
  refine ⟨by rw [Library.usize_saturating_sub_val, ip]; rfl, ?_⟩
  by_cases low : mtu < 1280
  · rw [ite_eq_left low]
    rw [decide_eq_true (small.mpr low)] at six
    cases Library.ok_inj six; rfl
  · rw [ite_eq_right low]
    rw [decide_eq_false (mt small.mp low)] at six
    cases Library.ok_inj six
    rw [Library.usize_saturating_sub_val, ip]; rfl

variable {before out : stackOn! lm im} {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize}
  {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize} {routing : given.Routing}

theorem stack_configure_taken_sizes {mtu : Nat}
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (ip : out.ip.host.config.mtu.val = mtu) (link : out.link.device_mtu.val = mtu) : PayloadsAt mtu out.sizes := by
  obtain ⟨stages⟩ := Stack_configure_native_stages returned
  obtain ⟨sameLink, sameIp, _⟩ := stages.returned_layers
  have deadline := stages.deadline
  rw [StackEffect.sync_link_due_eq] at deadline
  have sizes : out.sizes = stages.copied.sizes := by
    split at deadline <;> exact (congrArg (·.sizes) (Library.ok_inj deadline)).symm
  rw [sizes]
  exact stack_copied_sizes stages.copy (sameIp ▸ ip) (sameLink ▸ link)

/-- A configuration, taken or refused, leaves the sizes at the MTU when they were there before. -/
theorem stack_configure_sizes {accepted : Bool} {mtu : Nat} (same : PayloadsAt mtu before.sizes)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (accepted, out))
    (ip : out.ip.host.config.mtu.val = mtu) (link : out.link.device_mtu.val = mtu) : PayloadsAt mtu out.sizes := by
  cases accepted with
  | false => rw [(stack_configure_native_refused returned).1]; exact same
  | true => exact stack_configure_taken_sizes returned ip link

/-- A new interface's sizes are those of its MTU. -/
theorem iface_new_sizes {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : fictionet_core.Time} {s : ifaceOn! lm im} {mtu : Nat}
    (made : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev'))
    (ip : s.stack.ip.host.config.mtu.val = mtu) (link : s.stack.link.device_mtu.val = mtu) :
    PayloadsAt mtu s.stack.sizes := by
  obtain ⟨_, _, _, _, _, _, configured, -, -, moved, stack⟩ := iface_new_configured made
  rw [stack] at ip ⊢
  have sizes := stack_configure_taken_sizes configured ip
    ((congrArg (·.val) (LinkLayerTop.StationLater.advance moved).device_mtu).symm.trans link)
  exact sizes

#print axioms stack_copied_sizes
#print axioms stack_configure_sizes
#print axioms iface_new_sizes

end StackGlue.Poll
