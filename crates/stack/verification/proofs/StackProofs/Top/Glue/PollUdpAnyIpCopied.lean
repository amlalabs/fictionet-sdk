import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollStackConstructorConfigured

/-! # The stack's copy of `any_ip` is IP's setting when the copy is made

`Stack.copied` writes the addresses the sockets get, and IP's own `any_ip`
with them, on or off, whatever addresses the host holds. A configuration ends
in such a copy, or is refused and changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize}

/-- The copy has IP's setting at the moment it is made. -/
theorem stack_copied_any_ip {before out : stackOn! lm im} (copied : Stack.copied lm.mem im.mem before = ok out) :
    (addressListsOf out.addresses).any_ip = before.ip.host.config.any_ip := by
  unfold Stack.copied at copied
  obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  obtain ⟨⟨_, _⟩, _, copied⟩ := Library.bind_ok_inv copied
  obtain ⟨addresses, all, copied⟩ := Library.bind_ok_inv copied
  iterate 5 obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  cases Library.ok_inj copied
  unfold Stack.all_addresses at all
  obtain ⟨⟨_, _⟩, _, all⟩ := Library.bind_ok_inv all
  obtain ⟨_, setting, all⟩ := Library.bind_ok_inv all
  cases Library.ok_inj all
  cases Library.ok_inj setting
  rfl

/-- After a configuration that was taken the stack's copy has IP's setting. -/
theorem stack_configure_taken_any_ip {before out : stackOn! lm im}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize} {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize}
    {routing : fictionet_layer_ip.given.Routing} (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    (addressListsOf out.addresses).any_ip = out.ip.host.config.any_ip := by
  obtain ⟨stages⟩ := Stack_configure_native_stages returned
  have deadline := stages.deadline
  have copy := stack_copied_any_ip stages.copy
  have ip := stages.returned_layers.2.1
  rw [StackEffect.sync_link_due_eq] at deadline
  have addresses : out.addresses = stages.copied.addresses := by
    split at deadline <;> exact (congrArg (·.addresses) (Library.ok_inj deadline)).symm
  rw [addresses, copy, ip]

/-- A configuration, taken or refused, leaves the stack's copy at IP's setting
when it was there before. -/
theorem stack_configure_any_ip {before out : stackOn! lm im} {accepted : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize} {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize}
    {routing : fictionet_layer_ip.given.Routing} (same : (addressListsOf before.addresses).any_ip = before.ip.host.config.any_ip)
    (returned : Stack.configure lm.mem im.mem before addrs4 addrs4Len addrs6 addrs6Len routing = ok (accepted, out)) :
    (addressListsOf out.addresses).any_ip = out.ip.host.config.any_ip := by
  cases accepted with
  | false => rw [(stack_configure_return_fields returned).1 rfl]; exact same
  | true => exact stack_configure_taken_any_ip returned

/-- A new interface's copy has IP's setting. -/
theorem iface_new_any_ip {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : fictionet_core.Time}
    {s : ifaceOn! lm im}
    (made : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    (addressListsOf s.stack.addresses).any_ip = s.stack.ip.host.config.any_ip := by
  obtain ⟨_, _, _, _, _, _, configured, -, -, -, stack⟩ := iface_new_configured made
  have copied := stack_configure_taken_any_ip configured
  rw [stack]; exact copied

#print axioms iface_new_any_ip
#print axioms stack_copied_any_ip
#print axioms stack_configure_any_ip

end StackGlue.Poll
