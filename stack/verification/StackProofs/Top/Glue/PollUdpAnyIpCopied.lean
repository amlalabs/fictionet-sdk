import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollEntryNativeConfigureStages

/-! # The stack's copy of `any_ip` is IP's setting when the copy is made

`Stack.copied` writes the addresses the sockets get, and IP's own `any_ip`
with them, on or off, whatever addresses the host holds. A configuration ends
in such a copy, or is refused and changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The loop that reads the addresses gives back the host it read. -/
private theorem all_addresses_loop_host {h : fictionet_layer_ip.Host (IpArena R MB) (Std.Array Cidr4 4#usize)
      (Std.Array Cidr6 4#usize) (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
      (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize) (Std.Array U8 MB)
      (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)} :
    ∀ v4 v6 i out, Stack.all_addresses_loop h v4 v6 i = ok out → out.1 = h := by
  apply Stack.all_addresses_loop.fixpoint_induct h
    (motive := fun loop => ∀ v4 v6 i out, loop v4 v6 i = ok out → out.1 = h)
  · exact Loop.answers_admissible3 _
  · intro loop ih v4 v6 i out run
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact ih _ _ _ _ run
    · cases Library.ok_inj run; rfl

/-- The copy has IP's setting at the moment it is made. -/
theorem stack_copied_any_ip {before out : Stack R MB} (copied : Stack.copied before = ok out) :
    (addressListsOf out.addresses).any_ip = before.ip.host.config.any_ip := by
  unfold Stack.copied at copied
  obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  obtain ⟨⟨_, _⟩, _, copied⟩ := Library.bind_ok_inv copied
  obtain ⟨addresses, all, copied⟩ := Library.bind_ok_inv copied
  iterate 22 obtain ⟨_, _, copied⟩ := Library.bind_ok_inv copied
  cases Library.ok_inj copied
  unfold Stack.all_addresses at all
  obtain ⟨⟨host, _, _⟩, loop, all⟩ := Library.bind_ok_inv all
  cases Library.ok_inj all
  have same := all_addresses_loop_host _ _ _ _ loop
  dsimp only at same
  subst same
  rfl

/-- After a configuration that was taken the stack's copy has IP's setting. -/
theorem stack_configure_taken_any_ip {before out : Stack R MB}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize} {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize}
    {routing : fictionet_layer_ip.given.Routing} (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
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
theorem stack_configure_any_ip {before out : Stack R MB} {accepted : Bool}
    {addrs4 : Std.Array Cidr4 8#usize} {addrs4Len : Usize} {addrs6 : Std.Array Cidr6 8#usize} {addrs6Len : Usize}
    {routing : fictionet_layer_ip.given.Routing} (same : (addressListsOf before.addresses).any_ip = before.ip.host.config.any_ip)
    (returned : Stack.configure before addrs4 addrs4Len addrs6 addrs6Len routing = ok (accepted, out)) :
    (addressListsOf out.addresses).any_ip = out.ip.host.config.any_ip := by
  cases accepted with
  | false => rw [(stack_configure_return_fields returned).1 rfl]; exact same
  | true => exact stack_configure_taken_any_ip returned

/-- A new interface's copy has IP's setting. -/
theorem iface_new_any_ip {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB}
    (made : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev')) :
    (addressListsOf s.stack.addresses).any_ip = s.stack.ip.host.config.any_ip := by
  have facts := iface_new_initial_facts driver address linkSources ports dev dev' now s made
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, configured, _⟩ := facts.readback
  have off : s.stack.ip.host.config.any_ip = false := by rw [configured]; rfl
  unfold iface.InterfaceOf.new at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _, _⟩, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨stack, new, made⟩ := Library.bind_ok_inv made
  cases stack with
  | none => cases (Prod.mk.inj (Library.ok_inj made)).1
  | some stack =>
    obtain ⟨_, loop, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Option.some.inj (Prod.mk.inj (Library.ok_inj made)).1
    rw [StackEffect.set_loopback_eq] at loop
    cases Library.ok_inj loop
    rw [StackEffect.new_eq] at new
    obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
    obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
    split at new
    · cases Library.ok_inj new
    obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
    obtain ⟨link, _, new⟩ := Library.bind_ok_inv new
    cases link with
    | none => cases Library.ok_inj new
    | some _ =>
      obtain ⟨ip, _, new⟩ := Library.bind_ok_inv new
      cases ip with
      | none => cases Library.ok_inj new
      | some _ =>
        obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
        obtain ⟨⟨accepted, _⟩, configure, new⟩ := Library.bind_ok_inv new
        cases Option.some.inj (Library.ok_inj new)
        cases accepted with
        | true =>
          have taken := stack_configure_taken_any_ip configure
          exact taken
        | false =>
          have same := (stack_configure_return_fields configure).1 rfl
          refine Eq.trans ?_ off.symm
          change (addressListsOf stack.addresses).any_ip = false
          rw [same]
          unfold addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
          rfl

#print axioms iface_new_any_ip
#print axioms stack_copied_any_ip
#print axioms stack_configure_any_ip

end StackGlue.Poll
