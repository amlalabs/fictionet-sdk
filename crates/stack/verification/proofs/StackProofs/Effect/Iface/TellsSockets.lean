import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_apply_routes
import FictionetStack.Groups.iface_InterfaceOf_set_any_ip
import FictionetStack.Groups.iface_InterfaceOf_set_ip_addrs
import Library

/-! # `set_ip_addrs`, `set_any_ip` and `apply_routes` tell the sockets -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {im : IpMemory} {TM TE B G C O UM UE U P D A : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P D A} {s next : ifaceOn! lm im}
  {ss told : sockets.SocketSet TM UM TE B G C O UE U P D A}

/-- The interface takes the list, and then `tell_ip_addrs` runs. A refused list tells the sockets nothing. -/
theorem set_ip_addrs_ran {cidrs : Slice fictionet_core.addresses.Cidr} {answer : Bool}
    (ran : iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp s cidrs ss = ok (answer, next, told)) :
    ∃ given, iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (answer, given) ∧
      ((answer = false ∧ next = given ∧ told = ss) ∨
        (answer = true ∧ iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp given ss = ok (next, told))) := by
  unfold iface.InterfaceOf.set_ip_addrs at ran
  obtain ⟨⟨taken, given⟩, gives, ran⟩ := Library.bind_ok_inv ran
  cases taken with
  | false => cases Library.ok_inj ran; exact ⟨_, gives, .inl ⟨rfl, rfl, rfl⟩⟩
  | true =>
    obtain ⟨⟨_, _⟩, tells, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨_, gives, .inr ⟨rfl, tells⟩⟩

/-- And a list the interface refuses is the whole call. -/
theorem set_ip_addrs_not_given {cidrs : Slice fictionet_core.addresses.Cidr} {given : ifaceOn! lm im}
    (gives : iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (false, given)) :
    iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp s cidrs ss = ok (false, given, ss) := by
  unfold iface.InterfaceOf.set_ip_addrs
  rw [gives, Std.bind_ok]
  rfl

theorem set_ip_addrs_taken {cidrs : Slice fictionet_core.addresses.Cidr}
    (ran : iface.InterfaceOf.set_ip_addrs lm.mem im.mem tcp udp s cidrs ss = ok (true, next, told)) :
    ∃ given, iface.InterfaceOf.give_ip_addrs lm.mem im.mem s cidrs = ok (true, given) ∧
      iface.InterfaceOf.tell_ip_addrs lm.mem im.mem tcp udp given ss = ok (next, told) := by
  obtain ⟨_, gives, ⟨no, -⟩ | ⟨-, tells⟩⟩ := set_ip_addrs_ran ran
  · cases no
  · exact ⟨_, gives, tells⟩

/-- The stack is set, and then `sync_sockets` runs. -/
theorem set_any_ip_ran {on : Bool} (ran : iface.InterfaceOf.set_any_ip lm.mem im.mem tcp udp s on ss = ok (next, told)) :
    Stack.set_any_ip lm.mem im.mem s.stack on = ok next.stack ∧ next = { s with stack := next.stack } ∧
      iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp next ss = ok told := by
  unfold iface.InterfaceOf.set_any_ip at ran
  obtain ⟨_, sets, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, syncs, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨sets, rfl, syncs⟩

/-- The routes that wait are applied, and then `sync_sockets` runs. -/
theorem apply_routes_ran (waits : s.changed = true) (ran : iface.InterfaceOf.apply_routes lm.mem im.mem tcp udp s ss = ok (next, told)) :
    iface.InterfaceOf.routes_due lm.mem im.mem s = ok next ∧ iface.InterfaceOf.sync_sockets lm.mem im.mem tcp udp next ss = ok told := by
  rw [iface.InterfaceOf.apply_routes, ite_eq_left waits] at ran
  obtain ⟨_, due, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, syncs, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨due, syncs⟩

#print axioms apply_routes_ran
#print axioms set_ip_addrs_ran
#print axioms set_ip_addrs_taken
#print axioms set_any_ip_ran

end StackEffect
