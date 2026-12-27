import FictionetStack.Groups.iface_InterfaceOf_set_any_ip
import FictionetStack.Groups.iface_InterfaceOf_set_ip_addrs
import Library

/-! # `set_ip_addrs` and `set_any_ip` tell the sockets -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {R MB : Usize} {TM TE B G C O UM UE U P D A : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P D A} {s next : iface.InterfaceOf R MB}
  {ss told : sockets.SocketSet TM UM TE B G C O UE U P D A}

/-- The interface takes the list, and then `sync_sockets` runs. A refused list tells the sockets nothing. -/
theorem set_ip_addrs_ran {cidrs : Slice fictionet_layer_ip.given.GivenCidr} {answer : Bool}
    (ran : iface.InterfaceOf.set_ip_addrs tcp udp s cidrs ss = ok (answer, next, told)) :
    iface.InterfaceOf.give_ip_addrs s cidrs = ok (answer, next) ∧
      ((answer = false ∧ told = ss) ∨
        (answer = true ∧ iface.InterfaceOf.sync_sockets tcp udp next ss = ok told)) := by
  unfold iface.InterfaceOf.set_ip_addrs at ran
  obtain ⟨⟨taken, given⟩, gives, ran⟩ := Library.bind_ok_inv ran
  cases taken with
  | false => cases Library.ok_inj ran; exact ⟨gives, .inl ⟨rfl, rfl⟩⟩
  | true =>
    obtain ⟨_, syncs, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    exact ⟨gives, .inr ⟨rfl, syncs⟩⟩

/-- The stack is set, and then `sync_sockets` runs. -/
theorem set_any_ip_ran {on : Bool} (ran : iface.InterfaceOf.set_any_ip tcp udp s on ss = ok (next, told)) :
    Stack.set_any_ip s.stack on = ok next.stack ∧ next = { s with stack := next.stack } ∧
      iface.InterfaceOf.sync_sockets tcp udp next ss = ok told := by
  unfold iface.InterfaceOf.set_any_ip at ran
  obtain ⟨_, sets, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, syncs, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  exact ⟨sets, rfl, syncs⟩

#print axioms set_ip_addrs_ran
#print axioms set_any_ip_ran

end StackEffect
