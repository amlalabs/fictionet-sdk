import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.InterfaceStack

/-! # The multicast groups and the neighbour a user names are the stack's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- An IPv4 address as the stack counts it: its four octets, the first the highest. -/
def bits4 (octets : Std.Array U8 4#usize) : U32 := core.num.U32.from_be_bytes octets

/-- An IPv6 address as the stack counts it: its sixteen octets, the first the highest. -/
def bits6 (octets : Std.Array U8 16#usize) : U128 := core.num.U128.from_be_bytes octets

variable {p : PublicProfile} {n n' : NetOf p} {dev : p.D}

/-- `Net::learn_neighbour4` is one `learn_neighbour4` of the stack, on the interface's stack and the sockets. -/
theorem learn_neighbour4 {address : fictionet_net.core.net.ip_addr.Ipv4Addr} {link : Std.Array U8 6#usize}
    (ran : fictionet_net.net.Net.learn_neighbour4 p.tcp p.udp n address link = ok n') :
    ∃ next told below, Leaves (before := stateOf n dev)
      (one (.learnNeighbour4 (bits4 address.octets) link next told below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.learn_neighbour4, fictionet_net.iface.InterfaceOf.learn_neighbour4,
    StackEffect.interface_stack_mut_eq, fictionet_net.core.net.ip_addr.Ipv4Addr.to_bits, Std.bind_ok] at ran
  obtain ⟨⟨_, _⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨⟨next, told⟩, run, rest⟩ := Counted.bind_ok_inv inner
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨next, told, run, rfl⟩

variable {A : Type} {addr : A} {group : addresses.Address} {answer : Bool}
  (into : core.convert.Into A addresses.Address)

/-- `Net::join_multicast_group` is one `join_group4` or `join_group6` of the stack, by the address the
caller's value converts to. The user gets the stack's answer. -/
theorem join_multicast_group (named : into.into addr = ok group)
    (ran : fictionet_net.net.Net.join_multicast_group p.tcp p.udp into n addr = ok (answer, n')) :
    ∃ next, match group with
      | .V4 a => ∃ below, Leaves (before := stateOf n dev) (one (.joinGroup4 (bits4 a) answer next below)) (stateOf n' dev)
      | .V6 a => ∃ below, Leaves (before := stateOf n dev) (one (.joinGroup6 (bits6 a) answer next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.join_multicast_group, fictionet_net.iface.InterfaceOf.join_multicast_group, named, Std.bind_ok] at ran
  obtain ⟨⟨_, _⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  cases group <;>
  · simp only [StackEffect.interface_stack_mut_eq, lift, Std.bind_ok] at inner
    obtain ⟨⟨_, next⟩, run, rest⟩ := Counted.bind_ok_inv inner
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
    exact ⟨next, run, rfl⟩

/-- `Net::leave_multicast_group` is one `leave_group4` or `leave_group6` of the stack, by the address the
caller's value converts to. The user gets the stack's answer. -/
theorem leave_multicast_group (named : into.into addr = ok group)
    (ran : fictionet_net.net.Net.leave_multicast_group p.tcp p.udp into n addr = ok (answer, n')) :
    ∃ next, match group with
      | .V4 a => ∃ below, Leaves (before := stateOf n dev) (one (.leaveGroup4 (bits4 a) answer next below)) (stateOf n' dev)
      | .V6 a => ∃ below, Leaves (before := stateOf n dev) (one (.leaveGroup6 (bits6 a) answer next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.leave_multicast_group, fictionet_net.iface.InterfaceOf.leave_multicast_group, named, Std.bind_ok] at ran
  obtain ⟨⟨_, _⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  cases group <;>
  · simp only [StackEffect.interface_stack_mut_eq, lift, Std.bind_ok] at inner
    obtain ⟨⟨_, next⟩, run, rest⟩ := Counted.bind_ok_inv inner
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
    exact ⟨next, run, rfl⟩

/-- `Net::has_multicast_group` is one `has_group4` or `has_group6` of the stack, by the address the
caller's value converts to. The user gets the stack's answer. -/
theorem has_multicast_group (named : into.into addr = ok group)
    (ran : fictionet_net.net.Net.has_multicast_group p.tcp p.udp into n addr = ok answer) :
    match group with
      | .V4 a => ∃ below, Leaves (before := stateOf n dev) (one (.hasGroup4 (bits4 a) answer below)) (stateOf n dev)
      | .V6 a => ∃ below, Leaves (before := stateOf n dev) (one (.hasGroup6 (bits6 a) answer below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.has_multicast_group, fictionet_net.iface.InterfaceOf.has_multicast_group, named, Std.bind_ok] at ran
  cases group <;>
  · simp only [StackEffect.interface_stack_eq, lift, Std.bind_ok] at ran
    exact ⟨ran, rfl⟩

end NetCalls
