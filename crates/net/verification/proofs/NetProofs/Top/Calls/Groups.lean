import NetProofs.Acceptance.NetworkCalls

/-! # The multicast groups and the neighbour a user names are the stack's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- An IPv4 address as the stack counts it: its four octets, the first the highest. -/
def bits4 (octets : Std.Array U8 4#usize) : U32 := core.num.U32.from_be_bytes octets

/-- An IPv6 address as the stack counts it: its sixteen octets, the first the highest. -/
def bits6 (octets : Std.Array U8 16#usize) : U128 := core.num.U128.from_be_bytes octets

variable {p : PublicProfile} {n n' : NetOf p} {dev : p.D}

/-- `Net::learn_neighbor` is one `learn_neighbour4` of the stack, on the interface and the sockets. -/
theorem learn_neighbor {address : fictionet_net.core.net.ip_addr.Ipv4Addr} {link : Std.Array U8 6#usize}
    (ran : fictionet_net.net.Net.learn_neighbor p.tcp p.udp p.link.mem p.ip.mem n address link = ok n') :
    ∃ next told below, Leaves (before := stateOf n dev)
      (one (.learnNeighbour4 (bits4 address.octets) link next told below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.learn_neighbor, fictionet_net.iface.InterfaceOf.learn_neighbor,
    fictionet_net.core.net.ip_addr.Ipv4Addr.to_bits, Std.bind_ok] at ran
  obtain ⟨⟨_, _⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨⟨next, told⟩, run, rest⟩ := Counted.bind_ok_inv inner
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨next, told, run, rfl⟩

variable {A : Type} {addr : A} {group : addresses.Address}
  (into : core.convert.Into A addresses.Address)

/-- `Net::join_multicast_group` is one `join_group4` or `join_group6` of the stack, by the address the
caller's value converts to. The user hears
whether the stack took the group. -/
theorem join_multicast_group {answer : Refusable Unit GroupRefused} (named : into.into addr = ok group)
    (ran : fictionet_net.net.Net.join_multicast_group p.tcp p.udp p.link.mem p.ip.mem into n addr = ok (answer, n')) :
    ∃ taken next, answer = accepted taken ∧ match group with
      | .V4 a => ∃ below, Leaves (before := stateOf n dev) (one (.joinGroup4 (bits4 a) taken next below)) (stateOf n' dev)
      | .V6 a => ∃ below, Leaves (before := stateOf n dev) (one (.joinGroup6 (bits6 a) taken next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.join_multicast_group, fictionet_net.iface.InterfaceOf.join_multicast_group, named, Std.bind_ok] at ran
  obtain ⟨⟨taken, left⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  have done : answer = accepted taken ∧ n' = { n with iface := left } := by
    cases taken <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest); exact ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := done
  cases group <;>
  · simp only [lift, Std.bind_ok] at inner
    obtain ⟨⟨_, next⟩, run, rest⟩ := Counted.bind_ok_inv inner
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
    exact ⟨_, next, rfl, run, rfl⟩

/-- `Net::leave_multicast_group` is one `leave_group4` or `leave_group6` of the stack, by the address the
caller's value converts to. The user hears
whether the stack had the group. -/
theorem leave_multicast_group {answer : Refusable Unit GroupRefused} (named : into.into addr = ok group)
    (ran : fictionet_net.net.Net.leave_multicast_group p.tcp p.udp p.link.mem p.ip.mem into n addr = ok (answer, n')) :
    ∃ taken next, answer = accepted taken ∧ match group with
      | .V4 a => ∃ below, Leaves (before := stateOf n dev) (one (.leaveGroup4 (bits4 a) taken next below)) (stateOf n' dev)
      | .V6 a => ∃ below, Leaves (before := stateOf n dev) (one (.leaveGroup6 (bits6 a) taken next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.leave_multicast_group, fictionet_net.iface.InterfaceOf.leave_multicast_group, named, Std.bind_ok] at ran
  obtain ⟨⟨taken, left⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  have done : answer = accepted taken ∧ n' = { n with iface := left } := by
    cases taken <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest); exact ⟨rfl, rfl⟩)
  obtain ⟨rfl, rfl⟩ := done
  cases group <;>
  · simp only [lift, Std.bind_ok] at inner
    obtain ⟨⟨_, next⟩, run, rest⟩ := Counted.bind_ok_inv inner
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
    exact ⟨_, next, rfl, run, rfl⟩

/-- `Net::has_multicast_group` is one `has_group4` or `has_group6` of the stack, by the address the
caller's value converts to. The user gets the stack's answer. -/
theorem has_multicast_group {answer : Bool} (named : into.into addr = ok group)
    (ran : fictionet_net.net.Net.has_multicast_group p.tcp p.udp p.link.mem p.ip.mem into n addr = ok answer) :
    match group with
      | .V4 a => ∃ below, Leaves (before := stateOf n dev) (one (.hasGroup4 (bits4 a) answer below)) (stateOf n dev)
      | .V6 a => ∃ below, Leaves (before := stateOf n dev) (one (.hasGroup6 (bits6 a) answer below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.has_multicast_group, fictionet_net.iface.InterfaceOf.has_multicast_group, named, Std.bind_ok] at ran
  cases group <;>
  · simp only [lift, Std.bind_ok] at ran
    exact ⟨ran, rfl⟩

end NetCalls
