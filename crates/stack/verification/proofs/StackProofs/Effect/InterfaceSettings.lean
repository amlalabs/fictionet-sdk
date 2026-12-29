import StackProofs.Acceptance.OnMemory
import FictionetStack

/-! # The interface's settings go to its stack

Each is the stack's call of the same name on the interface's stack, and the rest of the interface stays. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- A call that ends by putting what it got into its result. -/
private theorem bind_ok_iff {A B : Type} {r : Result A} {f : A → B} {b : B} :
    (do let a ← r; ok (f a)) = ok b ↔ ∃ a, r = ok a ∧ b = f a := by
  cases r <;> simp [eq_comm]

variable {R MB : Usize} {i next : ifaceOn! lm R MB}

theorem interface_join_group4_iff {group : U32} {answer : Bool} :
    iface.settings.InterfaceOf.join_group4 lm.mem i group = ok (answer, next) ↔
      ∃ s, Stack.join_group4 lm.mem i.stack group = ok (answer, s) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : Bool × stackOn! lm R MB => (r.1, { i with stack := r.2 }))).trans ?_
  simp [and_left_comm]

theorem interface_join_group6_iff {group : U128} {answer : Bool} :
    iface.settings.InterfaceOf.join_group6 lm.mem i group = ok (answer, next) ↔
      ∃ s, Stack.join_group6 lm.mem i.stack group = ok (answer, s) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : Bool × stackOn! lm R MB => (r.1, { i with stack := r.2 }))).trans ?_
  simp [and_left_comm]

theorem interface_leave_group4_iff {group : U32} {answer : Bool} :
    iface.settings.InterfaceOf.leave_group4 lm.mem i group = ok (answer, next) ↔
      ∃ s, Stack.leave_group4 lm.mem i.stack group = ok (answer, s) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : Bool × stackOn! lm R MB => (r.1, { i with stack := r.2 }))).trans ?_
  simp [and_left_comm]

theorem interface_leave_group6_iff {group : U128} {answer : Bool} :
    iface.settings.InterfaceOf.leave_group6 lm.mem i group = ok (answer, next) ↔
      ∃ s, Stack.leave_group6 lm.mem i.stack group = ok (answer, s) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : Bool × stackOn! lm R MB => (r.1, { i with stack := r.2 }))).trans ?_
  simp [and_left_comm]

theorem interface_set_reassembly_timeout_iff {timeout : time.Duration} {answer : Bool} :
    iface.settings.InterfaceOf.set_reassembly_timeout lm.mem i timeout = ok (answer, next) ↔
      ∃ s, Stack.set_reassembly_timeout lm.mem i.stack timeout = ok (answer, s) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : Bool × stackOn! lm R MB => (r.1, { i with stack := r.2 }))).trans ?_
  simp [and_left_comm]

theorem interface_set_hardware_addr_iff {address : Option (Std.Array U8 6#usize)} {answer : Bool} :
    iface.settings.InterfaceOf.set_hardware_addr lm.mem i address = ok (answer, next) ↔
      ∃ s, Stack.set_hardware_addr lm.mem i.stack address = ok (answer, s) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : Bool × stackOn! lm R MB => (r.1, { i with stack := r.2 }))).trans ?_
  simp [and_left_comm]

theorem interface_set_receive_limit_iff {limit : Usize} :
    iface.settings.InterfaceOf.set_receive_limit lm.mem i limit = ok next ↔
      ∃ s, Stack.set_receive_limit lm.mem i.stack limit = ok s ∧ next = { i with stack := s } :=
  bind_ok_iff

theorem interface_learn_neighbour4_iff {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss told : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {address : U32} {link : Std.Array U8 6#usize} :
    iface.settings.InterfaceOf.learn_neighbour4 lm.mem tcp udp i ss address link = ok (next, told) ↔
      ∃ s, Stack.learn_neighbour4 lm.mem (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) i.stack ss address link =
        ok (s, told) ∧ next = { i with stack := s } := by
  refine (bind_ok_iff (f := fun r : stackOn! lm R MB × _ => ({ i with stack := r.1 }, r.2))).trans ?_
  simp [and_comm]

end StackEffect
