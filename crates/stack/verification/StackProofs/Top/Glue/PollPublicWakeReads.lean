import StackProofs.Top.Glue.PollWake
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual wake calculation of a timestamp query. -/
structure PollAtRead (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : iface.InterfaceOf R MB)
    (set : Sockets) (timestamp : time.Instant) (answer : Option time.Instant) : Prop where
  calculation : ∃ base raw wake next,
    facade.effective_micros s.stack.last_now timestamp.micros = ok base ∧
    iface.instant_to_ms timestamp = ok raw ∧
    sockets.upper.SocketSet.wake tcp udp set = ok wake ∧
    Stack.next_poll_ms s.stack raw wake = ok next ∧
    facade.poll_at_micros base next = ok (answer.map (·.micros))

/-- The delay uses the absolute wake returned by the same timestamp query. -/
structure PollDelayRead (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : iface.InterfaceOf R MB)
    (set : Sockets) (timestamp : time.Instant) (answer : Option time.Duration) : Prop where
  calculation : ∃ base wake,
    facade.effective_micros s.stack.last_now timestamp.micros = ok base ∧
    PollAtRead tcp udp s set timestamp wake ∧
    (match wake with
      | none => answer = none
      | some at_ => ∃ dur, answer = some dur ∧ facade.poll_delay_micros base at_.micros = ok dur.micros)

theorem PollAtRead.of_run {s s' : iface.InterfaceOf R MB} {set : Sockets} {timestamp : time.Instant}
    {answer : Option time.Instant}
    (ran : iface.InterfaceOf.poll_at tcp udp s timestamp set = ok (answer, s')) :
    PollAtRead tcp udp s set timestamp answer ∧ s' = s := by
  unfold iface.InterfaceOf.poll_at at ran
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq, bind_ok] at ran
  obtain ⟨base, effective, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨raw, converted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨wake, queried, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨next, scheduled, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨o, answerRead, ran⟩ := Library.bind_ok_inv ran
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨⟨base, raw, wake, next, effective, converted, queried, scheduled, answerRead⟩, rfl⟩
  | some at_ =>
    simp only [StackTime.from_micros_eq, bind_ok] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨⟨base, raw, wake, next, effective, converted, queried, scheduled, answerRead⟩, rfl⟩

theorem PollDelayRead.of_run {s s' : iface.InterfaceOf R MB} {set : Sockets} {timestamp : time.Instant}
    {answer : Option time.Duration}
    (ran : iface.InterfaceOf.poll_delay tcp udp s timestamp set = ok (answer, s')) :
    PollDelayRead tcp udp s set timestamp answer ∧ s' = s := by
  unfold iface.InterfaceOf.poll_delay at ran
  simp only [StackEffect.last_now_eq, StackTime.total_micros_eq, bind_ok] at ran
  obtain ⟨base, effective, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨wake, middle⟩, queried, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨absolute, rfl⟩ := PollAtRead.of_run queried
  cases wake with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨⟨base, none, effective, absolute, rfl⟩, rfl⟩
  | some at_ =>
    simp only [time.Duration.from_micros, bind_ok] at ran
    obtain ⟨micros, delay, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact ⟨⟨base, some at_, effective, absolute, ⟨⟨micros⟩, rfl, delay⟩⟩, rfl⟩

/-- These queries read the socket set and return the complete native answer. -/
inductive NativePublicWakeRead (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : State) : Type where
  | atTime (timestamp : time.Instant) (answer : Option time.Instant)
      (ran : iface.InterfaceOf.poll_at tcp udp before.ifaceState timestamp before.sockets =
        ok (answer, after.ifaceState))
      (sockets : after.sockets = before.sockets) (device : after.dev = before.dev) :
      NativePublicWakeRead tcp udp before after
  | delay (timestamp : time.Instant) (answer : Option time.Duration)
      (ran : iface.InterfaceOf.poll_delay tcp udp before.ifaceState timestamp before.sockets =
        ok (answer, after.ifaceState))
      (sockets : after.sockets = before.sockets) (device : after.dev = before.dev) :
      NativePublicWakeRead tcp udp before after

def NativePublicWakeRead.Observation {before after : State}
    (call : NativePublicWakeRead tcp udp before after) : Prop :=
  match call with
  | .atTime timestamp answer _ _ _ => PollAtRead tcp udp before.ifaceState before.sockets timestamp answer
  | .delay timestamp answer _ _ _ => PollDelayRead tcp udp before.ifaceState before.sockets timestamp answer

theorem NativePublicWakeRead.observe {before after : State} (call : NativePublicWakeRead tcp udp before after) :
    call.Observation ∧ after = before := by
  cases call with
  | atTime _ _ ran sockets device =>
    obtain ⟨seen, ifaceEq⟩ := PollAtRead.of_run ran
    refine ⟨seen, ?_⟩
    cases before
    cases after
    simp only [EgressState.mk.injEq]
    exact ⟨ifaceEq, device, sockets⟩
  | delay _ _ ran sockets device =>
    obtain ⟨seen, ifaceEq⟩ := PollDelayRead.of_run ran
    refine ⟨seen, ?_⟩
    cases before
    cases after
    simp only [EgressState.mk.injEq]
    exact ⟨ifaceEq, device, sockets⟩

#print axioms PollAtRead.of_run
#print axioms PollDelayRead.of_run
#print axioms NativePublicWakeRead.observe

end StackGlue.Poll
