import StackProofs.Top.Glue.PollWake
import StackProofs.Top.Glue.PollEgressState
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual wake calculation of a timestamp query. -/
structure PollAtRead (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im)
    (set : Sockets) (timestamp : time.Instant) (answer : Option time.Instant) : Prop where
  calculation : ∃ base raw wake next,
    facade.effective_micros s.stack.last_now timestamp.micros = ok base ∧
    iface.instant_to_ms timestamp = ok raw ∧
    sockets.upper.SocketSet.wake tcp udp set = ok wake ∧
    Stack.next_poll_ms lm.mem im.mem s.stack raw wake = ok next ∧
    facade.poll_at_micros base next = ok (answer.map (·.micros))

/-- The delay uses the absolute wake returned by the same timestamp query. -/
structure PollDelayRead (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : ifaceOn! lm im)
    (set : Sockets) (timestamp : time.Instant) (answer : Option time.Duration) : Prop where
  calculation : ∃ base wake,
    facade.effective_micros s.stack.last_now timestamp.micros = ok base ∧
    PollAtRead tcp udp s set timestamp wake ∧
    (match wake with
      | none => answer = none
      | some at_ => ∃ dur, answer = some dur ∧ facade.poll_delay_micros base at_.micros = ok dur.micros)

theorem PollAtRead.of_run {s s' : ifaceOn! lm im} {set : Sockets} {timestamp : time.Instant}
    {answer : Option time.Instant}
    (ran : iface.InterfaceOf.poll_at lm.mem im.mem tcp udp s timestamp set = ok (answer, s')) :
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

theorem PollDelayRead.of_run {s s' : ifaceOn! lm im} {set : Sockets} {timestamp : time.Instant}
    {answer : Option time.Duration}
    (ran : iface.InterfaceOf.poll_delay lm.mem im.mem tcp udp s timestamp set = ok (answer, s')) :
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

#print axioms PollAtRead.of_run
#print axioms PollDelayRead.of_run
end StackGlue.Poll
