import FictionetStack
import Library
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow

/-! The public wake queries read a stack only through its clock and the deadlines of its two
lower layers. A setter that changes neither leaves every wake answer as it was. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- `poll_at` answers the same at two interfaces with one clock and one lower deadline, for any
sockets, and returns the interface it was asked at. -/
theorem poll_at_of_lower_wake (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {i out : iface.InterfaceOf R MB}
    (clock : out.stack.last_now = i.stack.last_now)
    (wake : Stack.lower_wake out.stack = Stack.lower_wake i.stack) (timestamp : time.Instant)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr) {answer : Option time.Instant}
    (ran : iface.InterfaceOf.poll_at tcp udp i timestamp set = ok (answer, i)) :
    iface.InterfaceOf.poll_at tcp udp out timestamp set = ok (answer, out) := by
  unfold iface.InterfaceOf.poll_at at ran ⊢
  simp only [StackEffect.last_now_eq, Stack.next_poll_ms, StackEffect.clamped_now_eq, StackEffect.clampedNow, clock, wake, bind_ok] at ran ⊢
  obtain ⟨now, nowRun, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨base, baseRun, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨raw, rawRun, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨sockets, socketsRun, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨next, nextRun, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨due, dueRun, ran⟩ := Library.bind_ok_inv ran
  rw [nowRun, bind_ok, baseRun, bind_ok, rawRun, bind_ok, socketsRun, bind_ok, nextRun, bind_ok,
    dueRun, bind_ok]
  cases due with
  | none => cases Library.ok_inj ran; rfl
  | some at_ =>
    obtain ⟨instant, instantRun, ran⟩ := Library.bind_ok_inv ran
    cases Library.ok_inj ran
    simp only [instantRun, bind_ok]

end StackGlue.Poll
