import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Effect.Stack.LastNow

/-! # What decides the answer of `poll_egress`

The answer does not count the sync and the pulls before the loop. The loop's
`changed` bit is settled by its first lower step and its first transport turn:
every later round starts with the bit set. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {isIp : Bool}

/-- The sweep's bit: an arrival or a failed neighbour lookup changed a socket
since the last poll's end, or a TCP row was touched and TCP called a socket, a
report was handed up since the last sweep, or the sweep itself took a report
from the layer. The sweep clears the arrival bit. -/
theorem finish_egress_poll_answer {before after : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    (∃ told, swept = (before.arrived_changed ||
          before.tcp.touched && (before.tcp.called || before.tcp.reported || told)) ∧
        (told = true ↔ before.tcp.touched = true ∧ before.tcp.pending = true ∧
          StackEffect.SweepHasReport tcp before.tcp)) ∧
      after.arrived_changed = false := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : before.tcp.touched with
  | false =>
    simp only [touched, Bool.false_eq_true, ↓reduceIte] at run
    cases Library.ok_inj run
    exact ⟨⟨false, by simp⟩, rfl⟩
  | true =>
    simp only [touched, ↓reduceIte] at run
    obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · rename_i pending
      obtain ⟨⟨told, _⟩, settle, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      refine ⟨⟨told, by simp [Bool.or_assoc], ?_⟩, rfl⟩
      simpa [pending, StackEffect.SweepHasReport] using StackEffect.tcpSockets_settle_pending_reported settle
    · rename_i pending
      cases Library.ok_inj run
      exact ⟨⟨false, by simp, by simp [pending]⟩, rfl⟩

/-- The public answer, from the loop's bit and the sweep's. -/
theorem StandaloneEgressRun.answer_eq {timestamp : time.Instant} {start entry mid out : State} {eff : time.Instant}
    {timed cfg : iface.InterfaceOf R MB} {synced : Socks} {changed swept : Bool} {answer : iface.PollResult}
    (run : StandaloneEgressRun driver tcp udp timestamp start eff timed cfg synced isIp entry mid changed swept
      answer out) :
    ∃ told, (told = true ↔ mid.sockets.tcp.touched = true ∧ mid.sockets.tcp.pending = true ∧
        StackEffect.SweepHasReport tcp mid.sockets.tcp) ∧
      answer = if changed || (mid.sockets.arrived_changed ||
          mid.sockets.tcp.touched && (mid.sockets.tcp.called || mid.sockets.tcp.reported || told))
        then .SocketStateChanged else .None := by
  have read := run.answer
  obtain ⟨⟨told, swept_, told_⟩, _⟩ := finish_egress_poll_answer run.sweep
  refine ⟨told, told_, ?_⟩
  rw [swept_] at read
  simp only [StackEffect.poll_result_of_eq] at read
  split at read <;> rename_i h <;> rw [← Library.ok_inj read]
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

#print axioms finish_egress_poll_answer
#print axioms StandaloneEgressRun.answer_eq

end StackGlue.Poll
