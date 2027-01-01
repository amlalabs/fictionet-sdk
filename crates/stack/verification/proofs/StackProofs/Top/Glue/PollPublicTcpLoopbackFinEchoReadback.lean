import StackProofs.Top.Glue.PollPublicTcpLoopbackFinFirstPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen
import TcpLayer.Top.Wake.Far

/-! # Carry the fourth-poll receive and application readback into native close -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-- The client row after its exact final echo ACK and the application read
that drains all six echoed bytes. -/
def loopbackEchoClientDrained (receiver : LoopbackTcpRow) : LoopbackTcpRow :=
  loopbackEchoClearedReceive (loopbackPureAckSentRow receiver)

/-- The actual fourth receive's ACK fields remain true after the native ACK,
application read and client close. Close queues FIN and leaves the already
advertised receive window and the original native send state intact. -/
theorem loopback_echo_client_ready_for_fin
    (receiver : LoopbackTcpRow) (fields : LoopbackTcpEchoAckFields receiver)
    (drained : receiver.incarnation.send.max = receiver.incarnation.send.next)
    (sendOpen : receiver.incarnation.send.window ≠ 0#u64 ∧ LoopbackSendOpen receiver.incarnation.send)
    (seqBound : receiver.incarnation.send.next.val + 1 ≤ U64.max)
    (pastIss : receiver.incarnation.send.iss < receiver.incarnation.send.next)
    (warm : receiver.incarnation.cold_mask &&& (~~~conn.COLD_IW) = 0#u8) :
    LoopbackFinReady (loopbackClientCloseRow (loopbackEchoClientDrained receiver)) := by
  have wake : 0#u64 < receiver.incarnation.timers.wake := by
    rw [fields.wake]
    change 0 < seq.FAR.val
    rw [TcpLayerTop.far_eq]
    decide
  exact {
    state := Or.inl rfl, queued := rfl, sendEmpty := fields.empty
    drainedUna := fields.drained.symm, drainedMax := drained, sendOpen, seqBound, pastIss
    resend := fields.resend, noPathRetry := fields.retry, keepAlive := fields.keepAlive
    reset := fields.reset, idle := fields.idle, warm, receiveShift := fields.receiveShift
    recvEdge := fields.edge, recvEmpty := rfl, recvCapacity := fields.recvCap.moved, sendMss := fields.sendMss
    stamps := fields.stamps, network := fields.network, checksum := fields.checksum
    now := fields.now, wake, owes := rfl }

#print axioms loopback_echo_client_ready_for_fin

end StackGlue.Poll
