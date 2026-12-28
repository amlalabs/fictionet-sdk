import StackProofs.Top.Glue.PollPublicTcpLoopbackFinClientAckReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseReceiveOpen

/-! The same normalized FinWait2 row is ready for the actual reverse FIN. -/

open Aeneas Aeneas.Std fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native advancing ACK fixes the send window and retains the
old receive edge. Native owed normalization changes only the owed flag. -/
theorem loopback_reverse_fin_receive_ready_after_client_ack {before after : LoopbackTcpRow} {window : U16}
    (initial : LoopbackFirstFinClientAckFields before) (post : LoopbackFinWaitTwoAckReadback before after window)
    (recvSpace : 2 ^ 32 ≤ before.incarnation.recv.next.val)
    (recvBound : before.incarnation.recv.next.val + 1 < seq.LIMIT.val)
    (sendBound : before.incarnation.send.max.val < seq.LIMIT.val) :
    LoopbackReverseFinReceiveReady { after with owes := false } window := by
  have sendSpace : 2 ^ 32 ≤ after.incarnation.send.una.val := by
    rw [post.sendUna, initial.advancing.unitFlight]
    have floor := initial.advancing.issSpace
    have past := initial.advancing.pastIss
    rw [seq.CYCLE_val] at floor
    omega
  have sendLimit : after.incarnation.send.una.val < 2 ^ 62 := by
    rw [post.sendUna]
    rwa [seq.LIMIT_val] at sendBound
  exact {
    state := post.quiet.state
    recvFin := by change after.incarnation.recv.fin = false; rw [post.recv]; exact initial.recvFin
    recvEdge := by
      change after.incarnation.recv.edge.val = after.incarnation.recv.next.val + 8186
      rw [post.recv]
      exact initial.recvEdge
    recvSpace := by change 2 ^ 32 ≤ after.incarnation.recv.next.val; rw [post.recv]; exact recvSpace
    recvBound := by
      change after.incarnation.recv.next.val + 1 < seq.LIMIT.val
      rw [post.recv]
      exact recvBound
    synAcked := by
      have past := initial.advancing.pastIss
      change after.incarnation.send.iss.val < after.incarnation.send.una.val
      rw [post.settled.iss, post.sendUna, initial.advancing.unitFlight]
      omega
    sendSpace
    sendBound := sendLimit
    sendDrained := post.sendMax.trans post.sendUna.symm
    sendWindow := post.sendWindow
    sendShift := by change after.incarnation.agreed.send_shift = _; rw [post.agreed]; exact initial.prediction.shift
    sendEmpty := post.quiet.empty
    finSent := by
      obtain ⟨_, sent, past⟩ := post.quiet.sent
      exact .of_sent sent past
    stamps := by change after.incarnation.agreed.stamps = .Off; rw [post.agreed]; exact initial.prediction.stamps
    ecn := by change after.incarnation.agreed.ecn = .Off; rw [post.agreed]; exact initial.agreedEcn
    idle := post.idle
    lastKeepAlive := post.lastKeepAlive.trans initial.prediction.keepAlive }

#print axioms loopback_reverse_fin_receive_ready_after_client_ack

end StackGlue.Poll
