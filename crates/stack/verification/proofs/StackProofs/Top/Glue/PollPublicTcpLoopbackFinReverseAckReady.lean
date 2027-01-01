import StackProofs.Top.Glue.PollPublicTcpLoopbackFinClientReverseReady
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinReverseIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinPeerAck
import TcpLayer.Top.Wake.Far

/-! The actual reverse FIN enters TIME-WAIT ready to emit its final ACK. -/

open Aeneas Aeneas.Std fictionet_layer_tcp TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- A client whose FIN is acknowledged: everything it sent is, and nothing waits. -/
structure LoopbackFinWaitTwoDrained (row : LoopbackTcpRow) : Prop where
  sent : ∃ position, row.incarnation.send.fin = .Sent position ∧ position < row.incarnation.send.next
  empty : row.send_buffer.len = 0#usize
  drained : row.incarnation.send.next = row.incarnation.send.una
  past : row.incarnation.send.next ≠ row.incarnation.send.iss
  resend : row.incarnation.resend = .No
  keepAlive : row.incarnation.keep_alive_owed = .No
  noPathRetry : row.flight.retry_end = 0#u64
  reset : row.reset = .None

/-- Fields carried by the normalized client into the native reverse FIN
receive. The receive itself determines the owed flag and TIME-WAIT timers. -/
structure LoopbackReverseFinAckInput (client : LoopbackTcpRow) : Prop where
  quiet : LoopbackFinWaitTwoDrained client
  receiveShift : client.incarnation.agreed.receive_shift = 0#u8
  recvCap : LoopbackRing client.recv_buffer
  recvLen : client.recv_buffer.len = 0#usize
  sendMss : client.incarnation.agreed.send_mss = 1460#u64
  network : client.incarnation.ends.network = .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
  checksum : TxChecksumAndMtuOk client
  early : client.early.len = 0#usize
  cold : coldTx client = false
  now : client.now = 0#u64

theorem loopback_reverse_fin_ack_input_after_client_ack {before after : LoopbackTcpRow} {window : U16}
    (first : LoopbackFirstFinClientAckFields before) (post : LoopbackFinWaitTwoAckReadback before after window) :
    LoopbackReverseFinAckInput { after with owes := false } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (congrArg assemble.Runs.len post.settled.early).trans first.prediction.early, post.coldTxFalse,
    post.now.trans first.prediction.now⟩
  · exact ⟨post.quiet.sent, post.quiet.empty, post.quiet.drained, post.quiet.past,
      post.quiet.resend, post.quiet.keepAlive, post.quiet.noPathRetry, post.quiet.reset⟩
  · change after.incarnation.agreed.receive_shift = _
    rw [post.agreed]
    exact first.receiveShift
  · change LoopbackRing after.recv_buffer
    rw [post.recvRing]
    exact first.recvCap
  · change after.recv_buffer.len = _
    rw [post.recvRing]
    exact first.recvLen
  · change after.incarnation.agreed.send_mss = _
    rw [post.agreed]
    exact first.sendMss
  · change after.incarnation.ends.network = _
    rw [post.ends]
    exact first.network
  · change TxChecksumAndMtuOk after
    unfold TxChecksumAndMtuOk conn.Conn.ends conn.Conn.tx_base_sum conn.Conn.tx_max_len at *
    rw [post.ends, post.txSum, post.txMax]
    exact first.checksum

private theorem time_wait_wake_positive {client receiver : LoopbackTcpRow}
    (timers : LoopbackReverseFinTimers client receiver) (now : client.now = 0#u64) :
    0#u64 < receiver.incarnation.timers.wake := by
  change 0 < receiver.incarnation.timers.wake.val
  rw [timers.wake, timers.deadline, now, TcpLayerTop.far_eq]
  decide

private theorem time_wait_fin_not_unsent {client receiver : LoopbackTcpRow} {window : U16}
    (input : LoopbackFinWaitTwoDrained client) (received : LoopbackReverseFinReceived client receiver window)
    (fin : receiver.incarnation.send.fin = client.incarnation.send.fin) :
    TcpEffect.finUnsent receiver = false := by
  obtain ⟨position, sent, past⟩ := input.sent
  unfold TcpEffect.finUnsent
  rw [fin, sent, received.sendNext]
  exact decide_eq_false (not_le_of_gt past)

private theorem time_wait_ack_edge {client receiver : LoopbackTcpRow} {window : U16}
    (ready : LoopbackReverseFinReceiveReady client window) (received : LoopbackReverseFinReceived client receiver window) :
    receiver.incarnation.recv.edge.val = receiver.incarnation.recv.next.val + 8185 := by
  calc
    receiver.incarnation.recv.edge.val = client.incarnation.recv.edge.val := congrArg UScalar.val received.edge
    _ = client.incarnation.recv.next.val + 8186 := ready.recvEdge
    _ = (client.incarnation.recv.next.val + 1) + 8185 := by
      rw [Nat.add_assoc, show (1 : Nat) + 8185 = 8186 by decide]
    _ = receiver.incarnation.recv.next.val + 8185 := congrArg (· + 8185) received.next.symm

private theorem time_wait_tx_cache {client receiver : LoopbackTcpRow}
    (frame : LoopbackReverseFinRowFrame client receiver) (cache : TxChecksumAndMtuOk client) :
    TxChecksumAndMtuOk receiver := by
  unfold TxChecksumAndMtuOk conn.Conn.ends conn.Conn.tx_base_sum conn.Conn.tx_max_len at *
  rw [frame.ends, frame.txSum, frame.txMax]
  exact cache

/-- The actual reverse FIN leaves a drained original client with an owed
pure ACK. Its receive edge is unchanged while the FIN advanced RCV.NXT. -/
theorem loopback_reverse_fin_time_wait_ack_fields {client receiver : LoopbackTcpRow} {window : U16}
    (ready : LoopbackReverseFinReceiveReady client window) (input : LoopbackReverseFinAckInput client)
    (received : LoopbackReverseFinReceived client receiver window) (timers : LoopbackReverseFinTimers client receiver)
    (frame : LoopbackReverseFinRowFrame client receiver)
    (fin : receiver.incarnation.send.fin = client.incarnation.send.fin)
    (iss : receiver.incarnation.send.iss = client.incarnation.send.iss) :
    LoopbackFinAckNativeFields receiver := by
  refine {
    owes := received.owes
    past := by rw [received.sendNext, iss]; exact input.quiet.past
    drained := by rw [received.sendNext, received.sendUna]; exact input.quiet.drained
    allAcked := by rw [received.sendMax, received.sendUna]; exact ready.sendDrained
    empty := by rw [received.sendRing]; exact input.quiet.empty
    fin := time_wait_fin_not_unsent input.quiet received fin
    keepAlive := frame.keepAlive.trans input.quiet.keepAlive
    resend := frame.resend.trans input.quiet.resend
    retry := by rw [frame.retry]; exact input.quiet.noPathRetry
    reset := received.reset.trans input.quiet.reset
    idle := frame.idle.trans ready.idle
    ackTimer := timers.ack
    persistTimer := timers.persist
    wake := time_wait_wake_positive timers input.now
    receiveShift := by rw [received.agreed]; exact input.receiveShift
    edge := time_wait_ack_edge ready received
    recvCap := by rw [received.recvRing]; exact input.recvCap
    recvLen := by rw [received.recvRing]; exact input.recvLen
    sendMss := by rw [received.agreed]; exact input.sendMss
    coldClear := frame.cold input.early input.cold
    stamps := by rw [received.agreed]; exact ready.stamps
    network := by rw [frame.ends]; exact input.network
    checksum := time_wait_tx_cache frame input.checksum
    now := frame.now.trans input.now }

#print axioms loopback_reverse_fin_ack_input_after_client_ack
#print axioms loopback_reverse_fin_time_wait_ack_fields

end StackGlue.Poll
