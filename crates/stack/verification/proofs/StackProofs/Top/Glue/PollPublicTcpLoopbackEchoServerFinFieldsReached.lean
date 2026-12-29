import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoServerFinalAckReached
import StackProofs.Lemmas.StandardMessages

/-! Preserved native FIN receive inputs at the server's third echo poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

/-- Fields of the emitted server row and exact sequence bounds for its later ACK.
The FIN receiver uses the acknowledged end position once the fourth echo poll
advances SND.UNA. -/
structure LoopbackEchoServerFinBeforeAck (row : LoopbackTcpRow) : Prop where
  reset : row.reset = .None
  reportsPending : row.reports.pending = false
  recvFin : row.incarnation.recv.fin = false
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64
  ecnOff : row.incarnation.agreed.ecn = .Off
  coldTxClear : row.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0
  warm : coldTx row = false
  recvSpace : 2 ^ 32 ≤ row.incarnation.recv.next.val
  recvBound : row.incarnation.recv.next.val + 1 < seq.LIMIT.val
  sendSpace : 2 ^ 32 ≤ row.incarnation.send.max.val
  sendBound : row.incarnation.send.max.val < 2 ^ 62
  defaultRttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  initialRtoRange : 1000 ≤ row.incarnation.rtt.rto.val ∧ row.incarnation.rtt.rto.val ≤ 60000

/-- Carry the ordinary server fields through the exact receive, consume and
third native send, and bound the resulting positions using the handshake. -/
theorem loopback_echo_third_sent_server_fin_fields
    {firstIfc thirdIfc : ifaceOn! lm 7172#usize standardMessages}
    {firstSockets thirdSockets : AppVecSockets} {clientHandle : sockets.TcpHandle} {packet : Slice U8}
    {host : AppVecTcpHost} {base client clientAcked : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} {serverPort clientPort : U16}
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (timers : LoopbackFinalAckServerTimers base serverPort clientPort)
    (first : LoopbackTcpEchoFirstPoll firstIfc firstSockets clientHandle
      { base with settings.ack_delay_ms := 0#u64 } client extra
      clientPort serverPort pre.cliNext64 pre.srvNext64)
    (received : LoopbackTcpEchoServerReceive first)
    (third : LoopbackTcpEchoThirdPoll thirdIfc thirdSockets packet host
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow
        { base with settings.ack_delay_ms := 0#u64 } received.rx received.next received.line)))
      clientAcked extra serverPort clientPort pre.srvNext64 received.next) :
    LoopbackEchoServerFinBeforeAck third.sent := by
  have fields := third.sentPreserved
  have bit : third.sent.incarnation.cold_mask.val &&& conn.COLD_TX.val = 0 := by
    rw [fields.coldMask, conn.COLD_TX_val]
    change base.incarnation.cold_mask.val &&& 1 = 0
    have h : base.incarnation.cold_mask.val &&& 19 &&& 1 = base.incarnation.cold_mask.val &&& 1 := by
      rw [Nat.and_assoc, show (19 : Nat) &&& 1 = 1 by decide]
    rw [← h, timers.hotMask, Nat.zero_and]
  have warm : coldTx third.sent = false := by
    cases h : coldTx third.sent with
    | false => rfl
    | true => exact False.elim ((fields.postColdSound timers.reply.coldSound).1 h bit)
  have ecn : third.sent.incarnation.agreed.ecn = .Off := by
    cases h : third.sent.incarnation.agreed.ecn with
    | Off => rfl
    | On =>
      have enabled : coldTx third.sent = true := by
        unfold coldTx
        change third.sent.agreed.ecn = .On at h
        simp [h, Bool.or_assoc]
      rw [warm] at enabled
      contradiction
  have cycle : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
  have clientSpace : 2 ^ 32 ≤ pre.cliNext64.val := by rw [pre.cliNextVal, pre.cliIssVal, cycle]; omega
  have serverSpace : 2 ^ 32 ≤ pre.srvNext64.val := by rw [pre.srvNextVal, pre.srvIssVal, cycle]; omega
  have recvBound := loopback_final_ack_client_next_le pre
  have sendBound := loopback_final_ack_server_next_le pre
  refine {
    reset := fields.reset.trans timers.ordinary.reset
    reportsPending := by rw [fields.reports]; exact timers.reportsPending
    recvFin := fields.receiveFin.trans timers.recvFin
    receiveShift := by rw [fields.agreed]; exact timers.ordinary.receiveShift
    sendMss := by rw [fields.agreed]; exact timers.ordinary.sendMss
    ecnOff := ecn
    coldTxClear := bit
    warm := warm
    recvSpace := ?_
    recvBound := ?_
    sendSpace := ?_
    sendBound := ?_
    defaultRttConfig := fields.rttConfig.trans timers.reply.defaultRttConfig
    initialRtoRange := by rw [fields.rtt]; exact timers.reply.initialRtoRange }
  · rw [fields.receiveNext]
    change 2 ^ 32 ≤ received.next.val
    rw [received.advance]
    omega
  · rw [fields.receiveNext, seq.LIMIT_val]
    change received.next.val + 1 < 2 ^ 62
    rw [received.advance]
    omega
  · rw [third.sentMax, third.endPosition]
    omega
  · rw [third.sentMax, third.endPosition]
    omega

/-- Exact preserved FIN inputs on the original two-slot arena. -/
theorem bare_ip_loopback_third_echo_server_fin_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {distinct : serverPort ≠ clientPort}
    {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackPoll1SynOutcome opened}
    {p2 : BareIpLoopbackPoll2SynAckOutcome distinct p1}
    {p3 : BareIpLoopbackPoll3AckOutcome p2}
    (p4 : BareIpLoopbackTcpEstablishedOutcome p3)
    {firstIfc thirdIfc : ifaceOn! lm 7172#usize standardMessages}
    {firstSockets thirdSockets : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {client clientAcked : LoopbackTcpRow}
    (first : LoopbackTcpEchoFirstPoll firstIfc firstSockets f.client
      { p4.server with settings.ack_delay_ms := 0#u64 } client none
      clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64)
    (received : LoopbackTcpEchoServerReceive first)
    (third : LoopbackTcpEchoThirdPoll thirdIfc thirdSockets packet host
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow
        { p4.server with settings.ack_delay_ms := 0#u64 } received.rx received.next received.line)))
      clientAcked none serverPort clientPort p2.synAckTx.srvNext64 received.next) :
    LoopbackEchoServerFinBeforeAck third.sent :=
  loopback_echo_third_sent_server_fin_fields p2.finalAckPredecessor p4.serverTimers first received third

/-- The same exact preserved FIN inputs with the native rearmed listener
retained in the third physical slot. -/
theorem bare_ip_loopback_three_third_echo_server_fin_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture arenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    {p1 : BareIpLoopbackThreePoll1Outcome opened}
    {p2 : BareIpLoopbackThreePoll2Outcome p1}
    {p3 : BareIpLoopbackThreePoll3Outcome p2}
    (p4 : BareIpLoopbackThreeTcpEstablishedOutcome p3)
    (timers : LoopbackFinalAckServerTimers p4.server serverPort clientPort)
    {firstIfc thirdIfc : ifaceOn! lm 7172#usize standardMessages}
    {firstSockets thirdSockets : AppVecSockets} {packet : Slice U8}
    {host : AppVecTcpHost} {client clientAcked spare : LoopbackTcpRow}
    (first : LoopbackTcpEchoFirstPoll firstIfc firstSockets f.client
      { p4.server with settings.ack_delay_ms := 0#u64 } client (some spare)
      clientPort serverPort p2.cliNext64 p2.synAckTx.srvNext64)
    (received : LoopbackTcpEchoServerReceive first)
    (third : LoopbackTcpEchoThirdPoll thirdIfc thirdSockets packet host
      (loopbackEchoClearedReceive (loopbackPureAckSentRow (loopbackEchoReceivedRow
        { p4.server with settings.ack_delay_ms := 0#u64 } received.rx received.next received.line)))
      clientAcked (some spare) serverPort clientPort p2.synAckTx.srvNext64 received.next) :
    LoopbackEchoServerFinBeforeAck third.sent :=
  loopback_echo_third_sent_server_fin_fields p2.finalAckPredecessor timers first received third

#print axioms loopback_echo_third_sent_server_fin_fields
#print axioms bare_ip_loopback_third_echo_server_fin_fields
#print axioms bare_ip_loopback_three_third_echo_server_fin_fields

end StackGlue.Poll
