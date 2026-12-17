import StackProofs.Top.Glue.PollPublicTcpLoopbackFinThirdReleasedPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackFinLastAckIngress
import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataSent
import TcpLayer.Lemmas.Flight.FinHistory

/-! # Exact final ACK prerequisites from the actual released server FIN -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

/-- Row invariants retained by the previously drained server before FIN output. -/
structure LoopbackLastAckBeforeFin (row : LoopbackTcpRow) : Prop where
  cold : ColdMaskSound row
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  emptyFlight : ∀ iss una top text, FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una top text
  sackedEmpty : row.sacked.len = 0#usize
  issCycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  sendLimit : row.incarnation.send.next.val + 1 ≤ seq.LIMIT.val
  recvLimit : row.incarnation.recv.next.val < seq.LIMIT.val
  congestion : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rtt : (RttProofs.tcp row.incarnation.rtt).Bounded
  early : row.early.len = 0#usize
  lastKeepAlive : row.incarnation.last_keep_alive = seq.FAR
  sendWindow : 0#u64 < row.incarnation.send.window
  noFar : row.incarnation.tw_at_far = false
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  urgent : row.reports.urgent = false
  icmp : row.reports.icmp.active = false
  r1 : row.reports.r1 = false
  abandoned : row.reports.abandoned = 0#u64

/-- Native final ACK prerequisites on the exact reached LastAck server. -/
structure LoopbackLastAckServerInputs (sent : LoopbackTcpRow) : Prop where
  advancing : LoopbackFinAdvancingAckReady sent
  prediction : LoopbackFinAckPredictionReads sent
  empty : sent.send_buffer.len = 0#usize
  reset : sent.reset = .None
  urgent : sent.reports.urgent = false
  icmp : sent.reports.icmp.active = false
  r1 : sent.reports.r1 = false
  abandoned : sent.reports.abandoned = 0#u64

private theorem cold_sound_reverse_fin {before sent : LoopbackTcpRow}
    (frame : LoopbackFinSentReadback before sent)
    (state : before.incarnation.state = .CloseWait) (sound : ColdMaskSound before) :
    ColdMaskSound sent := by
  have mask : sent.incarnation.cold_mask = before.incarnation.cold_mask := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.cold_mask) frame.row
    exact kept
  have tx : coldTx sent = coldTx before := by
    conv_lhs => rw [frame.row]
    unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed conn.Conn.send_cold
      conn.Conn.congestion conn.Conn.state conn.Conn.send
    dsimp only
    rw [frame.state, state]
  have rx : coldRx sent = coldRx { before with incarnation.retrans.r1_advised := sent.incarnation.retrans.r1_advised } := by
    conv_lhs => rw [frame.row]
    rfl
  exact loopback_sent_cold_sound before sent mask tx rx frame.r1 sound

theorem loopback_last_ack_server_inputs_of_native_fin
    {before sent : LoopbackTcpRow} {window : U16} {unread : Usize} (ready : LoopbackReverseFinReady before window unread)
    (invariant : LoopbackLastAckBeforeFin before) (frame : LoopbackFinSentReadback before sent)
    (wake : 0#u64 < sent.incarnation.timers.wake) : LoopbackLastAckServerInputs sent := by
  have una : sent.incarnation.send.una = before.incarnation.send.next := frame.una.trans ready.drainedUna
  have iss : sent.incarnation.send.iss = before.incarnation.send.iss := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.send.iss) frame.row
    exact kept
  have recv : sent.incarnation.recv.next = before.incarnation.recv.next := by
    have kept := congrArg (fun row : LoopbackTcpRow => row.incarnation.recv.next) frame.row
    exact kept
  have sackLen : sent.sacked.len = 0#usize := by rw [frame.row]; exact invariant.sackedEmpty
  have flight : RowFlightWf (runsLaw vecTcpStorageLaws) sent := by
    have prior : FlightWf (runsLaw vecTcpStorageLaws) before.flight sent.incarnation.send.iss.val
        sent.incarnation.send.una.val sent.incarnation.send.max.val
        (textStart sent + sent.send_buffer.len.val) := invariant.emptyFlight _ _ _ _
    obtain ⟨tracked, record, valid⟩ := TcpLayerFlight.flight_record_fin_total 20#u64 false prior
    rw [Result.ok_injective (record.symm.trans frame.flightCall)] at valid
    exact valid
  exact {
    advancing := {
      state := .inr (by rw [frame.state, ready.state])
      fin := by rw [una]; exact frame.fin
      unitFlight := by rw [una]; exact frame.step
      sendNext := frame.nextMax
      coldMask := cold_sound_reverse_fin frame ready.state invariant.cold
      sendRing := by rw [frame.row]; exact invariant.sendRing
      flight := ⟨flight, by
        intro same
        have past := ready.pastIss
        change before.incarnation.send.iss.val < before.incarnation.send.next.val at past
        rw [iss] at same
        have value := congrArg UScalar.val same
        rw [frame.step] at value
        omega⟩
      sacked := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp [TcpLayerSackInv.boardOf, sackLen, TcpProtoSpec.SackRecovery.Apart]
      issSpace := by rw [iss]; exact invariant.issCycle
      pastIss := by rw [iss, una]; exact ready.pastIss
      maxBound := by rw [frame.step]; exact invariant.sendLimit
      recvBound := by rw [recv]; exact invariant.recvLimit
      shift := by
        rw [frame.row]
        change before.incarnation.agreed.send_shift.val ≤ 14
        rw [invariant.sendShift]
        decide
      congestion := by rw [frame.row]; exact invariant.congestion
      rttConfig := by rw [frame.row]; exact invariant.rttConfig
      rttBound := by rw [frame.row]; exact invariant.rtt }
    prediction := {
      idle := by rw [frame.row]; exact ready.idle
      early := by rw [frame.row]; exact invariant.early
      keepAlive := by rw [frame.row]; exact invariant.lastKeepAlive
      sendWindow := by rw [frame.row]; exact invariant.sendWindow
      wake
      noFar := by rw [frame.row]; exact invariant.noFar
      stamps := by rw [frame.row]; exact ready.stamps
      shift := by rw [frame.row]; exact invariant.sendShift
      now := by rw [frame.row]; exact ready.now }
    empty := by rw [frame.row]; exact ready.empty
    reset := by rw [frame.row]; exact ready.reset
    urgent := by rw [frame.row]; exact invariant.urgent
    icmp := by rw [frame.row]; exact invariant.icmp
    r1 := by rw [frame.row]; exact invariant.r1
    abandoned := by rw [frame.row]; exact invariant.abandoned }

/-- Apply the readback directly to the actual third released close poll. -/
theorem LoopbackTcpThirdReleasedPoll.final_ack_server_inputs
    {ifc : iface.InterfaceOf 7172#usize 6000#usize} {ss : AppVecSockets} {packet : Slice U8}
    {server client : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (third : LoopbackTcpThirdReleasedPoll ifc ss packet server client extra)
    (ready : LoopbackReverseFinReady server) (invariant : LoopbackLastAckBeforeFin server)
    (frame : LoopbackFinSentReadback server third.sent) : LoopbackLastAckServerInputs third.sent :=
  loopback_last_ack_server_inputs_of_native_fin ready invariant frame third.sentWake

#print axioms loopback_last_ack_server_inputs_of_native_fin
#print axioms LoopbackTcpThirdReleasedPoll.final_ack_server_inputs

end StackGlue.Poll
