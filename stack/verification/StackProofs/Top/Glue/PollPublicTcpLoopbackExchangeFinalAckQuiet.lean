import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckOpen
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckAdvance
import TcpLayer.Lemmas.AckStage.Retx
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Flight

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

open TcpLayerTopAckStageRetx
open TcpLayerTopAckStageGate
open TcpLayerArrive (refresh_cold_mask_only_mask)

private theorem cold_ack_keeps_no_resend (before after : LoopbackTcpRow)
    (una ack acked : U64) (stamps : Option (U32 × U32))
    (noResend : before.incarnation.resend = .No)
    (notFast : before.incarnation.congestion.recovery ≠ .Fast)
    (step : arrive.Conn.advance_una_cold bRef bMut eRef eMut before una ack acked stamps false =
      ok after) : after.incarnation.resend = .No := by
  have sampleKeeps {cleared sampled : LoopbackTcpRow} {board : assemble.Runs _}
      (clear : conn.Conn.clear_limited_transmit bRef bMut eRef eMut before = ok cleared)
      (sample : arrive.Conn.sample_from_ack bRef bMut eRef eMut
        (TcpEffect.advanceUnaColdPreSample cleared ack board) stamps ack = ok sampled) :
      sampled.incarnation.resend = .No ∧ sampled.incarnation.congestion.recovery ≠ .Fast := by
    have clearedFrame := clear_limited_rk bRef bMut eRef eMut before cleared clear
    have sampledFrame := sample_from_ack_keeps bRef bMut eRef eMut _ sampled stamps ack sample
    exact ⟨sampledFrame.resend.trans (clearedFrame.resend_kept.trans noResend),
      fun recovery => notFast (clearedFrame.recovery_kept.symm.trans
        ((congrArg congestion.Congestion.recovery sampledFrame.cong).symm.trans recovery))⟩
  match (TcpEffect.advance_una_cold_effect bRef bMut eRef eMut before una ack acked stamps false after).mp step with
  | .ece_fast_exit (ece := h) .. | .ece_fast_stay (ece := h) .. | .ece_not_fast (ece := h) .. =>
      cases h
  | .plain_fast (clear_ok := clear) (sample_ok := sample) (fast := fast) .. =>
      exact False.elim ((sampleKeeps clear sample).2 fast)
  | .plain_not_fast (self4 := adjusted) (clear_ok := clear) (sample_ok := sample) (cc_step := cc)
      (refresh_ok := refresh) .. =>
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask bRef bMut eRef eMut _ _ refresh
      have sampledNo := (sampleKeeps clear sample).1
      have ccNo : adjusted.incarnation.resend = .No := by
        cases cc with
        | reno => exact sampledNo
        | cubic _ cubic =>
            cases (TcpEffect.advance_una_cubic_effect bRef bMut eRef eMut _ _ _ _ _).mp cubic <;>
              exact sampledNo
      unfold TcpEffect.advanceUnaColdClearPrevLoss
      split <;> exact ccNo

private theorem advance_ack_keeps_no_resend (before after : LoopbackTcpRow) (ack : U64)
    (stamps : Option (U32 × U32)) (noResend : before.incarnation.resend = .No)
    (notFast : before.incarnation.congestion.recovery ≠ .Fast)
    (step : arrive.Conn.advance_una_inner bRef bMut eRef eMut before ack stamps false = ok after) :
    after.incarnation.resend = .No := by
  have afterEdge {issNext : U64} {stored : Bool × flight.Flight _} {sendBuf : ring.Ring _}
      {row : LoopbackTcpRow}
      (edge : TcpEffect.AdvanceUnaHandshake bRef bMut eRef eMut (TcpEffect.advanceUnaFlight before stored)
        issNext ack sendBuf row) :
      row.incarnation.resend = .No ∧ row.incarnation.congestion.recovery ≠ .Fast := by
    cases stored
    cases edge with
    | left_edge _ run =>
        obtain ⟨_, resend, _, congestion, _⟩ := left_handshake_gate bRef bMut eRef eMut _ _ _ _ run
        exact ⟨resend.trans noResend, fun fast => notFast ((congrArg fictionet_layer_tcp.congestion.Congestion.recovery congestion).symm.trans fast)⟩
    | past_edge => exact ⟨noResend, notFast⟩
  have afterCc {entered out : LoopbackTcpRow} {acked : U64}
      (resend : entered.incarnation.resend = .No) (noFast : entered.incarnation.congestion.recovery ≠ .Fast)
      (cc : TcpEffect.AdvanceUnaCongestion bRef bMut eRef eMut before entered ack acked stamps false out) :
      out.incarnation.resend = .No := by
    cases cc with
    | cold _ cold => exact cold_ack_keeps_no_resend _ _ _ _ _ _ resend noFast cold
    | fast _ _ sample fast _ =>
        have kept := sample_from_ack_keeps bRef bMut eRef eMut _ _ _ _ sample
        exact False.elim (noFast ((congrArg congestion.Congestion.recovery kept.cong).symm.trans fast))
    | open_ack _ _ sample _ _ =>
        exact (sample_from_ack_keeps bRef bMut eRef eMut _ _ _ _ sample).resend.trans resend
  match TcpEffect.advance_una_inner_to_run bRef bMut eRef eMut step with
  | .all_acked (edge_step := edge) (cong_step := cc) (timer_step := timer) .. =>
      have noRetry := afterCc (afterEdge edge).1 (afterEdge edge).2 cc
      cases timer with
      | disarm _ set | hold_rearm _ _ _ _ set =>
          exact (set_retransmit_keeps bRef bMut eRef eMut _ _ _ set).resend.trans noRetry
      | hold_keep => exact noRetry
  | .in_flight (self3 := armed) (edge_step := edge) (cong_step := cc) (timer_step := timer) (idle_step := idle) .. =>
      have noRetry := afterCc (afterEdge edge).1 (afterEdge edge).2 cc
      have beforeIdle : armed.incarnation.resend = .No := by
        cases timer with
        | rearm _ set => exact (set_retransmit_keeps bRef bMut eRef eMut _ _ _ set).resend.trans noRetry
        | hold_keep => exact noRetry
      cases idle <;> exact beforeIdle

open TcpLayerTopInv

/-- Native send and timing fields after the final ACK opens the server. -/
structure LoopbackFinalAckOrdinaryOutput (row : LoopbackTcpRow) : Prop where
  nextNotIss : row.incarnation.send.next ≠ row.incarnation.send.iss
  nextUna : row.incarnation.send.next = row.incarnation.send.una
  sendEmpty : row.send_buffer.len = 0#usize
  sendFin : row.incarnation.send.fin = .None
  keepAlive : row.incarnation.keep_alive_owed = .No
  resend : row.incarnation.resend = .No
  retryEnd : row.flight.retry_end = 0#u64
  reset : row.reset = .None
  ackTimer : row.incarnation.timers.ack = seq.FAR
  persistTimer : row.incarnation.timers.persist = seq.FAR
  wake : row.incarnation.timers.wake = seq.FAR
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  sendMss : row.incarnation.agreed.send_mss = 1460#u64

/-- The established server presents no work to native egress at the reached clock. -/
structure LoopbackFinalAckServerQuiet (row : LoopbackTcpRow) : Prop where
  wake : row.incarnation.timers.wake > 0#u64
  twAtFar : row.incarnation.tw_at_far = false
  owes : row.owes = false
  initialWindow : (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
  now : row.now = 0#u64
  generation : row.generation = 1#u64
  owned : row.orphaned = false
  sendRing : RingWf (bufLaw vecTcpStorageLaws) row.send_buffer
  ordinary : LoopbackFinalAckOrdinaryOutput row

/-- Native storage and initial send limit retained after the final ACK. -/
structure LoopbackFinalAckReplyFields (row : LoopbackTcpRow) : Prop where
  sendStart : row.send_buffer.start = 0#usize
  sendStorage : row.send_buffer.storage = loopbackTcpBuf
  retransmitFar : row.incarnation.timers.retransmit = seq.FAR
  cwnd : 1460 ≤ row.incarnation.congestion.cwnd.val
  iwSent : row.incarnation.send_cold.iw_sent = 0#u64
  issBound : row.incarnation.send.iss.val < U64.max
  issFloor : seq.CYCLE.val ≤ row.incarnation.send.iss.val
  issBelow : row.incarnation.send.iss.val < row.incarnation.send.una.val
  timeWait : row.incarnation.timers.time_wait = seq.FAR
  idleTimer : row.incarnation.timers.idle = seq.FAR
  noTimerHold : row.incarnation.ecn.timer_hold = false
  coldSound : ColdMaskSound row
  recovery : row.incarnation.congestion.recovery = .None
  congestionWf : CongestionWf row.incarnation.congestion row.incarnation.cc.cubic
  rttConfig : (RttProofs.config row.incarnation.rtt_config).Valid
  rttBounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  defaultRttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  initialRtoRange : 1000 ≤ row.incarnation.rtt.rto.val ∧ row.incarnation.rtt.rto.val ≤ 60000
  rtoPositive : 0#u64 < TcpEffect.rtoMs row
  sackedLen : row.sacked.len = 0#usize
  emptyFlight : ∀ iss una maxBound textBound,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una maxBound textBound

/-- A reached final ACK leaves no wake deadline or outstanding keep-alive
history for the established server. -/
structure LoopbackFinalAckServerTimers (row : LoopbackTcpRow) (serverPort clientPort : U16) : Prop where
  wakeFar : row.incarnation.timers.wake = seq.FAR
  lastKeepAliveFar : row.incarnation.last_keep_alive = seq.FAR
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := serverPort, remote_port := clientPort }
  idle : row.incarnation.idle = .Off
  sendWindow : row.incarnation.send.window = 8192#u64
  sendFin : row.incarnation.send.fin = .None
  recvEdge : row.incarnation.recv.edge.val = row.incarnation.recv.next.val + 8192
  sendShift : row.incarnation.agreed.send_shift = 0#u8
  stamps : row.incarnation.agreed.stamps = .Off
  txBaseSum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const row.incarnation.ends.network = ok pc ∧
    row.incarnation.tx_base_sum.val =
      pc.val + row.incarnation.ends.local_port.val + row.incarnation.ends.remote_port.val
  txMaxLen : fictionet_proto_tcp.segment.max_segment_len row.incarnation.ends.network = ok row.incarnation.tx_max_len
  recvBufStart : row.recv_buffer.start = 0#usize
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
  recvBufLen : row.recv_buffer.len = 0#usize
  earlyLen : row.early.len = 0#usize
  reportsPending : row.reports.pending = false
  reports : row.reports = conn.Reports.EMPTY
  recvFin : row.incarnation.recv.fin = false
  hotMask : row.incarnation.cold_mask.val &&& 19 = 0
  reply : LoopbackFinalAckReplyFields row
  ordinary : LoopbackFinalAckOrdinaryOutput row

private theorem final_ack_open_keeps_output_fields
    (before opened : LoopbackTcpRow) (seq32 : U32) (window : U16) (ack : U64)
    (openCall : arrive.Conn.ack_of_syn bRef bMut eRef eMut before seq32 window ack = ok opened) :
    opened.incarnation.resend = before.incarnation.resend ∧
    opened.incarnation.congestion = before.incarnation.congestion ∧
    opened.incarnation.ecn = before.incarnation.ecn ∧
    opened.incarnation.ack_owed = before.incarnation.ack_owed ∧
    opened.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed ∧
    opened.incarnation.tw_at_far = before.incarnation.tw_at_far ∧
    opened.incarnation.timers = before.incarnation.timers ∧
    opened.flight = before.flight ∧ opened.owes = before.owes ∧
    opened.incarnation.send.next = before.incarnation.send.next ∧
    opened.now = before.now ∧ opened.generation = before.generation ∧
    opened.orphaned = before.orphaned ∧
    opened.incarnation.last_keep_alive = before.incarnation.last_keep_alive ∧
    opened.incarnation.agreed = before.incarnation.agreed ∧ opened.reset = before.reset := by
  cases (TcpEffect.ack_of_syn_effect bRef bMut eRef eMut before seq32 window ack opened).mp openCall with
  | established _ _ _ _ refresh | finWait1 _ _ _ _ refresh | other _ _ _ refresh =>
      obtain ⟨_, rfl⟩ := refresh_cold_mask_only_mask bRef bMut eRef eMut _ _ refresh
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open fictionet_core TcpLayerTopDataGeneralPredictedAckState TcpLayerTopInv

variable {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
  {id : U32} {tcpKey udpKey : Array U8 32#usize}
  {f : BareIpLoopbackTcpPairFixture sources ports loopbackZeroInstant id tcpKey udpKey}
  {serverPort clientPort : U16} {hPortsNe : serverPort ≠ clientPort}
  {opened : BareIpLoopbackTcpOpenedState f serverPort clientPort}
  {p1 : BareIpLoopbackPoll1SynOutcome opened}

/-- Read the exact final ACK evolution to show that the native server owes
no further output and has no timer due at the current clock. -/
theorem loopback_final_ack_server_quiet_with_timer_frame
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (opening advanced : LoopbackTcpRow) (window : U16) (unsent : U64)
    (openedCall : arrive.Conn.ack_of_syn bRef bMut eRef eMut pre.serverAfter
      pre.cliAck32 window pre.srvNext64 = ok opening)
    (advanceCall : arrive.Conn.advance_una bRef bMut eRef eMut
      (loopbackServerAckAdvanceInput opening window) pre.srvNext64 none = ok advanced)
    (readback : LoopbackAckAdvanceReadback opening advanced pre.srvNext64)
    (len : advanced.send_buffer.len.val = 0)
    (fin : advanced.incarnation.send.fin = .None)
    (max : opening.incarnation.send.max = pre.srvNext64)
    (iss : advanced.incarnation.send.iss = pre.srvIss64)
    (oldUna : opening.incarnation.send.una = pre.srvIss64)
    (unsentCall : conn.Conn.unsent bRef bMut eRef eMut advanced = ok unsent) :
    LoopbackFinalAckServerQuiet (owedAfter advanced unsent) ∧
      (owedAfter advanced unsent).incarnation.timers.wake = seq.FAR ∧
      (owedAfter advanced unsent).incarnation.last_keep_alive = pre.serverAfter.incarnation.last_keep_alive := by
  obtain ⟨openResend, openRecovery, openEcn, openAck, openKeep, openTw, openTimers, openFlight,
    openOwes, openNext, openNow, openGen, openOrphaned, openKeepAlive, openAgreed, openReset⟩ := final_ack_open_keeps_output_fields _ _ _ _ _ openedCall
  have timers : opening.incarnation.timers =
      { conn.Timers.NONE with retransmit := 1000#u64, wake := 1000#u64 } :=
    openTimers.trans fields.timers
  have aff : opening.flight.retry_end = 0#u64 := by rw [openFlight, fields.flightRetryEnd]
  obtain ⟨_, pending, _, _, flightAck, owed⟩ := readback.flight.updates
  have idleFlight := TcpLayerTopHandshakeSynRecvGoFlight.acknowledge_idle eRef eMut
    opening.flight pre.srvNext64 aff
  have noPending : pending = false := congrArg Prod.fst
    (Result.ok_injective (flightAck.symm.trans idleFlight))
  have noOwes : advanced.owes = false := by
    rw [owed, noPending, openOwes, pre.afterOwes]
    rfl
  have noHold : opening.incarnation.ecn.timer_hold = false := by
    rw [openEcn, fields.noTimerHold]
  have retransmit := readback.retransmit max noHold
  have exactWake : advanced.incarnation.timers.wake = seq.FAR := by
    rcases readback.wake with wake | equal
    · apply UScalar.eq_of_val_eq
      have noAck := readback.ackTimer
      have noTw := readback.timeWaitTimer
      have noPersist := readback.persistTimer
      have noIdle := readback.idleTimer
      rw [timers] at noAck noTw noPersist noIdle
      rw [wake, retransmit, noAck, noTw, noPersist, noIdle]
      unfold conn.Timers.NONE
      simp
    · have impossible : (seq.FAR : U64) = 1000#u64 := by
        rw [← retransmit, equal, timers]
      exact ((by unfold seq.FAR; decide : (seq.FAR : U64) ≠ 1000#u64) impossible).elim
  have wakePositive : advanced.incarnation.timers.wake > 0#u64 := by
    rw [exactWake]
    unfold seq.FAR
    decide
  let before : LoopbackTcpRow :=
    { loopbackServerAckAdvanceInput opening window with recovery_exit := none }
  have advanceInner : arrive.Conn.advance_una_inner bRef bMut eRef eMut before
      pre.srvNext64 none false = ok advanced := by
    rw [TcpEffect.advance_una_eq] at advanceCall
    exact advanceCall
  have retainedKeepAlive : advanced.incarnation.last_keep_alive = pre.serverAfter.incarnation.last_keep_alive := by
    have preserved := TcpLayerTopDataGeneralPredictedRxw.advance_una_inner_full_keeps
      bRef bMut eRef eMut before advanced pre.srvNext64 none false advanceInner
    have preserved_keep := preserved.2.2.2.2.2.2.2.2
    change advanced.incarnation.last_keep_alive = opening.incarnation.last_keep_alive at preserved_keep
    exact preserved_keep.trans openKeepAlive
  have liveIw : (advanced.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val := by
    obtain ⟨_, _, _, _, sets⟩ :=
      TcpLayerTopAckStageGate.advance_una_inner_gate bRef bMut eRef eMut before advanced
        pre.srvNext64 none false advanceInner
    apply sets
    · change opening.incarnation.send.una.val < pre.srvNext64.val
      rw [oldUna, pre.srvNextVal]
      omega
    · change pre.srvNext64.val = opening.incarnation.send.iss.val + 1
      rw [← readback.flight.iss, iss, pre.srvNextVal]
  have beforeResend : before.incarnation.resend = .No := openResend.trans fields.resend
  have openedRecovery : opening.incarnation.congestion.recovery = .None :=
    (congrArg congestion.Congestion.recovery openRecovery).trans fields.recovery
  have beforeNotFast : before.incarnation.congestion.recovery ≠ .Fast := by
    change opening.incarnation.congestion.recovery ≠ .Fast
    rw [openedRecovery]
    decide
  have noResend : advanced.incarnation.resend = .No :=
    advance_ack_keeps_no_resend before advanced pre.srvNext64 none
      beforeResend beforeNotFast advanceInner
  have currentNext : advanced.incarnation.send.next = pre.srvNext64 := by
    calc
      advanced.incarnation.send.next =
        (if opening.incarnation.send.next < pre.srvNext64 then
          pre.srvNext64 else opening.incarnation.send.next) := readback.sendNext
      _ = pre.srvNext64 := by
        have next : opening.incarnation.send.next = pre.srvNext64 :=
          openNext.trans pre.afterNext
        rw [next]
        split <;> rfl
  have distinct : advanced.incarnation.send.next ≠ advanced.incarnation.send.iss := by
    rw [currentNext, iss]
    intro same
    have value := congrArg UScalar.val same
    rw [pre.srvNextVal] at value
    omega
  have empty : advanced.send_buffer.len = 0#usize := UScalar.eq_of_val_eq len
  have castZero : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have zeroUnsent : unsent = 0#u64 := by
    rw [conn.Conn.unsent_eq, TcpEffect.sub0_eq, Std.bind_ok, empty, castZero, lift,
      Std.bind_ok, TcpEffect.sub0_eq] at unsentCall
    apply UScalar.eq_of_val_eq
    rw [← Result.ok_injective unsentCall, Library.u64_saturating_sub_val]
    exact Nat.zero_sub _
  have more : TcpEffect.moreOwed advanced unsent = false := by
    unfold TcpEffect.moreOwed TcpEffect.finPending TcpEffect.resendOwed TcpEffect.keepAliveOwed
    rw [readback.ackOwed, openAck, fields.ackOwed, readback.keepAliveOwed, openKeep,
      fields.keepAliveOwed, zeroUnsent, fin, noResend]
    simp [distinct]
  have sameFlight : advanced.flight = opening.flight :=
    congrArg Prod.snd (Result.ok_injective (flightAck.symm.trans idleFlight))
  have agreed := readback.agreed.trans openAgreed
  have ordinary : LoopbackFinalAckOrdinaryOutput advanced :=
    { nextNotIss := distinct, nextUna := currentNext.trans readback.flight.una.symm,
      sendEmpty := empty, sendFin := fin, keepAlive := readback.keepAliveOwed.trans (openKeep.trans fields.keepAliveOwed),
      resend := noResend, retryEnd := by rw [sameFlight]; exact aff,
      reset := readback.reset.trans (openReset.trans fields.reset),
      ackTimer := by rw [readback.ackTimer, timers]; simp [conn.Timers.NONE, seq.FAR],
      persistTimer := by rw [readback.persistTimer, timers]; simp [conn.Timers.NONE, seq.FAR],
      wake := exactWake, receiveShift := (congrArg conn.Agreed.receive_shift agreed).trans fields.receiveShift,
      sendMss := (congrArg conn.Agreed.send_mss agreed).trans fields.sendMss }
  rw [owedAfter, ite_eq_right (by rw [more]; decide)]
  exact ⟨⟨wakePositive, readback.twAtFar.trans (openTw.trans pre.afterTwAtFar), noOwes, liveIw,
    readback.now.trans (openNow.trans fields.now),
    readback.generation.trans (openGen.trans fields.generation),
    readback.orphaned.trans (openOrphaned.trans fields.owned), readback.sendRing, ordinary⟩,
    exactWake, retainedKeepAlive⟩

theorem loopback_final_ack_server_quiet_from_fields
    (pre : LoopbackFinalAckServerPredecessor serverPort clientPort)
    (fields : BareIpLoopbackServerSynAckFields pre.serverBefore pre.serverAfter
      pre.srvNext64)
    (opening advanced : LoopbackTcpRow) (window : U16) (unsent : U64)
    (openedCall : arrive.Conn.ack_of_syn bRef bMut eRef eMut pre.serverAfter
      pre.cliAck32 window pre.srvNext64 = ok opening)
    (advanceCall : arrive.Conn.advance_una bRef bMut eRef eMut
      (loopbackServerAckAdvanceInput opening window) pre.srvNext64 none = ok advanced)
    (readback : LoopbackAckAdvanceReadback opening advanced pre.srvNext64)
    (len : advanced.send_buffer.len.val = 0)
    (fin : advanced.incarnation.send.fin = .None)
    (max : opening.incarnation.send.max = pre.srvNext64)
    (iss : advanced.incarnation.send.iss = pre.srvIss64)
    (oldUna : opening.incarnation.send.una = pre.srvIss64)
    (unsentCall : conn.Conn.unsent bRef bMut eRef eMut advanced = ok unsent) :
    LoopbackFinalAckServerQuiet (owedAfter advanced unsent) :=
  (loopback_final_ack_server_quiet_with_timer_frame pre fields opening advanced window unsent
    openedCall advanceCall readback len fin max iss oldUna unsentCall).1

theorem loopback_final_ack_server_quiet
    (p2 : BareIpLoopbackPoll2SynAckOutcome hPortsNe p1)
    (fields : BareIpLoopbackServerSynAckFields p2.serverSynRcvd p2.synAckTx.serverAfter
      p2.synAckTx.srvNext64)
    (opening advanced : LoopbackTcpRow) (window : U16) (unsent : U64)
    (openedCall : arrive.Conn.ack_of_syn bRef bMut eRef eMut p2.synAckTx.serverAfter
      p2.synAckTx.cliAck32 window p2.synAckTx.srvNext64 = ok opening)
    (advanceCall : arrive.Conn.advance_una bRef bMut eRef eMut
      (loopbackServerAckAdvanceInput opening window) p2.synAckTx.srvNext64 none = ok advanced)
    (readback : LoopbackAckAdvanceReadback opening advanced p2.synAckTx.srvNext64)
    (len : advanced.send_buffer.len.val = 0)
    (fin : advanced.incarnation.send.fin = .None)
    (max : opening.incarnation.send.max = p2.synAckTx.srvNext64)
    (iss : advanced.incarnation.send.iss = p2.synAckTx.srvIss64)
    (oldUna : opening.incarnation.send.una = p2.synAckTx.srvIss64)
    (unsentCall : conn.Conn.unsent bRef bMut eRef eMut advanced = ok unsent) :
    LoopbackFinalAckServerQuiet (owedAfter advanced unsent) :=
  loopback_final_ack_server_quiet_from_fields p2.finalAckPredecessor fields opening advanced window
    unsent openedCall advanceCall readback len fin max iss oldUna unsentCall

#print axioms loopback_final_ack_server_quiet
#print axioms loopback_final_ack_server_quiet_with_timer_frame

end StackGlue.Poll
