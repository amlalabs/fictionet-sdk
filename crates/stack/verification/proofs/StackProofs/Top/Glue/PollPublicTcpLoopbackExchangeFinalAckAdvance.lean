import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Flight
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckOpen
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import StackProofs.Top.Glue.PollPublicTcpLoopbackSendOpen

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp TcpLayerTopInv
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The actual SYN opening acknowledgment retains the clock, the estimator and its
configuration before advancing the send acknowledgment. -/
theorem loopback_server_ack_of_syn_retains_rtt (before opened : LoopbackTcpRow)
    (wireSeq : U32) (offered : U64) (ack : U64)
    (call : arrive.Conn.ack_of_syn bRef bMut eRef eMut before wireSeq offered ack = ok opened) :
    opened.incarnation.rtt = before.incarnation.rtt ∧
      opened.incarnation.rtt_config = before.incarnation.rtt_config ∧ opened.now = before.now := by
  cases (TcpEffect.ack_of_syn_effect bRef bMut eRef eMut before wireSeq offered ack opened).mp call with
  | established _ _ _ refresh | finWait1 _ _ _ refresh | other _ _ refresh =>
    obtain ⟨_, rfl⟩ := TcpLayerArrive.refresh_cold_mask_only_mask bRef bMut eRef eMut _ _ refresh
    exact ⟨rfl, rfl, rfl⟩

/-- The row whose ACK advances after the prediction path records the incoming
window field. Preserve the window maximum already installed by SYN opening. -/
def loopbackServerAckAdvanceInput (row : LoopbackTcpRow) (window : U16) : LoopbackTcpRow :=
  { row with
    incarnation.has_rx_ack_window := true
    incarnation.last_rx_ack_window := window
    incarnation.send := { row.incarnation.send with
      max_window := if core.convert.num.FromU64U16.from window > row.incarnation.send.max_window
        then core.convert.num.FromU64U16.from window else row.incarnation.send.max_window } }

/-- Exact native fields used to decide whether any output follows the final ACK. -/
structure LoopbackAckAdvanceReadback (before after : LoopbackTcpRow) (ack : U64) : Prop where
  flight : TcpLayerArrive.AdvanceUnaFlightPost bRef bMut eRef eMut before after ack
  now : after.now = before.now
  generation : after.generation = before.generation
  orphaned : after.orphaned = before.orphaned
  sendRing : RingWf (bufLaw vecTcpStorageLaws) after.send_buffer
  idle : after.incarnation.idle = before.incarnation.idle
  ends : after.incarnation.ends = before.incarnation.ends
  txBase : after.incarnation.tx_base_sum = before.incarnation.tx_base_sum
  txMax : after.incarnation.tx_max_len = before.incarnation.tx_max_len
  agreed : after.incarnation.agreed = before.incarnation.agreed
  sendNext : after.incarnation.send.next =
    if before.incarnation.send.next < ack then ack else before.incarnation.send.next
  ackOwed : after.incarnation.ack_owed = before.incarnation.ack_owed
  keepAliveOwed : after.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed
  ackTimer : after.incarnation.timers.ack = before.incarnation.timers.ack
  timeWaitTimer : after.incarnation.timers.time_wait = before.incarnation.timers.time_wait
  persistTimer : after.incarnation.timers.persist = before.incarnation.timers.persist
  idleTimer : after.incarnation.timers.idle = before.incarnation.timers.idle
  wake : after.incarnation.timers.wake.val = min after.incarnation.timers.retransmit.val
    (min after.incarnation.timers.ack.val (min after.incarnation.timers.time_wait.val
      (min after.incarnation.timers.persist.val after.incarnation.timers.idle.val))) ∨
    after.incarnation.timers = before.incarnation.timers
  twAtFar : after.incarnation.tw_at_far = before.incarnation.tw_at_far
  retransmit : before.incarnation.send.max = ack → before.incarnation.ecn.timer_hold = false →
    after.incarnation.timers.retransmit = seq.FAR
  reset : after.reset = before.reset
  coldSound : ColdMaskSound after
  congestionWf : CongestionWf after.incarnation.congestion after.incarnation.cc.cubic
  rttConfig : (RttProofs.config after.incarnation.rtt_config).Valid
  rttBounded : (RttProofs.tcp after.incarnation.rtt).Bounded
  ecn : after.incarnation.ecn = before.incarnation.ecn
  sackedLen : after.sacked.len = 0#usize
  issFloor : seq.CYCLE.val ≤ after.incarnation.send.iss.val
  sameRttConfig : after.incarnation.rtt_config = before.incarnation.rtt_config
  rtoRange : ∀ seg : arrive.Seg, seg.stamps = none → before.now.val < seq.FAR.val →
    before.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
    1000 ≤ before.incarnation.rtt.rto.val → before.incarnation.rtt.rto.val ≤ 60000 →
    1000 ≤ after.incarnation.rtt.rto.val ∧ after.incarnation.rtt.rto.val ≤ 60000

/-- The SYN consumed sequence space but left no packet-group flight.
The native advancing ACK retains that same empty native table. It is valid
at the bounds of the subsequent data send as well. -/
theorem LoopbackAckAdvanceReadback.emptyFlight
    {before after : LoopbackTcpRow} {ack : U64}
    (readback : LoopbackAckAdvanceReadback before after ack)
    (wf : RowFlightWf (runsLaw vecTcpStorageLaws) before)
    (top : before.incarnation.send.max = ack)
    (syn : ack.val = before.incarnation.send.iss.val + 1)
    (noRetry : before.flight.retry_end = 0#u64) :
    ∀ iss una maxBound textBound,
      FlightWf (runsLaw vecTcpStorageLaws) after.flight iss una maxBound textBound := by
  have empty : before.flight.len.val = 0 := by
    by_contra hasGroups
    have first : 0 < before.flight.len.val := Nat.pos_of_ne_zero hasGroups
    have starts := wf.groups_past_iss 0 first
    change before.incarnation.send.iss.val <
      (flightGroupAt (runsLaw vecTcpStorageLaws) before.flight 0).1 at starts
    have ends := wf.groups_wf 0 first
    unfold PacketGroupWf at ends
    have width := ends.2.2.1
    have limit := ends.2.2.2.2.1
    change (flightGroupAt (runsLaw vecTcpStorageLaws) before.flight 0).2.1 ≤
      before.incarnation.send.max.val at limit
    rw [top, syn] at limit
    omega
  obtain ⟨_, _, _, _, acknowledged, _⟩ := readback.flight.updates
  have idle := TcpLayerTopHandshakeSynRecvGoFlight.acknowledge_idle eRef eMut before.flight ack noRetry
  have flightEq : after.flight = before.flight :=
    congrArg Prod.snd (Result.ok_injective (acknowledged.symm.trans idle))
  intro iss una maxBound textBound
  rw [flightEq]
  exact FlightWf.of_empty wf.cap empty (wf.empty_tail empty)
    (congrArg UScalar.val noRetry) wf.fin_storage iss una maxBound textBound

/-- Advance the native server's SND.UNA from ISS through the SYN. Its one
acknowledged sequence number belongs to the SYN and consumes zero send bytes. -/
theorem loopback_server_advance_final_ack_with_readback
    (row : LoopbackTcpRow) (window : U16) (ack : U64)
    (state : row.incarnation.state = .Established)
    (fin : row.incarnation.send.fin = .None)
    (una : row.incarnation.send.una = row.incarnation.send.iss)
    (top : row.incarnation.send.max = ack)
    (succ : ack.val = row.incarnation.send.iss.val + 1)
    (cycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val)
    (limit : ack.val ≤ seq.LIMIT.val)
    (cold : ColdMaskSound row) (storage : BareIpLoopbackServerAckStorage row) :
    ∃ advanced : LoopbackTcpRow,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput row window) ack none =
        ok advanced ∧
      advanced.incarnation.state = .Established ∧
      advanced.incarnation.send.una = ack ∧
      advanced.incarnation.send.max = ack ∧
      advanced.incarnation.recv = row.incarnation.recv ∧
      advanced.send_buffer.len.val = row.send_buffer.len.val ∧
      advanced.incarnation.send.wl1 = row.incarnation.send.wl1 ∧
      advanced.incarnation.send.wl2 = row.incarnation.send.wl2 ∧
      (advanced.incarnation.send.window = row.incarnation.send.window ∧
        advanced.incarnation.send.taken = row.incarnation.send.taken ∧
        advanced.incarnation.send.edge = row.incarnation.send.edge) ∧
      advanced.incarnation.send.iss = row.incarnation.send.iss ∧
      advanced.incarnation.send.fin = .None ∧
      advanced.reports = row.reports ∧
      LoopbackAckAdvanceReadback row advanced ack := by
  let before : LoopbackTcpRow := { loopbackServerAckAdvanceInput row window with recovery_exit := none }
  have issHi : row.incarnation.send.iss.val < seq.LIMIT.val := by omega
  have unaGe : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := by rw [una]
  have unaLt : row.incarnation.send.una.val < ack.val := by rw [una, succ]; omega
  have room : min ack.val
      (match before.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max before.incarnation.send.una.val (before.incarnation.send.iss.val + 1) = 0 := by
    change min ack.val
      (match row.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) = 0
    rw [fin, succ, una]
    omega
  have hAckLe : ack.val ≤ before.incarnation.send.max.val := by
    change ack.val ≤ row.incarnation.send.max.val
    rw [top]
  have hMaxLimit : before.incarnation.send.max.val ≤ seq.LIMIT.val := by
    change row.incarnation.send.max.val ≤ seq.LIMIT.val
    rwa [top]
  have hRoom :
      min ack.val (match before.incarnation.send.fin with
        | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
      max before.incarnation.send.una.val (before.incarnation.send.iss.val + 1) <
        2 ^ UScalarTy.Usize.numBits := by
    exact (congrArg (fun n : Nat => n < 2 ^ UScalarTy.Usize.numBits) room).mpr (Nat.two_pow_pos _)
  obtain ⟨advanced, run, sameState, post⟩ :=
    TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec bRef bMut eRef eMut
      (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) before ack none false
      cold storage.ring storage.flight storage.sacked cycle issHi unaGe unaLt hAckLe hMaxLimit
      storage.congestion storage.rttConfig storage.rtt hRoom
  rcases post with ⟨flight, ackOwed, _, _, hIdle, keepAliveOwed, _, _, maskSound, _, _,
    sameClock, _, _, _, hEnds, hTxBase, hTxMax, hAgreed, ackTimer, timeWaitTimer, persistTimer,
    idleTimer, wake, hIss, hUna, next, hMax, hWindow, hWl1, hWl2, _, hFin,
    sendRing, _, hLen, _, hRecv, congestionWf, rttBounded, rttConfig, _, _, _,
    _, _, sameReset, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hReports, _, ecn, _,
    _, _, _, twAtFar, _, sacked, _⟩
  have sackEmpty : advanced.sacked.len = 0#usize := by
    have bounds := TcpLayerSackInv.runsInv_to_sliceRunsOk sacked
    have upper : before.incarnation.send.max.val = ack.val := congrArg UScalar.val top
    rw [upper] at bounds
    have empty : advanced.sacked.len.val = 0 := by
      by_contra nonempty
      have index : 0 < advanced.sacked.len.val := Nat.pos_of_ne_zero nonempty
      obtain ⟨left, width, right⟩ := bounds.bounds 0 index
      omega
    exact UScalar.eq_of_val_eq empty
  have rtoRange (seg : arrive.Seg) (stamps : seg.stamps = none)
      (clock : row.now.val < seq.FAR.val)
      (config : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
      (floor : 1000 ≤ row.incarnation.rtt.rto.val) (cap : row.incarnation.rtt.rto.val ≤ 60000) :
      1000 ≤ advanced.incarnation.rtt.rto.val ∧ advanced.incarnation.rtt.rto.val ≤ 60000 := by
    obtain ⟨observedRow, observedRun, observe⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_syn_observation bRef bMut eRef eMut
        (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) before ack none false
        cold storage.ring storage.flight storage.sacked cycle issHi unaGe unaLt hAckLe hMaxLimit
        storage.congestion storage.rttConfig storage.rtt hRoom
    have sameRow : observedRow = advanced := Result.ok_injective (observedRun.symm.trans run)
    subst observedRow
    obtain ⟨sampled, valid, sampledCfg, began, sampledObserve, same⟩ := observe una
    obtain ⟨beginFloor, beginCap⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began floor cap
    rw [← stamps] at sampledObserve
    have defaultConfig : sampled.incarnation.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 } := by
      rw [sampledCfg]
      change row.incarnation.rtt_config = _
      rw [config]
      unfold fictionet_core.rtt.TcpConfig.DEFAULT
      rfl
    exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := seg)
      (row := advanced) sampledObserve (by rw [same.now]; exact clock) defaultConfig beginFloor beginCap
  have hLength : advanced.send_buffer.len.val = row.send_buffer.len.val := by
    exact (congrArg (fun n : Nat => advanced.send_buffer.len.val = before.send_buffer.len.val - n)
      room).mp hLen
  refine ⟨advanced, ?_, sameState.trans state, hUna, hMax.trans top, hRecv, hLength,
    hWl1, hWl2.1, ⟨hWindow, hWl2.2⟩, hIss, hFin.trans fin, hReports, ?_⟩
  · rw [TcpEffect.advance_una_eq]
    exact run
  · obtain ⟨consumed, pending, amount, buffer, acknowledged, owes⟩ := flight.updates
    have originalBuffer : TcpEffect.AdvanceUnaBuffer bRef bMut row consumed advanced.send_buffer := by
      cases buffer with
      | clear all clear => exact .clear all clear
      | consume fits consume => exact .consume fits consume
    obtain ⟨stoppedRow, stoppedRun, _, _, _, stops, _⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_keeps_recovery_point bRef bMut eRef eMut
        (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) before ack none false
        cold storage.ring storage.flight storage.sacked cycle issHi unaGe unaLt hAckLe hMaxLimit
        storage.congestion storage.rttConfig storage.rtt hRoom
    have sameRow : stoppedRow = advanced := Result.ok_injective (stoppedRun.symm.trans run)
    obtain ⟨hostRow, hostRun, _, hostOrphaned⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_host_frame bRef bMut eRef eMut
        (bufLaw vecTcpStorageLaws) (runsLaw vecTcpStorageLaws) before ack none false
        cold storage.ring storage.flight storage.sacked cycle issHi unaGe unaLt hAckLe hMaxLimit
        storage.congestion storage.rttConfig storage.rtt hRoom
    have hostRowEq : hostRow = advanced := Result.ok_injective (hostRun.symm.trans run)
    have waiter := TcpLayerArrive.advance_una_inner_waiter bRef bMut eRef eMut before advanced ack none false run
    have sameGen : advanced.generation = row.generation :=
      UScalar.eq_of_val_eq (congrArg Prod.fst waiter)
    refine ⟨⟨hIss, hUna, hMax, hFin, ⟨consumed, pending, amount, originalBuffer, acknowledged, owes⟩⟩,
      sameClock, sameGen, hostRowEq ▸ hostOrphaned, sendRing, hIdle, hEnds, hTxBase, hTxMax, hAgreed, next, ackOwed, keepAliveOwed, ackTimer, timeWaitTimer, persistTimer, idleTimer, wake, twAtFar, ?_, sameReset, maskSound, congestionWf,
      ?_, rttBounded, ecn, sackEmpty, by rw [hIss]; exact cycle, rttConfig, rtoRange⟩
    swap
    · rw [rttConfig]
      exact storage.rttConfig
    intro max holdOff
    rw [← sameRow]
    exact stops max.symm holdOff

/-- Advance the native server's SND.UNA from ISS through the SYN. Its one
acknowledged sequence number belongs to the SYN and consumes zero send bytes. -/
theorem loopback_server_advance_final_ack_with_window
    (row : LoopbackTcpRow) (window : U16) (ack : U64)
    (state : row.incarnation.state = .Established)
    (fin : row.incarnation.send.fin = .None)
    (una : row.incarnation.send.una = row.incarnation.send.iss)
    (top : row.incarnation.send.max = ack)
    (succ : ack.val = row.incarnation.send.iss.val + 1)
    (cycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val)
    (limit : ack.val ≤ seq.LIMIT.val)
    (cold : ColdMaskSound row) (storage : BareIpLoopbackServerAckStorage row) :
    ∃ advanced : LoopbackTcpRow,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput row window) ack none =
        ok advanced ∧
      advanced.incarnation.state = .Established ∧
      advanced.incarnation.send.una = ack ∧
      advanced.incarnation.send.max = ack ∧
      advanced.incarnation.recv = row.incarnation.recv ∧
      advanced.send_buffer.len.val = row.send_buffer.len.val ∧
      advanced.incarnation.send.wl1 = row.incarnation.send.wl1 ∧
      advanced.incarnation.send.wl2 = row.incarnation.send.wl2 ∧
      (advanced.incarnation.send.window = row.incarnation.send.window ∧
        advanced.incarnation.send.taken = row.incarnation.send.taken ∧
        advanced.incarnation.send.edge = row.incarnation.send.edge) ∧
      advanced.incarnation.send.iss = row.incarnation.send.iss ∧
      advanced.incarnation.send.fin = .None ∧
      advanced.reports = row.reports := by
  obtain ⟨advanced, run, state, una, top, recv, length, wl1, wl2, window, iss, fin, reports, _⟩ :=
    loopback_server_advance_final_ack_with_readback row window ack state fin una top succ cycle limit cold storage
  exact ⟨advanced, run, state, una, top, recv, length, wl1, wl2, window, iss, fin, reports⟩

/-- Advance the native server's SND.UNA from ISS through the SYN. Its one
acknowledged sequence number belongs to the SYN and consumes zero send bytes. -/
theorem loopback_server_advance_final_ack
    (row : LoopbackTcpRow) (window : U16) (ack : U64)
    (state : row.incarnation.state = .Established)
    (fin : row.incarnation.send.fin = .None)
    (una : row.incarnation.send.una = row.incarnation.send.iss)
    (top : row.incarnation.send.max = ack)
    (succ : ack.val = row.incarnation.send.iss.val + 1)
    (cycle : seq.CYCLE.val ≤ row.incarnation.send.iss.val)
    (limit : ack.val ≤ seq.LIMIT.val)
    (cold : ColdMaskSound row) (storage : BareIpLoopbackServerAckStorage row) :
    ∃ advanced : LoopbackTcpRow,
      arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput row window) ack none =
        ok advanced ∧
      advanced.incarnation.state = .Established ∧
      advanced.incarnation.send.una = ack ∧
      advanced.incarnation.send.max = ack ∧
      advanced.incarnation.recv = row.incarnation.recv ∧
      advanced.send_buffer.len.val = row.send_buffer.len.val := by
  obtain ⟨advanced, run, established, advancedUna, advancedMax, recv, length, _⟩ :=
    loopback_server_advance_final_ack_with_window row window ack state fin una top succ cycle limit cold storage
  exact ⟨advanced, run, established, advancedUna, advancedMax, recv, length⟩

#print axioms loopback_server_ack_of_syn_retains_rtt
#print axioms LoopbackAckAdvanceReadback.emptyFlight
#print axioms loopback_server_advance_final_ack_with_readback
#print axioms loopback_server_advance_final_ack_with_window
#print axioms loopback_server_advance_final_ack

end StackGlue.Poll
