import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Inv.TopInv.RowDefs.FlightWf
import TcpLayer.Effect.Flight.Clear
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckDecode
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangePoll1Three

/-! # Post-SYN-TX client row fields for the third bare-IP loopback poll

Extracts all client `row 1` fields after the first poll's SYN transmission directly from
`BareIpLoopbackTcpOpenedState` and `BareIpLoopbackSynTxOutcome`, matching the
exact forward `Tcp.prepare` and `output.Conn.sent` results via determinism
(`Result.ok_injective`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Complete field summary of client `row 1` after the first poll's SYN transmission,
sufficient to drive `arrive_row_with_mtu` / `arrive_syn_sent` during the third poll. -/
structure LoopbackClientSynSentAfterTxFields (row : LoopbackTcpRow)
    (serverPort clientPort : U16) (cliIss64 cliNext64 : U64) : Prop where
  state : row.incarnation.state = .SynSent
  ends : row.incarnation.ends =
    { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
      local_port := clientPort, remote_port := serverPort }
  isn : row.incarnation.isn = .Seated
  sendIss : row.incarnation.send.iss = cliIss64
  sendUna : row.incarnation.send.una = cliIss64
  sendNext : row.incarnation.send.next = cliNext64
  sendMax : row.incarnation.send.max = cliNext64
  sendFin : row.incarnation.send.fin = .None
  recvFin : row.incarnation.recv.fin = false
  generation : row.generation = 2#u64
  owned : row.orphaned = false
  now : row.now = 0#u64
  timersWake : row.incarnation.timers.wake = 1000#u64
  timersAck : row.incarnation.timers.ack = seq.FAR
  timersTimeWait : row.incarnation.timers.time_wait = seq.FAR
  timersPersist : row.incarnation.timers.persist = seq.FAR
  timersIdle : row.incarnation.timers.idle = seq.FAR
  twAtFar : row.incarnation.tw_at_far = false
  idle : row.incarnation.idle = .Off
  karnActive : row.incarnation.karn.active = true
  karnSeq : row.incarnation.karn.seq = cliNext64
  karnSentAt : row.incarnation.karn.sent_at = 0#u64
  rttConfig : row.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT
  rttBounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  rttRto : row.incarnation.rtt.rto = 1000#u128
  settings : row.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 }
  ecn : row.incarnation.ecn = conn.EcnState.OFF
  agreedEcn : row.incarnation.agreed.ecn = .Off
  receiveShift : row.incarnation.agreed.receive_shift = 0#u8
  receiveMss : row.incarnation.agreed.receive_mss = 1460#u64
  sendCold : row.incarnation.send_cold = conn.SendCold.EMPTY
  activeTsMode : row.incarnation.send_cold.active_ts_offer = .Current
  pathMss : row.incarnation.send_cold.path_mss = seq.FAR
  urgentActive : row.incarnation.send_cold.urgent_active = false
  recvBufStorage : row.recv_buffer.storage = loopbackTcpBuf
  recvBufLen : row.recv_buffer.len = 0#usize
  recvUrgent : row.incarnation.recv_cold.urgent_signaled = false
  recvBufOrigin : row.recv_buffer.start = 0#usize
  emptyFlight : ∀ iss una maxBound textBound,
    FlightWf (runsLaw vecTcpStorageLaws) row.flight iss una maxBound textBound
  sackedLen : row.sacked.len = 0#usize
  sendBufLen : row.send_buffer.len = 0#usize
  sendBufOrigin : row.send_buffer.start = 0#usize
  sendBufStorage : row.send_buffer.storage = loopbackTcpBuf
  earlyLen : row.early.len = 0#usize
  congRecovery : row.incarnation.congestion.recovery = .None
  retryEnd : row.flight.retry_end = 0#u64
  reopenFromTw : row.reopen.from_tw = false
  resend : row.incarnation.resend = .No
  keepAliveOwed : row.incarnation.keep_alive_owed = .No
  reset : row.reset = .None
  reportsPending : row.reports.pending = false
  txBaseSum : ∃ pc : U64,
    fictionet_proto_tcp.segment.pseudo_const
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok pc ∧
    row.incarnation.tx_base_sum.val = pc.val + clientPort.val + serverPort.val
  txMaxLen : row.incarnation.tx_max_len = 65515#usize

/-- The selected connection's after-SYN fields follow from the actual open,
seat and sent calls irrespective of the scheduler's table capacity. -/
theorem loopback_native_syn_tx_row_after_fields_and_mask
    {serverPort clientPort : U16} {tcpKey : Array U8 32#usize}
    {host : AppVecTcpHost} {serverRow source closedRow : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (synTx : BareIpLoopbackNativeSynTxOutcome host serverRow extra serverPort clientPort)
    (hS : LoopbackSynSentReadyFields source serverPort clientPort)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedSendStorage : closedRow.send_buffer.storage = loopbackTcpBuf)
    (clientGen : source.generation = 2#u64) (clientOwned : source.orphaned = false)
    (openActive : ∃ rowC0, user.Conn.open_active_with_mtu bRef bMut eRef eMut closedRow
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := clientPort, remote_port := serverPort }
      0#u64 2#u64 1500#u32 = ok (.Ok (), rowC0) ∧
      source = { rowC0 with settings := { rowC0.settings with ack_delay_ms := 10#u64 } })
    (native : LoopbackClientSynTxRun source synTx.rowSeated synTx.rowAfter tcpKey host.micros synTx.iss64
        synTx.synBuilt) :
    LoopbackClientSynSentAfterTxFields synTx.rowAfter serverPort clientPort
      synTx.iss64 synTx.next64 ∧
      synTx.rowAfter.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
        closedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  have hOpenFields :
      source.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 } ∧
      source.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      (RttProofs.tcp source.incarnation.rtt).Bounded ∧
      source.incarnation.send_cold = conn.SendCold.EMPTY ∧
      source.incarnation.agreed.ecn = .Off ∧
      source.early.len = 0#usize ∧
      source.incarnation.congestion.recovery = .None ∧
      (∃ pc : U64,
        fictionet_proto_tcp.segment.pseudo_const
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok pc ∧
        source.incarnation.tx_base_sum.val = pc.val + clientPort.val + serverPort.val) ∧
      source.incarnation.tx_max_len = 65515#usize ∧
      source.send_buffer.start = 0#usize ∧ source.send_buffer.storage = loopbackTcpBuf ∧
      source.recv_buffer.start = 0#usize ∧
      (∀ iss una maxBound textBound,
        FlightWf (runsLaw vecTcpStorageLaws) source.flight iss una maxBound textBound) ∧
      source.sacked.len = 0#usize ∧ source.incarnation.recv_cold.urgent_signaled = false ∧
      source.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
        closedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
    obtain ⟨rowC0, hAct, hEq⟩ := openActive
    have hRun := TcpEffect.open_active_with_mtu_to_run bRef bMut eRef eMut hAct
    cases hRun with
    | @opened _ started refrRow ps wl bs ml cgAct _ hRst hPs hWl hBs hMl hStart hCong hRefr =>
      rw [TcpEffect.reset_settings_eq] at hRst
      obtain rfl := Result.ok_injective hRst
      have hStartRun := TcpEffect.start_sending_to_run bRef bMut eRef eMut hStart
      cases hStartRun with
      | @started seated sacked0 early0 sendBuffer recvBuffer clearedFlight cap shift rtt cg0 settled idled _
          hSeat hClrSk hClrTx hClrFl hClrRx hClrEa hCap hShift hRtt _ hSettle hIdle hRefr0 =>
        obtain ⟨_, hStartEq⟩ := TcpLayerTier1.refresh_cold_mask_result bRef bMut eRef eMut _ _ hRefr0
        obtain ⟨_, hRefrEq⟩ := TcpLayerTier1.refresh_cold_mask_result bRef bMut eRef eMut _ _ hRefr
        rw [TcpEffect.start_idle_eq] at hIdle
        have hIdleEq : idled = TcpEffect.armed (TcpEffect.startedRow settled) :=
          (Result.ok_injective hIdle).symm
        rw [TcpLayerSettleIdle.settle_idle_eq] at hSettle
        have hSettleEq : settled = _ := (Result.ok_injective hSettle).symm
        have hSeatedNextRtt : seated.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT := by
          unfold user.Conn.seat_iss at hSeat
          obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
          split at hSeat
          · obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
            obtain rfl := Result.ok_injective (by simpa [lift] using hSeat)
            exact closedNextRtt
          · obtain rfl := Result.ok_injective hSeat
            exact closedNextRtt
        have seatedSendStorage : seated.send_buffer.storage = loopbackTcpBuf := by
          unfold user.Conn.seat_iss at hSeat
          obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
          split at hSeat
          · obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
            obtain rfl := Result.ok_injective (by simpa [lift] using hSeat)
            exact closedSendStorage
          · obtain rfl := Result.ok_injective hSeat
            exact closedSendStorage
        have clearSend : ring.Ring.clear bRef bMut seated.send_buffer =
            ok { seated.send_buffer with start := 0#usize, len := 0#usize } := rfl
        have clearedSend := Result.ok_injective (hClrTx.symm.trans clearSend)
        have hSeatedSet : seated.settings = conn.Settings.DEFAULT := by
          unfold user.Conn.seat_iss at hSeat
          obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
          split at hSeat
          · obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
            obtain rfl := Result.ok_injective (by simpa [lift] using hSeat); rfl
          · obtain rfl := Result.ok_injective hSeat; rfl
        have hSeatedTx : seated.incarnation.tx_base_sum = bs ∧ seated.incarnation.tx_max_len = ml := by
          unfold user.Conn.seat_iss at hSeat
          obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
          split at hSeat
          · obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
            obtain rfl := Result.ok_injective (by simpa [lift] using hSeat); exact ⟨rfl, rfl⟩
          · obtain rfl := Result.ok_injective hSeat; exact ⟨rfl, rfl⟩
        rw [TcpEffect.runs_clear_eq] at hClrEa; obtain rfl := Result.ok_injective hClrEa
        have hRttSpec := RttProofs.tcp_new_spec seated.next_rtt_config
          (by rw [hSeatedNextRtt]; exact loopback_rtt_default_valid)
        obtain ⟨rtt', hRtt', hRttEq⟩ := Library.ok_of_spec hRttSpec
        have hCfgFits : (RttProofs.config seated.next_rtt_config).Representable := by
          rw [hSeatedNextRtt]
          simp [RttProofs.config, fictionet_core.rtt.TcpConfig.DEFAULT,
            RttSpec.Tcp.Config.Representable, RttSpec.clockLimit]
        have hRttBnd : (RttProofs.tcp rtt).Bounded := by
          have hSame : rtt = rtt' := Result.ok_injective (hRtt.symm.trans hRtt')
          rw [hSame, hRttEq]; exact RttSpec.FiniteTcp.initial_bounded _ hCfgFits
        have hCongRec : cgAct.recovery = congestion.Recovery.None := by
          unfold congestion.Congestion.opened at hCong
          obtain ⟨w, hw, hCong⟩ := Library.bind_ok_inv hCong
          rw [← Result.ok_injective hCong]
          unfold congestion.Congestion.new at hw
          obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
          obtain ⟨_, _, hw⟩ := Library.bind_ok_inv hw
          rw [← Result.ok_injective hw]
        have hPsVal : ps.val < 2 ^ 34 := by
          obtain ⟨ps0, hPs0, hPs0Lt⟩ := loopback_v4_pseudo_const
          have hSame : ps = ps0 := Result.ok_injective (hPs.symm.trans hPs0)
          rw [hSame]; exact hPs0Lt
        have hBsVal : bs.val = ps.val + clientPort.val + serverPort.val := by
          have h16 : (2 : Nat) ^ UScalarTy.U16.numBits = 2 ^ 16 := by decide
          have h64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := by decide
          have hB1 : clientPort.val < 2 ^ 16 := by have := clientPort.hBounds; rwa [h16] at this
          have hB2 : serverPort.val < 2 ^ 16 := by have := serverPort.hBounds; rwa [h16] at this
          have hC1 : (core.convert.num.FromU64U16.from clientPort).val = clientPort.val := by
            change (UScalar.cast .U64 clientPort).val = clientPort.val
            rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [h64]; omega)]
          have hC2 : (core.convert.num.FromU64U16.from serverPort).val = serverPort.val := by
            change (UScalar.cast .U64 serverPort).val = serverPort.val
            rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [h64]; omega)]
          have hM : U64.max = 18446744073709551615 := by scalar_tac
          obtain ⟨wl', hWl', hWlV⟩ := Library.ok_of_spec
            (U64.add_spec (x := ps) (y := core.convert.num.FromU64U16.from clientPort) (by omega))
          have hW : wl = wl' := Result.ok_injective (hWl.symm.trans hWl')
          obtain ⟨bs', hBs', hBsV⟩ := Library.ok_of_spec
            (U64.add_spec (x := wl) (y := core.convert.num.FromU64U16.from serverPort) (by rw [hW]; omega))
          have hB : bs = bs' := Result.ok_injective (hBs.symm.trans hBs')
          rw [hB, hBsV, hW, hWlV, hC1, hC2]
        have hMl65 : ml = 65515#usize := by
          unfold fictionet_proto_tcp.segment.max_segment_len at hMl
          exact (Result.ok_injective hMl).symm
        rw [hEq, hRefrEq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ps, hPs, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change { started.settings with ack_delay_ms := 10#u64 } = _
          rw [hStartEq, hIdleEq, hSettleEq]
          exact congrArg (fun s => { s with ack_delay_ms := 10#u64 }) hSeatedSet
        · change started.incarnation.rtt_config = _; rw [hStartEq, hIdleEq, hSettleEq]; exact hSeatedNextRtt
        · change (RttProofs.tcp started.incarnation.rtt).Bounded
          rw [hStartEq, hIdleEq, hSettleEq]; exact hRttBnd
        · change started.incarnation.send_cold = _
          rw [hStartEq, hIdleEq, hSettleEq]; rfl
        · change started.incarnation.agreed.ecn = _
          rw [hStartEq, hIdleEq, hSettleEq]; rfl
        · change started.early.len = _; rw [hStartEq, hIdleEq, hSettleEq]; rfl
        · exact hCongRec
        · change started.incarnation.tx_base_sum.val = _
          rw [hStartEq, hIdleEq, hSettleEq]
          simpa [TcpEffect.initializedSendRow, hSeatedTx.1] using hBsVal
        · change started.incarnation.tx_max_len = _
          rw [hStartEq, hIdleEq, hSettleEq]
          simpa [TcpEffect.initializedSendRow, hSeatedTx.2] using hMl65
        · change started.send_buffer.start = _
          rw [hStartEq, hIdleEq, hSettleEq]
          change sendBuffer.start = _
          rw [clearedSend]
        · change started.send_buffer.storage = _
          rw [hStartEq, hIdleEq, hSettleEq]
          change sendBuffer.storage = _
          rw [clearedSend]
          exact seatedSendStorage
        · change started.recv_buffer.start = _
          rw [hStartEq, hIdleEq, hSettleEq]
          change recvBuffer.start = _
          have clearRecv : ring.Ring.clear bRef bMut seated.recv_buffer =
              ok { seated.recv_buffer with start := 0#usize, len := 0#usize } := rfl
          rw [Result.ok_injective (hClrRx.symm.trans clearRecv)]
        · intro iss una maxBound textBound
          change FlightWf _ started.flight _ _ _ _
          rw [hStartEq, hIdleEq, hSettleEq]
          change FlightWf _ clearedFlight _ _ _ _
          rw [TcpEffect.flight_clear_eq] at hClrFl
          rw [← Result.ok_injective hClrFl]
          exact FlightWf.of_clear _ _ _ _ _ _
        · change started.sacked.len = _
          rw [hStartEq, hIdleEq, hSettleEq]
          change sacked0.len = _
          rw [TcpEffect.runs_clear_eq] at hClrSk
          obtain rfl := Result.ok_injective hClrSk
          rfl
        · change started.incarnation.recv_cold.urgent_signaled = false
          rw [hStartEq, hIdleEq, hSettleEq]
          change conn.RecvCold.EMPTY.urgent_signaled = false
          unfold conn.RecvCold.EMPTY
          rfl
        · have limitedRefr (a b : LoopbackTcpRow)
              (run : conn.Conn.refresh_cold_mask bRef bMut eRef eMut a = ok b) :
              b.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
                a.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
            obtain ⟨mask, out⟩ := TcpLayerTier1.refresh_cold_mask_result bRef bMut eRef eMut _ _ run
            rw [out]
            exact TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bRef bMut eRef eMut a mask
              (run.trans (congrArg ok out))
          have final := limitedRefr _ _ hRefr
          rw [hRefrEq] at final
          change _ = started.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val at final
          change _ = closedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
          rw [final, limitedRefr _ _ hRefr0, hIdleEq, hSettleEq]
          change ((seated.incarnation.cold_mask &&& (~~~ conn.COLD_DEFERRED)).val &&&
            conn.COLD_LIMITED.val) = _
          rw [UScalar.val_and, Nat.and_assoc,
            show (~~~ conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val = conn.COLD_LIMITED.val by
              unfold conn.COLD_DEFERRED conn.COLD_LIMITED
              decide]
          have seatedMask : seated.incarnation.cold_mask = closedRow.incarnation.cold_mask := by
            unfold user.Conn.seat_iss at hSeat
            obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
            split at hSeat
            · obtain ⟨_, _, hSeat⟩ := Library.bind_ok_inv (by simpa [lift] using hSeat)
              obtain rfl := Result.ok_injective (by simpa [lift] using hSeat); rfl
            · obtain rfl := Result.ok_injective hSeat; rfl
          rw [seatedMask]
  obtain ⟨hOpenSet, hOpenRttCfg, hOpenRttBnd, hOpenSendCold, hOpenAgreedEcn, hOpenEarly0,
    hOpenCongRec, hOpenTxBase, hOpenTxMax, sendOrigin, sendStorage, recvOrigin, emptyFlight, sackedLen, recvUrgent, limitedMask⟩ := hOpenFields
  have hOpenPathMss : source.incarnation.send_cold.path_mss = seq.FAR := by
    rw [hOpenSendCold]; unfold conn.SendCold.EMPTY; rfl
  obtain ⟨iss32', iss64', rowSeated', hSeat, _, _, _, -, -, hSeatedEq'⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec bRef bMut eRef eMut source tcpKey host.micros 0#u64
  let synPlan' : output.Plan := { seq := iss64', text := 0#u64, flags := arrive.SYN }
  let synBuilt' : output.Built := { plan := synPlan', header := 32#usize, window := 8192#u16 }
  have hSeatedSC : rowSeated'.incarnation.send_cold = source.incarnation.send_cold := by
    rw [hSeatedEq']; simp [hS.urgentActive]
  have hSeatedEq : synTx.rowSeated = rowSeated' :=
    Result.ok_injective (native.seat.symm.trans hSeat)
  have issEq : synTx.iss64 = iss64' := by
    rw [← native.seatedIss, hSeatedEq, hSeatedEq']
  have hSentActual : output.Conn.sent bRef bMut eRef eMut rowSeated' synBuilt' 0#u64 =
      ok synTx.rowAfter := by
    simpa only [hSeatedEq, native.plan, issEq, synBuilt', synPlan'] using native.sent
  obtain ⟨next64', hNextAdd, hNextVal'⟩ := Library.ok_of_spec
    (U64.add_spec (x := iss64') (y := 1#u64) (by
      have h1 : (1#u64 : U64).val = 1 := rfl
      have hC : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
      have hB : iss32'.val < 2 ^ 32 := iss32'.hBounds
      have hM : U64.max = 18446744073709551615 := by scalar_tac
      omega))
  let cleared : LoopbackTcpRow := { rowSeated' with incarnation.wait_v6 := 0#u128 }
  have hEndRun : TcpEffect.SentEndRun bRef bMut eRef eMut cleared synPlan' 32#usize false
      cleared iss64' next64' := by
    have hTxt0 : (iss64' + 0#u64 : Result U64) = ok iss64' := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := iss64') (y := 0#u64) (by scalar_tac))
      rwa [show v = iss64' from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hEnd0 : (next64' + 0#u64 : Result U64) = ok next64' := by
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (U64.add_spec (x := next64') (y := 0#u64) (by scalar_tac))
      rwa [show v = next64' from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hHasSyn : TcpEffect.sentHasSyn synPlan' = 1#u64 := by
      unfold TcpEffect.sentHasSyn TcpEffect.sentSynFin; dsimp only [synPlan']; unfold arrive.SYN arrive.FIN; decide
    have hHasFin : TcpEffect.sentHasFin synPlan' = 0#u64 := by
      unfold TcpEffect.sentHasFin TcpEffect.sentSynFin; dsimp only [synPlan']; unfold arrive.SYN arrive.FIN; decide
    exact .syn_only (by unfold TcpEffect.sentSynFin; dsimp only [synPlan']; unfold arrive.SYN arrive.FIN; decide)
      hHasFin hTxt0 (by rw [hHasSyn]; exact hNextAdd) (by rw [hHasFin]; exact hEnd0)
  have hKarn : output.Conn.sent_karn bRef bMut eRef eMut cleared iss64' next64'
      rowSeated'.incarnation.send.max 0#u64 =
      ok { cleared with incarnation := { cleared.incarnation with
        karn := { seq := next64', sent_at := 0#u64, active := true } } } :=
    TcpEffect.sent_karn_arm_any bRef bMut eRef eMut cleared iss64' next64'
      rowSeated'.incarnation.send.max 0#u64 (by rw [hSeatedEq'])
      (by change rowSeated'.incarnation.karn.active = false; rw [hSeatedEq']; exact hS.karnActive)
  let self4 : LoopbackTcpRow := { cleared with incarnation := { cleared.incarnation with
    karn := { seq := next64', sent_at := 0#u64, active := true } } }
  let self5 : LoopbackTcpRow := TcpEffect.sentWithSend self4 synPlan' next64' self4.flight
  have hRto : conn.Conn.rto_ms bRef bMut eRef eMut self5 = ok 1000#u64 := by
    rw [TcpEffect.rto_ms_eq]; congr 1
    apply UScalar.eq_of_val_eq
    rw [TcpEffect.rtoMs_val]
    have hRtoV : self5.incarnation.rtt.rto = 1000#u128 := by
      change rowSeated'.incarnation.rtt.rto = _; rw [hSeatedEq']; exact hS.rttRto
    rw [hRtoV, seq.FAR_val]; decide
  have hNextNe : next64' ≠ iss64' := by
    intro hEq; have h1 : (1#u64 : U64).val = 1 := rfl; have := congrArg UScalar.val hEq; omega
  have hNextGt : next64' > iss64' := by
    have h1 : (1#u64 : U64).val = 1 := rfl; change iss64'.val < next64'.val; omega
  have hRetFar : self5.incarnation.timers.retransmit = seq.FAR := by
    change rowSeated'.incarnation.timers.retransmit = _; rw [hSeatedEq', hS.timers]; unfold conn.Timers.NONE; rfl
  have hEcnHoldOff : self5.incarnation.ecn.timer_hold = false := by
    change rowSeated'.incarnation.ecn.timer_hold = _; rw [hSeatedEq', hS.ecn]; unfold conn.EcnState.OFF; rfl
  have hNeedsRetrans : TcpEffect.sentNeedsRetrans rowSeated' self5 synPlan' next64' = true := by
    unfold TcpEffect.sentNeedsRetrans; simp [synPlan', hNextNe, hRetFar]
  let self6 : LoopbackTcpRow :=
    TcpEffect.sentArmRow rowSeated' self5 self5 synPlan' next64' 0#u64 1000#u64 false
  let tc2 : Bool :=
    (TcpEffect.sentArmFields rowSeated' self5 self5 synPlan' next64' 0#u64 1000#u64 false).timerChanged
  have hTc2 : tc2 = true := by
    change (TcpEffect.sentArmFields rowSeated' self5 self5 synPlan' next64' 0#u64 1000#u64 false).timerChanged = true
    unfold TcpEffect.sentArmFields; simp [synPlan', hNextNe, hRetFar, hEcnHoldOff]
  have hUnsent0 : conn.Conn.unsent bRef bMut eRef eMut self6 = ok 0#u64 := by
    unfold conn.Conn.unsent
    have hBuf0 : self6.send_buffer.len = 0#usize := by
      change rowSeated'.send_buffer.len = _; rw [hSeatedEq']; exact hS.sendBufLen
    have hCastU64 : UScalar.cast .U64 (0#usize : Usize) = 0#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
    rw [hBuf0, TcpEffect.sub0_eq, Std.bind_ok, hCastU64, lift, Std.bind_ok, TcpEffect.sub0_eq]
    congr 1; exact UScalar.eq_of_val_eq (by
      rw [Library.u64_saturating_sub_val]; have h0 : (0#u64 : U64).val = 0 := rfl; omega)
  have hNoPersist : TcpEffect.sentNeedsPersistArm self6 0#u64 = false := by
    refine TcpEffect.sentNeedsPersistArm_of_done (TcpEffect.finUnsent_none _ ?_)
    change rowSeated'.incarnation.send.fin = _; rw [hSeatedEq']; exact hS.sendFin
  let self8 : LoopbackTcpRow :=
    { self6 with incarnation := { self6.incarnation with
      timers := { self6.incarnation.timers with persist := TcpEffect.sentPersistNoArm self6 0#u64 } } }
  obtain ⟨wake64, hSettleEq, hWakeVal⟩ := TcpEffect.settle_exists self8.incarnation.timers
  have hPersFar0 : self6.incarnation.timers.persist = seq.FAR := by
    change rowSeated'.incarnation.timers.persist = _; rw [hSeatedEq', hS.timers]; unfold conn.Timers.NONE; rfl
  have hPersFar : self8.incarnation.timers.persist = seq.FAR := by
    change TcpEffect.sentPersistNoArm self6 0#u64 = seq.FAR
    unfold TcpEffect.sentPersistNoArm; simp [hPersFar0]
  have hAckFar : self8.incarnation.timers.ack = seq.FAR := by
    change rowSeated'.incarnation.timers.ack = _; rw [hSeatedEq', hS.timers]; unfold conn.Timers.NONE; rfl
  have hTwFar : self8.incarnation.timers.time_wait = seq.FAR := by
    change rowSeated'.incarnation.timers.time_wait = _; rw [hSeatedEq', hS.timers]; unfold conn.Timers.NONE; rfl
  have hIdleFar : self8.incarnation.timers.idle = seq.FAR := by
    change rowSeated'.incarnation.timers.idle = _; rw [hSeatedEq', hS.timers]; unfold conn.Timers.NONE; rfl
  let self9 : LoopbackTcpRow :=
    { self8 with incarnation := { self8.incarnation with
      timers := { self8.incarnation.timers with wake := wake64 } } }
  let rowAfter' : LoopbackTcpRow := TcpEffect.sentFinalRow self9 false
  have hColdClear : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
    change (rowSeated'.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
    rw [hSeatedEq']; exact hS.coldTxClear
  have hRepFinFalse : TcpEffect.sentRepairsFin rowSeated' synPlan' = false := by
    unfold TcpEffect.sentRepairsFin; dsimp only [synPlan']
    rw [show decide ((0#u64 : U64) > 0#u64) = false by decide,
      show (arrive.SYN &&& arrive.FIN != 0#u8) = false by unfold arrive.SYN arrive.FIN; decide]
    simp
  have hSentForward : output.Conn.sent bRef bMut eRef eMut rowSeated' synBuilt' 0#u64 = ok rowAfter' := by
    refine (TcpEffect.sent_effect bRef bMut eRef eMut rowSeated' synBuilt' 0#u64 rowAfter').mpr ?_
    refine .mk
      (.skip (by intro h; rw [hSeatedEq'] at h; exact lt_irrefl _ h.1))
      (.no_resend (by rw [hSeatedEq']; exact hS.resend))
      (.off (by unfold alive.Conn.idle_on; rw [hSeatedEq', hS.idle]))
      (by show TcpEffect.SentEndRun bRef bMut eRef eMut cleared synPlan' 32#usize
            (TcpEffect.sentRepairsFin rowSeated' synPlan') cleared iss64' next64'
          rw [hRepFinFalse]; exact hEndRun)
      (.karn hNextNe hKarn)
      (.small_text (by change next64' > rowSeated'.incarnation.send.max; rw [hSeatedEq']; exact hNextGt)
        (by dsimp only [synBuilt', synPlan']; decide))
      (.no_ack (by change synPlan'.flags &&& arrive.ACK = 0#u8; dsimp only [synPlan']; unfold arrive.SYN arrive.ACK; decide))
      (.empty hNeedsRetrans (lt_irrefl 0#u64) hRto)
      (.skip (Or.inr (Or.inr hColdClear)))
      (.mk hUnsent0 (.no_arm hNoPersist) (.off rfl)
        (.settle (by
          change TcpEffect.sentPersistNoArmChanged self6 0#u64 tc2 = true
          unfold TcpEffect.sentPersistNoArmChanged; simp [hTc2]) hSettleEq)
        (.no_unsent (by decide)))
  have hRowAfterEq : synTx.rowAfter = rowAfter' :=
    Result.ok_injective (hSentActual.symm.trans hSentForward)
  have hNextSame : next64' = synTx.next64 := by
    have h1 := synTx.afterNext
    rw [hRowAfterEq] at h1
    have hGtN : next64' > self4.incarnation.send.next := by
      change next64' > rowSeated'.incarnation.send.next; rw [hSeatedEq']; exact hNextGt
    have h2 : rowAfter'.incarnation.send.next = next64' := by
      unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change TcpEffect.sentNextSeq self4 synPlan' next64' = next64'
                 unfold TcpEffect.sentNextSeq; simp [synPlan', hNextNe, hGtN])
    exact h2.symm.trans h1
  refine ⟨{
    state := synTx.afterState
    ends := synTx.afterEnds
    isn := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.isn = _; rw [hSeatedEq'])
    sendIss := synTx.afterIss
    sendUna := synTx.afterUna
    sendNext := synTx.afterNext
    sendMax := synTx.afterMax
    sendFin := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.send.fin = _; rw [hSeatedEq']; exact hS.sendFin)
    recvFin := by
      rw [hRowAfterEq]
      unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.incarnation.recv.fin = _; rw [hSeatedEq']; exact hS.recvFin)
    generation := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.generation = _; rw [hSeatedEq']; exact clientGen)
    owned := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.orphaned = _; rw [hSeatedEq']; exact clientOwned)
    now := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.now = _; rw [hSeatedEq']; exact hS.now)
    timersWake := synTx.afterWake
    timersAck := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> exact hAckFar
    timersTimeWait := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> exact hTwFar
    timersPersist := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> exact hPersFar
    timersIdle := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> exact hIdleFar
    twAtFar := synTx.afterTwAtFar
    idle := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.idle = _; rw [hSeatedEq']; exact hS.idle)
    karnActive := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> rfl
    karnSeq := by rw [hRowAfterEq, ← hNextSame]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> rfl
    karnSentAt := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> rfl
    rttConfig := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.rtt_config = _; rw [hSeatedEq']; exact hOpenRttCfg)
    rttBounded := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change (RttProofs.tcp rowSeated'.incarnation.rtt).Bounded; rw [hSeatedEq']; exact hOpenRttBnd)
    rttRto := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.incarnation.rtt.rto = _; rw [hSeatedEq']; exact hS.rttRto)
    settings := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.settings = _; rw [hSeatedEq']; exact hOpenSet)
    ecn := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.ecn = _; rw [hSeatedEq']; exact hS.ecn)
    agreedEcn := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.agreed.ecn = _; rw [hSeatedEq']; exact hOpenAgreedEcn)
    receiveShift := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.agreed.receive_shift = _; rw [hSeatedEq']; exact hS.receiveShift)
    receiveMss := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.agreed.receive_mss = _; rw [hSeatedEq']; exact hS.receiveMss)
    sendCold := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.send_cold = _; rw [hSeatedSC]; exact hOpenSendCold)
    activeTsMode := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.send_cold.active_ts_offer = _; rw [hSeatedSC]; exact hS.activeTsMode)
    pathMss := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.send_cold.path_mss = _; rw [hSeatedSC]; exact hOpenPathMss)
    urgentActive := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.send_cold.urgent_active = _; rw [hSeatedSC]; exact hS.urgentActive)
    recvBufStorage := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.recv_buffer.storage = _; rw [hSeatedEq']; exact hS.recvBufStorage)
    recvBufLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.recv_buffer.len = _; rw [hSeatedEq']; exact hS.recvBufLen)
    recvUrgent := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.incarnation.recv_cold.urgent_signaled = _; rw [hSeatedEq']; exact recvUrgent)
    recvBufOrigin := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.recv_buffer.start = _; rw [hSeatedEq']; exact recvOrigin)
    emptyFlight := by
      intro iss una maxBound textBound
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change FlightWf _ rowSeated'.flight _ _ _ _; rw [hSeatedEq']; exact emptyFlight _ _ _ _)
    sackedLen := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.sacked.len = _; rw [hSeatedEq']; exact sackedLen)
    sendBufLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.send_buffer.len = _; rw [hSeatedEq']; exact hS.sendBufLen)
    sendBufOrigin := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.send_buffer.start = _; rw [hSeatedEq']; exact sendOrigin)
    sendBufStorage := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.send_buffer.storage = _; rw [hSeatedEq']; exact sendStorage)
    earlyLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.early.len = _; rw [hSeatedEq']; exact hOpenEarly0)
    congRecovery := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.congestion.recovery = _; rw [hSeatedEq']; exact hOpenCongRec)
    retryEnd := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.flight.retry_end = _; rw [hSeatedEq']; exact hS.flightRetryEnd)
    reopenFromTw := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.reopen.from_tw = _; rw [hSeatedEq']; exact hS.reopenFromTw)
    resend := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.resend = _; rw [hSeatedEq']; exact hS.resend)
    keepAliveOwed := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.keep_alive_owed = _; rw [hSeatedEq']; exact hS.keepAliveOwed)
    reset := synTx.afterReset
    reportsPending := synTx.afterReportsPending
    txBaseSum := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change ∃ pc, _ ∧ rowSeated'.incarnation.tx_base_sum.val = _; rw [hSeatedEq']; exact hOpenTxBase)
    txMaxLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.tx_max_len = _; rw [hSeatedEq']; exact hOpenTxMax) }, ?_⟩
  rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
  split <;> (change rowSeated'.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = _; rw [hSeatedEq']; exact limitedMask)

/-- Project the original native row field result. -/
theorem loopback_native_syn_tx_row_after_fields
    {serverPort clientPort : U16} {tcpKey : Array U8 32#usize}
    {host : AppVecTcpHost} {serverRow source closedRow : LoopbackTcpRow} {extra : Option LoopbackTcpRow}
    (synTx : BareIpLoopbackNativeSynTxOutcome host serverRow extra serverPort clientPort)
    (hS : LoopbackSynSentReadyFields source serverPort clientPort)
    (closedNextRtt : closedRow.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (closedSendStorage : closedRow.send_buffer.storage = loopbackTcpBuf)
    (clientGen : source.generation = 2#u64) (clientOwned : source.orphaned = false)
    (openActive : ∃ rowC0, user.Conn.open_active_with_mtu bRef bMut eRef eMut closedRow
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := clientPort, remote_port := serverPort }
      0#u64 2#u64 1500#u32 = ok (.Ok (), rowC0) ∧
      source = { rowC0 with settings := { rowC0.settings with ack_delay_ms := 10#u64 } })
    (native : LoopbackClientSynTxRun source synTx.rowSeated synTx.rowAfter tcpKey host.micros synTx.iss64
        synTx.synBuilt) :
    LoopbackClientSynSentAfterTxFields synTx.rowAfter serverPort clientPort
      synTx.iss64 synTx.next64 :=
  (loopback_native_syn_tx_row_after_fields_and_mask synTx hS closedNextRtt closedSendStorage
    clientGen clientOwned openActive native).1

/-- Read the same native row fields from the original two-row public result. -/
theorem loopback_syn_tx_row_after_fields_and_mask
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened) :
    LoopbackClientSynSentAfterTxFields synTx.rowAfter serverPort clientPort
      synTx.iss64 synTx.next64 ∧
      synTx.rowAfter.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
        f.closedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  let tx : BareIpLoopbackNativeSynTxOutcome opened.ssConnect.tcp.host opened.listenRow
      none serverPort clientPort :=
    ⟨synTx.iss32, synTx.iss64, synTx.next64, synTx.rowSeated, synTx.rowAfter,
      synTx.hostPrep, synTx.hostAfter, synTx.synBuilt, synTx.issVal, synTx.nextVal,
      synTx.prepareSyn, synTx.hostPrepEq, synTx.emitSyn, synTx.hostAfterEq,
      synTx.afterState, synTx.afterEnds, synTx.afterIss, synTx.afterUna, synTx.afterNext,
      synTx.afterMax, synTx.afterOwes, synTx.afterWake, synTx.afterTwAtFar, synTx.afterReset,
      synTx.afterReportsPending, synTx.prepareQuiet,
      ⟨opened.synSentRow, opened.rowsEq, by rw [opened.hostKey]; exact synTx.rowRun⟩⟩
  exact loopback_native_syn_tx_row_after_fields_and_mask tx (loopback_syn_sent_row_ready_fields opened)
    f.closedNextRtt f.closedSendBuf opened.clientGen opened.clientOwned opened.openActiveRow synTx.rowRun

/-- Project the original native row field result. -/
theorem loopback_syn_tx_row_after_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports ipv4Ids stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened) :
    LoopbackClientSynSentAfterTxFields synTx.rowAfter serverPort clientPort
      synTx.iss64 synTx.next64 :=
  (loopback_syn_tx_row_after_fields_and_mask opened synTx).1

/-- Read the exact native row receipt of the first public three-row poll. -/
theorem loopback_three_syn_tx_row_after_fields_and_mask
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackThreePoll1Outcome opened) :
    LoopbackClientSynSentAfterTxFields p1.synTx.rowAfter serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64 ∧
      p1.synTx.rowAfter.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
        f.closedRow.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
  obtain ⟨ready, _⟩ :=
    loopback_syn_sent_row_ready_fields_from_open f.closedRow opened.synSentRow serverPort clientPort
      f.closedRecvBuf f.closedNextRtt f.closedReset f.closedResend opened.clientState
      opened.clientEnds opened.clientIsnDue opened.clientOwes opened.clientIss opened.clientNext
      opened.openActiveRow
  obtain ⟨source, rows, native⟩ := p1.synTx.rowRun
  have sameRow : source = opened.synSentRow := by
    have same := congrArg (fun rows : alloc.vec.Vec LoopbackTcpRow => rows.slice.val[1]?)
      (rows.symm.trans opened.rowsEq)
    exact Option.some.inj same
  rw [sameRow, opened.hostKey] at native
  exact loopback_native_syn_tx_row_after_fields_and_mask p1.synTx ready f.closedNextRtt f.closedSendBuf
    opened.clientGen opened.clientOwned opened.openActiveRow native

/-- Project the original native row field result. -/
theorem loopback_three_syn_tx_row_after_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpThreeFixture sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16} {opened : BareIpLoopbackTcpThreeOpenedState f serverPort clientPort}
    (p1 : BareIpLoopbackThreePoll1Outcome opened) :
    LoopbackClientSynSentAfterTxFields p1.synTx.rowAfter serverPort clientPort
      p1.synTx.iss64 p1.synTx.next64 :=
  (loopback_three_syn_tx_row_after_fields_and_mask p1).1

/-- When the 8192-byte receive ring is empty and `RCV.NXT = RCV.EDGE` well below
`seq.LIMIT`, `conn.Conn.window_offered` returns `8192#u64`. -/
theorem loopback_window_offered_8192_at_eq (row : LoopbackTcpRow)
    (hBuf : row.recv_buffer.storage = loopbackTcpBuf)
    (hLen : row.recv_buffer.len = 0#usize)
    (hNext : row.incarnation.recv.next = row.incarnation.recv.edge)
    (hEdgeLim : row.incarnation.recv.edge.val ≤ seq.CYCLE.val + 2 ^ 32 + 1) :
    conn.Conn.window_offered bRef bMut eRef eMut row = ok 8192#u64 := by
  have hAsRef : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
  have hSLen : row.recv_buffer.storage.slice.len = 8192#usize := by
    apply UScalar.eq_of_val_eq; rw [Slice.len_val, hBuf]; exact loopback_tcp_buf_len
  have hCap8192 : ring.Ring.capacity bRef bMut row.recv_buffer = ok 8192#usize := by
    unfold ring.Ring.capacity; rw [hAsRef, Std.bind_ok, hSLen]
  have hRoom8192 : ring.Ring.room bRef bMut row.recv_buffer = ok 8192#usize := by
    unfold ring.Ring.room; rw [hAsRef, Std.bind_ok, hSLen, hLen]
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by scalar_tac))
    rwa [show v = 8192#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
  simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
    conn.Conn.update_step_eq, TcpEffect.sub0_eq, Std.bind_ok, hRoom8192, hCap8192, hNext]
  have hHalf : core.num.Usize.div_ceil 8192#usize 2#usize = ok 4096#usize := by
    obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec 8192#usize 2#usize (by decide))
    rwa [show v = 4096#usize from UScalar.eq_of_val_eq (by rw [hvv]; decide)] at hv
  rw [show core.num.U64.saturating_sub row.incarnation.recv.edge row.incarnation.recv.edge = 0#u64 from
      UScalar.eq_of_val_eq (by simp [TcpLayerScoreboard.sat_val]),
    show UScalar.cast .U64 8192#usize = 8192#u64 from UScalar.eq_of_val_eq (by scalar_tac)]
  simp only [show ¬ ((8192#u64 : U64) = 0#u64) by decide, ↓reduceIte, hHalf, Std.bind_ok, lift,
    show UScalar.cast .U64 4096#usize = 4096#u64 from UScalar.eq_of_val_eq (by scalar_tac)]
  obtain ⟨step, hStep, hStepVal⟩ := TcpEffect.min64_exists 4096#u64 row.incarnation.agreed.send_mss
  have hStepBound : step.val ≤ 4096 := by rw [hStepVal]; exact Nat.min_le_left _ _
  obtain ⟨sum, hSum, hSumVal⟩ := Library.ok_of_spec (U64.add_spec (x := 0#u64) (y := step) (by scalar_tac))
  rw [hStep, Std.bind_ok, hSum, Std.bind_ok]
  simp only [show sum ≤ 8192#u64 by scalar_tac, ↓reduceIte]
  obtain ⟨sh, hSh, hShVal⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (x := 1#u64) (y := 31#i32) (by scalar_tac) (by scalar_tac))
  have hS : sh.val = 2147483648 := by
    have hSz : U64.size = 18446744073709551616 := by scalar_tac
    have := hShVal.1; rw [hSz] at this; simpa using this
  obtain ⟨lim, hLim, hLimVal⟩ := Library.ok_of_spec
    (U64.sub_spec (x := seq.LIMIT) (y := sh) (by
      have hL : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
      omega))
  have hNotNear : ¬ (row.incarnation.recv.edge ≥ lim) := by
    have hL : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; decide
    have hC : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; decide
    scalar_tac
  rw [hSh, Std.bind_ok, hLim, Std.bind_ok]
  simp [hNotNear]

#print axioms loopback_native_syn_tx_row_after_fields_and_mask
#print axioms loopback_syn_tx_row_after_fields_and_mask
#print axioms loopback_three_syn_tx_row_after_fields_and_mask
#print axioms LoopbackClientSynSentAfterTxFields
#print axioms loopback_native_syn_tx_row_after_fields
#print axioms loopback_syn_tx_row_after_fields
#print axioms loopback_three_syn_tx_row_after_fields
#print axioms loopback_window_offered_8192_at_eq

end StackGlue.Poll
