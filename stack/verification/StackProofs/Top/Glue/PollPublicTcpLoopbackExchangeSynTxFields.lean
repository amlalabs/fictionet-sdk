import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynAckDecode

/-! # Post-SYN-TX client row fields for the third bare-IP loopback poll

Extracts all client `row 1` fields after the first poll's SYN transmission directly from
`BareIpLoopbackTcpOpenedState` and `BareIpLoopbackSynTxOutcome`, matching the
exact forward `Tcp.prepare` and `output.Conn.sent` results via determinism
(`Result.ok_injective`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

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
  sendBufLen : row.send_buffer.len = 0#usize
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

/-- Extracts all post-SYN-TX fields of `synTx.rowAfter` directly from
`BareIpLoopbackTcpOpenedState` and `BareIpLoopbackSynTxOutcome`. -/
theorem loopback_syn_tx_row_after_fields
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource}
    {stamp : time.Instant} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture sources ports stamp id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort)
    (synTx : BareIpLoopbackSynTxOutcome opened) :
    LoopbackClientSynSentAfterTxFields synTx.rowAfter serverPort clientPort
      synTx.iss64 synTx.next64 := by
  have hS := loopback_syn_sent_row_ready_fields opened
  have hL := loopback_listen_row_quiet_fields opened
  have hOpenFields :
      opened.synSentRow.settings = { conn.Settings.DEFAULT with ack_delay_ms := 10#u64 } ∧
      opened.synSentRow.incarnation.rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT ∧
      (RttProofs.tcp opened.synSentRow.incarnation.rtt).Bounded ∧
      opened.synSentRow.incarnation.send_cold = conn.SendCold.EMPTY ∧
      opened.synSentRow.incarnation.agreed.ecn = .Off ∧
      opened.synSentRow.early.len = 0#usize ∧
      opened.synSentRow.incarnation.congestion.recovery = .None ∧
      (∃ pc : U64,
        fictionet_proto_tcp.segment.pseudo_const
          (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) = ok pc ∧
        opened.synSentRow.incarnation.tx_base_sum.val = pc.val + clientPort.val + serverPort.val) ∧
      opened.synSentRow.incarnation.tx_max_len = 65515#usize := by
    obtain ⟨rowC0, hAct, hEq⟩ := opened.openActiveRow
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
            exact f.closedNextRtt
          · obtain rfl := Result.ok_injective hSeat
            exact f.closedNextRtt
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
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨ps, hPs, ?_⟩, ?_⟩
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
  obtain ⟨hOpenSet, hOpenRttCfg, hOpenRttBnd, hOpenSendCold, hOpenAgreedEcn, hOpenEarly0,
    hOpenCongRec, hOpenTxBase, hOpenTxMax⟩ := hOpenFields
  have hOpenPathMss : opened.synSentRow.incarnation.send_cold.path_mss = seq.FAR := by
    rw [hOpenSendCold]; unfold conn.SendCold.EMPTY; rfl
  obtain ⟨iss32', iss64', rowSeated', hSeat, hIssVal', _, _, -, -, hSeatedEq'⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec bRef bMut eRef eMut opened.synSentRow tcpKey 0#u64
  let synPlan' : output.Plan := { seq := iss64', text := 0#u64, flags := arrive.SYN }
  let synBuilt' : output.Built := { plan := synPlan', header := 32#usize, window := 8192#u16 }
  let hostPrep' : AppVecTcpHost :=
    { opened.ssConnect.tcp.host with
      rows := loopbackTwoTcpRows opened.listenRow rowSeated'
      prepared := .Row 1#usize
      built := synBuilt' }
  have hSeatedSC : rowSeated'.incarnation.send_cold = opened.synSentRow.incarnation.send_cold := by
    rw [hSeatedEq']; simp [hS.urgentActive]
  have hCast0 : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  have hBuild : output.Conn.build bRef bMut eRef eMut rowSeated' synPlan' = ok (some synBuilt') := by
    have hSeatedWin : output.Conn.window_field bRef bMut eRef eMut rowSeated' arrive.SYN = ok 8192#u16 :=
      loopback_syn_row_window_8192 rowSeated' arrive.SYN (by unfold arrive.SYN; decide)
        (by rw [hSeatedEq']; exact hS.recvBufStorage)
        (by rw [hSeatedEq']; exact hS.recvBufLen)
        (by rw [hSeatedEq', hS.recvNext, hS.recvEdge])
        (by rw [hSeatedEq', hS.recvEdge]; omega)
    have hSeatedOut : output.Conn.outgoing bRef bMut eRef eMut rowSeated' synPlan' 8192#u16 =
        ok (loopbackSynOutgoing serverPort clientPort iss32') :=
      loopback_syn_row_outgoing rowSeated' serverPort clientPort iss32' iss64'
        (by rw [hSeatedEq']; exact hS.ends) (by rw [hSeatedEq']; exact hS.stamps)
        (by rw [hSeatedEq']; exact hS.agreedEcn)
        (by rw [hSeatedEq', hS.ecn]; unfold conn.EcnState.OFF; rfl)
        (by rw [hSeatedSC]; exact hS.urgentActive) (by rw [hSeatedEq']; exact hS.synTimestamp)
        (by rw [hSeatedSC]; exact hS.activeTsMode) (by rw [hSeatedEq']; exact hS.receiveShift)
        (by rw [hSeatedEq']; exact hS.receiveMss)
        (loopback_seq_wire_of_cycle_add iss32' iss64' hIssVal')
    refine (TcpEffect.build_effect bRef bMut eRef eMut rowSeated' synPlan' (some synBuilt')).mpr ?_
    refine .full_some hSeatedWin
      (by rw [TcpEffect.needs_full_header_val]; simp [synPlan', arrive.SYN])
      (by
        change output.Conn.full_header_len bRef bMut eRef eMut rowSeated' synPlan' 8192#u16
          (UScalar.cast .Usize 0#u64) = ok (some 32#usize)
        rw [hCast0]
        refine (TcpEffect.full_header_len_effect bRef bMut eRef eMut rowSeated' synPlan' 8192#u16
          0#usize (some 32#usize)).mpr ?_
        exact .mk hSeatedOut
          (by rw [hSeatedEq', hS.ends]; exact loopback_syn_header_len serverPort clientPort iss32'))
  have hPlanRow : plan_row bRef bMut eRef eMut opened.synSentRow tcpKey
      opened.ssConnect.tcp.host.built 0#u64 = ok (1#u8, rowSeated', synBuilt') := by
    rw [TcpEffect.plan_row_eq]
    have hUnsent : user.Conn.syn_unsent bRef bMut eRef eMut opened.synSentRow = ok true := by
      unfold user.Conn.syn_unsent; rw [hS.state, hS.isn, hS.sendMax, hS.sendIss]; simp
    rw [hUnsent, Std.bind_ok, ite_eq_left rfl, hSeat, Std.bind_ok]
    have hPlan : output.Conn.plan bRef bMut eRef eMut rowSeated' = ok (.Segment synPlan') := by
      refine (TcpEffect.plan_effect bRef bMut eRef eMut rowSeated' (.Segment synPlan')).mpr ?_
      refine .syn (by rw [hSeatedEq']; exact hS.state)
        (TcpEffect.plan_syn_at_iss bRef bMut eRef eMut arrive.SYN (by rw [hSeatedEq']))
        (by
          unfold output.segment_or_nothing
          have hIssSeated : rowSeated'.incarnation.send.iss = iss64' := by rw [hSeatedEq']
          rw [hIssSeated])
    rw [hPlan, Std.bind_ok]
    simp only [synPlan', show ¬ ((0#u64 : U64) > 0#u64) by decide,
      show ¬ (iss64' < rowSeated'.incarnation.send.max) by rw [hSeatedEq']; exact lt_irrefl _,
      show ¬ ((0#u64 : U64) > rowSeated'.now) by rw [hSeatedEq', hS.now]; decide,
      ↓reduceIte, Std.bind_ok]
    have hRowEta : ({ rowSeated' with now := rowSeated'.now } : LoopbackTcpRow) = rowSeated' := rfl
    rw [hRowEta, hBuild, Std.bind_ok]
  have hRow0Quiet : Tcp.offer vecTcpMemory opened.ssConnect.tcp.host 0#usize 0#u64 =
      ok (none, opened.ssConnect.tcp.host) :=
    loopback_tcp_row_prepare_quiet opened.ssConnect.tcp.host opened.listenRow opened.synSentRow 0#usize
      opened.rowsEq opened.hostClock (Or.inl rfl)
      (by simp [hL.1]; unfold seq.FAR; decide) (by simp [hL.2.1]) (by simp [hL.2.2.1])
  have hRow1Syn : Tcp.offer vecTcpMemory opened.ssConnect.tcp.host 1#usize 0#u64 =
      ok (some 32#usize, hostPrep') := by
    rw [TcpEffect.Tcp.offer_eq, opened.rowsEq, loopback_row_mut _ _ 1#usize,
      Std.bind_ok, Std.uncurry_apply_pair]
    have hGet1 : ((loopbackTwoTcpRows opened.listenRow opened.synSentRow).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some opened.synSentRow := rfl
    rw [hGet1]; dsimp only
    have hWakeOff : TcpLayerTier1.offerWakeActive opened.synSentRow = false := by
      unfold TcpLayerTier1.offerWakeActive
      rw [hS.timers, hS.twAtFar]; unfold conn.Timers.NONE; simp
    rw [hWakeOff]
    simp only [Bool.false_eq_true, ↓reduceIte, opened.hostClock, opened.hostKey,
      show ¬ ((0#u64 : U64) > 0#u64) by decide, Std.bind_ok, Std.uncurry_apply_pair]
    have hOwesReset : opened.synSentRow.owes = true ∧ opened.synSentRow.reset = conn.Reset.None :=
      ⟨hS.owes, hS.reset⟩
    rw [hOwesReset.1, hOwesReset.2]
    simp only [↓reduceIte, Std.bind_ok, Std.uncurry_apply_pair]
    have hEta : ({ opened.synSentRow with owes := true, reset := conn.Reset.None } : LoopbackTcpRow) =
        opened.synSentRow := by rw [← hS.owes, ← hS.reset]
    rw [hEta]
    apply thenOk3 hPlanRow
    have hNotAgain : (1#u8 : U8) ≠ PLAN_AGAIN := by unfold PLAN_AGAIN; decide
    have hLenBuilt : output.Built.length synBuilt' = ok 32#usize := by
      unfold output.Built.length
      simp only [synBuilt', synPlan', lift, Std.bind_ok, hCast0]
      exact StackDifftest.usize_add_eq 32#usize 0#usize 32#usize rfl
    apply thenOk3 (a := synBuilt') (b := rowSeated') (c := 1#u8) (by
      rw [ite_eq_right (by intro h; exact hNotAgain h)])
    rw [ite_eq_right (by decide : ¬ ((1#u8 : U8) != 1#u8) = true)]
    apply thenOk hLenBuilt
    have hSet1 : alloc.vec.Vec.mk ((loopbackTwoTcpRows opened.listenRow opened.synSentRow).slice.set_opt
        1#usize (some rowSeated')) = loopbackTwoTcpRows opened.listenRow rowSeated' := rfl
    rw [hSet1]; congr 1; simp [hostPrep', opened.hostClock, opened.hostKey]
  have hPrepForward :
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        vecTcpMemory opened.ssConnect.tcp.host 0#u64 =
        ok (some { len := 32#usize, requested := loopbackSynIpSend, least := 0#usize }, hostPrep') := by
    rw [TcpEffect.Tcp.layer_prepare_eq]
    have hChoose := loopback_choose_len_two opened.ssConnect.tcp.host hostPrep' opened.listenRow
      opened.synSentRow opened.hostOwedLen opened.hostDeferredMask opened.rowsEq opened.hostTurn
      hRow0Quiet (some 32#usize) hRow1Syn
    apply thenOk2 hChoose
    dsimp only [hostPrep']
    apply thenOk (loopback_row_at opened.listenRow rowSeated' 1#usize)
    have hGet1S : ((loopbackTwoTcpRows opened.listenRow rowSeated').slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some rowSeated' := rfl
    rw [hGet1S]
    apply thenOk (a := (rowSeated'.incarnation.cold_mask &&& conn.COLD_TX)) rfl
    have hColdClear : (rowSeated'.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 := by
      rw [hSeatedEq']; exact hS.coldTxClear
    rw [hColdClear]
    apply thenOk2 (a := synBuilt') (b := (0#u8, none)) (by rw [ite_eq_right (by decide)])
    rw [hSeatedEq', hS.ends]
    exact thenOk loopback_send_of_with_syn rfl
  have hHostPrepEq : synTx.hostPrep = hostPrep' :=
    (Prod.mk.inj (Result.ok_injective (synTx.prepareSyn.symm.trans hPrepForward))).2
  have hSeatedEq : synTx.rowSeated = rowSeated' := by
    have h1 := congrArg (fun h => h.rows.slice.val[1]?) (synTx.hostPrepEq.symm.trans hHostPrepEq)
    exact Option.some.inj h1
  have hBuiltEq : synTx.synBuilt = synBuilt' :=
    congrArg (fun h => h.built) (synTx.hostPrepEq.symm.trans hHostPrepEq)
  let dummy32 : Slice U8 := Slice.from (List.replicate 32 0#u8) (by simp; scalar_tac)
  obtain ⟨out', hEmit, -, -⟩ := synTx.emitSyn dummy32
    (by change dummy32.val.length = 32; simp [dummy32, Slice.from_val])
  have hSentActual : output.Conn.sent bRef bMut eRef eMut rowSeated' synBuilt' 0#u64 =
      ok synTx.rowAfter := by
    rw [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq] at hEmit
    have hPrepClk : synTx.hostPrep.clock = 0#u64 := by rw [synTx.hostPrepEq]; exact opened.hostClock
    rw [loopback_step_clock_zero synTx.hostPrep hPrepClk, Std.bind_ok, Std.uncurry_apply_pair,
      synTx.hostPrepEq] at hEmit
    dsimp only at hEmit
    rw [loopback_row_mut opened.listenRow synTx.rowSeated 1#usize, Std.bind_ok,
      Std.uncurry_apply_pair] at hEmit
    have hGet1S : ((loopbackTwoTcpRows opened.listenRow synTx.rowSeated).slice.val :
        List LoopbackTcpRow)[(1#usize : Usize).val]? = some synTx.rowSeated := rfl
    rw [hGet1S] at hEmit
    obtain ⟨⟨rows1, out1⟩, hStep, hEmit⟩ := Library.bind_ok_inv hEmit
    obtain ⟨⟨ok_, out2⟩, _, hStep⟩ := Library.bind_ok_inv hStep
    cases ok_ with
    | false =>
      change ok (alloc.vec.Vec.mk
        ((loopbackTwoTcpRows opened.listenRow synTx.rowSeated).slice.set_opt 1#usize
          (some synTx.rowSeated)), out2) = ok (rows1, out1) at hStep
      have hSetSame :
          alloc.vec.Vec.mk
            ((loopbackTwoTcpRows opened.listenRow synTx.rowSeated).slice.set_opt 1#usize
              (some synTx.rowSeated)) =
          loopbackTwoTcpRows opened.listenRow synTx.rowSeated := rfl
      have hRows1Eq : rows1 = loopbackTwoTcpRows opened.listenRow synTx.rowSeated := by
        have hP := (Prod.mk.inj (Result.ok_injective hStep)).1
        rw [← hP]; exact hSetSame
      rw [hRows1Eq] at hEmit
      change (do
        let next ← (1#usize + 1#usize : Result Usize)
        let i ← vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          (loopbackTwoTcpRows opened.listenRow synTx.rowSeated)
        if next < i then
          ok ({ opened.ssConnect.tcp.host with
            rows := loopbackTwoTcpRows opened.listenRow synTx.rowSeated,
            turn := next, prepared := .Nothing, built := synTx.synBuilt }, out1)
        else
          ok ({ opened.ssConnect.tcp.host with
            rows := loopbackTwoTcpRows opened.listenRow synTx.rowSeated,
            turn := 0#usize, prepared := .Nothing, built := synTx.synBuilt }, out1)) =
        ok (synTx.hostAfter, out') at hEmit
      rw [StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        loopback_row_count, Std.bind_ok,
        ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)] at hEmit
      have hHostEq := (Prod.mk.inj (Result.ok_injective hEmit)).1
      rw [synTx.hostAfterEq] at hHostEq
      have hR1 := Option.some.inj (congrArg (fun h => h.rows.slice.val[1]?) hHostEq)
      have hNextEq : synTx.next64 = synTx.iss64 := by
        have h1 := synTx.afterNext
        have h2 := synTx.afterIss
        rw [← hR1, hSeatedEq, hSeatedEq'] at h1 h2
        exact h1.symm.trans h2
      have hV := congrArg UScalar.val hNextEq
      have hNV := synTx.nextVal
      omega
    | true =>
      have hNotGt0 : ¬ ((0#u64 : U64) > synTx.rowSeated.now) := by
        rw [hSeatedEq, hSeatedEq', hS.now]; decide
      change (do
        let i ← if (0#u64 : U64) > synTx.rowSeated.now then ok 0#u64 else ok synTx.rowSeated.now
        let conn1 ← output.Conn.sent bRef bMut eRef eMut { synTx.rowSeated with now := i }
          synTx.synBuilt 0#u64
        ok (alloc.vec.Vec.mk
          ((loopbackTwoTcpRows opened.listenRow synTx.rowSeated).slice.set_opt 1#usize (some conn1)),
          out2)) = ok (rows1, out1) at hStep
      rw [ite_eq_right hNotGt0, Std.bind_ok] at hStep
      have hRowEta : ({ synTx.rowSeated with now := synTx.rowSeated.now } : LoopbackTcpRow) =
          synTx.rowSeated := rfl
      rw [hRowEta] at hStep
      obtain ⟨conn1, hSent1, hStep⟩ := Library.bind_ok_inv hStep
      have hSet1 :
          alloc.vec.Vec.mk
            ((loopbackTwoTcpRows opened.listenRow synTx.rowSeated).slice.set_opt 1#usize
              (some conn1)) =
          loopbackTwoTcpRows opened.listenRow conn1 := rfl
      have hRows1Eq : rows1 = loopbackTwoTcpRows opened.listenRow conn1 := by
        have hP := (Prod.mk.inj (Result.ok_injective hStep)).1
        rw [← hP]; exact hSet1
      rw [hRows1Eq] at hEmit
      change (do
        let next ← (1#usize + 1#usize : Result Usize)
        let i ← vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
          (loopbackTwoTcpRows opened.listenRow conn1)
        if next < i then
          ok ({ opened.ssConnect.tcp.host with
            rows := loopbackTwoTcpRows opened.listenRow conn1,
            turn := next, prepared := .Nothing, built := synTx.synBuilt }, out1)
        else
          ok ({ opened.ssConnect.tcp.host with
            rows := loopbackTwoTcpRows opened.listenRow conn1,
            turn := 0#usize, prepared := .Nothing, built := synTx.synBuilt }, out1)) =
        ok (synTx.hostAfter, out') at hEmit
      rw [StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl, Std.bind_ok,
        loopback_row_count, Std.bind_ok,
        ite_eq_right (by decide : ¬ (2#usize : Usize) < 2#usize)] at hEmit
      have hHostEq := (Prod.mk.inj (Result.ok_injective hEmit)).1
      rw [synTx.hostAfterEq] at hHostEq
      have hR1 := Option.some.inj (congrArg (fun h => h.rows.slice.val[1]?) hHostEq)
      rw [hR1, hSeatedEq, hBuiltEq] at hSent1
      exact hSent1
  obtain ⟨next64', hNextAdd, hNextVal'⟩ := Library.ok_of_spec
    (U64.add_spec (x := iss64') (y := 1#u64) (by
      have h1 : (1#u64 : U64).val = 1 := rfl
      have hC : seq.CYCLE.val = 2 ^ 32 := by unfold seq.CYCLE; decide
      have hB : iss32'.val < 2 ^ 32 := iss32'.hBounds
      have hM : U64.max = 18446744073709551615 := by scalar_tac
      omega))
  have hEndRun : TcpEffect.SentEndRun bRef bMut eRef eMut rowSeated' synPlan' 32#usize false
      rowSeated' iss64' next64' := by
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
  have hKarn : output.Conn.sent_karn bRef bMut eRef eMut rowSeated' iss64' next64'
      rowSeated'.incarnation.send.max 0#u64 =
      ok { rowSeated' with incarnation := { rowSeated'.incarnation with
        karn := { seq := next64', sent_at := 0#u64, active := true } } } :=
    TcpEffect.sent_karn_arm_any bRef bMut eRef eMut rowSeated' iss64' next64'
      rowSeated'.incarnation.send.max 0#u64 (by rw [hSeatedEq']) (by rw [hSeatedEq']; exact hS.karnActive)
  let self4 : LoopbackTcpRow := { rowSeated' with incarnation := { rowSeated'.incarnation with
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
    unfold TcpEffect.sentNeedsPersistArm; simp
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
      (by show TcpEffect.SentEndRun bRef bMut eRef eMut rowSeated' synPlan' 32#usize
            (TcpEffect.sentRepairsFin rowSeated' synPlan') rowSeated' iss64' next64'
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
  exact {
    state := synTx.afterState
    ends := synTx.afterEnds
    isn := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.isn = _; rw [hSeatedEq'])
    sendIss := synTx.afterIss
    sendUna := synTx.afterUna
    sendNext := synTx.afterNext
    sendMax := synTx.afterMax
    sendFin := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.send.fin = _; rw [hSeatedEq']; exact hS.sendFin)
    generation := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.generation = _; rw [hSeatedEq']; exact opened.clientGen)
    owned := by
      rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow
      split <;> (change rowSeated'.orphaned = _; rw [hSeatedEq']; exact opened.clientOwned)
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
    sendBufLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.send_buffer.len = _; rw [hSeatedEq']; exact hS.sendBufLen)
    earlyLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.early.len = _; rw [hSeatedEq']; exact hOpenEarly0)
    congRecovery := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.congestion.recovery = _; rw [hSeatedEq']; exact hOpenCongRec)
    retryEnd := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.flight.retry_end = _; rw [hSeatedEq']; exact hS.flightRetryEnd)
    reopenFromTw := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.reopen.from_tw = _; rw [hSeatedEq']; exact hS.reopenFromTw)
    resend := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.resend = _; rw [hSeatedEq']; exact hS.resend)
    keepAliveOwed := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.keep_alive_owed = _; rw [hSeatedEq']; exact hS.keepAliveOwed)
    reset := synTx.afterReset
    reportsPending := synTx.afterReportsPending
    txBaseSum := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change ∃ pc, _ ∧ rowSeated'.incarnation.tx_base_sum.val = _; rw [hSeatedEq']; exact hOpenTxBase)
    txMaxLen := by rw [hRowAfterEq]; unfold rowAfter' TcpEffect.sentFinalRow; split <;> (change rowSeated'.incarnation.tx_max_len = _; rw [hSeatedEq']; exact hOpenTxMax) }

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

#print axioms LoopbackClientSynSentAfterTxFields
#print axioms loopback_syn_tx_row_after_fields
#print axioms loopback_window_offered_8192_at_eq

end StackGlue.Poll
