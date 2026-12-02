import TcpLayerTopRowsInvPlus
import TcpLayerTopRowRecoveryFrame
import TcpLayerTopRowsInvPlusKit
import TcpLayerTopRowsInvPlusSteps
import TcpLayerTopRowsInvPlusTimers
import TcpLayerTopRowsInvPlusReturns
import TcpLayerTopRowsInvPlusSynEmit
import TcpLayerTopRowsInvPlusSynRto
import TcpLayerTopRowPathNative
import TcpLayerTopTimersDeferred
import TcpLayerTopTimersChosen
import TcpLayerTopTimersReset
import TcpLayerTopTimersProgressWrap
import TcpLayerTopTimersColdReset
import TcpLayerTopTimersRowDeferred
import TcpLayerTopTimersOfferRow
import TcpLayerTopTimersOfferRowInputs
import TcpLayerTopTimersIdleRestart
import TcpLayerTopTimersTickRtoOk
import TcpLayerTopTimersTickRecordInputs
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopTimersRowEmit
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopTimersEmitSent
import TcpLayerTopTimersPrepareCompose
import TcpLayerTopTimersFinished
import TcpLayerTopPhases
import TcpLayerTopTimersRowEmitResidualMinimalDefs

/-! # TcpLayerTopRowsInvPlusPrepare: the row tick that backs off the retransmission -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (effNow effNow_val stepped stepped_clock step_clock_eq
  deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem saved_flight_from_log_local {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm r inc)
    (valid : inc.Ok cfgOf secret 0 tcpEndpointConfig)
    (four : HasFourTuple r.state) (opened : established inc.agreed inc.proto = true)
    (fast : r.congestion.recovery = .Fast) : r.send_cold.loss_flight.val ≤ 1073741821 := by
  obtain ⟨_, _, _, _, _, fastEq, recovery, episodeSync, _⟩ := hrm.cong_sync four opened
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fastEq.mp fast with recovering | episode
    · exact recovery recovering
    · exact episode
  obtain ⟨ep, recorded⟩ := Option.isSome_iff_exists.mp active
  have saved := (episodeSync ep recorded).2.1
  obtain ⟨before, _, _, occurrence, readFlight⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.lossEpisode_flight_source inc.agreed (entries inc.log) recorded
  obtain ⟨_, log⟩ := TcpProtoSpec.SendStream.prefixes_split occurrence
  obtain ⟨net, _, _, endpoint⟩ := valid
  have wire := endpoint.2.2.2.2.1
  have beforeEvents : ∀ pe ∈ withPrefix (proj before), EventOk net (cfgOf secret) inc.agreed pe := by
    intro pe member
    apply wire.2.2.2.2.2.2.2.2.2.2
    rw [log, TcpProtoSpec.SendStream.proj_append]
    exact TcpProtoSpec.SendStream.withPrefix_append_mem member
  rw [← saved, readFlight]
  unfold flightSize
  dsimp only
  split
  · rename_i selected
    have width := TcpLayerTopDataUserHelpers.sndFlight_le_window_max_of_eventOk beforeEvents selected
    have control : (if (ourFinSeq (proj before)).isSome then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact width.trans (by omega)
  · omega

private theorem owedReplies_cw_nil (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (h : owedReplies a p = []) :
    owedReplies a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) = [] := by
  cases cr with
  | false => exact h
  | true =>
    show owedReplies a (p ++ [Event.cwndReduced t]) = []
    unfold owedReplies at h ⊢
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
      List.foldl_nil, h]
    rfl

private theorem synAck_mem_cw {cr : Bool} {t : Nat} {a : Agreed} {p : List Event}
    (h : Reply.synAck ∈ owedReplies a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p)) : Reply.synAck ∈ owedReplies a p := by
  cases cr with
  | false => exact h
  | true => exact TcpLayerTopRowSynUnacked.mem_snoc_noRx (e := Event.cwndReduced t) rfl h

private theorem synAckHeadLog_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event)
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p) :
    TcpLayerTopRowSynUnacked.SynAckHeadLog a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) := by
  cases cr with
  | false => exact old
  | true =>
    show TcpLayerTopRowSynUnacked.SynAckHeadLog a (p ++ [Event.cwndReduced t])
    exact TcpLayerTopRowSynUnacked.head_snoc_quiet rfl rfl (fun _ _ => nofun) old

private theorem effProbeAny_cw (cr : Bool) (t : Nat) (a : Agreed) (p : List Event) :
    TcpLayerTopRowReads.effProbeAny a (TcpLayerTopTimersTickRtoRmiQuiet.cwOpt cr t p) =
      TcpLayerTopRowReads.effProbeAny a p := by
  cases cr with
  | false => rfl
  | true =>
    unfold TcpLayerTopRowReads.effProbeAny
    show (withPrefix (p ++ [Event.cwndReduced t])).any _ = _
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append]
    simp

private theorem lt32_ofNat_local {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem tick_rto_extra_preserved
    {r rowI r2 row : conn.Conn Bf Rn} {now at' pt' wt' : U64} {a' : Bool}
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hrto_run : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI now = ok r2)
    (hrow_eq : row = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } })
    (hlt : r.send.una.val < r.send.max.val)
    (hdiff : r.send.max.val - r.send.una.val ≤ 1073741826)
    (hmss : r.congestion.mss.val ≤ 65535)
    (hcfg : r.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                             minimum := 1000#u64, maximum := some 60000#u64 })
    (hvalid : (RttProofs.config r.rtt_config).Valid)
    (hbounded : (RttProofs.tcp r.rtt).Bounded)
    (hrto_lo : 1000 ≤ r.rtt.rto.val)
    (hrto_hi : r.rtt.rto.val ≤ 60000)
    (noR2 : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit r now) :
    row.incarnation.last_send = r.incarnation.last_send ∧
    row.send_cold.path_mss = r.send_cold.path_mss ∧
    row.send_cold.crossing = r.send_cold.crossing ∧
    row.retrans.probe_seen = r.retrans.probe_seen ∧
    row.retrans.first_handoff = r.retrans.first_handoff ∧
    row.send_cold.largest_flight_segment = r.send_cold.largest_flight_segment := by
  have hI_extra : rowI.send = r.send ∧ rowI.congestion = r.congestion ∧
      rowI.rtt_config = r.rtt_config ∧ rowI.rtt = r.rtt ∧
      rowI.incarnation.last_send = r.incarnation.last_send ∧
      rowI.send_cold = r.send_cold ∧ rowI.retrans = r.retrans := by
    rcases hk with rfl | ⟨_, r_mid, _, _, _, _, hr_mid, rfl, _⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hr_mid with rfl | ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have noR2AfterIdle : ¬ TcpLayerTopTimersTickRtoShape.RtoR2Hit rowI now := fun reached =>
    noR2 ((TcpLayerTopTimersTickRtoShape.rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoOut, hrtoSpec, _, hboBranch⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI now
    (by rw [hI_extra.1]; exact Nat.le_of_lt hlt)
    (by rw [hI_extra.1]; exact hdiff)
    (by rw [hI_extra.2.1]; exact hmss)
    (by rw [hI_extra.2.2.1]; exact hcfg)
    (by rw [hI_extra.2.2.1]; exact hvalid)
    (by rw [hI_extra.2.2.2.1]; exact hbounded)
    (by rw [hI_extra.2.2.2.1]; exact hrto_lo)
    (by rw [hI_extra.2.2.2.1]; exact hrto_hi)
  have hr2_rto : r2 = rtoOut := ok_inj (hrto_run.symm.trans hrtoSpec)
  have hmax_ne_una : rowI.send.max ≠ rowI.send.una := by
    rw [hI_extra.1]
    exact fun heq => (Nat.ne_of_lt hlt) (congrArg UScalar.val heq.symm)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrto_shape, _⟩ :=
    ((hboBranch noR2AfterIdle).resolve_left (fun w => hmax_ne_una w.1)).2
  let r1Cond : Prop :=
    (if (!decide (rowI.send.una = rowI.send.iss) && (rowI.send.window == 0#u64)) then
        rowI.retrans.probe_since else rowI.retrans.retry_since).val < seq.FAR.val ∧
      conn.R1_RETRANSMISSIONS.val ≤ (TcpLayerTopTimersTickRto.rtoExpiryCount rowI).val ∧
      ¬ (rowI.send.una ≠ rowI.send.iss ∧ rowI.send.window = 0#u64 ∧
          rowI.incarnation.probe_answered = conn.Answered.Yes)
  have hrto_fields :
      rtoOut.incarnation.last_send = rowI.incarnation.last_send ∧
      rtoOut.send_cold.path_mss = rowI.send_cold.path_mss ∧
      rtoOut.send_cold.crossing = rowI.send_cold.crossing ∧
      rtoOut.retrans.probe_seen = rowI.retrans.probe_seen ∧
      rtoOut.retrans.first_handoff = rowI.retrans.first_handoff ∧
      rtoOut.send_cold.largest_flight_segment = rowI.send_cold.largest_flight_segment := by
    rw [hrto_shape]
    by_cases hr1 : r1Cond
    · have ht : r1Cond = True := eq_true hr1
      dsimp only [r1Cond] at ht
      simp only [ht, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    · have hf : r1Cond = False := eq_false hr1
      dsimp only [r1Cond] at hf
      simp only [hf, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  exact ⟨by rw [hrow_eq, hr2_rto]; exact hrto_fields.1.trans hI_extra.2.2.2.2.1,
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.1.trans (congrArg (·.path_mss) hI_extra.2.2.2.2.2.1),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.1.trans (congrArg (·.crossing) hI_extra.2.2.2.2.2.1),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.1.trans (congrArg (·.probe_seen) hI_extra.2.2.2.2.2.2),
    by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.1.trans (congrArg (·.first_handoff) hI_extra.2.2.2.2.2.2),
    (by rw [hrow_eq, hr2_rto]; exact hrto_fields.2.2.2.2.2.trans (congrArg (·.largest_flight_segment) hI_extra.2.2.2.2.2.1))⟩

/-- `RowsInvPlus` upgrade of `TickBackoffOut`. -/
def TickBackoffOutPlus (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) (s s' : Tcp M Bf Rn Rw Ow)
    (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (h : List LayerEv)
    (i : Usize) (r row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  let es := TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock
  let suffix := es.map (TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId i r) inc.pair)
  let after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)
  TcpLayerTopTimersTickRtoOk.TimerResentRange row after ∧
  TcpLayerTopTimersTickRtoOk.TimerResendCursor row ∧
  (RttSpec.Precision.ContainsEstimate (RttProofs.tcp r.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate) ∧
  SlotSome mem s' i row ∧
  TcpTopRel mem laws config key s' (l ++ suffix) h ∧
  (tcpHostForm config.receive_bytes key).At s.clock.val suffix ∧
  (∀ e ∈ suffix, (tcpHostForm config.receive_bytes key).Own e) ∧
  TcpLayerTopTimersTickRelOut.TickFrame mem s s' i ∧
  Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l suffix s.clock.val s.clock.val ∧
    ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ suffix)) cs' ∧
      RowsInvPlus mem laws config key s' cs' (l ++ suffix) ∧
      NotBeforeInv mem laws s' cs' (l ++ suffix) ∧
      DueInv mem laws s' cs' (l ++ suffix) ∧
      ∀ n, n ≠ slotRecordId i r → cs' n = cs n

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersTickRtoOk.tick_row_out_backoff`:
preserves `RowRecords` and `RowsInvPlus` across an ordinary RTO backoff (`TickRtoBackoff`). -/
theorem tick_row_out_backoff_plus {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {init : List (Inc Msg)} {i : Usize} {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {back : Option (conn.Conn Bf Rn) → Rw} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some r, back))
    (last : cs (slotRecordId i r) = init ++ [inc])
    (branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff r s.clock)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock = ok row)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (range : TcpLayerTopTimersTickRtoOk.TimerResentRange r inc)
    (retry : TcpLayerTopTimersTickRtoOk.BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc r s.clock) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickBackoffOutPlus laws config key s s' cs l h i r row inc := by
  let nm := slotRecordId i r
  let es := TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock
  let evs := es.map (TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)
  let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
  let after := TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)
  let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
  let installed : Tcp M Bf Rn Rw Ow :=
    TcpLayerTopTimersTickTake.raiseFlags row { s with rows := back (some row) }
  have slot := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  obtain ⟨four, rowI, r2, a', at', pt', wt', ⟨hk, _⟩, hrto_run, _, _, _, hrow_eq,
    karn, hdeadline, _, _, unaSince, _, _, ackOr, keptAck, _, hnext_rto, _, ecn, congestion, loss,
    fields, owes, handled, kept⟩ :=
    TcpLayerTopTimersTickRtoShape.tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      slot rfl branch run
  have state : row.state = r.state := kept .state (by decide)
  have live := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four
  have latest : (cs nm).getLast? = some inc := by rw [last]; simp
  have matched := TcpLayerTopTimersTickNow.rmi_last_of_slot (inc := inc) slot live latest
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wf⟩ := slot.slot_wf
  obtain ⟨_, issUna, unaNext, nextMax, _, flight, _, _, _, _, _, _, _, _, _, _, cfgValid,
    rttBounded, rtoLo, rtoHi, _, _, _, _, _, cwWf, _⟩ := wf four
  have resent := TcpLayerTopTimersTickRtoOk.resent_by_timer_of_range matched four issUna
    branch.2.2.2.2.1 (span_of_room flight) range
  have afterRange : TcpLayerTopTimersTickRtoOk.TimerResentRange row after :=
    TcpLayerTopTimersTickRtoOk.timer_resent_range_backoff range
      (kept .sendUna (by decide)) (kept .sendMax (by decide)) loss.1 s.clock.val
      (TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock)
      (TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock)
  have named : nm ∈ names (toHostLog l) := matched.in_names
  have member : inc ∈ cs nm := by rw [last]; simp
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (reads.1 nm named).2.2.2.2.2.2.2.2 inc member
  have samples : RttSamplesOk inc.agreed (entries inc.log) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := valid
    exact sampleRule
  have oldTimes := rel.clock_inv.host_time_le
  have timed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (reads.1 nm named)
    (fun ev found ta eq => oldTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
    inc member
  have episodeSpan : established inc.agreed inc.proto = true → r.congestion.recovery = .Fast →
      r.send.max.val + max r.send_cold.loss_flight.val 1 - (r.congestion.recover.val + 1) < 2147483648 := by
    intro opened fast
    exact TcpLayerTopDataCong.episode_span_of_saved_flight matched four opened (span_of_room flight)
      (saved_flight_from_log_local matched valid four opened fast) fast
  have historyAfter : established inc.agreed inc.proto = true →
      rowAvoidanceHistory row after := by
    intro opened
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync four opened
    exact TcpLayerTopTimersTickRtoRmiLog.rowAvoidanceHistory_backoff r row inc s.clock.val
      (TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
      (TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock)
      (TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock)
      prior.2.1 (kept .sendUna (by decide)) (kept .sendMax (by decide)) congestion.2.2.2.2.1
  obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
    TcpLayerTopTimersTickRtoOk.row_matches_backoff slot matched branch run samples valid timed
      resent retry episodeSpan historyAfter
  have hostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ evs)) records :=
    TcpLayerTopTimersTickRtoOk.host_reads_backoff reads named last oldTimes matched.not_ended validAfter
  have due : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
      (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := Or.inl branch.2.1
  have actual : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
    simp only [TcpLayerTopTimersTickTake.TickRun, due, ↓reduceIte]
    rw [TcpLayerTopTimersTickHost.output_tick_bumped]
    exact run
  have liveResult : TcpLayerTopTimersTickTake.stateClosed r.state = false := by
    cases answer : TcpLayerTopTimersTickTake.stateClosed r.state
    · rfl
    · exact (live ((TcpLayerTopTimersTickRelOut.stateClosed_iff _).mp answer)).elim
  have selectedTick : Tcp.tick_row_for_take mem s i s.clock = ok (false, installed) := by
    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back read actual,
      state, TcpLayerTopTimersTickRelOut.backToListen_same]
    simp only [Bool.false_eq_true, ↓reduceIte, liveResult, installed]
  obtain ⟨_, _, _, reportFlags, adviceFlags, step⟩ :=
    TcpLayerTopTimersTickRtoOk.slot_step_backoff slot present read last branch run selectedTick
  have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) read
  have goodSlot := TcpLayerTopTimersTickRtoOk.slot_inv_backoff slot branch run reportFlags
    adviceFlags step matchAfter
  have logEq : after.proto = TcpLayerTopTimersTickRtoRmiQuiet.cwOpt
      (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) s.clock.val inc.proto := by
    change proj (entries (TcpLayerTopFrame.Inc.appendOwn inc
      ((TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock).map Ev.entry)).log) = _
    rw [TcpLayerTopFrame.appendOwn_entries,
      TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
      TcpLayerTopTimersTickRtoCond.rtoEntries,
      TcpLayerTopTimersTickRtoRmiQuiet.proj_backoff]
    rfl
  obtain ⟨_, _, _, pending, _⟩ := rel.host_queue.pending_reports_match
  obtain ⟨pendingAfter, reportsAfter⟩ := TcpLayerTopTimersTickRtoOk.backoff_reports fields
    (pending i r present)
  have facts : ∀ e ∈ es,
      let x := TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair e
      let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      tag.ev.isOpen = false ∧ tag.ev.time = some s.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
    intro e found
    change e ∈ TcpLayerTopTimersTickRtoCond.rtoEntries inc r row.congestion s.clock at found
    rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have quiet : ∀ x ∈ evs,
      x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s.clock.val ∧
      ∀ owed, owedStep owed x = some owed := by
    intro x found
    obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := TcpLayerTopTimersTickCloseLog.closeEv nm inc.pair)).1 found
    obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
    exact ⟨a, b, c, d, time, owed⟩
  have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s.clock.val := by
    intro x found
    obtain ⟨entry, member, rfl⟩ :=
      (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
    obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
    exact ⟨openCall, time⟩
  have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
      ∃ cs',
        HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ evs)) cs' ∧
        RowsInv mem laws config key installed cs' (l ++ evs) ∧
        NotBeforeInv mem laws installed cs' (l ++ evs) ∧
        DueInv mem laws installed cs' (l ++ evs) ∧
        (∀ n, n ≠ slotRecordId i r → cs' n = cs n) ∧ cs' = records := by
    refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
      (recordsFit := fun cs' => cs' = records)
      (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by
        rw [state]; intro htw
        exact (Nat.ne_of_lt branch.2.2.2.1.2)
          (congrArg UScalar.val (matched.tw_retransmit_clear htw))))
      rel present update
      TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
      fields.generation_eq (kept .ends (by decide)) (kept .bound (by decide)) fields.reset_eq
      live (Or.inl state) (fun _ bit => ⟨live, fields.deferred_eq ▸ bit⟩)
      (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
      (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
        intro e found _
        rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          intro equal <;> cases equal)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared (by
        intro e found _
        rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
          intro equal <;> cases equal))
      (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
      (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩)
      (fun x found => (quiet x found).2.2.2.2.1)
      (fun owed x found => (quiet x found).2.2.2.2.2 owed)
      reportsAfter pendingAfter reads rows.1 notBefore dueBefore ?_
    · intro _
      refine ⟨records, after, hostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
        (fun impossible => (live (state.symm.trans impossible)).elim), (fun _ => matchAfter), rfl⟩
      · intro c found
        have installedLast : records (slotRecordId i r) = init ++ [after] := step.cs'_nm
        rw [installedLast] at found
        rw [last, List.dropLast_concat]
        rcases List.mem_append.1 found with p0 | final
        · exact Or.inl p0
        · exact Or.inr (List.mem_singleton.1 final)
      · exact rows.1.reopen_no_syn_data nm named inc member
      · intro listening
        have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen after.toConn listening
        change TcpProtoSpec.ended after.proto = true at ended
        rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ended_cw, matched.not_ended] at ended
        cases ended
      · rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.crossingSyns_cw,
          TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw,
          TcpLayerTopTimersTickRtoRmiQuiet.peerSyns_cw]
        exact rows.1.all_syns_ws nm named inc member
  have installedEq : s' = installed :=
    congrArg Prod.snd (ok_inj (tick.symm.trans selectedTick))
  have atClock : (tcpHostForm config.receive_bytes key).At s.clock.val evs :=
    TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
  have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
    fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
  have rowOut := TcpLayerTopTimersTickRelOut.tick_row_out_of_due present read due actual
    (Or.inl state) ⟨evs, framed.1, atClock, own⟩ tick
  obtain ⟨chosen, postReads, postRows, postNotBefore, postDue, otherRecords, same⟩ := framed.2
  subst chosen
  have timedOut : Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l evs s.clock.val s.clock.val :=
    (TcpLayerTopTimersTickRtoRmiLog.onTime_backoff_of_step rel reads rows.1 framed.1
      postReads postRows step update.clock live state logEq atClock own
      (fun _ found _ _ sameEv => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at sameEv)).2.2
  obtain ⟨hrow_ls, hrow_pmss, hrow_cross, hrow_pseen, hrow_fh, hrow_lfs⟩ :=
    tick_rto_extra_preserved hk hrto_run hrow_eq branch.2.2.2.2.1 (span_of_room flight) cwWf.1
      slot.rtt_min_floor.2 cfgValid rttBounded rtoLo rtoHi branch.2.2.2.2.2
  -- Prove `RowRecords (runsLaw laws) row after` and `RecordsInv laws installed records`.
  have hRecInstalled : RecordsInv laws installed records := by
    refine TcpLayerTopRowsInvPlus.recordsInv_after step rows.2 ?_
      (ReopenKept.of_same state fields.reopen_eq (kept .now (by decide)))
    obtain ⟨hrec0, hrd0, hpath0, _⟩ := (rows.2 i r present).last inc latest
    have hisIss : r.send.iss = row.send.iss := (kept .sendIss (by decide)).symm
    have hisUna : row.send.una = r.send.una := kept .sendUna (by decide)
    have hisMax : row.send.max = r.send.max := kept .sendMax (by decide)
    have hout_eo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat r.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched four issUna
        (unaNext.trans nextMax) (span_of_room flight), ite_eq_left branch.2.2.2.2.1]
    have hnxt_eq : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat r.send.max.val :=
      (matched.snd_sync four (Nat.lt_of_le_of_lt issUna branch.2.2.2.2.1)).2.2.1
    have hpos_max : 0 < r.send.max.val := Nat.lt_of_le_of_lt (Nat.zero_le _) branch.2.2.2.2.1
    have hrecov_p1 : row.congestion.recover.val + 1 = r.send.max.val := by
      have hr1 := congestion.2.2.1
      omega
    -- Decompose `es = .timerExpired s.clock.val :: tail` where `∀ e ∈ tail, RowRecovery.Quiet e`.
    let tail : List (Entry Msg) :=
      (match TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion with
       | some c => [Entry.congestion s.clock.val c] | none => []) ++
      (if !TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto then
         [Entry.wire (.cwndReduced s.clock.val)] else []) ++
      (if TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock then
         [Entry.negativeAdvice s.clock.val] else []) ++
      (if TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock then
         [Entry.report s.clock.val .excessiveRetransmission] else [])
    have hes_eq : es = Entry.timerExpired s.clock.val :: tail := by
      dsimp only [es, TcpLayerTopTimersTickRtoCond.rtoEntries, tail]
      cases TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion <;>
        cases (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) <;>
        cases TcpLayerTopTimersTickRtoCond.rtoR1Hit r s.clock <;>
        cases TcpLayerTopTimersTickRtoCond.rtoR1Report r s.clock <;> rfl
    have htail_quiet : ∀ e ∈ tail, TcpLayerTopRowRecovery.Quiet e := by
      intro e he
      simp only [tail, List.mem_append] at he
      rcases he with ((h1 | h2) | h3) | h4
      · cases hrc : TcpLayerTopTimersTickRtoCond.rtoCong inc r row.congestion <;> simp [hrc] at h1
        subst h1; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h2 <;> simp at h2
        subst h2; exact ⟨Or.inr ⟨s.clock.val, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h3 <;> simp at h3
        subst h3; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
      · split at h4 <;> simp at h4
        subst h4; exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    have hafter_ag : after.agreed = inc.agreed := rfl
    have hafter_ent : entries after.log = entries inc.log ++ Entry.timerExpired s.clock.val :: tail := by
      change entries (TcpLayerTopFrame.Inc.appendOwn inc (es.map Ev.entry)).log = _
      rw [TcpLayerTopFrame.appendOwn_entries,
        TcpLayerTopTimersTickRtoRmiLog.entries_map_entry, hes_eq]
    have hafter_ent_assoc : entries after.log =
        (entries inc.log ++ [Entry.timerExpired s.clock.val]) ++ tail := by
      rw [hafter_ent]; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. `RowRecovery row after`
      -- the timeout rewinds SND.NXT and moves the congestion, retry, RTT, Karn, timer and
      -- send-cold parts; every field is read against the log with the timer entries appended
      refine TcpLayerTopRowRecovery.rowRecovery_frame hrec0
        [.sendNext, .recover, .recovery, .limitedSent, .retryClock, .handoff, .karn, .rtt,
          .lastSend, .timerRetransmit, .timerHold, .probeSince, .largestFlight, .resentEnd, .repair,
          .resend, .limitedCredit, .epBudget, .epSent, .epPartial, .limitedBit]
        ?_ [] (fun _ h => nomatch h) ?_
      · intro p hp
        cases p <;> simp at hp <;> simp only [TcpLayerTopRowRecovery.RPart.Same] <;>
          first
          | exact kept .state (by decide)
          | exact kept .sendIss (by decide)
          | exact kept .sendUna (by decide)
          | exact kept .sendMax (by decide)
          | exact kept .sendFin (by decide)
          | exact kept .sendWindow (by decide)
          | rw [show row.agreed = r.agreed from kept .agreed (by decide)]
      · intro f _
        cases f
        case newreno_sync =>
          exact fun _ _ => by
            have hend : newRenoRecoveryEnd after.agreed (entries after.log) =
                some (UInt32.ofNat r.send.max.val) := by
              rw [hafter_ag, hafter_ent_assoc,
                TcpLayerTopRowRecovery.append_quiet_of_snoc _
                  (TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_quiet inc.agreed) _ _ htail_quiet,
                TcpLayerTopRowRecovery.newRenoRecoveryEnd_snoc_timer]
              change (if (earliestOutstanding inc.agreed inc.proto).isSome then
                some (sndState inc.agreed inc.proto).nxt else _) = _
              rw [hout_eo, hnxt_eq]; simp
            rw [hend, hisUna, hisMax, hrecov_p1]
            exact ⟨fun e he => by cases he; exact ⟨rfl, Nat.le_of_lt branch.2.2.2.2.1, Or.inl (Nat.le_refl _)⟩,
              fun he => by cases he⟩
        case limited_sync =>
          exact fun _ _ _ _ => by
            rw [hafter_ag, hafter_ent_assoc,
              TcpLayerTopRowRecovery.append_quiet_of_snoc _
                (TcpLayerTopRowRecovery.limitedSent_snoc_quiet inc.agreed) _ _ htail_quiet,
              TcpLayerTopRowRecovery.limitedSent_snoc_timer]
            exact Nat.zero_le _
        case retrans_origin_sync =>
          exact fun _ _ => by
            obtain ⟨hpos, hsince, _⟩ := hrec0.retrans_origin_sync four branch.2.2.2.2.1
            have hpos1 : earliestRtoPosition inc.agreed (entries inc.log ++ [.timerExpired s.clock.val]) =
                some (UInt32.ofNat r.send.una.val) := by
              unfold earliestRtoPosition
              have hp : proj (entries inc.log ++ [Entry.timerExpired s.clock.val]) = inc.proto := by
                change proj (entries inc.log ++ [Entry.timerExpired s.clock.val]) = proj (entries inc.log)
                unfold proj; simp [Entry.event?]
              rw [hp, hout_eo, Option.some_or]
            obtain ⟨p1, p2, p3⟩ := TcpLayerTopRowRecovery.rto_append_quiet
              inc.agreed _ tail htail_quiet _ hpos1
            rw [hafter_ag, hafter_ent_assoc, hisUna, unaSince.2, p1, p2, p3,
              TcpLayerTopRowRecovery.ordinaryRtoStallSince_snoc_timer inc.agreed _ s.clock.val _ hpos,
              fields.counted_expiry]
            exact ⟨rfl, hsince, retry.1⟩
        case rto_sync =>
          exact fun _ hsyn rp hrp => by
            rw [← hisIss, hisMax] at hsyn
            have hold := hrec0.rto_sync four hsyn
            have hpt : rtoRecoveryPoint after.agreed (entries after.log) =
                some (UInt32.ofNat r.send.max.val) := by
              rw [hafter_ag, hafter_ent_assoc,
                TcpLayerTopRowRecovery.append_quiet_of_snoc _
                  (TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_quiet inc.agreed) _ _ htail_quiet,
                TcpLayerTopRowRecovery.rtoRecoveryPoint_snoc_timer]
              have hout' : earliestOutstanding inc.agreed (proj (entries inc.log)) =
                  some (UInt32.ofNat r.send.una.val) := hout_eo
              have hnxt' : (sndState inc.agreed (proj (entries inc.log))).nxt =
                  UInt32.ofNat r.send.max.val := hnxt_eq
              rw [hout', hnxt', ite_eq_left_of_eq_true _ _ (eq_true Option.isSome_some)]
              cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
              | none => rfl
              | some r0 =>
                dsimp only
                obtain ⟨hr0e, _, h2⟩ := hold r0 hr0
                by_cases hlt : lt32 r0 (UInt32.ofNat r.send.max.val) = true
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
                  by_cases heq : r.congestion.recover.val + 1 = r.send.max.val
                  · rw [hr0e, heq]
                  · exact absurd (by rw [hr0e]; exact lt32_ofNat_local (by omega) (by omega)) hlt
            rw [hpt] at hrp; cases hrp
            rw [hisUna, hisMax, hrecov_p1]
            exact ⟨rfl, by have := branch.2.2.2.2.1; omega, Nat.le_refl _⟩
        case handoff_sync =>
          exact fun _ hidle => by
            rw [hisUna, hisMax] at hidle
            exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt branch.2.2.2.2.1)
        case syn_resent_timeout =>
          exact fun hss _ => by
            have hss0 : r.state = .SynSent := state ▸ hss
            have hmax_le := ((rows.1.pre_sync_clean i r present).2.2 hss0).2.2.1
            have huna_iss : r.send.una = r.send.iss :=
              UScalar.eq_of_val_eq (by have := branch.2.2.2.2.1; omega)
            have hzwp_f : (!(decide (r.send.una = r.send.iss)) && (r.send.window == 0#u64)) = false := by
              simp [huna_iss]
            simpa only [hzwp_f, Bool.false_eq_true, ↓reduceIte] using congestion.2.2.2.1
        case karn_unsampled =>
          exact TcpLayerTopRowRecovery.karnUnsampled_of_timeout hafter_ent_assoc htail_quiet
        case rto_est_sync =>
          exact fun _ => containsAfter (hrec0.rto_est_sync four)
        case last_send_sync =>
          exact fun _ t0 ht0 => by
            unfold TcpLayerTopRowRecovery.lastTextSendAt at ht0
            change ((txs after.proto).filter _).getLast?.map _ = some t0 at ht0
            rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.txs_cw] at ht0
            rw [hrow_ls]
            exact hrec0.last_send_sync four t0 ht0
        case deferred_origin =>
          exact fun _ =>
            have hfh : row.retrans.first_handoff = .None :=
              hrow_fh.trans ((hrec0.deferred_origin four).flight_no_handoff branch.2.2.2.2.1)
            { unheld_deferred := fun _ _ _ hidle _ _ => by
                rw [hisUna, hisMax] at hidle
                exact absurd (congrArg UScalar.val hidle) (Nat.ne_of_lt branch.2.2.2.2.1)
              flight_no_handoff := fun _ => hfh
              non_live_no_handoff := fun _ => hfh
              fin_acked_no_handoff := fun _ => hfh
              syn_prefix_sync := by
                rw [hafter_ag, hafter_ent_assoc]
                exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet _ _ tail htail_quiet
                  (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer _ _ _
                    (hrec0.deferred_origin four).syn_prefix_sync)
              idle_probe_sync := fun _ _ held => by rw [hfh] at held; cases held }
        case una_since_far =>
          exact hrec0.una_since_far.of_armed four (Or.inl branch.2.2.2.2.1)
            (fun h0 => by have hlt := branch.2.2.2.1.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
            unaSince.2
        case flight_cover =>
          exact TcpLayerTopRowRecovery.flightCover_of hrec0.flight_cover (fun _ => four)
            hisIss.symm (Nat.le_of_eq (by rw [hisUna])) (Nat.le_of_eq (by rw [hisMax]))
            (fun p hp => by rw [show row.send.fin = r.send.fin from kept .sendFin (by decide)]; exact hp)
            (Nat.le_of_eq (by rw [hrow_lfs])) hafter_ag ⟨_, hafter_ent⟩
        case fast_gate =>
          exact TcpLayerTopRowRecovery.FastGate.of_timeout hrec0.fast_gate (fun _ => four)
            (by rw [state])
            (by rw [show row.agreed = r.agreed from kept .agreed (by decide)])
            (kept .repair (by decide))
            (by rw [hisMax]; exact hrecov_p1)
            (fun hl => TcpLayerTopRowRecovery.LimitedOk.of_zero (fields.limited_zero hl))
            (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion)
        case go_back =>
          exact TcpLayerTopRowRecovery.GoBackCover.of_caught (Nat.le_of_eq (by
            rw [hnext_rto, hisUna]; split_ifs with hui <;> simp [hui]))
        case go_back_pending =>
          exact TcpLayerTopRowRecovery.GoBackPending.of_rewind hafter_ent_assoc
            htail_quiet hafter_ag hout_eo hnxt_eq hisUna hisMax
            (by rw [hnext_rto, hisUna]; split_ifs with hui <;> simp [hui]) (span_of_room flight)
        case dup_idle =>
          exact TcpLayerTopRowRecovery.dupIdle_of_zero (by rw [hafter_ag, hafter_ent_assoc, TcpLayerTopRowRecovery.append_quiet_of_snoc _ (TcpLayerTopRowRecovery.dupAcks_snoc_quiet inc.agreed) _ _ htail_quiet, TcpLayerTopRowRecovery.dupAcks_snoc_timer_zero])
        case resent_sync =>
          exact TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched
            hrec0.resent_sync (fun _ => four) four issUna branch.2.2.2.2.1 hout_eo hisIss.symm hisUna hisMax
            loss.1 congestion.2.2.2.1 hafter_ag hafter_ent htail_quiet
    · -- 2. `RowReads row after`
      have hmax_ne_iss_row : row.send.max ≠ row.send.iss := by
        rw [hisMax, ← hisIss]
        exact fun heq => (Nat.ne_of_lt (Nat.lt_of_le_of_lt issUna branch.2.2.2.2.1))
          (congrArg UScalar.val heq.symm)
      refine TcpLayerTopRowReads.RowReads.frame hrd0 (TcpLayerTopTimersTickRtoShape.backoffChangedParts)
        kept
        ([.isn, .activeTsOffer, .ecnHold, .reducedUntil, .persist, .resend, .timerResentEnd])
        (by xparts_by [hrow_fh, fields.challenge_eq, hrow_pseen, ecn.1])
        (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
        (fun o ho => by
          -- the backoff appends at most one `cwndReduced`: a quiet, non-closing event
          cases o
          case challenge => exact TcpLayerTopRowReads.RObs.challenge_of_append hafter_ag _ hafter_ent
          case reduction => exact absurd ho (by decide)
          all_goals
            have hp := logEq
            cases cw : (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto)
            · rw [cw] at hp
              exact TcpLayerTopRowReads.RObs.kept_of_proto hafter_ag hp _ (by decide)
            · rw [cw] at hp
              exact TcpLayerTopRowReads.RObs.kept_of_quietEv hafter_ag hp
                (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced _) (fun _ _ h => by cases h) _
                (by decide))
        TcpLayerTopRowReads.allStates
        (TcpLayerTopRowReads.mem_allStates _) ?_
      reads_rest
      case timer_resend_cursor =>
        exact fun _ t => TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff slot branch run t
      case iss_guard =>
        -- the RTO clears the hold and puts the marker at SND.MAX
        exact TcpLayerTopRowReads.issGuard_of_max ecn.2.1 (Nat.le_of_eq (by rw [ecn.2.2.2, hisMax]))
          (by rw [hisUna, hisMax]; exact branch.2.2.2.2.1)
      case syn_sent =>
        have hold_ss := hrd0.syn_sent
        intro hss
        exact TcpLayerTopRowsInvPlusSynRto.synSentFresh_after_rto
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            slot branch run hold_ss hss
      case fin_ack_owed =>
        have hold_fa := hrd0.fin_ack_owed
        exact handled.elim
            (fun hsameT => TcpLayerTopRowReads.finAckOwed_of_same hold_fa state
              (kept .recvFin (by decide)) hsameT keptAck)
            TcpLayerTopRowReads.finAckOwed_of_owed
      case synack_ack =>
        have hold := hrd0.synack_ack
        exact TcpLayerTopRowReads.synAckAck_of_step hold state
            (fun h => by rw [hafter_ag, logEq] at h; exact synAck_mem_cw h)
            (kept .sendMax (by decide)) (kept .sendIss (by decide)) keptAck (kept .sendUna (by decide))
      case seat_reads =>
        exact TcpLayerTopRowReads.seatReads_of_sent hmax_ne_iss_row
      case isn_due_passive =>
        exact TcpLayerTopRowReads.isnDuePassive_of_sent hmax_ne_iss_row
      case syn_recv_unheld =>
        exact TcpLayerTopRowReads.synRecvUnheld_of_clear ecn.2.1
      case syn_timers_quiet =>
        -- the expiry stops or keeps the delayed ACK, keeps the probes, and arms persist only
        -- once the SYN is acknowledged
        intro st
        have sr : r.state = .SynSent ∨ r.state = .SynReceived := state ▸ st
        obtain ⟨a0, p0, q0⟩ := hrd0.syn_timers_quiet sr
        refine ⟨ackOr.elim id (fun e => e.trans a0), ?_,
          (kept .probesUnanswered (by decide)).trans q0⟩
        rcases fields.persist_eq with far | ⟨_, ne⟩ | same
        · exact far
        · exact absurd ((rows.1.syn_una_iss_sync i r present four).1 sr) ne
        · exact same.trans p0
      case syn_recv_fresh =>
        have hold := hrd0.syn_recv_fresh
        -- RFC 6298 section 5.5: the backoff keeps SMSS, leaves timeout recovery or none,
        -- and keeps the previous loss end outside fast recovery
        intro hsr
        have h0 := hold (state.symm.trans hsr)
        exact ⟨by rw [congestion.1, kept .agreed (by decide)]; exact h0.mss_eq,
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion,
          by rw [(loss.2.2 h0.not_fast).2]; exact h0.prev_loss_zero,
          Nat.le_trans (TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
            ((rows.1.syn_una_iss_sync i r present four).1 (Or.inr (state.symm.trans hsr))))
            (TcpLayerTopRowReads.le_initialWindow _),
          by rw [kept .recvColdFin (by decide)]; exact h0.early_far,
          fun he _ => absurd he hmax_ne_iss_row⟩
      case rto_armed =>
        exact TcpLayerTopRowReads.rtoArmed_of_deadline_val
            (by rw [fields.clock_eq]; exact hdeadline)
      case syn_recv_lost =>
        have hold := hrd0.syn_recv_lost
        exact TcpLayerTopRowReads.synRecvLost_of_le hold state (kept .sendIss (by decide))
            (kept .sendMax (by decide)) (by rw [logEq, TcpLayerTopTimersTickRtoRmiQuiet.ourSyns_cw])
            (fun hsr =>
            TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
              ((rows.1.syn_una_iss_sync i r present four).1 (Or.inr (state.symm.trans hsr))))
      case fw1_syn_cong =>
        have hold := hrd0.fw1_syn_cong
        -- RFC 5681 section 3.1 / RFC 6298 section 5.5: the RTO of our SYN,ACK at
        -- SND.UNA = ISS sets one SMSS, outside fast recovery
        intro hfw hu
        have e1 : row.send.una = r.send.una := kept .sendUna (by decide)
        have e2 : row.send.iss = r.send.iss := kept .sendIss (by decide)
        have hu0 : r.send.una = r.send.iss := by rw [← e1, ← e2]; exact hu
        obtain ⟨h0, -⟩ := hold (by rw [← state]; exact hfw) hu0
        have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion hu0
        exact ⟨⟨by rw [congestion.1, kept .agreed (by decide)]; exact h0.mss_eq,
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion,
          by rw [(loss.2.2 h0.not_fast).2]; exact h0.prev_loss_zero,
          Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩
      case fast_recover_lt_ru =>
        exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion)
      case fast_una_le =>
        exact TcpLayerTopRowReads.fastUnaLe_of_not_fast (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast congestion)
      case cwnd_le_largest =>
        have o := hrd0.cwnd_le_largest
        exact fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.le_largest congestion
          (o four).1 (o four).2 cwWf.1 (span_of_room flight)
      case syn_sent_timeout =>
        -- RFC 5681 section 3.1 / RFC 6298 section 5.5: the RTO at SND.UNA = ISS sets one SMSS
        intro _ _ hu
        have e1 : row.send.una = r.send.una := kept .sendUna (by decide)
        have e2 : row.send.iss = r.send.iss := kept .sendIss (by decide)
        exact TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss congestion
          (by rw [← e1, ← e2]; exact hu)
      case mss_pos =>
        -- the RTO keeps SMSS (`CongestionBackoff`)
        exact fun _ => by rw [congestion.1]; exact hrd0.mss_pos four
    · -- 3. `RowPathCong row after`
      have hv : TcpLayerTopRowPath.rowIpVersion row = TcpLayerTopRowPath.rowIpVersion r := by
        unfold TcpLayerTopRowPath.rowIpVersion; rw [kept .ends (by decide)]
      have ho : TcpLayerTopRowPath.rowOptions row = TcpLayerTopRowPath.rowOptions r := by
        unfold TcpLayerTopRowPath.rowOptions; rw [kept .agreed (by decide)]
      have hpath_eq : ∀ rb k, TcpLayerTopRowPath.cfgPath rb k (TcpLayerTopRowPath.rowIpVersion r) after.proto =
          TcpLayerTopRowPath.cfgPath rb k (TcpLayerTopRowPath.rowIpVersion r) inc.proto := by
        intro rb k
        unfold TcpLayerTopRowPath.cfgPath
        rw [logEq]
        cases (!TcpLayerTopTimersTickRtoShape.rtoProbe r && ectEver inc.proto) with
        | false => rfl
        | true =>
          exact TcpLayerTopRowPath.pathLimit_append_quiet _ inc.proto [.cwndReduced s.clock.val]
            (fun e he _ _ => by simp at he; subst he; exact ⟨nofun, nofun⟩)
      exact
        { path_sync := fun _ hntw rb k => by
            rw [hrow_pmss, hv, hpath_eq rb k]; rw [state] at hntw
            exact hpath0.path_sync four hntw rb k
          mss_path := fun _ hntw hfar => by
            rw [congestion.1, ho, hrow_pmss]; rw [state] at hntw; rw [hrow_pmss] at hfar
            exact hpath0.mss_path four hntw hfar
          path_floor := fun _ hntw => by
            rw [hrow_pmss]; rw [state] at hntw
            exact hpath0.path_floor four hntw }
    · -- 4. `RowSackCong (runsLaw laws) row after`
      exact TcpLayerTopRowSack.RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
        (fun _ => by
          rw [show after.agreed = inc.agreed from rfl, hafter_ent_assoc,
            TcpLayerTopRowSack.sackedBlocks_append _ _ tail
              (fun e he t => (htail_quiet e he).2.1 t)
              (fun e he x m heq => by
                have hq := (htail_quiet e he).1
                subst heq
                simp [Entry.event?] at hq),
            TcpLayerTopRowSack.sackedBlocks_timeout])
  refine ⟨rowOut, afterRange, TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff slot branch run,
    containsAfter, ?_, ?_, atClock, own, ?_, timedOut, ?_⟩
  · rw [installedEq]; exact TcpLayerTopFrameHost.slot_at step
  · simpa only [installedEq] using framed.1
  · rw [installedEq]; exact TcpLayerTopTimersTickRelOut.tickFrame_of_slotUpdate update rfl rfl
  · rw [installedEq]
    exact ⟨records, postReads, ⟨postRows, hRecInstalled⟩, postNotBefore, postDue, otherRecords⟩

end RowTickOfferAndPreparePlus

#print axioms tick_row_out_backoff_plus

end TcpLayerTopRowsInvPlusPrepare
