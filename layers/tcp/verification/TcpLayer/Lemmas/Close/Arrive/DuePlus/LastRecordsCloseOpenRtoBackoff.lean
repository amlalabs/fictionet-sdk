import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.CongFloor
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Iw.Rto
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1.Tick
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.PathRetry.Cancel

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {M Bf Rn Rw Ow : Type}

theorem runPre_of_slotInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize} {row : conn.Conn Bf Rn}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hft : HasFourTuple row.state) :
    TcpLayerTopTimersTickReturnRun.RunPre row := by
  have hfr := hinv.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := hinv.idle_deadlines_exact
  exact
    { iss := fun _ => a2
      una := Nat.le_trans a3 a4
      diff := (span_of_room a6)
      mss := a26.1
      cfg := hinv.rtt_min_floor.2
      valid := a17
      bounded := a18
      rto_lo := a19
      rto_hi := a20
      idle_exact := ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩ }

private theorem rto_backoff_extra_fields
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row rowI r2 row1 : conn.Conn Bf Rn} {a' : Bool} {at' pt' wt' : U64}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := clk } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI clk)
    (hstep : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst rowI clk = ok r2)
    (hrow1 : row1 = { r2 with
      incarnation.ack_owed := a',
      incarnation.timers := { r2.timers with ack := at', persist := pt', wake := wt' } }) :
    row1.send_cold.path_mss = row.send_cold.path_mss ∧
      row1.retrans.probe_seen = row.retrans.probe_seen ∧
      row1.incarnation.last_send = row.incarnation.last_send ∧
      r2.timers.ack = row.timers.ack ∧
      r2.ack_owed = row.ack_owed ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.send_cold.largest_flight_segment = row.send_cold.largest_flight_segment ∧
      row1.retrans.probe_at = row.retrans.probe_at ∧
      row1.send_cold.first_syn_ack = row.send_cold.first_syn_ack := by
  have ⟨_, hwk, _, _, hlt, noR2, _⟩ := hbr
  have hcl := hinv.slot_wf.closed
  have hli := hinv.slot_wf.listener
  have hfr := hinv.slot_wf.connected
  have hft : HasFourTuple row.state := by
    have hwf : row.timers.wake ≠ seq.FAR := fun he => by
      have hlt_far := hwk.2
      rw [he] at hlt_far
      exact Nat.lt_irrefl _ hlt_far
    cases hs : row.state with
    | Closed => exact absurd (hcl hs).2.1 hwf
    | Listen => exact absurd (hli hs).1 hwf
    | _ => trivial
  obtain ⟨_, _, _, _, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hI_eqs : rowI.send_cold = row.send_cold ∧
      rowI.incarnation.last_send = row.incarnation.last_send := by
    rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
    · exact ⟨rfl, rfl⟩
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl⟩
  have hltI : rowI.send.una.val < rowI.send.max.val := by rw [keptIdleFields.send]; exact hlt
  have flight : rowI.send.max ≠ rowI.send.una := fun same => by
    rw [same] at hltI; exact Nat.lt_irrefl _ hltI
  obtain ⟨idleAckOwed, idleAckTimer⟩ : rowI.ack_owed = row.ack_owed ∧ rowI.timers.ack = row.timers.ack :=
    keptIdleFields.delayed_ack.kept_of (fun h => (Nat.ne_of_lt hlt) (congrArg UScalar.val h.2.symm))
  have noR2AfterIdle : ¬ RtoR2Hit rowI clk := fun reached =>
    noR2 ((rtoR2Hit_idleKept hk).mp reached)
  obtain ⟨rtoRow, rtoRun, _, backoff⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI clk (Nat.le_of_lt hltI) (by rw [keptIdleFields.send]; exact (span_of_room a6))
    (by rw [keptIdleFields.congestion]; exact a26.1) (by rw [keptIdleFields.rtt_config]; exact hinv.rtt_min_floor.2)
    (by rw [keptIdleFields.rtt_config]; exact a17) (by rw [keptIdleFields.rtt]; exact a18)
    (by rw [keptIdleFields.rtt]; exact a19) (by rw [keptIdleFields.rtt]; exact a20)
  have rtoEq : r2 = rtoRow := ok_inj (hstep.symm.trans rtoRun)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterRto, _⟩ :=
    ((backoff noR2AfterIdle).resolve_left (fun waiting => flight waiting.1)).2
  dsimp only at afterRto
  rw [hrow1, rtoEq]
  by_cases advice : RtoR1Due rowI clk <;>
    unfold RtoR1Due at advice <;>
    dsimp only at advice <;>
    simp only [advice, ↓reduceIte] at afterRto <;>
    rw [afterRto] <;>
    exact ⟨congrArg (·.path_mss) hI_eqs.1, congrArg (·.probe_seen) keptIdleFields.retrans, hI_eqs.2,
      idleAckTimer, idleAckOwed,
      congrArg (·.first_handoff) keptIdleFields.retrans,
      congrArg (·.largest_flight_segment) hI_eqs.1, congrArg (·.probe_at) keptIdleFields.retrans,
      congrArg (·.first_syn_ack) hI_eqs.1⟩

/-- **`RowRecords` across an ordinary RTO backoff on any `IsCloseOrOpenState` row.**
Covers both open-window timeout and zero-window-probe timeout with no `recovery ≠ .Fast` guard. -/
theorem rowRecords_close_open_rto_backoff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    (hco : IsCloseOrOpenState row.state)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate)
    (shape : ShapeOk (entries inc.log)) :
    let es := rtoEntries inc row row1.congestion clk
    RowRecords (runsLaw laws) row1 (Inc.appendOwn inc (es.map Ev.entry)) := by
  dsimp only at containsAfter ⊢
  set es := rtoEntries inc row row1.congestion clk
  set afterInc := Inc.appendOwn inc (es.map Ev.entry)
  have hft : HasFourTuple row.state := hco.four
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  obtain ⟨backoffValues, backoffRun⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have hk := backoffRun.idle.kept
  have hstep := backoffRun.retransmit_run
  have hack_s := backoffRun.ack_settled
  have hrow1 := backoffRun.result_row
  have hkarn_false := backoffRun.effects.karn_off
  have hdeadline := backoffRun.effects.retry_deadline
  have huna_since := backoffRun.effects.stall_origins
  have hnext_rto := backoffRun.effects.next_send
  have hecn := backoffRun.effects.ecn
  have hcong := backoffRun.effects.congestion
  have hloss := backoffRun.effects.loss_window
  have fields := backoffRun.effects.host
  have keptParts := backoffRun.effects.preserved
  have hlossWin := hloss
  obtain ⟨hpath_mss, hprobe_seen, hlast_send, hr2_ack, hr2_owed, hfirst_handoff, hlfs, hprobe_at, hfsa⟩ :=
    rto_backoff_extra_fields hinv hbr hk hstep hrow1
  have hstate : row1.state = row.state := keptParts .state (by decide)
  have hiss : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
  have huna : row1.send.una = row.send.una := keptParts .sendUna (by decide)
  have hsmax : row1.send.max = row.send.max := keptParts .sendMax (by decide)
  have houtstanding : row.send.una.val < row.send.max.val := hbr.outstanding
  have hsent : row.send.iss.val < row.send.max.val :=
    Nat.lt_of_le_of_lt (hpre.iss hft) houtstanding
  have hnow_le : row.now.val ≤ row1.now.val := by
    rw [fields.clock_eq]; exact hinv.row_now_le
  have hentries : entries afterInc.log = entries inc.log ++ es := by
    rw [appendOwn_entries, entries_map_entry]
  have hagreed : afterInc.agreed = inc.agreed := appendOwn_agreed _ _
  have hlogEq : afterInc.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries afterInc.log) = _
    rw [hentries]
    unfold es rtoEntries
    rw [proj_backoff]
    rfl
  -- 1. `RowRecovery row1 afterInc`
  have hRec1 : RowRecovery row1 afterInc := by
    have heo : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat row.send.una.val) := by
      rw [TcpLayerTopTimersTickRow.earliestOutstanding_of_row matched hft (hpre.iss hft)
        hpre.una hpre.diff, ite_eq_left houtstanding]
    have hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val :=
      (matched.snd_sync hft hsent).2.2.1
    have hrec_max : row1.congestion.recover.val + 1 = row.send.max.val := by
      have h0 := hcong.2.2.1
      omega
    have hcnt : row1.retrans.retransmissions.val =
        min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
          (UInt32.ofNat row.send.una.val)) U8.max := by
      rw [fields.counted_expiry]; exact retry.1
    let esRest : List (Entry Msg) := backoffRest clk.val (rtoCong inc row row1.congestion)
      (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) (rtoR1Hit row clk) (rtoR1Report row clk)
    have hlog_cons : entries afterInc.log = entries inc.log ++ .timerExpired clk.val :: esRest := by
      rw [hentries]
      exact congrArg (entries inc.log ++ ·) (rtoBackoffEntries_eq _ _ _ _ _)
    have hquiet : ∀ e ∈ esRest, TcpLayerTopRowRecovery.Quiet e :=
      fun _ he => quiet_of_restKind (restKind_of_mem he)
    have hlastText : TcpLayerTopRowRecovery.lastTextSendAt (entries afterInc.log) =
        TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) :=
      lastTextSendAt_of_txs_eq (by change txs afterInc.proto = txs inc.proto; rw [hlogEq, txs_cw])
    exact rowRecovery_backoff_not_synSent
      (iwCount := fun o => TcpLayerTopRowIwRto.iwCount_of_rto o matched shape hinv.send_max_le_buf
        houtstanding hpre.diff hcong (fun _ => hft) hstate hiss huna hsmax
        (keptParts .sendFin (by decide)) (congrArg (·.len) (keptParts .sendBuffer (by decide)))
        fields.iw_eq (Nat.le_of_eq (congrArg UScalar.val fields.iw_sent_eq).symm) hagreed hlog_cons
        hquiet)
      (ltCredit := fun _ => TcpLayerTopRowIwCount.LtCredit.of_zero (fields.limited_zero (old.1.fast_gate hft).2.2.1))
      old.1 fields (by rw [hstate]; exact hco.ne_synSent)
      (fun _ => hft) heo hnxt hiss huna hsmax hpre.diff hrec_max
      huna_since.2 hcnt hagreed hlog_cons hquiet houtstanding
      (by rw [hnext_rto, huna]; split_ifs with hui <;> simp [hui])
      (fun oldEst _ => containsAfter (oldEst hft))
      (fun oldLs => TcpLayerTopRowRecovery.lastSendLe_of_same oldLs (fun _ => hft)
        hlast_send hlastText)
      (fun o => TcpLayerTopRowRecovery.DeferredOriginRowInv.of_flight
        (by rw [huna, hsmax]; exact houtstanding)
        (by rw [hfirst_handoff]; exact o.flight_no_handoff houtstanding)
        (by
          rw [hagreed, hlog_cons, show entries inc.log ++ .timerExpired clk.val :: esRest =
            (entries inc.log ++ [.timerExpired clk.val]) ++ esRest by simp]
          exact TcpLayerTopRowRecovery.syn_prefix_sync_append_quiet inc.agreed _ _ hquiet
            (TcpLayerTopRowRecovery.syn_prefix_sync_snoc_timer inc.agreed _ clk.val o.syn_prefix_sync)))
      (fun u => u.of_armed hft (Or.inl houtstanding)
        (fun h0 => by have hlt := hbr.retransmit_due.2; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
        huna_since.2)
      (fun fc => TcpLayerTopRowRecovery.flightCover_of fc (fun _ => hft) hiss
        (Nat.le_of_eq (by rw [huna])) (Nat.le_of_eq (by rw [hsmax])) (fun p hp => by
          rw [show row1.send.fin = row.send.fin from keptParts .sendFin (by decide)]; exact hp)
        (Nat.le_of_eq (by rw [hlfs])) hagreed ⟨es, hentries⟩)
      (fun r => TcpLayerTopTimersTickRecordInputs.resentSync_backoff matched r (fun _ => hft) hft
        (hpre.iss hft) houtstanding heo hiss huna hsmax hloss.1 hcong.2.2.2.1 hagreed hlog_cons
        hquiet)
      (fun o => TcpLayerTopRowRecovery.FastGate.of_timeout o (fun _ => hft) (by rw [hstate])
        (by rw [show row1.agreed = row.agreed from keptParts .agreed (by decide)])
        (keptParts .repair (by decide)) (by rw [hsmax]; exact hrec_max)
        (fun hl => TcpLayerTopRowRecovery.LimitedOk.of_zero (fields.limited_zero hl))
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong))
        (TcpLayerTopRowRecovery.R1Row.tick_rto hinv matched old.1 hbr hrun retry)
  -- 2. `RowReads row1 afterInc`
  have hReads1 : RowReads row1 afterInc := by
    have hag : row1.agreed = row.agreed := keptParts .agreed (by decide)
    have hecn_eq : row1.agreed.ecn = row.agreed.ecn := congrArg (·.ecn) hag
    have hfin_eq : row1.recv.fin = row.recv.fin := keptParts .recvFin (by decide)
    -- The row stays in its synchronized state: only the clauses those states leave to prove.
    refine TcpLayerTopRowReads.RowReads.of_states TcpLayerTopRowReads.syncedStates (by
      rw [hstate]
      exact TcpLayerTopRowReads.mem_syncedStates hco.ne_closed hco.ne_timeWait hco.ne_listen
        hco.ne_synReceived hco.ne_synSent) ?_
    states_rest
    case first_syn_ack =>
      -- the RTO keeps the state, the send sequence and `first_syn_ack`, and logs at most a
      -- congestion reduction: no arrival and no segment of ours
      have hlog : ∀ o ∈ TcpLayerTopRowReads.RObs.protoGroups, o.Kept inc afterInc := by
        have hp := hlogEq
        cases cw : (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto)
        · rw [cw] at hp
          exact TcpLayerTopRowReads.RObs.kept_of_proto hagreed hp
        · rw [cw] at hp
          exact TcpLayerTopRowReads.RObs.kept_of_quietEv hagreed hp
            (TcpLayerTopTimersTickRtoRmiQuiet.quiet_cwndReduced _) (fun _ _ h => by cases h)
      obtain ⟨hsyns, -, -⟩ := hlog .syns (by decide)
      exact TcpLayerTopRowReads.firstSynAck_of_step old.2.1.first_syn_ack hstate huna hiss hsmax
        hfsa (by rw [hsyns])
    case closing_tw_early =>
      -- the RTO keeps the out-of-order runs
      have hearly : row1.early = row.early := keptParts .recvEarly (by decide)
      exact fun h => by
        rw [hearly]
        exact old.2.1.closing_tw_early (by rw [hstate] at h; exact h)
    case timer_resend_cursor =>
      exact fun _ t => TcpLayerTopTimersTickRtoOk.timer_resend_cursor_backoff hinv hbr hrun t
    case fin_past_iss =>
      exact TcpLayerTopRowReads.finPastIss_of_same old.2.1.fin_past_iss (fun f => hstate ▸ f)
        (keptParts .sendFin (by decide)) hiss hsmax
    case iss_guard =>
      -- the RTO clears the hold and puts the reduction marker at SND.MAX
      exact TcpLayerTopRowReads.issGuard_of_max hecn.2.1
        (Nat.le_of_eq (by rw [hecn.2.2.2, hsmax])) (by rw [huna, hsmax]; exact houtstanding)
    case fast_recover_lt_ru =>
      exact TcpLayerTopRowReads.fastRecoverLtRu_of_not_fast
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case fast_una_le =>
      exact TcpLayerTopRowReads.fastUnaLe_of_not_fast
        (TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong)
    case mss_pos =>
      -- the RTO keeps SMSS (`CongestionBackoff`)
      exact fun _ => by rw [hcong.1]; exact old.2.1.mss_pos hft
    case cwnd_le_largest =>
      have hfr0 := hinv.slot_wf.connected
      obtain ⟨_, _, _, _, _, fl0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cw0, _⟩ :=
        hfr0 hft
      exact fun _ => TcpLayerTopTimersTickRtoShape.CongestionBackoff.le_largest hcong
        (old.2.1.cwnd_le_largest hft).1 (old.2.1.cwnd_le_largest hft).2 cw0.1 (span_of_room fl0)
    case cwnd_floor =>
      -- the RTO keeps ssthresh and cwnd at least SMSS (`backoff_floor`), SND.UNA and the probe
      intro _
      obtain ⟨ss0, cw0, ord0⟩ := old.2.1.cwnd_floor hft
      have issUna0 := (hinv.slot_wf.connected hft).iss_le_una
      obtain ⟨s1, c1⟩ := TcpLayerTopCongFloor.backoff_floor hcong ss0 cw0
        (TcpLayerTopCongFloor.fast_una_lt_max old.1 old.2.1 hft
          (Nat.lt_of_le_of_lt issUna0 houtstanding))
      exact ⟨s1, fun _ => c1, by rw [hprobe_at, huna, hiss]; exact ord0⟩
    case ka_off_probes =>
      exact TcpLayerTopRowReads.kaOffProbes_of_same old.2.1.ka_off_probes hstate
        (keptParts .keepAliveMs (by decide)) (keptParts .probesUnanswered (by decide))
    case ecn_off_quiet =>
      exact TcpLayerTopRowReads.ecnOffQuiet_of_same old.2.1.ecn_off_quiet
        hstate hecn_eq hecn.1
    case ecn_may_mark =>
      exact TcpLayerTopRowReads.ecnMayMark_of_mono old.2.1.ecn_may_mark
        hstate hecn_eq (TcpLayerTopRowReads.ecnMayMarkReady_of_same hstate hiss hsmax)
        (fun hm => by rw [hlogEq, ecnMayMark_cw]; exact hm)
    case challenge_sync =>
        rw [hagreed, hentries]
        exact TcpLayerTopRowReads.challengeSync_of_append old.2.1.challenge_sync hstate
          hnow_le fields.challenge_eq
    case probe_sync =>
      exact TcpLayerTopRowReads.probeSync_of_same old.2.1.probe_sync hstate
        hprobe_seen (keptParts .probeAnswered (by decide))
        (by rw [hagreed, hlogEq, effProbeAny_cw])
    case fin_ack_owed =>
      exact finAckOwed_of_tick_ack old.2.1.fin_ack_owed hstate hfin_eq
        hr2_ack hr2_owed hack_s (by rw [hrow1]) (by rw [hrow1])
    case syn_unseen =>
      exact TcpLayerTopRowReads.synUnseen_of_same old.2.1.syn_unseen hstate hiss huna
        hprobe_seen
    case synack_head =>
      exact fun four ntw => by
        unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
        rw [hagreed, hlogEq]
        exact synAckHeadLog_cw _ _ _ _ (old.2.1.synack_head (hstate ▸ four) (hstate ▸ ntw))
    case shift_off =>
      exact TcpLayerTopRowReads.shiftOff_of_agreed old.2.1.shift_off hstate hag
    case closing_no_text =>
      exact TcpLayerTopRowReads.closingNoText_of_same old.2.1.closing_no_text
        hstate huna hiss (congrArg (·.len) (keptParts .sendBuffer (by decide)))
    case synack_ack =>
      exact TcpLayerTopRowReads.synAckAck_of_step old.2.1.synack_ack hstate
        (fun h => by rw [hagreed, hlogEq] at h; exact synAck_mem_cw h) hsmax hiss
        (TcpLayerTopRowReads.tickAck_mono hr2_owed hack_s (by rw [hrow1])) huna hfsa
        (fun received => absurd received hco.ne_synReceived)
    case rto_armed =>
      exact TcpLayerTopRowReads.rtoArmed_of_deadline_val (by rw [fields.clock_eq]; exact hdeadline)
    case fw1_syn_cong =>
      exact fun hfw hu => by
        have hu0 : row.send.una = row.send.iss := by rw [← huna, ← hiss]; exact hu
        obtain ⟨h0, -⟩ := old.2.1.fw1_syn_cong (by rw [← hstate]; exact hfw) hu0
        have hle := TcpLayerTopTimersTickRtoShape.CongestionBackoff.cwnd_le_mss hcong hu0
        exact ⟨⟨hcong.1.trans (h0.mss_eq.trans (congrArg (·.send_mss) hag).symm),
          TcpLayerTopTimersTickRtoShape.CongestionBackoff.not_fast hcong,
          (hlossWin.2.2 h0.not_fast).2.trans h0.prev_loss_zero,
          Nat.le_trans hle (TcpLayerTopRowReads.le_initialWindow _)⟩, fun _ => hle⟩
    case recv_fin_state =>
      exact TcpLayerTopRowReads.recvFinState_of_same old.2.1.recv_fin_state hstate
        hfin_eq
  -- 3. `RowPathCong row1 afterInc`
  have hPath1 : RowPathCong row1 afterInc :=
    old.2.2.1.of_same (RowPathCong.same_state hstate)
      (congrArg (·.network) (keptParts .ends (by decide)))
      hpath_mss hcong.1 (congrArg (·.stamps) (keptParts .agreed (by decide)))
      (fun cfg => by rw [hlogEq, pathLimit_cw])
  -- 4. `RowSackCong (runsLaw laws) row1 afterInc`
  have hSack1 : RowSackCong (runsLaw laws) row1 afterInc :=
    RowSackCong.of_empty (by rw [fields.sacked_eq]; rfl)
      (fun _ => by
        rw [hagreed, hentries]
        exact TcpLayerTopTimersTickRtoRmiLog.sackedBlocks_rtoBackoff _ _ _ _ _ _ _)
      (by
        rcases fields.resend_none with hno | ⟨-, hnone⟩
        · exact TcpLayerTopRowSack.FirstOwed.of_not_first (by rw [hno]; intro h; cases h)
        · refine TcpLayerTopRowSack.FirstOwed.of_go_back (by rw [hnone]; intro h; cases h) (Nat.le_of_eq ?_)
          rw [hnext_rto, huna]
          split <;> (rename_i hc; first | rfl | rw [hc]))
  exact ⟨hRec1, hReads1, hPath1, hSack1⟩

/-- **The path retry across an ordinary RTO backoff**: `retransmit_timeout`
cancels the retry and keeps SND.UNA, SND.MAX, the sent FIN and the MSS; the
log grows by the backoff entries, none a segment of ours. -/
theorem retry_close_open_rto_backoff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (hco : IsCloseOrOpenState row.state)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (oldRetry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc])) :
    let es := rtoEntries inc row row1.congestion clk
    TcpLayerPathRetry.RowRetry (runsLaw laws) row1 (init ++ [Inc.appendOwn inc (es.map Ev.entry)]) := by
  intro es
  obtain ⟨_, backoffRun⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have kept := backoffRun.effects.preserved
  have hrow1 := backoffRun.result_row
  have logEq : (Inc.appendOwn inc (es.map Ev.entry)).proto =
      cwOpt (!rtoProbe row && ectEver inc.proto) clk.val inc.proto := by
    change proj (entries (Inc.appendOwn inc (es.map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
    rfl
  refine TcpLayerPathRetry.RowRetry.cancelled (es := es) oldRetry
    (by rw [hrow1]; exact backoffRun.effects.flight)
    (by rw [hrow1]; exact kept .sendUna (by decide)) (by rw [hrow1]; exact kept .sendMax (by decide))
    (by rw [hrow1]; exact kept .sendFin (by decide)) (fun _ => hco.four) rfl
    (by rw [appendOwn_entries, entries_map_entry]) ?_ ?_ ?_
  · intro _ pos low high
    have una : row1.send.una = row.send.una := by rw [hrow1]; exact kept .sendUna (by decide)
    have max : row1.send.max = row.send.max := by rw [hrow1]; exact kept .sendMax (by decide)
    have before := (oldRetry hco.four inc (by simp)).history.outstanding pos
      (by rwa [una] at low) (by rwa [max] at high)
    change TcpProtoSpec.outstanding (sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed
      (Inc.appendOwn inc (es.map Ev.entry)).proto) _ = true
    rw [logEq, sndState_cw]
    exact before
  · intro e found z m same
    change e ∈ rtoEntries inc row row1.congestion clk at found
    rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases same
  · intro e found t' n same
    change e ∈ rtoEntries inc row row1.congestion clk at found
    rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases same

/-- **`LastRecords` across an ordinary RTO backoff on any `IsCloseOrOpenState` row.** -/
theorem lastRecords_close_open_rto_backoff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hinv : SlotInv laws config key cs l clk ro ao slot row)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId slot row) row inc)
    (old : RowRecords (runsLaw laws) row inc)
    {offer : Nat → List (Option Bool)} {handedOff : Bool}
    (record : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig offer handedOff)
    (hco : IsCloseOrOpenState row.state)
    (hst1 : row1.state = row.state)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (retry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row clk)
    (containsAfter :
      let es := rtoEntries inc row row1.congestion clk
      let after := Inc.appendOwn inc (es.map Ev.entry)
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row1.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto after.agreed (entries after.log)).estimate)
    (shape : ShapeOk (entries inc.log))
    (oldRetry : TcpLayerPathRetry.RowRetry (runsLaw laws) row (init ++ [inc])) :
    let es := rtoEntries inc row row1.congestion clk
    LastRecords (runsLaw laws) row1 (init ++ [Inc.appendOwn inc (es.map Ev.entry)]) :=
  LastRecords.snoc
    (rowRecords_close_open_rto_backoff hinv matched old hco hbr hrun retry containsAfter shape)
    (fun _ waiting => by
      have flight := TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max_of_wf
        record hinv.slot_wf hinv.toRowClauses matched (hst1 ▸ waiting)
      exact (Nat.ne_of_lt hbr.outstanding (congrArg UScalar.val flight.1)).elim)
    (retry_close_open_rto_backoff hinv hco hbr hrun oldRetry)

section UnifiedDueTick

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- Deferred-RTO `RowsInvPlus` receipt for the two branches that enter `retransmit_timeout`
with `SND.UNA = SND.MAX` (`unheld` and `heldExpiry`); the `heldFuture` branch is discharged
directly inside `close_open_due_tick_plus` via `TcpLayerTopTimersTickHeldFuture`. -/
structure TickDeferredPlusReceipt (laws : TcpStorageLaws mem) (config : memory.Config)
    (key : Std.Array U8 32#usize) : Prop where
  unheld : SelectedTickPlusReceipt laws config key TickDeferredDue
  heldExpiry : SelectedTickPlusReceipt laws config key
    (fun row now => TickHeldDeferred row now ∧ DeferredDeadlineDue row now)

end UnifiedDueTick

section ClosingDuePlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem phase3_public_take_general_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l)
    (dueBefore : DueInv mem laws s cs l)
    (target : TargetsRow mem s b i row hasFin)
    (phase3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true))
    (unicast : DestinationUnicast b) :
    ∃ net bytes sy ce rows,
      let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
      TcpTopRel mem laws config key start l h ∧
      RowsInvPlus mem laws config key start cs l ∧
      NotBeforeInv mem laws start cs l ∧
      DueInv mem laws start cs l ∧
      (∃ proto dg src dst decoded,
        b = .Upward (.Transport proto dg) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
        network_of src dst = ok (some net) ∧
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
        syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some i) ∧ SlotSome mem start i row ∧ ce_of net dg = ok ce) ∧
      TargetsRow mem start b i row hasFin ∧
      ∀ r after, Tcp.take_general mem start net bytes sy ce now = ok (r, after) →
        (tcpTakes mem).arrive s now b = ok (.Done, after) := by
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
    decode, syns, keep, find, slot, fin⟩ := target
  let ce := dgCeBit dg
  have readCe : ce_of net dg = ok ce := ce_of_eq_dgCeBit addresses network
  obtain ⟨rows, same, raw⟩ :=
    take_with_ce_phase3_to_general_received mem laws s net bytes sy ce now decode find slot fin phase3
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have hobs : TcpObsEq mem start s := ⟨rfl, same.1, same.2⟩
  obtain ⟨startRel, startRows, startNb, startDue⟩ :=
    TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq_with_records hobs rel reads rowsPlus.1
      notBefore dueBefore
  have startRec : RecordsInv laws start cs :=
    recordsInv_of_rows rowsPlus.2 same.1 same.2
  have found : Tcp.find_for mem start net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    find_for_congr_ok mem same net _ _ find
  have startSlot : SlotSome mem start i row := by
    obtain ⟨count, counted, inside, readRow⟩ := slot
    exact ⟨count, same.1.trans counted, inside, (same.2 i).trans readRow⟩
  refine ⟨net, bytes, sy, ce, rows, startRel, ⟨startRows, startRec⟩, startNb, startDue,
    ⟨proto, dg, src, dst, decoded, input, addresses, network, datagram, decode, syns,
      keep, found, startSlot, readCe⟩,
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, input, addresses, network, datagram,
      decode, syns, keep, found, startSlot, fin⟩, ?_⟩
  intro r after run
  have rerun : Tcp.take_general mem { s with clock := effNow s now, rows := rows } net bytes sy ce
      (effNow s now) = Tcp.take_general mem start net bytes sy ce now := by
    exact (TcpLayerTakeGeneral.take_general_step mem start net bytes sy ce now).symm
  rw [input]
  exact takes_arrive_of_take_with_ce mem s after now proto dg addresses network datagram syns readCe
    (raw.trans (rerun.trans run)) (unicast _ _ _ _ _ input addresses network)

end ClosingDuePlus

#print axioms rowRecords_close_open_rto_backoff
#print axioms lastRecords_close_open_rto_backoff
end TcpLayerTopCloseArriveDuePlus
