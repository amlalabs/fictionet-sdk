import FictionetLayerTcp
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Close.NoWireCloseEntries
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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.DuePlus.LastRecordsCloseOpenRtoBackoff
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.TickRowOutHeldFutureWithLast
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransSyncBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.SlotInvBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.TickRowOutBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Arrive.ReturnsToListen
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerTopTimersTickHeldFuture (tick_row_out_held_future_with_last)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section UnifiedDueTick

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- **Unified 7-branch due-tick producer over `RowsInvPlus` and `TcpTopInvPlus`.**
Dispatches every reachable branch of `Tcp.tick_row_for_take` on a clock-stepped host `s0`
holding any `IsCloseOrOpenState` row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`,
`Closing`, `LastAck`) with a due wake timer at `eff = s0.clock`:
1. idle / user-timeout close (`closed = true`),
2. outstanding R2 abort (`closed = true`),
3. ordinary RTO backoff (open-window or zero-window probe, `closed = false`),
4. legacy ECN timer-hold release with `first_handoff = .None` (`closed = false`),
5. held-deferred future ECN release (`TcpLayerTopTimersTickHeldFuture`, `closed = false`),
6. deferred-RTO expiry (`unheld` or `heldExpiry`, via `TickDeferredPlusReceipt`),
7. calm tick (`closed = false`). -/
theorem close_open_due_tick_plus {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s0 cs l)
    (hDue : DueInv deviceMtu mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hco : IsCloseOrOpenState row.state)
    (wake : TcpEffect.tickWakeDue row eff = true)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey cs slot row eff)
    (hdeferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key cookieKey deviceMtu) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row eff closed after ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ events) ∧
      DueInv deviceMtu mem laws after cs' (l ++ events) ∧
      (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hwake : row.timers.wake.val ≤ s0.clock.val ∧ row.timers.wake.val < seq.FAR.val :=
    (TcpEffect.tickWakeDue_iff.mp wake).resolve_right (fun far =>
      Nat.lt_irrefl _ (far.1 ▸ hRel.clock_inv.clock_lt_far))
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl hwake
  have hinv := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := hco.four
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := hco.not_twDue
  have hlive : row.state ≠ .Closed := hco.ne_closed
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := TcpLayerTopTimersTickReturnRun.runPre_of_slotInv hinv hft
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have mkPlus (s' : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) (cs' : Nat → List (Inc Msg))
      (kept : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
      (reads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey))
      (rowsPlus' : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ es))
      (nb' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es))
      (due' : DueInv deviceMtu mem laws s' cs' (l ++ es)) :
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h :=
    ⟨kept.kept, kept.clock_inv, kept.host_queue,
      ⟨cs', reads', rowsPlus', nb', due'⟩, kept.only_logged, kept.opened⟩
  have stateOrOf (cur : conn.Conn Bf Rn)
      (hs : cur.state = row.state ∨ cur.state = .Closed ∨
        (row.state = .SynReceived ∧ cur.state = .Listen)) :
      cur.state = row.state ∨ cur.state = .Closed := by
    rcases hs with h0 | h0 | ⟨hsr, _⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · exact absurd hsr hco.ne_synReceived
  by_cases closes : TcpEffect.isFinWait2Due row s0.clock = true ∨
      TcpLayerTopTimersTickRow.IdleCloseDue row s0.clock
  · have trigger : TcpLayerTopTimersTickCloseIdle.TickCloseAt cs slot row s0.clock := by
      by_cases orphan : TcpEffect.isFinWait2Due row s0.clock = true
      · exact Or.inr (Or.inl ⟨orphan, fun inc last =>
          (hRec.records slot row hslot).orphan_deadline inc last (TcpEffect.isFinWait2Due_iff.mp orphan).1
            (TcpEffect.isFinWait2Due_state orphan)⟩)
      · exact Or.inr (Or.inr ⟨hwake, hnotTw, orphan, closes.resolve_left orphan,
          hinputs.2.2.2.2 hft⟩)
    obtain ⟨hcl_true, out, events, kept, atNow, own, cs', reads', rows', nb', due', off, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot trigger htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    have hrec' : RecordsInv deviceMtu laws after cs' :=
      recordsInv_out_gone hRec hslot out
        (fun r hr => by rw [slot_row_eq hr currentSlot, hstClosed]; exact id) off
    exact ⟨closed, after, cur, events, cs', htick, out, frame, currentSlot, closedIff,
      stateOrOf cur stateOf, mkPlus after events cs' kept reads' ⟨rows', hrec'⟩ nb' due',
      reads', ⟨rows', hrec'⟩, nb', due', off.off, own_of_timerMade own, atNow, onTime'⟩
  · have noOrphan : TcpEffect.isFinWait2Due row s0.clock ≠ true := fun orphan => closes (Or.inl orphan)
    have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      TcpLayerTopTimersTickCalmIdle.IdleNoClose.of_not_due (fun idle => closes (Or.inr idle))
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases houtstanding : row.send.una.val < row.send.max.val
      · by_cases hr2 : RtoR2Hit row s0.clock
        · -- Branch 2: outstanding R2 abort (`closed = true`).
          have hnsr : ¬ (row.state = .SynReceived ∧
              TcpLayerReturnsToListen.returnsToListen row = true) :=
            fun hsr => hco.ne_synReceived hsr.1
          obtain ⟨out, events, kept, atNow, own, cs', reads', rows', nb', due', off, onTime'⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
              hR hRows hNB hDue hRel rfl hslot hwake ⟨hnoIdle.1, hnoIdle.2.1⟩ hret houtstanding hr2
              (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
          obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped hwake ⟨hnoIdle.1, hnoIdle.2.1⟩
              hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
          have hcl_true : closed = true := by
            rw [hdirect.1, hrow1Cl]; rfl
          have hstCl : cur.state = .Closed := closedIff.mp hcl_true
          have hrec' : RecordsInv deviceMtu laws after cs' :=
            recordsInv_out_gone hRec hslot out
              (fun r hr => by rw [slot_row_eq hr currentSlot, hstCl]; exact id) off
          exact ⟨closed, after, cur, events, cs', htick, out, frame, currentSlot, closedIff,
            stateOrOf cur stateOf, mkPlus after events cs' kept reads' ⟨rows', hrec'⟩ nb' due',
            reads', ⟨rows', hrec'⟩, nb', due', off.off, own_of_timerMade own, atNow, onTime'⟩
        · -- Branch 3: ordinary RTO backoff (`closed = false`).
          have hbranch : TickRtoBackoff row s0.clock :=
            { time_wait_not_due := hnotTw, wake_due := hwake, idle_kept := hnoIdle,
              retransmit_due := hret, outstanding := houtstanding, r2_not_hit := hr2, orphan_not_due := noOrphan }
          obtain ⟨inc, hlast, matched, _⟩ :=
            TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
          obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
          have hrange : TimerResentRange row inc := (hinputs.1 hbranch init inc hcs_last).1
          have hretry : BackoffRetry (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc row s0.clock :=
            (hinputs.1 hbranch init inc hcs_last).2
          let nm := slotRecordId slot row
          let es := rtoEntries inc row row1.congestion s0.clock
          let evs := es.map (closeEv nm inc.pair)
          let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
          let afterInc := Inc.appendOwn inc (es.map Ev.entry)
          let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
          let installed : Tcp M Bf Rn Rw Ow :=
            raiseFlags row1 { s0 with rows := back (some row1) }
          obtain ⟨_, backoffRun⟩ :=
            tick_rto_shape
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              hinv rfl hbranch hrun0
          have congestion := backoffRun.effects.congestion
          have fields := backoffRun.effects.host
          have keptParts := backoffRun.effects.preserved
          have hstate : row1.state = row.state := keptParts .state (by decide)
          have hnamed : nm ∈ names (toHostLog l) := matched.in_names
          have hmember : inc ∈ cs nm := by rw [hcs_last]; simp
          have hvalid := (hR.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
          have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
            exact sampleRule
          have holdTimes := hRel.clock_inv.host_time_le
          have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnamed)
            (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
            inc hmember
          have hresent := resent_by_timer_of_range matched hft (hpre.iss hft) houtstanding
            hpre.diff hrange
          have episodeSpan : established inc.agreed inc.proto = true →
              row.congestion.recovery = .Fast →
              row.send.max.val + max row.send_cold.loss_flight.val 1 -
                (row.congestion.recover.val + 1) < 2147483648 := by
            intro opened fast
            exact TcpLayerTopDataCong.episode_span_of_saved_flight matched hft opened hpre.diff
              (saved_flight_from_log matched hvalid hft opened fast) fast
          have historyAfter : established inc.agreed inc.proto = true →
              rowAvoidanceHistory row1 afterInc := by
            intro opened
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := matched.cong_sync hft opened
            exact rowAvoidanceHistory_backoff row row1 inc s0.clock.val
              (rtoCong inc row row1.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto)
              (rtoR1Hit row s0.clock) (rtoR1Report row s0.clock)
              prior.2.1 (keptParts .sendUna (by decide)) (keptParts .sendMax (by decide))
              congestion.2.2.2.2.1
          obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
            row_matches_backoff hinv matched hbranch hrun0 hsamples hvalid htimed hresent hretry
              episodeSpan historyAfter (TcpLayerTopNoWireClose.no_wire_close_of_hostReads hR hRel.only_logged matched.in_names hmember)
          have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
              (toHostLog (l ++ evs)) records (tcpCookieTags cookieKey) :=
            host_reads_backoff hR hnamed hcs_last holdTimes matched.not_ended
              hRows.handOffs_complete validAfter
          have hactual : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock row1 := by
            simp only [TickRun, show (row.timers.wake.val ≤ s0.clock.val ∧
              row.timers.wake.val < seq.FAR.val) ∨ (s0.clock = seq.FAR ∧ row.incarnation.tw_at_far = true)
              from Or.inl hwake, ↓reduceIte]
            exact hrun_bumped
          have hliveResult : stateClosed row.state = false := by
            cases answer : stateClosed row.state
            · rfl
            · exact (hlive ((stateClosed_iff _).mp answer)).elim
          have hselectedTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (false, installed) := by
            rw [tick_row_for_take_spec mem s0 slot s0.clock row row1 back hmut hactual,
              show row1.incarnation.state = _ from hstate]
            simp only [Bool.false_eq_true, ↓reduceIte, hliveResult, installed]
          obtain ⟨hcl_eq, hinsta_eq⟩ := Prod.mk.inj (ok_inj (htick.symm.trans hselectedTick))
          subst hcl_eq; subst hinsta_eq
          obtain ⟨_, hframe, currentSlot, reportFlags, adviceFlags, step⟩ :=
            slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 hselectedTick
          have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
          have holdRec : RowRecords deviceMtu (runsLaw laws) row inc := (hRec.records slot row hslot).last inc hlast
          have goodSlot := slot_inv_backoff hinv hbranch
            (fun _ far => hbranch.retransmit_due.2.ne (congrArg UScalar.val (holdRec.1.una_since_far hft (.inl hbranch.outstanding) far)))
            hrun0 reportFlags adviceFlags step matchAfter
          have logEq : afterInc.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) s0.clock.val inc.proto := by
            change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion s0.clock).map Ev.entry)).log) = _
            rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
            rfl
          obtain ⟨_, _, _, pending, _⟩ := hRel.host_queue.pending_reports_match
          obtain ⟨pendingAfter, reportsAfter⟩ :=
            backoff_reports (inc := inc) (l := l) (nm := nm) fields (pending slot row hslot)
          have facts : ∀ e ∈ es,
              let x := closeEv nm inc.pair e
              let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
              tag.ev.isOpen = false ∧ tag.ev.time = some s0.clock.val ∧
              ∀ owed, owedStep owed x = some owed := by
            intro e found
            change e ∈ rtoEntries inc row row1.congestion s0.clock at found
            rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          have quiet : ∀ x ∈ evs,
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
              ∀ owed, owedStep owed x = some owed := by
            intro x found
            obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
            obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
            exact ⟨a, b, c, d, time, owed⟩
          have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s0.clock.val := by
            intro x found
            obtain ⟨entry, member, rfl⟩ :=
              (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
            obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
            exact ⟨openCall, time⟩
          have hlastRec1 : LastRecords deviceMtu (runsLaw laws) row1 (records (slotRecordId slot row1)) := by
            rw [recordId_of_generation fields.generation_eq]
            change LastRecords deviceMtu (runsLaw laws) row1
              (TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry) (slotRecordId slot row))
            rw [step.cs'_nm]
            exact lastRecords_close_open_rto_backoff hinv matched holdRec hvalid hco hstate hbranch hrun0
              hretry containsAfter (by obtain ⟨_, -, -, het0⟩ := hvalid; exact het0.1)
              (by have h := (hRec.records slot row hslot).retry; rw [step.cs_nm] at h; exact h)
          have framed : TcpTopRel mem laws config key cookieKey deviceMtu installed (l ++ evs) h ∧
              ∃ cs',
                HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
                  (toHostLog (l ++ evs)) cs' (tcpCookieTags cookieKey) ∧
                RowsInv mem laws config key cookieKey deviceMtu installed cs' (l ++ evs) ∧
                NotBeforeInv deviceMtu mem laws installed cs' (l ++ evs) ∧
                DueInv deviceMtu mem laws installed cs' (l ++ evs) ∧
                (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧ cs' = records := by
            refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
              (timer := TcpLayerTopTimersTickRtoRmiLog.backoff_timer hft)
              (quiet := fun e he => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; exact TcpLayerTopTimersTickCloseLog.closeEv_sizeQuiet _ _ _)
              (receiveQuiet := fun e he => by
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
                exact TcpLayerTopTimersTickCloseLog.closeEv_receiveQuiet _ _ _)
              (recordsFit := fun cs' => cs' = records)
              (stillReopen := fun _ => fields.reopen_eq)
              (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff)
              (way := TcpLayerTopTimersTickCloseLog.closeEvs_oneWay TcpLayerTopTimersTickRtoRmiLog.backoff_oneWay)
              (hdtw := fun _ _ _ _ le => ⟨fun _ => le.trans_lt (backoffRun.effects.later hRel.clock_inv.clock_lt_far),
                .of_ne (by
                rw [hstate]; intro htw
                exact (Nat.ne_of_lt hbranch.retransmit_due.2)
                  (congrArg UScalar.val (matched.tw_retransmit_clear htw)))⟩)
              hRel hslot update
              TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
              fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
              (Or.inl fields.reset_eq) hlive (Or.inl hstate)
              (fun _ bit => ⟨hlive, fields.deferred_of bit⟩)
              (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
              (TcpLayerTopTimersTickCloseLog.closeEvs_only_logged (by
                intro e found
                rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl))
              (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
              (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩))
              (fun x found => (quiet x found).2.2.2.2.1)
              (fun _ owed x found => (quiet x found).2.2.2.2.2 owed)
              reportsAfter pendingAfter hR hRows hNB hDue ?_
            intro _
            refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, ?_, goodSlot,
              (fun impossible _ => (hlive (hstate.symm.trans impossible)).elim),
              (fun _ => matchAfter), rfl⟩
            · exact ⟨_, _, step.cs_nm, step.cs'_nm, step.start_eq, step.pair_eq,
                  step.carried_eq, step.agreed_eq⟩
            · exact hRows.reopen_no_syn_data nm hnamed inc hmember
            · intro listening
              have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen
                afterInc.toConn listening
              change TcpProtoSpec.ended afterInc.proto = true at ended
              rw [logEq, ended_cw, matched.not_ended] at ended
              cases ended
            · rw [logEq, crossingSyns_cw, ourSyns_cw]
              exact hRows.all_syns_ws nm hnamed inc hmember
          obtain ⟨kept, chosen, reads', rows', nb', due', off, rfl⟩ := framed
          have hrec' : RecordsInv deviceMtu laws installed records :=
            recordsInv_of_slotUpdate hRec update hslot off (fun _ => hlastRec1)
              (ends := fun _ => .of_open fun closed => hlive (hstate.symm.trans closed))
          have atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s0.clock.val evs :=
            TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
          have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e :=
            fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
          have rowOut := tick_row_out_of_due hslot hmut (Or.inl hwake) hactual (Or.inl hstate)
            ⟨evs, kept, atNow, own⟩ hselectedTick
          have onTime' : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l evs s0.clock.val s0.clock.val :=
            (onTime_backoff_of_step hRel hR hRows kept reads' rows' step update.clock hlive hstate
              logEq atNow own
              (fun _ found t feedback same => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
                cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
          have closedIff : (false = true ↔ row1.state = .Closed) :=
            ⟨fun h => Bool.false_ne_true h |>.elim, fun hc => absurd (hstate.symm.trans hc) hlive⟩
          exact ⟨false, installed, row1, evs, records, hselectedTick, rowOut, hframe, currentSlot,
            closedIff, Or.inl hstate, mkPlus installed evs records kept reads' ⟨rows', hrec'⟩ nb' due',
            reads', ⟨rows', hrec'⟩, nb', due', off, own, atNow, onTime'⟩
      · by_cases held : row.ecn.timer_hold = true
        · have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease row s0.clock :=
            { time_wait_not_due := hnotTw, wake_due := hwake, idle_kept := hnoIdle,
              retransmit_due := hret, no_outstanding := houtstanding, timer_held := held, orphan_not_due := noOrphan }
          cases marker : row.retrans.first_handoff with
          | None =>
            -- Branch 4: legacy ECN timer-hold release with `first_handoff = .None` (`closed = false`).
            obtain ⟨out, es, kept, atNow, own, onTime', frame, cs', reads', rows', nb', due',
              off, hgen1, currentSlot, pre, inc, hcs_last, hlastLog⟩ :=
              TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_last
                hRel hR hRows hNB hDue rfl hslot hmut release marker
                (hinputs.2.2.1 release marker) (hinputs.2.2.2.1 release marker).1
                (hinputs.2.2.2.1 release marker).2 hrun_bumped htick
            obtain ⟨_, _, _, _, _, _, cur, curSlot', closedIff, stateOf⟩ := id out
            have hcurEq : cur = row1 := slot_row_eq curSlot' currentSlot
            subst cur
            have hlast : (cs (slotRecordId slot row)).getLast? = some inc := by simp [hcs_last]
            have hcs'_eq : cs' (slotRecordId slot row) =
                pre ++ [extendLast inc (.entry (.timerExpired s0.clock.val))] :=
              hlastLog.elim (fun htw => absurd htw.1 hco.ne_timeWait) (fun hntw => hntw.2)
            obtain ⟨_, rowI, r2, a', at', pt', wt', hk, hr2_call, hack_s, _, _, hrow1_eq⟩ :=
              TcpLayerTopTimersTickEcnShape.tick_ecn_shape
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                hinv rfl release marker hrun0
            obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              { rowI with
                incarnation.timers := { rowI.timers with retransmit := seq.FAR },
                incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
            have hr2_eq : r2 = { rowI with
                incarnation.cold_mask := mask,
                incarnation.timers := { rowI.timers with retransmit := seq.FAR },
                incarnation.ecn := TcpLayerTier1.releasedEcn rowI } :=
              ok_inj (hr2_call.symm.trans hmask)
            have hmaskLim : (mask.val &&& conn.COLD_LIMITED.val) =
                (rowI.cold_mask.val &&& conn.COLD_LIMITED.val) := by
              have h := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of _ _ _ _ _ mask hmask; exact h
            have hmaskIw : (mask.val &&& conn.COLD_IW.val) =
                (rowI.cold_mask.val &&& conn.COLD_IW.val) := by
              have h := TcpLayerTopTimersTickRow.refresh_cold_mask_iw_of _ _ _ _ _ mask hmask; exact h
            have hstate1 : row1.state = row.state := by
              rw [hrow1_eq, hr2_eq]
              exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).state
            have hunaEq : row.send.una = row.send.max :=
              UScalar.eq_of_val_eq (by have := hpre.una; omega)
            obtain ⟨inc0, hlast0, matched0, _⟩ :=
              TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
            rw [hlast] at hlast0
            obtain rfl := Option.some.inj hlast0
            have hsackInv : TcpLayerSackInv.RunsInv (runsLaw laws) row.sacked
                (row.send.una.val + 1) row.send.max.val :=
              hinv.slot_wf.sack_board
            have hlastRec1 : LastRecords deviceMtu (runsLaw laws) row1 (cs' (slotRecordId slot row1)) := by
              rw [recordId_of_generation hgen1, hcs'_eq]
              have old := hRec.records slot row hslot
              rw [hcs_last] at old
              exact lastRecords_close_open_ecn_release matched0 old
                hco hstate1 (hpre.iss hft) hunaEq
                (TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot (by
                  rcases hco with h | h | h
                  · unfold IsOpenDataState at h
                    cases hs : row.state <;> rw [hs] at h <;> simp_all
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))) hlast matched0)
                marker hsackInv hle_now hk hr2_eq hack_s hrow1_eq hmaskLim hmaskIw
            have hrec' : RecordsInv deviceMtu laws after cs' := by
              intro j r' hslot'
              by_cases hji : j = slot
              · subst j
                rw [slot_row_eq hslot' currentSlot]
                exact ⟨hlastRec1, .of_four (by rw [hstate1]; exact hft)⟩
              · have holdSlot : SlotSome mem s0 j r' := (frame.slotSome_iff_of_ne hji).mp hslot'
                have hneId : slotRecordId j r' ≠ slotRecordId slot row :=
                  fun heq => hji (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff heq)
                rw [off _ hneId]
                exact hRec j r' holdSlot
            exact ⟨closed, after, row1, es, cs', htick, out, frame, currentSlot, closedIff,
              stateOrOf row1 stateOf, mkPlus after es cs' kept reads' ⟨rows', hrec'⟩ nb' due',
              reads', ⟨rows', hrec'⟩, nb', due', off, own_of_timerMade own, atNow, onTime'⟩
          | Deferred =>
            by_cases hdDue : DeferredDeadlineDue row s0.clock
            · -- Branch 6b: held-deferred expiry (`heldExpiry` via `TickDeferredPlusReceipt`).
              obtain ⟨out, es, kept, atNow, own, cs', reads', rowsPlus', nb', due', off, onTime'⟩ :=
                (hdeferred houtstanding).heldExpiry s0 after cs l h slot row closed
                  hRel hR hRowsPlus hNB hDue hslot ⟨⟨release, marker⟩, hdDue⟩ htick
              obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
              exact ⟨closed, after, cur, es, cs', htick, out, frame, currentSlot, closedIff,
                stateOrOf cur stateOf, mkPlus after es cs' kept reads' rowsPlus' nb' due',
                reads', rowsPlus', nb', due', off, own, atNow, onTime'⟩
            · -- The pacing hold expires while the first handoff remains deferred.
              let es := [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row)
                (endsToPair row.ends) (.ecnHoldReleased s0.clock.val)]
              obtain ⟨_, last, -⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
              obtain ⟨out, frame, kept, atNow, own, timed, ⟨cs', reads', rows', nb', due', other, recStep⟩,
                _, _, currentSlot⟩ :=
                tick_row_out_held_future_with_last hRel hR hRows hNB hDue rfl hslot hmut
                  ⟨release, marker⟩ hdDue hco.ne_timeWait (hRowsPlus.reads hslot last).iss_guard hrun_bumped htick
              obtain ⟨_, _, _, _, _, _, cur, curSlot', closedIff, stateOf⟩ := id out
              have hcurEq : cur = row1 := slot_row_eq curSlot' currentSlot
              subst cur
              have rowsPlus' : RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ es) :=
                ⟨rows', recStep hRec⟩
              exact ⟨closed, after, row1, es, cs', htick, out, frame, currentSlot, closedIff,
                stateOrOf row1 stateOf, mkPlus after es cs' kept reads' rowsPlus' nb' due',
                reads', rowsPlus', nb', due', other, own_of_timerMade own, atNow, timed⟩
        · -- Branch 6a: unheld deferred-RTO expiry (`unheld` via `TickDeferredPlusReceipt`).
          have hnoHold : row.ecn.timer_hold = false := Bool.eq_false_iff.mpr held
          obtain ⟨out, es, kept, atNow, own, cs', reads', rowsPlus', nb', due', off, onTime'⟩ :=
            (hdeferred houtstanding).unheld s0 after cs l h slot row closed
              hRel hR hRowsPlus hNB hDue hslot
              { time_wait_not_due := hnotTw
                wake_due := hwake
                idle_kept := hnoIdle
                retransmit_due := hret
                no_outstanding := houtstanding
                timer_unheld := hnoHold
                orphan_not_due := noOrphan }
              htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
          exact ⟨closed, after, cur, es, cs', htick, out, frame, currentSlot, closedIff,
            stateOrOf cur stateOf, mkPlus after es cs' kept reads' rowsPlus' nb' due',
            reads', rowsPlus', nb', due', off, own, atNow, onTime'⟩
    · -- Branch 7: calm tick (`closed = false`, `events = []`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        exact (show TcpLayerTopTimersTickCalm.TickCalm row s0.clock from
          ⟨hnotTw, (fun _ => ⟨hnoIdle.1, hnoIdle.2.1, hnoIdle.2.2, hret⟩), noOrphan⟩).withNow _
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, stateOf⟩ := id out
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec
      have hnow_eq : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      rw [hnow_eq] at hspec
      obtain ⟨row', htick', _, _, _, hwake_spec⟩ := hspec
      have hr1_eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1_eq
      obtain ⟨closedI, rowI, hidl, _, hcf⟩ := hwake_spec ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hwake), hnotTw, noOrphan⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpair : (closedI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep2, a', at', pt', wt', hack_s, _, _, hrow1_eq⟩ := hcf rfl
      have hnoRetI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by
        rw [keptIdleFields.timers_retransmit]; exact hret
      rw [ite_eq_right hnoRetI] at hstep2
      subst hstep2
      have hstate1 : row1.state = row.state := by rw [hrow1_eq]; exact keptIdleFields.state
      have hgen1 : row1.generation = row.generation := by rw [hrow1_eq]; exact keptIdleFields.generation
      have hcurEq : cur = row1 := by
        have hafterEq := hdirect.2
        have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
        have hslot1 : SlotSome mem after slot row1 := by
          rw [hafterEq]
          exact (TcpLayerTopTimersTickFrame.slot_cases hup hslot slot row1).2 (Or.inl ⟨rfl, rfl⟩)
        exact slot_row_eq currentSlot hslot1
      subst cur
      have hrec' : RecordsInv deviceMtu laws after cs := by
        intro j r' hslot'
        by_cases hji : j = slot
        · subst j
          rw [slot_row_eq hslot' currentSlot, recordId_of_generation hgen1]
          exact ⟨lastRecords_close_open_calm_tick (hRec.records slot row hslot) hco hstate1 hle_now hk
            hack_s hrow1_eq, .of_four (by rw [hstate1]; exact hft)⟩
        · exact hRec j r' ((frame.slotSome_iff_of_ne hji).mp hslot')
      have kept' : TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ []) h := by
        simpa only [List.append_nil] using kept
      have reads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ [])) cs (tcpCookieTags cookieKey) := by
        simpa only [List.append_nil] using hR
      have rowsPlus' : RowsInvPlus mem laws config key cookieKey deviceMtu after cs (l ++ []) := by
        rw [List.append_nil]; exact ⟨rows', hrec'⟩
      have nb'' : NotBeforeInv deviceMtu mem laws after cs (l ++ []) := by
        simpa only [List.append_nil] using nb'
      have due'' : DueInv deviceMtu mem laws after cs (l ++ []) := by
        simpa only [List.append_nil] using due'
      exact ⟨closed, after, row1, [], cs, htick, out, frame, currentSlot, closedIff,
        stateOrOf row1 stateOf, mkPlus after [] cs kept' reads' rowsPlus' nb'' due'',
        reads', rowsPlus', nb'', due'', fun _ _ => rfl,
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun h0 => by simpa only [List.append_nil] using h0⟩

/-- **Arrival-level 7-branch due-tick producer over `TcpTopInvPlus`:**
steps the host clock (`Tcp.step_clock`) and runs `close_open_due_tick_plus`, with `RowsInvPlus` and `TcpTopInvPlus`
across every branch for any `IsCloseOrOpenState` row. -/
theorem close_open_arrival_due_tick_plus {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (hco : IsCloseOrOpenState row.state)
    (wake : TcpEffect.tickWakeDue row (effNow s now) = true)
    (inputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs deviceMtu laws config key cookieKey cs i row (effNow s now))
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key cookieKey deviceMtu) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val := by
  dsimp only
  let clocked := stepped s now
  obtain ⟨step, rowsSame, clockSame, time, clockedRel, clockedReads, clockedRows,
    clockedNotBefore, clockedDue, atClock, timelyClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rowsPlus.1 notBefore dueBefore
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = s.rows from rowsSame]
    exact present
  have clockedRec : RecordsInv deviceMtu laws clocked cs := by
    intro j r' hslot'
    exact rowsPlus.2 j r' (by unfold SlotSome at hslot' ⊢; rwa [← rowsSame])
  have clockedRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu clocked cs
      (l ++ if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []) :=
    ⟨clockedRows, clockedRec⟩
  obtain ⟨closed, after, current, events, cs', htick, _, hframe, currentSlot, isClosed, stateOf,
    hplus, keptReads, keptRowsPlus, keptNotBefore, keptDue, other, own, atTick, timelyTick⟩ :=
    close_open_due_tick_plus clockedRel clockedReads clockedRowsPlus clockedNotBefore clockedDue
      clockSame clockedSlot hco wake inputs deferred
  rw [← time] at atClock timelyClock
  refine ⟨closed, after, current, events, cs', step, htick, hframe, currentSlot, isClosed, stateOf,
    ?_, ?_, ?_, ?_, ?_, other, own, ?_, ?_⟩
  · simpa only [List.append_assoc] using hplus
  · simpa only [List.append_assoc] using keptReads
  · simpa only [List.append_assoc] using keptRowsPlus
  · simpa only [List.append_assoc] using keptNotBefore
  · simpa only [List.append_assoc] using keptDue
  · intro e member t timeOf
    exact (List.mem_append.1 member).elim (fun h0 => atClock e h0 t timeOf)
      (fun h0 => atTick e h0 t timeOf)
  · intro recoverable
    simpa only [List.append_assoc] using timelyTick (timelyClock recoverable)

end UnifiedDueTick

section ClosingDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 3: Due `CLOSING` and `LAST-ACK` arrival producers over `TcpTopInvPlus` -/

/-- **Due `CLOSING` or `LAST-ACK` arrival tick over `TcpTopInvPlus`:**
specializes `close_open_arrival_due_tick_plus` to `row.state = .Closing ∨ row.state = .LastAck`
from `RowsInvPlus`. -/
theorem closing_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (hwake : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key cookieKey deviceMtu) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val :=
  close_open_arrival_due_tick_plus now rel reads rowsPlus notBefore dueBefore present
    (IsCloseOrOpenState.of_closing state) (TcpEffect.tickWakeDue_iff.mpr (Or.inl hwake))
    (TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now rel reads rowsPlus present)
    deferred

end ClosingDuePlus

section PeerFinDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 4: Due peer-`<FIN>` arrival producers over `TcpTopInvPlus` -/

/-- **Due peer-`<FIN>` (open-data) arrival tick over `TcpTopInvPlus`:**
specializes `close_open_arrival_due_tick_plus` to `IsOpenDataState row.state` with
`RowsInvPlus`. -/
theorem peerFin_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l)
    (dueBefore : DueInv deviceMtu mem laws s cs l)
    (present : SlotSome mem s i row)
    (openRow : IsOpenDataState row.state)
    (wake : TcpEffect.tickWakeDue row (effNow s now) = true)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TickDeferredPlusReceipt laws config key cookieKey deviceMtu) :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current events cs',
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked i eff = ok (closed, after) ∧
      TickFrame mem clocked after i ∧
      SlotSome mem after i current ∧
      (closed = true ↔ current.state = .Closed) ∧
      (current.state = row.state ∨ current.state = .Closed) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ (clockEvents ++ events)) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (clockEvents ++ events))) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ (clockEvents ++ events)) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      DueInv deviceMtu mem laws after cs' (l ++ (clockEvents ++ events)) ∧
      (∀ n, n ≠ slotRecordId i row → cs' n = cs n) ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val :=
  close_open_arrival_due_tick_plus now rel reads rowsPlus notBefore dueBefore present
    (IsCloseOrOpenState.of_open openRow) wake
    (TcpLayerTopTimersTickRecordInputs.timerTickRecordInputsCs_of_rowsInvPlus now rel reads rowsPlus present)
    deferred

end PeerFinDuePlus

#print axioms close_open_due_tick_plus
#print axioms close_open_arrival_due_tick_plus
#print axioms closing_due_tick_plus
#print axioms peerFin_due_tick_plus
end TcpLayerTopCloseArriveDuePlus
