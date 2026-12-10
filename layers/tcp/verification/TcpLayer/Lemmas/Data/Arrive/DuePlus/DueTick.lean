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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.DuePlus.CalmTick
import TcpLayer.Lemmas.Data.Arrive.DuePlus.DeferredBackoff.DeferredBackoffStepPlus
import TcpLayer.Lemmas.Data.Arrive.DuePlus.EcnRelease
import TcpLayer.Lemmas.Data.Arrive.DuePlus.Helpers
import TcpLayer.Lemmas.Data.Arrive.DuePlus.RtoBackoff
import TcpLayer.Lemmas.PathRetry.RtoBackoff
import TcpLayer.Lemmas.PathRetry.EcnRelease
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Keep
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Receipts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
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
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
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

/-! # TcpLayerTopDataArriveDuePlus: the open-data due tick over TcpTopInvPlus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickCalmTail
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickEcnRel
open TcpLayerTopTimersTickHeldFuture
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickResidual
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueKeep
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

variable {cookieKey : Option TcpCookieKey}

section OpenDueTickPlus

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Due open-data arrival tick threading `TcpTopInvPlus` on `clocked` through every
non-closing branch, or proving `closed = true` with `TcpTopRel`. -/
theorem open_data_due_tick_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey s l h)
    (now : U64)
    (hslot : SlotSome mem s at_ row)
    (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    :
    let eff := effNow s now
    let clocked := stepped s now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ closed after current tickEvents,
      Tcp.step_clock mem s now = ok (eff, clocked) ∧
      Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) ∧
      TickFrame mem clocked after at_ ∧
      SlotSome mem after at_ current ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ tickEvents) ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l (clockEvents ++ tickEvents) eff.val eff.val ∧
      ((closed = true ∧ current.state = .Closed ∧
          TcpTopRel mem laws config key cookieKey after (l ++ (clockEvents ++ tickEvents)) h) ∨
        (closed = false ∧ current.state = row.state ∧
          TcpTopInvPlus mem laws config key cookieKey after (l ++ (clockEvents ++ tickEvents)) h)) := by
  dsimp only
  set eff := effNow s now
  set clocked := stepped s now
  set clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  have rel := H.toRel
  obtain ⟨cs, reads, rowsPlus, nb, dueBefore⟩ := H.witness
  have rows := rowsPlus.1
  have records := rowsPlus.2
  obtain ⟨stepClock, sameRowsS, sameClockS, clockTimeS, steppedRel, steppedReads, steppedRows,
    steppedNB, steppedDue, atClock, onTimeClock⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows nb dueBefore
  have steppedRec : RecordsInv laws clocked cs := recordsInv_of_rows_eq records sameRowsS
  have steppedRowsPlus : RowsInvPlus mem laws config key cookieKey clocked cs (l ++ clockEvents) :=
    ⟨steppedRows, steppedRec⟩
  have deferredInputs : DeferredHostInputs mem clocked cs :=
    TcpLayerTopTimersTickResidual.deferredHostInputs_of_rowsInvPlus steppedReads steppedRowsPlus
  have steppedSlot : SlotSome mem clocked at_ row := by
    unfold SlotSome; rw [show clocked.rows = s.rows from sameRowsS]; exact hslot
  have dueAtClock : TcpLayerTopTimersTickEarly.TickDue row clocked.clock := by
    rw [show clocked.clock = eff from sameClockS]; exact Or.inl due
  have inv := slotInv_of_invs steppedRel.clock_inv steppedRel.host_queue
    steppedRows steppedNB steppedDue steppedSlot
  obtain ⟨_, back, closed, after, _, _, htick0, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists clocked clocked.clock inv
      steppedSlot dueAtClock
  have htick : Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) := by
    rw [← show clocked.clock = eff from sameClockS]; exact htick0
  have hft : HasFourTuple row.state := open_four openRow
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait openRow
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row clocked.clock := fun htw => hntw htw.1
  have hnotSr : row.state ≠ .SynReceived := isOpenDataState_ne_synReceived openRow
  have hdirect : ¬ (row.state = .SynReceived ∧
      TcpLayerReturnsToListen.returnsToListen row = true) := fun h => hnotSr h.1
  have hdueClock : row.timers.wake.val ≤ clocked.clock.val ∧ row.timers.wake.val < seq.FAR.val := by
    rw [show clocked.clock = eff from sameClockS]; exact due
  have hnow_le : row.now.val ≤ clocked.clock.val := steppedRel.clock_inv.row_now_le at_ row steppedSlot
  have hbumped_now : (if clocked.clock > row.now then clocked.clock else row.now) = clocked.clock := by
    split
    · rfl
    · rename_i hng
      have hnotlt : ¬ (row.now.val < clocked.clock.val) := hng
      exact UScalar.eq_of_val_eq (by omega)
  have hAtMerge : ∀ {events : List (CallsEv Msg)},
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clocked.clock.val events →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ events) := by
    intro events hat e he t ht
    rcases List.mem_append.1 he with hc | htv
    · rw [← clockTimeS] at atClock; exact atClock e hc t ht
    · exact (hat e htv t ht).trans (congrArg UScalar.val sameClockS)
  have hOTMerge : ∀ {events : List (CallsEv Msg)},
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ clockEvents) events
        clocked.clock.val clocked.clock.val →
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l (clockEvents ++ events) eff.val eff.val := by
    intro events hot hrec
    rw [← clockTimeS] at onTimeClock
    have hot' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ clockEvents) events eff.val eff.val := by
      simpa only [show clocked.clock.val = eff.val from congrArg UScalar.val sameClockS] using hot
    simpa only [List.append_assoc] using hot' (onTimeClock hrec)
  have finishClosed : ∀ {events : List (CallsEv Msg)},
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey clocked (l ++ clockEvents) h
        at_ row clocked.clock closed after →
      TcpTopRel mem laws config key cookieKey after ((l ++ clockEvents) ++ events) h →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clocked.clock.val events →
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ clockEvents) events
        clocked.clock.val clocked.clock.val →
      closed = true →
      ∃ closed after current tickEvents,
        Tcp.step_clock mem s now = ok (eff, clocked) ∧
        Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) ∧
        TickFrame mem clocked after at_ ∧
        SlotSome mem after at_ current ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ tickEvents) ∧
        OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l (clockEvents ++ tickEvents) eff.val eff.val ∧
        ((closed = true ∧ current.state = .Closed ∧
            TcpTopRel mem laws config key cookieKey after (l ++ (clockEvents ++ tickEvents)) h) ∨
          (closed = false ∧ current.state = row.state ∧
            TcpTopInvPlus mem laws config key cookieKey after (l ++ (clockEvents ++ tickEvents)) h)) := by
    intro events outRel hrelAfter hatEv hotEv hclT
    obtain ⟨_, _, _, _, frame, _, current, curSlot, isCl, _⟩ := outRel
    subst closed
    exact ⟨true, after, current, events, stepClock, htick, frame, curSlot,
      hAtMerge hatEv, hOTMerge hotEv,
      Or.inl ⟨rfl, isCl.mp rfl, by simpa only [List.append_assoc] using hrelAfter⟩⟩
  have hlast_ex : ∃ inc, (cs (slotRecordId at_ row)).getLast? = some inc := by
    obtain ⟨inc0, hlast0, _, _⟩ := ((steppedRows.slot_wf at_ row steppedSlot).connected hft).matched
    exact ⟨inc0, hlast0⟩
  obtain ⟨inc, hlast⟩ := hlast_ex
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.1 hlast
  have hrec0 : RowRecords (runsLaw laws) row inc :=
    ⟨steppedRowsPlus.recovery steppedSlot hlast, steppedRowsPlus.reads steppedSlot hlast,
      steppedRowsPlus.path steppedSlot hlast, steppedRowsPlus.sack steppedSlot hlast⟩
  have hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ clockEvents) (slotRecordId at_ row) row inc := by
    obtain ⟨_, hlast0, hm0, _⟩ := ((steppedRows.slot_wf at_ row steppedSlot).connected hft).matched
    rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
    exact hm0
  obtain ⟨_, backC, hrdC, hmutC⟩ := laws.rows.1 clocked.rows at_
  have hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut clocked.rows at_ =
      ok (some row, backC) := by
    obtain ⟨_, _, _, hsrd⟩ := steppedSlot
    rw [hrdC] at hsrd
    obtain rfl := ok_inj hsrd
    exact hmutC
  obtain ⟨row1, hrun0⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    clocked.clock inv hft
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if clocked.clock > row.now then clocked.clock else row.now }
      clocked.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row clocked.clock).trans hrun0
  have hdispatch : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clocked.clock row1 := by
    unfold TickRun; dsimp only; rw [ite_eq_left (Or.inl hdueClock)]; exact hrun_bumped
  have hclosed_iff_eq : row1.state = .Closed → closed = true := by
    intro hcl1
    have hcl1' : TcpLayerTickRowForTake.stateClosed row1.state = true := by
      rw [hcl1]; rfl
    have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
    rw [hcl1'] at hsel
    exact (Prod.mk.inj (ok_inj (htick0.symm.trans hsel))).1
  have finishKept : ∀ {events : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)},
      closed = false →
      TickFrame mem clocked after at_ →
      SlotSome mem after at_ row1 →
      row1.state = row.state →
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clocked.clock.val events →
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ clockEvents) events
        clocked.clock.val clocked.clock.val →
      TcpTopInvPlus mem laws config key cookieKey after ((l ++ clockEvents) ++ events) h →
      ∃ closed after current tickEvents,
        Tcp.step_clock mem s now = ok (eff, clocked) ∧
        Tcp.tick_row_for_take mem clocked at_ eff = ok (closed, after) ∧
        TickFrame mem clocked after at_ ∧
        SlotSome mem after at_ current ∧
        (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At eff.val (clockEvents ++ tickEvents) ∧
        OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l (clockEvents ++ tickEvents) eff.val eff.val ∧
        ((closed = true ∧ current.state = .Closed ∧
            TcpTopRel mem laws config key cookieKey after (l ++ (clockEvents ++ tickEvents)) h) ∨
          (closed = false ∧ current.state = row.state ∧
            TcpTopInvPlus mem laws config key cookieKey after (l ++ (clockEvents ++ tickEvents)) h)) := by
    intro events cs' hclF frame curSlot hstEq hatEv hotEv hplusAfter
    subst hclF
    exact ⟨false, after, row1, events, stepClock, htick, frame, curSlot,
      hAtMerge hatEv, hOTMerge hotEv,
      Or.inr ⟨rfl, hstEq, by simpa only [List.append_assoc] using hplusAfter⟩⟩
  by_cases expired : TcpEffect.isFinWait2Due row clocked.clock = true ∨
      TcpLayerTopTimersTickRow.IdleCloseDue row clocked.clock
  · have closes : TcpLayerTopTimersTickCloseIdle.TickCloseAt cs at_ row clocked.clock := by
      by_cases orphan : TcpEffect.isFinWait2Due row clocked.clock = true
      · exact Or.inr (Or.inl ⟨orphan, fun inc latest =>
          (steppedRec at_ row steppedSlot).orphan_deadline inc latest
            (TcpEffect.isFinWait2Due_iff.mp orphan).1 (TcpEffect.isFinWait2Due_state orphan)⟩)
      · exact Or.inr (Or.inr ⟨hdueClock, hnotTw, orphan, expired.resolve_left orphan⟩)
    obtain ⟨done, out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        steppedReads steppedRows steppedNB steppedDue steppedRel rfl steppedSlot closes htick0
    exact finishClosed out hrelAfter hatEv hotEv done
  · have noOrphan : TcpEffect.isFinWait2Due row clocked.clock ≠ true :=
      fun orphan => expired (Or.inl orphan)
    have hnoIdle : IdleNoClose row clocked.clock := by
      exact IdleNoClose.of_not_due (fun idle => expired (Or.inr idle))
    by_cases hretDue : row.timers.retransmit.val ≤ clocked.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hout : row.send.una.val < row.send.max.val
      · by_cases hr2 : RtoR2Hit row clocked.clock
        · have hinputs := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
            (clk := clocked.clock) steppedRel steppedReads steppedRowsPlus steppedSlot
          have hretry := (hinputs.2.1 hft hout hr2).2
          obtain ⟨_, _, _, _, _, _, hrow1_cl, _, _, _, _, _, _, _, _⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
              steppedRel steppedReads steppedRows steppedNB steppedDue rfl steppedSlot hmut
              hrun_bumped hdueClock ⟨hnoIdle.1, hnoIdle.2.1⟩ hretDue hout hr2 hretry hdirect
          obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
            TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
              steppedReads steppedRows steppedNB steppedDue steppedRel rfl steppedSlot
              hdueClock ⟨hnoIdle.1, hnoIdle.2.1⟩ hretDue hout hr2 hretry hdirect htick0
          exact finishClosed out hrelAfter hatEv hotEv (hclosed_iff_eq hrow1_cl)
        · -- `TickRtoBackoff`
          have hbr : TickRtoBackoff row clocked.clock :=
            { time_wait_not_due := hnotTw, wake_due := hdueClock, idle_kept := hnoIdle,
              retransmit_due := hretDue, outstanding := hout, r2_not_hit := hr2, orphan_not_due := noOrphan }
          have hinputs := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
            (clk := clocked.clock) steppedRel steppedReads steppedRowsPlus steppedSlot
          obtain ⟨hres, hretry⟩ := hinputs.1 hbr init inc hcs_eq
          have wfF := inv.slot_wf.connected
          obtain ⟨_, hiss, _, _, _, hflight, _⟩ := wfF hft
          let nm := slotRecordId at_ row
          let es := rtoEntries inc row row1.congestion clocked.clock
          let evs := es.map (closeEv nm inc.pair)
          let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
          let afterInc := Inc.appendOwn inc (es.map Ev.entry)
          let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
          let installed : Tcp M Bf Rn Rw Ow :=
            TcpLayerTickRowForTake.raiseFlags row1 { clocked with rows := backC (some row1) }
          obtain ⟨_, backoffRun⟩ :=
            tick_rto_shape mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst inv rfl hbr hrun0
          have congestion := backoffRun.effects.congestion
          have fields := backoffRun.effects.host
          have keptParts := backoffRun.effects.preserved
          have hst1 : row1.state = row.state := keptParts .state (by decide)
          have hnamed : nm ∈ names (toHostLog (l ++ clockEvents)) := hrm0.in_names
          have hmember : inc ∈ cs nm := by rw [hcs_eq]; simp
          have hvalid := (steppedReads.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
          have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
            exact sampleRule
          have holdTimes := steppedRel.clock_inv.host_time_le
          have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (steppedReads.1 nm hnamed)
            (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
            inc hmember
          have hresent := resent_by_timer_of_range hrm0 hft hiss hout (span_of_room hflight) hres
          have hepisode : established inc.agreed inc.proto = true → row.congestion.recovery = .Fast →
              row.send.max.val + max row.send_cold.loss_flight.val 1 -
                (row.congestion.recover.val + 1) < 2147483648 := fun opened fast =>
            TcpLayerTopDataCong.episode_span_of_saved_flight hrm0 hft opened (span_of_room hflight)
              (saved_flight_from_log hrm0 hvalid hft opened fast) fast
          have hhist : established inc.agreed inc.proto = true → rowAvoidanceHistory row1 afterInc := by
            intro opened
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prior⟩ := hrm0.cong_sync hft opened
            exact rowAvoidanceHistory_backoff row row1 inc clocked.clock.val
              (rtoCong inc row row1.congestion) (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto)
              (rtoR1Hit row clocked.clock) (rtoR1Report row clocked.clock)
              prior.2.1 (keptParts .sendUna (by decide)) (keptParts .sendMax (by decide))
              congestion.2.2.2.2.1
          obtain ⟨hvalidAfter, _, hmatchAfter, containsAfter⟩ :=
            row_matches_backoff inv hrm0 hbr hrun0 hsamples hvalid htimed hresent hretry
              hepisode hhist
          have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (toHostLog ((l ++ clockEvents) ++ evs)) records (tcpCookieTags cookieKey) :=
            host_reads_backoff steppedReads hnamed hcs_eq holdTimes hrm0.not_ended
              steppedRows.handOffs_complete hvalidAfter
          have hclF_st : TcpLayerTickRowForTake.stateClosed row1.state = false := by
            rw [hst1]; rcases open_cases openRow with hs | hs | hs | hs <;>
              simp [TcpLayerTickRowForTake.stateClosed, hs]
          have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
          rw [hclF_st] at hsel
          have hpair_tick := ok_inj (htick0.symm.trans hsel)
          have hclF : closed = false := (Prod.mk.inj hpair_tick).1
          have hafterEq : after = installed := (Prod.mk.inj hpair_tick).2
          have htickInst : Tcp.tick_row_for_take mem clocked at_ clocked.clock = ok (false, installed) := by
            rw [htick0, hclF, hafterEq]
          obtain ⟨_, hframe, curSlot, reportFlags, adviceFlags, step⟩ :=
            slot_step_backoff inv steppedSlot hmut hcs_eq hbr hrun0 htickInst
          have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
          have hgoodSlot := slot_inv_backoff inv hbr hrun0 reportFlags adviceFlags step hmatchAfter
          obtain ⟨_, _, _, hpending, _⟩ := steppedRel.host_queue.pending_reports_match
          obtain ⟨hpendingAfter, hreportsAfter⟩ := backoff_reports fields (hpending at_ row steppedSlot)
          have hfacts : ∀ e ∈ es,
              let x := closeEv nm inc.pair e
              let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧
              x.time = some clocked.clock.val ∧ tag.ev.isOpen = false ∧
              tag.ev.time = some clocked.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
            intro e found
            change e ∈ rtoEntries inc row row1.congestion clocked.clock at found
            rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
          have hquiet : ∀ x ∈ evs,
              x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧
              x.time = some clocked.clock.val ∧ ∀ owed, owedStep owed x = some owed := by
            intro x found
            obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
            obtain ⟨a, b0, c0, d0, time, _, _, owed⟩ := hfacts entry member
            exact ⟨a, b0, c0, d0, time, owed⟩
          have htagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some clocked.clock.val := by
            intro x found
            obtain ⟨entry, member, rfl⟩ :=
              (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
            obtain ⟨_, _, _, _, _, openCall, time, _⟩ := hfacts entry member
            exact ⟨openCall, time⟩
          have hlogEq : afterInc.proto = cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) clocked.clock.val inc.proto := by
            change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clocked.clock).map Ev.entry)).log) = _
            rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
            rfl
          have hframed : TcpTopRel mem laws config key cookieKey installed ((l ++ clockEvents) ++ evs) h ∧
              ∃ cs',
                HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                  (toHostLog ((l ++ clockEvents) ++ evs)) cs' (tcpCookieTags cookieKey) ∧
                RowsInv mem laws config key cookieKey installed cs' ((l ++ clockEvents) ++ evs) ∧
                NotBeforeInv mem laws installed cs' ((l ++ clockEvents) ++ evs) ∧
                DueInv mem laws installed cs' ((l ++ clockEvents) ++ evs) ∧
                (∀ n, n ≠ nm → cs' n = cs n) ∧ cs' = records := by
            refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
              (recordsFit := fun cs' => cs' = records)
              (stillReopen := fun _ => fields.reopen_eq)
              (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff)
              (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by
                rw [hst1]; intro htw
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                  _, _, _, _, _, hmW, _⟩ := wfF hft
                exact (Nat.ne_of_lt hretDue.2) (congrArg UScalar.val (hmW.tw_retransmit_clear htw))))
              steppedRel steppedSlot hup
              TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
              fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
              (Or.inl fields.reset_eq) hlive (Or.inl hst1)
              (fun _ bit => ⟨hlive, fields.deferred_eq ▸ bit⟩)
              (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
              (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
                intro e found _
                rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                  intro equal <;> cases equal)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared (by
                intro e found _
                rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                  intro equal <;> cases equal))
              (fun x found => (htagQuiet x found).1) (fun x found => (htagQuiet x found).2)
              (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent steppedRel.kept (fun x found => by obtain ⟨a, b0, c0, d0, _⟩ := hquiet x found; exact ⟨a, b0, c0, d0⟩))
              (fun x found => (hquiet x found).2.2.2.2.1)
              (fun _ owed x found => (hquiet x found).2.2.2.2.2 owed)
              hreportsAfter hpendingAfter steppedReads steppedRows steppedNB steppedDue ?_
            intro _
            refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, ?_, hgoodSlot,
              (fun impossible _ => (hlive (hst1.symm.trans impossible)).elim), (fun _ => hmatchAfter), rfl⟩
            · exact ⟨_, _, step.cs_nm, step.cs'_nm, step.start_eq, step.pair_eq,
                  step.carried_eq, step.agreed_eq⟩
            · exact steppedRows.reopen_no_syn_data nm hnamed inc hmember
            · intro listening
              have hended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen afterInc.toConn listening
              change TcpProtoSpec.ended afterInc.proto = true at hended
              rw [hlogEq, ended_cw, hrm0.not_ended] at hended
              cases hended
            · rw [hlogEq, crossingSyns_cw, ourSyns_cw, peerSyns_cw]
              exact steppedRows.all_syns_ws nm hnamed inc hmember
          obtain ⟨hrelAfter, _, hreads', hrows', hnb', hdue', hoff, rfl⟩ := hframed
          have hatEv : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At clocked.clock.val evs :=
            TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (hquiet x found).2.2.2.2.1)
          have hownEv : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e :=
            fun x found => ⟨(hquiet x found).1, (hquiet x found).2.1⟩
          have hotEv : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ clockEvents) evs
              clocked.clock.val clocked.clock.val :=
            (onTime_backoff_of_step steppedRel steppedReads steppedRows hrelAfter hreads' hrows' step
              hup.clock hlive hst1 hlogEq hatEv hownEv
              (fun _ found _ feedback same => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
                cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
          have hrowRec1 := rowRecords_open_rto_backoff inv hrm0 hrec0 openRow hbr hrun0 hretry containsAfter
            (by obtain ⟨_, -, -, het0⟩ := hvalid; exact het0.1)
          have notWaiting : row1.state ≠ .FinWait2 := by
            intro waiting
            have empty := (TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max steppedReads
              steppedRows steppedSlot hcs_eq hrm0 (hst1.symm.trans waiting)).1
            exact (Nat.lt_irrefl _ (empty ▸ hout))
          have hRecs1 : RecordsInv laws installed records :=
            recordsInv_of_slotUpdate steppedRec hup steppedSlot hoff (fun old => by
              dsimp only [records]
              rw [recordId_of_gen (i := at_) fields.generation_eq, step.cs'_nm]
              rw [hcs_eq] at old
              exact LastRecords.snoc hrowRec1 (fun _ waiting => (notWaiting waiting).elim)
                (TcpLayerPathRetry.retry_rto_backoff inv hbr hrun0 old.retry))
          have hPlus1 : TcpTopInvPlus mem laws config key cookieKey installed ((l ++ clockEvents) ++ evs) h :=
            ⟨hrelAfter.kept, hrelAfter.clock_inv, hrelAfter.host_queue,
              ⟨records, hreads', ⟨hrows', hRecs1⟩, hnb', hdue'⟩, hrelAfter.no_wire_close, hrelAfter.no_rtt_cleared, hrelAfter.open_first⟩
          have curSlot' : SlotSome mem after at_ row1 := by rw [hafterEq]; exact curSlot
          have hframe' : TickFrame mem clocked after at_ := by rw [hafterEq]; exact hframe
          have hPlus1' : TcpTopInvPlus mem laws config key cookieKey after ((l ++ clockEvents) ++ evs) h := by
            rw [hafterEq]; exact hPlus1
          exact finishKept (cs' := records) hclF hframe' curSlot' hst1 hatEv hotEv hPlus1'
      · -- `¬ row.send.una.val < row.send.max.val` -> `row.send.una = row.send.max`
        have huna : row.send.una = row.send.max := by
          have wfF := (inv.slot_wf.connected hft)
          have hsu := wfF.una_le_next
          have hsm := wfF.next_le_max
          exact UScalar.eq_of_val_eq (by omega)
        by_cases hecnHold : row.ecn.timer_hold = true
        · have hbrEcn : TickEcnRelease row clocked.clock :=
            { time_wait_not_due := hnotTw, wake_due := hdueClock, user_timeout_not_due := hnoIdle.1,
              keep_alive_abort_not_due := hnoIdle.2.2, retransmit_due := hretDue, no_outstanding := hout, timer_held := hecnHold, orphan_not_due := noOrphan }
          cases hfh : row.retrans.first_handoff with
          | None =>
            -- `TickEcnRelease` `.None`
            have noRetry : ∀ inc1, (cs (slotRecordId at_ row)).getLast? = some inc1 →
                earliestRtoPosition inc1.agreed (entries inc1.log) = none := by
              have hti := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
                (clk := clocked.clock) steppedRel steppedReads steppedRowsPlus steppedSlot
              exact hti.2.2.1 hbrEcn hfh
            have hrdEcn := TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus
              steppedRowsPlus steppedSlot hbrEcn hfh
            obtain ⟨⟨events, hatEv, hownEv, hotEv, hrelAfter, cs', reads', rows', nb', due', off,
                pre, inc1, hcs1, hres1⟩, hgenEq, _, hstEq⟩ :=
              tick_row_ecn_release_rel_with_last steppedRel steppedReads steppedRows steppedNB steppedDue
                rfl steppedSlot hmut hbrEcn hfh noRetry hrdEcn.1 hrdEcn.2 hrun_bumped
            have hntw1 : row.state ≠ .TimeWait := hntw
            rcases hres1 with ⟨htw0, _⟩ | ⟨_, hcs_after⟩
            · exact absurd htw0 hntw1
            · rw [hcs_eq] at hcs1
              have hpre : pre = init ∧ inc1 = inc := by
                have hrev := congrArg List.reverse hcs1
                simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.cons_append, List.cons.injEq] at hrev
                have hrev2 := congrArg List.reverse hrev.2
                simp only [List.reverse_reverse] at hrev2
                exact ⟨hrev2.symm, hrev.1.symm⟩
              obtain ⟨rfl, rfl⟩ := hpre
              have hclF_st : TcpLayerTickRowForTake.stateClosed row1.state = false := by
                rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;>
                  simp [TcpLayerTickRowForTake.stateClosed, hs]
              have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
              rw [hclF_st] at hsel
              have hpair_tick := ok_inj (htick0.symm.trans hsel)
              have hclF : closed = false := (Prod.mk.inj hpair_tick).1
              have hafterEq : after = raiseFlags row1 { clocked with rows := backC (some row1) } :=
                (Prod.mk.inj hpair_tick).2
              have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
              have hup' : TcpLayerTopTimersTickFrame.SlotUpdate mem clocked after at_ row1 := by
                rw [hafterEq]; exact hup
              have curSlot : SlotSome mem after at_ row1 := by
                obtain ⟨n, hn, hlt, _⟩ := steppedSlot
                obtain ⟨_, srd⟩ := laws.rows.2.1 clocked.rows at_ row backC hmut row1
                rw [hafterEq]
                exact ⟨n, (hup.count.trans hn), hlt, by
                  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some row1)) at_ = ok (some row1)
                  rw [srd]; simp⟩
              obtain ⟨hrowRec1, retainedDeadline⟩ := rowRecords_open_ecn_release inv hrm0 hrec0 openRow hbrEcn hfh
                (TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot steppedRows steppedReads steppedSlot
                  (by
                    have hO := openRow
                    generalize row.state = st at hO ⊢
                    cases st <;> first | exact False.elim hO | simp) hlast hrm0)
                hrun0
              have hRecs1 : RecordsInv laws after cs' :=
                recordsInv_of_slotUpdate steppedRec hup' steppedSlot off (fun old => by
                  rw [recordId_of_gen (i := at_) hgenEq, hcs_after]
                  have deadline := old.orphan_deadline inc1 hlast
                  rw [hcs_eq] at old
                  exact LastRecords.snoc hrowRec1
                    (fun released waiting => retainedDeadline deadline released waiting)
                    (TcpLayerPathRetry.retry_ecn_release inv hbrEcn hfh hrun0 old.retry))
              have hPlus1 : TcpTopInvPlus mem laws config key cookieKey after ((l ++ clockEvents) ++ events) h := by
                rw [← hafterEq] at hrelAfter rows' nb' due'
                exact ⟨hrelAfter.kept, hrelAfter.clock_inv, hrelAfter.host_queue,
                  ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩, hrelAfter.no_wire_close, hrelAfter.no_rtt_cleared, hrelAfter.open_first⟩
              have hframe : TickFrame mem clocked after at_ := by
                rw [hafterEq]
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup.count, hup.other⟩
              exact finishKept (cs' := cs') hclF hframe curSlot hstEq hatEv hotEv hPlus1
          | Deferred =>
            have hheld : TickHeldDeferred row clocked.clock := ⟨hbrEcn, hfh⟩
            by_cases hdead : DeferredDeadlineDue row clocked.clock
            · by_cases hr2 : RtoR2Hit row clocked.clock
              · have hinputsDef : DeferredHostInputs mem clocked cs :=
                  deferredInputs
                obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
                  tick_deferred_heldExpiry_receipt steppedRel steppedReads steppedRows steppedNB steppedDue
                    steppedSlot ⟨hheld, hdead⟩ hinputsDef htick0
                have hclT : closed = true := by
                  obtain ⟨hft', _, huna', _, ready, rowRto, _, _, _, _,
                    hready, hrto, _, _, _, hafter'⟩ :=
                    tick_deferred_heldExpiry_shape inv rfl ⟨hheld, hdead⟩ hrun0
                  obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
                  have hmaxR : ready.send.max = ready.send.una := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact huna'.symm
                  have hr2R : RtoR2Hit ready clocked.clock := by
                    unfold RtoR2Hit at hr2 ⊢
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hr2
                  have a17 := (inv.slot_wf.connected hft').config_valid
                  have a18 := (inv.slot_wf.connected hft').estimate_bounded
                  have a19 := (inv.slot_wf.connected hft').rto_min
                  have a20 := (inv.slot_wf.connected hft').rto_max
                  have a26 := (inv.slot_wf.connected hft').congestion_wf
                  have ⟨hmssR, hcfgR, hvalR, hbndR, hloR, hhiR⟩ :
                      ready.congestion.mss.val ≤ 65535 ∧
                      ready.rtt_config = row.rtt_config ∧
                      (RttProofs.config ready.rtt_config).Valid ∧
                      (RttProofs.tcp ready.rtt).Bounded ∧ 1000 ≤ ready.rtt.rto.val ∧ ready.rtt.rto.val ≤ 60000 := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
                      exact ⟨a26.1, rfl, a17, a18, a19, a20⟩
                  obtain ⟨rtoOut, hrunOut, hcloseOut, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    ready clocked.clock (by rw [hmaxR]) (by rw [hmaxR, Nat.sub_self]; decide)
                    hmssR (hcfgR.trans inv.rtt_min_floor.2) hvalR hbndR hloR hhiR
                  have hrtoEq : rowRto = rtoOut := ok_inj (hrto.symm.trans hrunOut)
                  have hdirectR : ¬ (ready.incarnation.state = .SynReceived ∧
                      TcpLayerReturnsToListen.returnsToListen ready = true) := by
                    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hdirect
                  obtain ⟨_, _, hrs⟩ := (hcloseOut hr2R).2 hdirectR
                  have hclRto : rowRto.state = .Closed := by rw [hrtoEq, hrs]
                  have hcl1 : row1.state = .Closed := by rw [hafter', hclRto]
                  exact hclosed_iff_eq hcl1
                exact finishClosed out hrelAfter hatEv hotEv.1 hclT
              · obtain ⟨_, _, _, rowI, ready, rowRto, ack, ackAt, persist, wake,
                  hready, hrtoRun, hack, hpers, hwake, hrow1Eq⟩ :=
                  tick_deferred_heldExpiry_shape inv rfl ⟨hheld, hdead⟩ hrun0
                obtain ⟨hclF, htickOut, curSlot, hstEq, events, cs', hatEv, _, hotEv,
                  hPlus1, _, _, _, _, _⟩ :=
                  deferred_backoff_step_plus steppedRel steppedReads steppedRowsPlus steppedNB steppedDue
                    steppedSlot hmut openRow huna hfh hlast hr2 hdueClock hretDue.1 hdispatch hready hready.ecn_with_reduction
                    hrtoRun hack hpers hwake hrow1Eq htick0 hretDue.2
                obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := htickOut
                exact finishKept (cs' := cs') hclF frame curSlot hstEq hatEv hotEv hPlus1
            · -- `heldFuture` (`closed = false`)
              let es := [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId at_ row)
                (endsToPair row.ends) (.ecnHoldReleased clocked.clock.val)]
              obtain ⟨keptRel, hatEv, _, hotEv, ⟨cs', reads', rows', nb', due', _, recStep⟩, _, _, hstEq⟩ :=
                tick_row_held_future_rel_with_last steppedRel steppedReads steppedRows steppedNB steppedDue
                  rfl steppedSlot hmut hheld hdead hntw hrun_bumped
              have hclF_st : TcpLayerTickRowForTake.stateClosed row1.state = false := by
                rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;>
                  simp [TcpLayerTickRowForTake.stateClosed, hs]
              have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
              rw [hclF_st] at hsel
              have hpair_tick := ok_inj (htick0.symm.trans hsel)
              have hclF : closed = false := (Prod.mk.inj hpair_tick).1
              have hafterEq : after = raiseFlags row1 { clocked with rows := backC (some row1) } :=
                (Prod.mk.inj hpair_tick).2
              have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
              have hframe : TickFrame mem clocked after at_ := by
                rw [hafterEq]
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hup.count, hup.other⟩
              have curSlot : SlotSome mem after at_ row1 := by
                obtain ⟨n, hn, hlt, _⟩ := steppedSlot
                obtain ⟨_, srd⟩ := laws.rows.2.1 clocked.rows at_ row backC hmut row1
                rw [hafterEq]
                exact ⟨n, hup.count.trans hn, hlt, by
                  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some row1)) at_ = ok (some row1)
                  rw [srd]; simp⟩
              subst hclF
              rw [← hafterEq] at keptRel rows' nb' due' recStep
              have hRecs1 : RecordsInv laws after cs' := recStep steppedRec
              have hPlus1 : TcpTopInvPlus mem laws config key cookieKey after ((l ++ clockEvents) ++ es) h :=
                ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
                  ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩,
                  keptRel.no_wire_close, keptRel.no_rtt_cleared, keptRel.open_first⟩
              exact ⟨false, after, row1, es, stepClock, htick, hframe, curSlot,
                hAtMerge hatEv, hOTMerge hotEv,
                Or.inr ⟨rfl, hstEq, by simpa only [List.append_assoc] using hPlus1⟩⟩
        · -- `row.ecn.timer_hold = false` (`TickDeferredDue`)
          have hdefDue : TickDeferredDue row clocked.clock :=
            { time_wait_not_due := hnotTw, wake_due := hdueClock, idle_kept := hnoIdle,
              retransmit_due := hretDue, no_outstanding := hout, timer_unheld := Bool.eq_false_iff.mpr hecnHold,
              orphan_not_due := noOrphan }
          have hfh : row.retrans.first_handoff = .Deferred :=
            ((deferredInputs at_ row steppedSlot inc hlast).2).unheld_deferred hft huna (fun hf => by rw [hf] at hretDue; exact Nat.lt_irrefl _ hretDue.2)
              (Bool.eq_false_iff.mpr hecnHold)
          by_cases hr2 : RtoR2Hit row clocked.clock
          · have hinputsDef : DeferredHostInputs mem clocked cs :=
              deferredInputs
            obtain ⟨out, events, hrelAfter, hatEv, _, _, _, _, _, _, _, hotEv⟩ :=
              tick_deferred_unheld_receipt steppedRel steppedReads steppedRows steppedNB steppedDue
                steppedSlot hdefDue hinputsDef htick0
            have hclT : closed = true := by
              obtain ⟨hft', _, huna', _, ready, rowRto, _, _, _, _,
                hready, hrto, _, _, _, hafter'⟩ :=
                tick_deferred_unheld_shape inv rfl hdefDue hrun0
              obtain ⟨_, _, _, _, _, -, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
              have hmaxR : ready.send.max = ready.send.una := by
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact huna'.symm
              have hr2R : RtoR2Hit ready clocked.clock := by
                unfold RtoR2Hit at hr2 ⊢
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hr2
              have a17 := (inv.slot_wf.connected hft').config_valid
              have a18 := (inv.slot_wf.connected hft').estimate_bounded
              have a19 := (inv.slot_wf.connected hft').rto_min
              have a20 := (inv.slot_wf.connected hft').rto_max
              have a26 := (inv.slot_wf.connected hft').congestion_wf
              have ⟨hmssR, hcfgR, hvalR, hbndR, hloR, hhiR⟩ :
                  ready.congestion.mss.val ≤ 65535 ∧
                  ready.rtt_config = row.rtt_config ∧
                  (RttProofs.config ready.rtt_config).Valid ∧
                  (RttProofs.tcp ready.rtt).Bounded ∧ 1000 ≤ ready.rtt.rto.val ∧ ready.rtt.rto.val ≤ 60000 := by
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
                  exact ⟨a26.1, rfl, a17, a18, a19, a20⟩
              obtain ⟨rtoOut, hrunOut, hcloseOut, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                ready clocked.clock (by rw [hmaxR]) (by rw [hmaxR, Nat.sub_self]; decide)
                hmssR (hcfgR.trans inv.rtt_min_floor.2) hvalR hbndR hloR hhiR
              have hrtoEq : rowRto = rtoOut := ok_inj (hrto.symm.trans hrunOut)
              have hdirectR : ¬ (ready.incarnation.state = .SynReceived ∧
                  TcpLayerReturnsToListen.returnsToListen ready = true) := by
                rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact hdirect
              obtain ⟨_, _, hrs⟩ := (hcloseOut hr2R).2 hdirectR
              have hclRto : rowRto.state = .Closed := by rw [hrtoEq, hrs]
              have hcl1 : row1.state = .Closed := by rw [hafter', hclRto]
              exact hclosed_iff_eq hcl1
            exact finishClosed out hrelAfter hatEv hotEv.1 hclT
          · obtain ⟨_, _, _, rowI, ready, rowRto, ack, ackAt, persist, wake,
              hready, hrtoRun, hack, hpers, hwake, hrow1Eq⟩ :=
              tick_deferred_unheld_shape inv rfl hdefDue hrun0
            obtain ⟨hclF, htickOut, curSlot, hstEq, events, cs', hatEv, _, hotEv,
              hPlus1, _, _, _, _, _⟩ :=
              deferred_backoff_step_plus steppedRel steppedReads steppedRowsPlus steppedNB steppedDue
                steppedSlot hmut openRow huna hfh hlast hr2 hdueClock hretDue.1 hdispatch hready hready.ecn_with_reduction
                hrtoRun hack hpers hwake hrow1Eq htick0 hretDue.2
            obtain ⟨_, _, _, _, frame, _, _, _, _, _⟩ := htickOut
            exact finishKept (cs' := cs') hclF frame curSlot hstEq hatEv hotEv hPlus1
    · -- `TickCalm` (`closed = false`)
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm row clocked.clock :=
        ⟨hnotTw, (fun _ => ⟨hnoIdle.1, hnoIdle.2.1, hnoIdle.2.2, hretDue⟩), noOrphan⟩
      obtain ⟨out, keptRel, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          steppedRel steppedReads steppedRows steppedNB steppedDue rfl steppedSlot dueAtClock
          (hcalm.withNow _) htick0
      obtain ⟨_, _, _, _, frame, _, cur, curSlot, isCl, _⟩ := out
      obtain ⟨_, hstEq, hgenEq, _, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          inv hft rfl hcalm hrun0
      have hclF_st : TcpLayerTickRowForTake.stateClosed row1.state = false := by
        rw [hstEq]; rcases open_cases openRow with hs | hs | hs | hs <;>
          simp [TcpLayerTickRowForTake.stateClosed, hs]
      have hsel := tick_row_for_take_spec mem clocked at_ clocked.clock row row1 backC hmut hdispatch
      rw [hclF_st] at hsel
      have hpair_tick := ok_inj (htick0.symm.trans hsel)
      have hclF : closed = false := (Prod.mk.inj hpair_tick).1
      have hafterEq : after = raiseFlags row1 { clocked with rows := backC (some row1) } :=
        (Prod.mk.inj hpair_tick).2
      have hcurEq : cur = row1 := by
        obtain ⟨_, _, _, hsrd⟩ := curSlot
        obtain ⟨_, hrb⟩ := laws.rows.2.1 clocked.rows at_ row backC hmut row1
        rw [hafterEq] at hsrd
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some row1)) at_ = ok (some cur) at hsrd
        rw [hrb at_, ite_eq_left rfl] at hsrd
        exact (Option.some.inj (ok_inj hsrd)).symm
      subst cur
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row clocked.clock
        (fun _ => ((inv.slot_wf.connected hft)).iss_le_una)
        (by have := (inv.slot_wf.connected hft); exact this.una_le_next.trans this.next_le_max)
        (span_of_room ((inv.slot_wf.connected hft)).send_room)
        ((inv.connected hft).congestion_wf).1
        inv.rtt_min_floor.2
        ((inv.connected hft)).config_valid
        ((inv.connected hft)).estimate_bounded
        ((inv.connected hft)).rto_min
        ((inv.connected hft)).rto_max
        ⟨inv.idle_deadlines_exact.1, fun hoff => ⟨(inv.idle_deadlines_exact.2.2.1 hoff).1,
          (inv.idle_deadlines_exact.2.2.1 hoff).2.1⟩, inv.idle_deadlines_exact.2.2.2.1⟩
      have hbumped_now' : (if row.now.val < clocked.clock.val then clocked.clock else row.now) =
          clocked.clock := by
        split
        · rfl
        · exact UScalar.eq_of_val_eq (by omega)
      dsimp only at hspec; rw [hbumped_now'] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      obtain rfl : row1 = row' := ok_inj (hrun0.symm.trans htick')
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS.2
        ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl hdueClock), hnotTw, noOrphan⟩
      obtain ⟨rI', hI'⟩ := idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := clocked.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        clocked.clock (fun _ => ((inv.slot_wf.connected hft)).iss_le_una)
        ⟨inv.idle_deadlines_exact.1, fun hoff => ⟨(inv.idle_deadlines_exact.2.2.1 hoff).1,
          (inv.idle_deadlines_exact.2.2.1 hoff).2.1⟩, inv.idle_deadlines_exact.2.2.2.1⟩ hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI hrI
      obtain ⟨hk, _⟩ := idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := clocked.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI clocked.clock (fun _ => ((inv.slot_wf.connected hft)).iss_le_una)
        ⟨inv.idle_deadlines_exact.1, fun hoff => ⟨(inv.idle_deadlines_exact.2.2.1 hoff).1,
          (inv.idle_deadlines_exact.2.2.1 hoff).2.1⟩, inv.idle_deadlines_exact.2.2.2.1⟩ hI'

      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, _, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ clocked.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [(idleKept_fields hk).timers_retransmit]; exact hretDue
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hRecs1 : RecordsInv laws after cs :=
        recordsInv_of_tickFrame steppedRec frame steppedSlot curSlot (fun _ _ => rfl)
          (fun old => by
            rw [recordId_of_gen hgenEq]
            have fields := idleKept_fields hk
            exact old.of_kept
              (fun c _ o => rowRecords_open_calm_tick o openRow hnow_le hk hack_s hrow1_tail)
              (fun read c latest released waiting => OrphanDeadlineMatches.of_timer_frame
                (read c latest (by rwa [hrow1_tail, fields.orphaned] at released)
                  (hstEq ▸ waiting))
                (by rw [hrow1_tail]; exact fields.timers_time_wait)
                (by rw [hrow1_tail]; exact fields.tw_at_far))
              (fun r => TcpLayerPathRetry.RowRetry.of_kept r
                (by rw [hrow1_tail]; exact fields.flight)
                (by rw [hrow1_tail, fields.send])
                (by rw [hrow1_tail, fields.send])
                (by rw [hrow1_tail]; exact congrArg (·.fin) fields.send)
                (by rw [hrow1_tail, fields.agreed])
                (by rw [hstEq]; exact id)))
      subst hclF
      have hPlus1 : TcpTopInvPlus mem laws config key cookieKey after (l ++ clockEvents) h :=
        ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
          ⟨cs, steppedReads, ⟨rows', hRecs1⟩, nb', due'⟩,
          keptRel.no_wire_close, keptRel.no_rtt_cleared, keptRel.open_first⟩
      exact ⟨false, after, row1, [], stepClock, htick, frame, curSlot,
        hAtMerge (fun _ h0 => by cases h0),
        hOTMerge (fun hrec => by simpa only [List.append_nil] using hrec),
        Or.inr ⟨rfl, hstEq, by simpa only [List.append_nil, List.append_assoc] using hPlus1⟩⟩

end OpenDueTickPlus

/-! ## Section 3: Drop-in `dataDuePlus` and `DataArrivePlus` composers -/

section TopPlus

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

#print axioms open_data_due_tick_plus

end TopPlus

end TcpLayerTopDataArriveDuePlus
