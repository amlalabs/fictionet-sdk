import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Step
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PublicTake
import TcpLayer.Lemmas.Close.Arrive.DuePlus.Phase3PublicTakeFlows
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PeerFinDueTickPlus
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.RowsInvPlus.Arrive.Closing.ClosingDueKeptPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenTickClosedPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Host.TickEnds
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.RowsInvPlus.FinPast
import TcpLayer.Lemmas.Dispatch.FreeKept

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
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopFrame
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed)
open TcpLayerTopCloseArriveClosingGo (CloseGoStep close_state_closing close_state_ne
  takeSeg_facts runSack runSackLen below_of_dgArrival)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue lastAck_una_lt_max idle_close_control_guard tick_closes)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_rowPhase
  open_data_ack_always_go fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (PeerFinDeferredControl take_general_open_after_kept_tick_row)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoPlusStep)
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopRecoverable (extendLast)
open TcpLayerTopRowsInvPlusHost (TickEnds tickEnds_of_closed)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

open TcpLayerTopCloseArriveDuePlus

namespace TcpLayerTopRowsInvPlusArriveClosing

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ClosingDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **Full (quiet + due) unicast `CLOSING` / `LAST-ACK` arrival:** the plain obligation, and the
obligation over the carried relation given `OpenGoRowRecords`. Quiet and state-keeping due ticks
go through `closing_due_kept_plus`; closing ticks through `finish_open_after_closing_tick_plus`
(which needs no `OpenGoRowRecords`). -/
theorem closing_due_unicast_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (closeGoInputs : (TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs cookieKey deviceMtu))
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))))
    (unicast : DestinationUnicast b)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b ∧
      ((TcpLayerTopRowsInvPlusArriveOpenData.OpenGoRowRecords cookieKey deviceMtu) →
        TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now b ∨
          TickEnds mem row (effNow s now) ∧
            TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b) := by
  have rel := relPlus.toRel
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  obtain ⟨cs, reads, rowsPlus, notBefore, dueBefore⟩ := relPlus.witness
  obtain ⟨net, bytes, sy, ce, rows, startRel, same, startRowsPlus, startNb, startDue, startFrame, observed,
    startTarget, publicRunMtu⟩ :=
    phase3_public_take_flows now b rel reads rowsPlus notBefore dueBefore selected.target unicast
  let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
  have free := free.of_same_rows (t := start) same
  have ⟨_, _, _, _, _, _, _, _, _, dec0, _, _, startFind, startSlot, _⟩ := observed
  have notState : ∀ {x : conn.State}, x ≠ .Closing → x ≠ .LastAck → row.incarnation.state ≠ x :=
    fun {_} c la e => by
      rcases state with h0 | h0
      · exact c ((show row.incarnation.state = _ from h0).symm.trans e).symm
      · exact la ((show row.incarnation.state = _ from h0).symm.trans e).symm
  by_cases due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val
  · have hwakeStart : row.timers.wake.val ≤ (effNow start now).val ∧
        row.timers.wake.val < seq.FAR.val := due
    obtain ⟨closed, after, current, events, cs', step, tick, frame, currentSlot, isClosed, stateOf,
      keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTime, onTime⟩ :=
      closing_due_tick_plus now startRel reads startRowsPlus startNb startDue startSlot state
        hwakeStart deferred
    cases closed with
    | true =>
      have currentClosed : current.state = .Closed := isClosed.mp rfl
      obtain ⟨_, sameRows, _, _, steppedRel, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRowsPlus.1
          startNb startDue
      have steppedSlot : SlotSome mem (stepped start now) i row := by
        unfold SlotSome
        rw [show (stepped start now).rows = start.rows from sameRows]
        exact startSlot
      have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
      have notTw : row.state ≠ .TimeWait := by rcases state with h0 | h0 <;> rw [h0] <;> nofun
      have closes := tick_closes steppedRel (TcpLayerStepClock.stepped_clock start now) steppedSlot
        four notTw tick
      have untouched j old (elsewhere : j ≠ i) (early : SlotSome mem s j old) : SlotSome mem after j old := by
        apply (frame.slotSome_iff_of_ne elsewhere).mpr
        obtain ⟨count, counted, inside, read⟩ := early
        exact ⟨count, by rw [sameRows]; exact startFrame.1.trans counted, inside,
          by rw [sameRows]; exact (startFrame.2 j).trans read⟩
      have plus : TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
        refine TcpLayerTopArriveOver.ArriveOblOver.mono
          (fun _ _ _ step => ⟨step.1, step.2.after_closed_tick currentSlot currentClosed untouched⟩)
          (TcpLayerTopRowsInvPlusArriveOpenData.finish_open_after_closing_tick_plus (v6ev := v6ev)
          (start := start) (startNow := now) rel prepare
          offerRead four unicast ⟨rfl, rfl⟩
          startRel (TcpLayerTopTimersReset.effNow_eq_clock now startRel.clock_inv) observed
          startTarget publicRunMtu
          step tick frame currentSlot currentClosed keptPlus atTime onTime ?_)
        intro proto' dg' src' dst' decoded' seg' input' addr' net' data' dec' segOf' full noRst'
        have sameRun := dec0.symm.trans dec'
        injection (Result.ok_injective sameRun) with sameDec
        subst sameDec
        have control := fun guard => TcpLayerTopCloseArriveOpenDueClose.due_controlOnly (h := h) (proto := proto')
          startRel four guard addr' net' data' dec0 segOf' startFind startSlot noRst'
        have finPast := startRowsPlus.finPast startSlot
        rcases closes with orphan | idle | outstanding | defDue | unanswered
        · exact absurd (TcpEffect.isFinWait2Due_state orphan) (notState nofun nofun)
        · rcases idle_close_control_guard startRel startSlot four notTw idle with
            outstanding | waiting | keepAlive | unanswered
          · exact control (.inl (.inl outstanding))
          · exact TcpLayerTopCloseArriveDeferredControl.fourTuple_handoff_controlOnly
              reads startRowsPlus startTarget four waiting proto' dg' net bytes _ seg'
              input' data' dec' segOf' noRst'
          · exact control (.inl (.inr keepAlive))
          · exact control (.inr (.inr ⟨unanswered, notTw, finPast⟩))
        · exact control (.inl (.inl outstanding))
        · exact deferredControl defDue full proto' dg' net bytes _ seg' input' data' dec' segOf' noRst'
        · exact control (.inr (.inr ⟨unanswered, notTw, finPast⟩))
      exact ⟨plus.toPlus.toArriveObl, fun _ => .inr ⟨tickEnds_of_closed laws steppedSlot tick, plus⟩⟩
    | false =>
      have notClosed : current.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
      have sameState : current.state = row.state := stateOf.resolve_right notClosed
      exact (closing_due_kept_plus (v6ev := v6ev) now b state unicast startRel observed startTarget startFrame publicRunMtu
        step tick frame currentSlot sameState keptPlus.toRel keptReads keptRowsPlus keptNb keptDue
        atTime onTime closeGoInputs).imp
        (·.toArriveObl) (fun taken records => .inl (taken @records))
  · obtain ⟨step, sameRows, sameClock, clockTime, steppedRel, steppedReads, steppedRows,
      steppedNb, steppedDue, atClock, onTimeClock⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads now startRel reads startRowsPlus.1
        startNb startDue
    rw [← clockTime] at atClock onTimeClock
    have steppedRec : RecordsInv deviceMtu laws (stepped start now) cs :=
      recordsInv_of_rows_eq startRowsPlus.2 sameRows
    have steppedSlot : SlotSome mem (stepped start now) i row := by
      unfold SlotSome
      rw [show (stepped start now).rows = start.rows from sameRows]
      exact startSlot
    obtain ⟨_, back, hrd, hmut⟩ := laws.rows.1 (stepped start now).rows i
    have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (stepped start now).rows i =
        ok (some row, back) := by
      obtain ⟨_, _, _, hr⟩ := steppedSlot
      rw [hrd] at hr
      rw [hmut, ok_inj hr]
    let now1 : U64 := effNow start now
    let row0 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
    have htwA : row.incarnation.tw_at_far = false :=
      (steppedNb.time_wait_only i row steppedSlot
        ⟨(IsCloseOrOpenState.of_closing state).ne_timeWait, Or.inl (by
          cases hst : row.state <;> simp [IsClosingState, hst] at state ⊢)⟩).2
    have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row0 := by
      unfold TickRun
      have hnot : ¬ ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
        rintro (h0 | ⟨-, h0⟩)
        · exact due h0
        · rw [htwA] at h0; cases h0
      simp only [hnot, ↓reduceIte]; rfl
    let after1 : Tcp M Bf Rn Rw Ow :=
      raiseFlags row0 { stepped start now with rows := back (some row0) }
    have hcl_false : stateClosed row0.state = false := by
      rcases state with h0 | h0 <;> (change stateClosed row.state = false; rw [h0]; rfl)
    have htick : Tcp.tick_row_for_take mem (stepped start now) i now1 = ok (false, after1) := by
      rw [tick_row_for_take_spec mem (stepped start now) i now1 row row0 back hmut' hrun]
      simp only [Bool.false_eq_true, ↓reduceIte, hcl_false]; rfl
    have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row0) hmut'
    have frame : TickFrame mem (stepped start now) after1 i := tickFrame_of_slotUpdate hup rfl rfl
    have curSlot : SlotSome mem after1 i row0 := slotSome_of_slotUpdate hup steppedSlot
    have hle : row.now.val ≤ row0.now.val := by
      change row.now.val ≤ (if now1 > row.now then now1 else row.now).val
      split
      · rename_i hg; have : row.now.val < now1.val := hg; omega
      · exact le_refl _
    have hclk : row0.now.val ≤ (stepped start now).clock.val := by
      change (if now1 > row.now then now1 else row.now).val ≤ (stepped start now).clock.val
      have := steppedRel.clock_inv.row_now_le i row steppedSlot
      split
      · rw [sameClock]
      · exact this
    obtain ⟨rel1, rows1, nb1, due1⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records steppedRel steppedReads
        steppedRows steppedNb steppedDue steppedSlot hup
        TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
        rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
        (fun hold => TcpLayerTopTimersTickFrame.slotInv_host
          (TcpLayerTopTimersTickNow.slotInv_now_bump hold hle hclk) hup.clock
          TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao)
    have rec1 : RecordsInv deviceMtu laws after1 cs :=
      TcpLayerTopDataArriveQuietInputs.recordsInv_of_now_bump steppedRec steppedSlot hle
        hup.count hup.other hup.at_row
    exact (closing_due_kept_plus (v6ev := v6ev) now b state unicast startRel observed startTarget startFrame publicRunMtu
      step htick frame curSlot rfl rel1 steppedReads ⟨rows1, rec1⟩ nb1 due1
      atClock onTimeClock closeGoInputs).imp
        (·.toArriveObl) (fun taken records => .inl (taken @records))

/-- **Full (quiet + due) `CLOSING` / `LAST-ACK` arrival over `TcpTopInvPlus`:**
discharges quiet ticks, closing ticks, and state-keeping due ticks from `TcpTopInvPlus`,
`prepare`, `TickDeferredReceiptPlus`,
`deferredControl`, and `CloseGoInputs` — eliminating `PrepareTotal`, `rowReads`,
`challengeCountOk`, `unaIssCrossingOffers`, `lastAckFinAckedLog`, `timerTickRecordInputs`,
and `timerTickDeferredReceipt`. -/
theorem closing_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (closeGoInputs : (TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs cookieKey deviceMtu))
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      (∀ proto dg net bytes decoded seg,
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
        arrive.seg_of decoded (Slice.len bytes) = ok seg →
        ((seg.flags &&& arrive.RST) != 0#u8) = false →
        MayOweReset (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))))))
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  arrive_close_transport now b relPlus.toRel
    ⟨i, row, hasFin, selected.target, .inl (close_state_closing state)⟩ fun unicast =>
      (closing_due_unicast_plus (v6ev := v6ev) prepare closeGoInputs b relPlus selected state deferred
        deferredControl unicast).1

/-- **Full (quiet + due) `LAST-ACK` arrival over `TcpTopInvPlus`:**
requires **zero** `TickDeferredReceiptPlus` and **zero**
`deferredControl`, **zero** `PrepareTotal`, **zero** `rowReads`, **zero** `challengeCountOk`,
**zero** `unaIssCrossingOffers`, and **zero** `lastAckFinAckedLog`. -/
theorem lastAck_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64}
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (closeGoInputs : (TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs cookieKey deviceMtu))
    (b : Bl)
    (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (selected : SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin)
    (state : row.state = .LastAck)
    (v6ev : TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu b)
    (free : FreeToTick mem s (TcpLayerStepClock.effNow s now) b := by assumption) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  have hslot : SlotSome mem s i row := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _⟩ := selected.target
    exact hs
  have hlt : row.send.una.val < row.send.max.val := lastAck_una_lt_max relPlus.toRel hslot state
  closing_due_arrive_plus (v6ev := v6ev) prepare closeGoInputs b relPlus selected (.inr state)
    (fun hnot => absurd hlt hnot)
    (fun hdef _ => absurd hlt (hdef.elim (fun d => d.no_outstanding) (fun d => d.1.1.no_outstanding)))

end ClosingDuePlus

#print axioms closing_due_unicast_plus
#print axioms closing_due_arrive_plus
#print axioms lastAck_due_arrive_plus

end TcpLayerTopRowsInvPlusArriveClosing
