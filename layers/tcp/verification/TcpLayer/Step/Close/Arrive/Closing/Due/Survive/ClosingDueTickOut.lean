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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Closing.Due.Survive.TickTimed
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.ArrivalDueTickRecords
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingHost
open TcpLayerTopCloseArriveClosingGo
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopTimersTickTake TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRow

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDueSurvive

section Discharges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## 3. Discharges of `tickOut`, `kept`, `closingDueSurvive`, and `lastAckDueSurvive` -/

/-- Discharges `tickOut` of `close_arrival_due_full` from the shared Phase 4
tick record inputs (`timerTickRecordInputs`) and deferred receipt
(`timerTickDeferredReceipt`). -/
theorem closingDue_tickOut
    {s : Tcp M Bf Rn Rw Ow} {h : List LayerEv} {now : U64} {i : Usize} {row : conn.Conn Bf Rn}
    (timerTickRecordInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerStepClock.effNow s now))
    (timerTickDeferredReceipt : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key)
    (due : row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val) :
    ∀ (s1 : Tcp M Bf Rn Rw Ow) (L : List (CallsEv Msg)) (closed : Bool)
      (s' : Tcp M Bf Rn Rw Ow),
      TcpTopRel mem laws config key s1 L h → SlotSome mem s1 i row → s1.clock = arrivalClock s now →
      Tcp.tick_row_for_take mem s1 i (arrivalClock s now) = ok (closed, s') →
      TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' ∧
      TickTimed mem laws config key L h (arrivalClock s now) s' := by
  intro s1 L closed s' rel1 hslot1 hclk1 htk
  obtain ⟨cs1, reads1, rows1, notBefore1, due1⟩ := rel1.witness
  have hreached : Machines.callTime (arrivalClock s now) ≤ s1.clock.val := by
    rw [hclk1]; exact TcpLayerStepClock.callTime_le _
  have heff1 : TcpLayerStepClock.effNow s1 (arrivalClock s now) = arrivalClock s now :=
    (TcpLayerStepClock.effNow_of_le s1 _ hreached).trans hclk1
  have hstep1 : TcpLayerStepClock.stepped s1 (arrivalClock s now) = s1 :=
    TcpLayerStepClock.stepped_of_le s1 _ hreached
  have hinputs1 : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs1 i row
      (TcpLayerStepClock.effNow s1 (arrivalClock s now)) :=
    timerTickRecordInputs (arrivalClock s now) rel1 reads1 hslot1
  have hdue1 : TcpLayerTopTimersTickEarly.TickDue row
      (TcpLayerStepClock.effNow s1 (arrivalClock s now)) := by
    rw [heff1]
    exact Or.inl due
  have htk_clk : Tcp.tick_row_for_take mem s1 i s1.clock = ok (closed, s') := by
    rwa [hclk1]
  have hinputs_clk : TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs1 i row s1.clock := by
    rw [hclk1, ← heff1]
    exact hinputs1
  have hout : TickRowOut mem laws config key s1 L h i row (arrivalClock s now) closed s' := by
    rw [← hclk1]
    exact TcpLayerTopTimersTickRtoOk.tick_row_out_dispatch rel1 reads1 rows1 notBefore1 due1
      hslot1 htk_clk hinputs_clk timerTickDeferredReceipt
  obtain ⟨closed2, after2, _, events2, _, _, htk2, _, _, _, _, rel2, _, _, _, _, _, hown2, hat2, hon2⟩ :=
    TcpLayerTopTimersTickRtoOk.arrival_due_tick_records (arrivalClock s now) rel1 reads1 rows1
      notBefore1 due1 hslot1 hdue1 hinputs1 timerTickDeferredReceipt
  rw [heff1, hstep1] at htk2
  rw [heff1] at hat2 hon2
  have hng1 : ¬ (TcpLayerStepClock.clockAt (arrivalClock s now) > s1.clock) := by
    intro hc
    have hv : s1.clock.val < (TcpLayerStepClock.clockAt (arrivalClock s now)).val := hc
    rw [TcpLayerStepClock.clockAt_val] at hv
    exact absurd hreached (by omega)
  simp only [hng1, ↓reduceIte, List.nil_append] at rel2 hat2 hon2
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (htk2.symm.trans htk))
  exact ⟨hout, events2, rel2, hat2, hown2, hon2⟩

#print axioms closingDue_tickOut

/-- The waiting-deferred-first-send conditions under which `output.Conn.tick`
enters `output.Conn.retransmit_timeout` with `SND.UNA = SND.MAX`: either the
retransmission timer fires with no ECN hold (`TickDeferredDue`), or an ECN
timer hold releases a retained first handoff whose restored deadline is already
reached (`TickHeldDeferred ∧ DeferredDeadlineDue`). -/
def ClosingDeferredDue {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  TcpLayerTopTimersTickRtoOk.TickDeferredDue row eff ∨
    (TcpLayerTopTimersTickRtoOk.TickHeldDeferred row eff ∧
      TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row eff)

/-- The row-level condition under which `output.Conn.tick` (and hence
`Tcp.tick_row_for_take`) closes a `CLOSING` or `LAST-ACK` row at `eff`.
Definitionally equal (`rfl`) to `TcpLayerTopCloseArriveClosingDueClose.ClosingTickCloses`. -/
def ClosingTickCloses {B E : Type} (row : conn.Conn B E) (eff : U64) : Prop :=
  (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∧
  (((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff) ∨
   (TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff ∧
      (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
      row.send.una.val < row.send.max.val ∧ TcpLayerTopTimersTickReturnRun.R2Hit row eff) ∨
   (ClosingDeferredDue row eff ∧ TcpLayerTopTimersTickReturnRun.R2Hit row eff))

private theorem ite_incarnation_state {B E : Type} {P : Prop} [inst : Decidable P]
    {a b : conn.Conn B E} {s : conn.State}
    (ha : a.incarnation.state = s) (hb : b.incarnation.state = s) :
    (@ite _ P inst a b).incarnation.state = s := by
  cases inst with
  | isFalse _ => exact hb
  | isTrue _ => exact ha

private theorem retransmit_timeout_not_r2_state {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (rowI row2 : conn.Conn Bf Rn) (eff : U64)
    (una : rowI.send.una.val ≤ rowI.send.max.val)
    (flight : rowI.send.max.val - rowI.send.una.val ≤ 1073741826)
    (mss : rowI.congestion.mss.val ≤ 65535)
    (cfg : rowI.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                               minimum := 1000#u64, maximum := some 60000#u64 })
    (valid : (RttProofs.config rowI.rtt_config).Valid)
    (bounded : (RttProofs.tcp rowI.rtt).Bounded)
    (floor : 1000 ≤ rowI.rtt.rto.val) (cap : rowI.rtt.rto.val ≤ 60000)
    (notR2 : ¬ TcpLayerTopTimersTickReturnRun.R2Hit rowI eff)
    (run : output.Conn.retransmit_timeout bR bM eR eM rowI eff = ok row2) :
    row2.state = rowI.state := by
  classical
  dsimp only [TcpLayerTopTimersTickReturnRun.R2Hit] at notR2
  obtain ⟨row2', hok2, _, hBackoff⟩ :=
    TcpLayerTopTimersTickRto.retransmit_timeout_spec bR bM eR eM rowI eff
      una flight mss cfg valid bounded floor cap
  obtain rfl := TcpLayerScoreboard.ok_inj (run.symm.trans hok2)
  change row2.incarnation.state = rowI.incarnation.state
  rcases hBackoff notR2 with ⟨_, _, _, _, _, _, _, _, _, waitingShape⟩ | ⟨_, sent⟩
  · rcases waitingShape with ⟨_, afterEq⟩ | ⟨_, _, _, _, _, _, _, _, afterEq⟩ <;>
      rw [afterEq] <;> exact ite_incarnation_state rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterEq, _⟩ := sent
    rw [afterEq]
    exact ite_incarnation_state rfl rfl

/-- If `Tcp.tick_row_for_take` closes a related `CLOSING` or `LAST-ACK` row,
`ClosingTickCloses row eff` holds. -/
theorem closing_tick_closes_of_closed
    {s after : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (rel : TcpTopRel mem laws config key s l h)
    (slot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (tick : Tcp.tick_row_for_take mem s i eff = ok (true, after)) :
    ClosingTickCloses row eff := by
  obtain ⟨_, _, rows, notBefore, dueBefore⟩ := rel.witness
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows notBefore dueBefore slot
  have four : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have notClosed : row.state ≠ .Closed := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have notTw : row.state ≠ .TimeWait := by
    rcases state with h0 | h0 <;> rw [h0] <;> exact conn.State.noConfusion
  have twFarFalse : row.incarnation.tw_at_far = false :=
    (notBefore.time_wait_only i row slot notTw).2
  have notFar : ¬ (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, hfar⟩
    rw [twFarFalse] at hfar
    cases hfar
  have notTwDue : ¬ TcpLayerTopTimersTickReturnRun.TwDue row eff := fun tw => notTw tw.1
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have ⟨_, _, _, slotRead⟩ := slot
  rw [slotRead] at read
  obtain rfl := TcpLayerScoreboard.ok_inj read
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨row', htick, _, _, hwk⟩ := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff).trans htick
  have wake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val := by
    by_contra notWake
    let row0 : conn.Conn Bf Rn := { row with now := if eff > row.now then eff else row.now }
    have run0 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row0 := by
      unfold TickRun
      rw [ite_eq_right (fun d => d.elim notWake notFar)]
    have noListen : backToListen row.state row0.state = false := by
      rcases state with h0 | h0 <;> simp [backToListen, row0, h0]
    have spec0 := tick_row_for_take_spec mem s i eff row row0 back readMut run0
    rw [noListen] at spec0
    simp only [Bool.false_eq_true, ↓reduceIte] at spec0
    have closedEq := (Prod.mk.inj (TcpLayerScoreboard.ok_inj (tick.symm.trans spec0))).1
    exact notClosed ((stateClosed_iff row0.state).mp closedEq.symm)
  have run1 : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff row' := by
    unfold TickRun
    rw [ite_eq_left (Or.inl wake)]
    exact bumped
  have noListen : backToListen row.state row'.state = false := by
    rcases state with h0 | h0 <;> simp [backToListen, h0]
  have spec1 := tick_row_for_take_spec mem s i eff row row' back readMut run1
  rw [noListen] at spec1
  simp only [Bool.false_eq_true, ↓reduceIte] at spec1
  have row'Closed : row'.state = .Closed :=
    (stateClosed_iff row'.state).mp
      ((Prod.mk.inj (TcpLayerScoreboard.ok_inj (tick.symm.trans spec1))).1.symm)
  refine ⟨wake, ?_⟩
  by_cases idle : (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row eff
  · exact .inl idle
  · right
    have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row eff :=
      ⟨fun x => idle (.inl x), fun x => idle (.inr x)⟩
    obtain ⟨closedIdle, rowI, hidl, _, hcf⟩ := hwk ⟨wake, notTwDue⟩
    obtain ⟨closedIdle', rowI', hI, hct', hcf'⟩ := TcpLayerTopTimersTickRow.idle_due_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := if row.now.val < eff.val then eff else row.now } : conn.Conn Bf Rn) with
        owes := true } eff p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (hidl.symm.trans hI))
    have hcf0 : closedIdle = false := by
      cases hc : closedIdle
      · rfl
      · exfalso
        obtain ⟨hreach, _⟩ := hct' hc
        rcases hreach with ⟨_, hle, hlt, _⟩ | hfar
        · exact noIdle.1 ⟨hle, hlt⟩
        · exact noIdle.2 hfar
    obtain ⟨_, hshape⟩ := hcf' hcf0
    obtain ⟨_, _, _, _, _, _, hIeq⟩ := TcpLayerTopTimersTickCloseR2Row.idle_kept_shape hshape
    obtain ⟨row2, hrow2_spec, _, _, _, _, _, _, _, hrow'⟩ := hcf hcf0
    have row2Closed : row2.state = .Closed := by
      have stEq : row'.state = row2.state := by rw [hrow']
      exact stEq.symm.trans row'Closed
    have rowI_notClosed : rowI.state ≠ .Closed := by
      rw [hIeq]
      exact notClosed
    have retransmitI : rowI.incarnation.timers.retransmit.val ≤ eff.val ∧
        rowI.incarnation.timers.retransmit.val < seq.FAR.val := by
      by_contra notRet
      rw [ite_eq_right notRet] at hrow2_spec
      exact rowI_notClosed (hrow2_spec ▸ row2Closed)
    have retransmit : row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val := by
      simpa [hIeq] using retransmitI
    rw [ite_eq_left retransmitI] at hrow2_spec
    by_cases hold : (decide (rowI.send.max = rowI.send.una) && rowI.incarnation.ecn.timer_hold) = true
    · rw [ite_eq_left hold] at hrow2_spec
      have holdParts := Bool.and_eq_true_iff.mp hold
      have maxEqI : rowI.send.max = rowI.send.una := of_decide_eq_true holdParts.1
      have maxEq : row.send.max = row.send.una := by rwa [hIeq] at maxEqI
      have notOut : ¬ row.send.una.val < row.send.max.val := by
        rw [maxEq]
        exact Nat.lt_irrefl _
      have holdRow : row.ecn.timer_hold = true := by
        have hI := holdParts.2
        rwa [hIeq] at hI
      cases hfh : row.retrans.first_handoff with
      | None =>
        have hfhI : rowI.retrans.first_handoff = .None := by rw [hIeq]; exact hfh
        rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI eff hfhI] at hrow2_spec
        obtain ⟨mask, hmask, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          { rowI with
            incarnation.timers.retransmit := seq.FAR,
            incarnation.ecn := TcpLayerTier1.releasedEcn rowI }
        have sameRow2 := TcpLayerScoreboard.ok_inj (hrow2_spec.symm.trans hmask)
        have stEq : row2.state = rowI.state := by rw [sameRow2]
        exact False.elim (rowI_notClosed (stEq.symm.trans row2Closed))
      | Deferred =>
        have hfhI : rowI.retrans.first_handoff = .Deferred := by rw [hIeq]; exact hfh
        obtain ⟨mask, deadline, hdead, hrel⟩ :=
          TcpLayerTopTimersTickRto.tickEcnRelease_deferred
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            rowI eff hfhI
        rw [hrel] at hrow2_spec
        let ready : conn.Conn Bf Rn := { rowI with
          incarnation.ecn := TcpLayerTopTimersTickRto.deferredReleaseEcn rowI deadline eff,
          incarnation.timers.retransmit := deadline,
          incarnation.cold_mask := mask }
        have dueDead : deadline.val ≤ eff.val ∧ deadline.val < seq.FAR.val := by
          by_contra notDue
          rw [ite_eq_right notDue] at hrow2_spec
          have sameRow2 : row2 = ready := TcpLayerScoreboard.ok_inj hrow2_spec.symm
          have stEq : row2.state = rowI.state := by rw [sameRow2]
          exact rowI_notClosed (stEq.symm.trans row2Closed)
        rw [ite_eq_left dueDead] at hrow2_spec
        have readyNotClosed : ready.state ≠ .Closed := rowI_notClosed
        have hr2Ready : TcpLayerTopTimersTickReturnRun.R2Hit ready eff := by
          by_contra notR2
          have stEq := retransmit_timeout_not_r2_state
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            ready row2 eff
            (by dsimp only [ready]; rw [hIeq]; exact p2)
            (by dsimp only [ready]; rw [hIeq]; exact p3)
            (by dsimp only [ready]; rw [hIeq]; exact p4)
            (by dsimp only [ready]; rw [hIeq]; exact p5)
            (by dsimp only [ready]; rw [hIeq]; exact p6)
            (by dsimp only [ready]; rw [hIeq]; exact p7)
            (by dsimp only [ready]; rw [hIeq]; exact p8)
            (by dsimp only [ready]; rw [hIeq]; exact p9)
            notR2 hrow2_spec
          exact readyNotClosed (stEq.symm.trans row2Closed)
        have hr2 : TcpLayerTopTimersTickReturnRun.R2Hit row eff := by
          change TcpLayerTopTimersTickReturnRun.R2Hit rowI eff at hr2Ready
          rw [hIeq] at hr2Ready
          exact hr2Ready
        have hdeadRow : deadline.val = min (row.retrans.retry_since.val + row.rtt.rto.val) seq.FAR.val := by
          rw [hIeq] at hdead
          exact hdead
        have defDead : TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row eff := by
          unfold TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue
          omega
        exact .inr ⟨.inr ⟨⟨⟨notTwDue, wake, noIdle.1, retransmit, notOut, holdRow⟩, hfh⟩, defDead⟩, hr2⟩
    · rw [ite_eq_right hold] at hrow2_spec
      have hr2I : TcpLayerTopTimersTickReturnRun.R2Hit rowI eff := by
        by_contra notR2
        have stEq := retransmit_timeout_not_r2_state
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          rowI row2 eff (by rw [hIeq]; exact p2) (by rw [hIeq]; exact p3) (by rw [hIeq]; exact p4)
          (by rw [hIeq]; exact p5) (by rw [hIeq]; exact p6) (by rw [hIeq]; exact p7)
          (by rw [hIeq]; exact p8) (by rw [hIeq]; exact p9) notR2 hrow2_spec
        exact rowI_notClosed (stEq.symm.trans row2Closed)
      have hr2 : TcpLayerTopTimersTickReturnRun.R2Hit row eff := by rw [hIeq] at hr2I; exact hr2I
      by_cases outstanding : row.send.una.val < row.send.max.val
      · exact .inl ⟨noIdle, retransmit, outstanding, hr2⟩
      · have unaEq : row.send.max = row.send.una :=
          UScalar.eq_of_val_eq (by omega)
        have noHold : row.ecn.timer_hold = false := by
          cases hhold : row.ecn.timer_hold
          · rfl
          · exfalso
            apply hold
            rw [hIeq]
            change (decide (row.send.max = row.send.una) && row.ecn.timer_hold) = true
            simp [unaEq, hhold]
        exact .inr ⟨.inl ⟨notTwDue, wake, noIdle, retransmit, outstanding, noHold⟩, hr2⟩

#print axioms closing_tick_closes_of_closed

/-- Discharges `kept` of `close_arrival_due_full` from
`¬ ClosingTickCloses row (effNow s now)`. -/
theorem closingDue_kept
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (hslot : SlotSome mem s i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
    (notCloses : ¬ ClosingTickCloses row
      (TcpLayerStepClock.effNow s now)) :
    ∀ row1, TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (arrivalClock s now) row1 →
      row1.state = row.state := by
  have harr_eq : arrivalClock s now = TcpLayerStepClock.effNow s now := rfl
  intro row1 hrun1
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s.rows i
  have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, TcpLayerArrive.ok_inj hr]
  have hback : backToListen row.state row1.state = false := by
    rcases state with h0 | h0 <;> rw [h0] <;> rfl
  have htk1 := tick_row_for_take_spec mem s i (TcpLayerStepClock.effNow s now) row row1 back
    hmut' (harr_eq ▸ hrun1)
  rw [hback] at htk1
  simp only [Bool.false_eq_true, ↓reduceIte] at htk1
  have hnot_closed : row1.state ≠ .Closed := by
    intro hcl1
    have hsc : stateClosed row1.state = true := (stateClosed_iff row1.state).mpr hcl1
    rw [hsc] at htk1
    exact notCloses (closing_tick_closes_of_closed rel hslot state htk1)
  let row0 : conn.Conn Bf Rn :=
    { row with now := if arrivalClock s now > row.now then arrivalClock s now else row.now }
  have hrun0 :
      (if (row.timers.wake.val ≤ (arrivalClock s now).val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (arrivalClock s now = seq.FAR ∧ row.incarnation.tw_at_far = true) then
        output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row0 (arrivalClock s now) = ok row1
      else row1 = row0) := hrun1
  split at hrun0
  · obtain ⟨_, -, hRows, -, -⟩ := rel.witness
    have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
    have h4t : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
    have a17 := (hwf.connected h4t).config_valid
    have a18 := (hwf.connected h4t).estimate_bounded
    have a26 := (hwf.connected h4t).congestion_wf
    have hns : row0.incarnation.state ≠ .SynReceived := by
      show row.state ≠ _; rcases state with h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
    obtain ⟨row', htick, -, -, -, -, -, -, -, -, -, -, -, hst_or⟩ :=
      TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws) row0 (arrivalClock s now)
        hns hwf.send_ring hwf.recv_ring a26.1 a17 a18
    obtain rfl := TcpLayerArrive.ok_inj (hrun0.symm.trans htick)
    rcases hst_or with hcl | ⟨hst_eq, _⟩
    · exact False.elim (hnot_closed hcl)
    · exact hst_eq
  · rw [hrun0]

#print axioms closingDue_kept

end Discharges
end TcpLayerTopCloseArriveClosingDueSurvive
