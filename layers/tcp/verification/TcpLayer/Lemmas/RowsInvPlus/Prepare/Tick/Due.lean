import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Backoff.TickRowOutBackoffPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Calm
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Ecn
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Returns.RowRecordsReturnTwOfRun
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Tick.Take

/-! # TcpLayerTopRowsInvPlusPrepare: the due row tick and the offer after it -/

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
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowTickOfferAndPreparePlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem tick_outstanding_retransmit_shape
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now ro ao i r)
    (four : HasFourTuple r.state)
    (tw : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now)
    (wake : r.timers.wake.val ≤ now.val ∧ r.timers.wake.val < seq.FAR.val)
    (noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r now)
    (retransmit : r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r now = ok row) :
    ∃ rowI r2,
      TcpLayerTopTimersTickCalmIdle.IdleKept
        ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI now ∧
      output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst rowI now = ok r2 ∧
      row.state = r2.state := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  have hnow' : (if r.now.val < now.val then now else r.now) = now := by
    have := inv.row_now_le
    split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
  have hspec := TcpLayerTopTimersTickRto.output_tick_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r now p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  dsimp only at hspec
  rw [hnow'] at hspec
  obtain ⟨row', htick, _, _, hwake⟩ := hspec
  obtain rfl := ok_inj (run.symm.trans htick)
  obtain ⟨closed, rowI, hidl, _, hcf⟩ := hwake ⟨wake, tw⟩
  obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) now
    p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) noIdle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hI'))
  obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ ({ r with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn) rowI now
    p1 (by simpa [keepAliveDeadline, userTimeoutDeadline] using p10) hI'
  obtain ⟨_, _, _, _, _, _, _, _, _, f10, _, _, _, _, f15, _, _, _, _, _, _⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  obtain ⟨r2, hstep, _, _, _, _, _, _, _, hrow_eq⟩ := hcf rfl
  have hrtI : rowI.timers.retransmit.val ≤ now.val ∧ rowI.timers.retransmit.val < seq.FAR.val := by
    rw [f15]; exact retransmit
  have hmaxI : rowI.send.una.val < rowI.send.max.val := by rw [f10]; exact outstanding
  have active : ¬ ((decide (rowI.send.max = rowI.send.una) && rowI.ecn.timer_hold) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨same, _⟩
    rw [same] at hmaxI
    exact Nat.lt_irrefl _ hmaxI
  simp only [hrtI, active, ↓reduceIte] at hstep
  exact ⟨rowI, r2, hk, hstep, by rw [hrow_eq]⟩

private theorem tick_r2_post_state
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {ro ao : Bool} {i : Usize} {r row : conn.Conn Bf Rn}
    (inv : TcpLayerTopTimersTickSlot.SlotInv laws config key cs l now ro ao i r)
    (four : HasFourTuple r.state)
    (tw : ¬ TcpLayerTopTimersTickReturnRun.TwDue r now)
    (wake : r.timers.wake.val ≤ now.val ∧ r.timers.wake.val < seq.FAR.val)
    (noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r now)
    (retransmit : r.timers.retransmit.val ≤ now.val ∧ r.timers.retransmit.val < seq.FAR.val)
    (outstanding : r.send.una.val < r.send.max.val)
    (hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit r now)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r now = ok row) :
    (r.state = .SynReceived → ¬ (r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true) →
      r.opened = conn.Opened.Passive → row.state = .Listen) ∧
    (¬ (r.state = .SynReceived ∧
        ((r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true) ∨
          r.opened = conn.Opened.Passive)) →
      row.state = .Closed) := by
  obtain ⟨_, p2, p3, p4, p5, p6, p7, p8, p9, _⟩ :=
    TcpLayerTopTimersTickCloseRow.tick_premises inv four
  obtain ⟨rowI, r2, hk, hrto_r, hrow_st_eq⟩ :=
    tick_outstanding_retransmit_shape inv four tw wake noIdle retransmit outstanding run
  have hitI : TcpLayerTopTimersTickRtoShape.RtoR2Hit rowI now :=
    (TcpLayerTopTimersTickRtoShape.rtoR2Hit_idleKept hk).mpr hit
  obtain ⟨f1, _, _, _, _, _, _, _, _, f10, _, _, _, _, _, _, _, _, f19, f20, f21⟩ :=
    TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have imore := TcpLayerTopTimersTickRtoShape.idleKept_more hk
  obtain ⟨r2', hrto_sp, hr2_hit, _⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    rowI now (by rw [f10]; exact p2) (by rw [f10]; exact p3) (by rw [f19]; exact p4)
    (by rw [f21]; exact p5) (by rw [f21]; exact p6) (by rw [f20]; exact p7)
    (by rw [f20]; exact p8) (by rw [f20]; exact p9)
  have hr2_eq' : r2 = r2' := ok_inj (hrto_r.symm.trans hrto_sp)
  have hopI : rowI.incarnation.opened = r.opened := imore.2.2.2.2.2.2.2.1
  have hreopI : rowI.reopen = r.reopen := imore.2.2.2.2.2.2.2.2.1
  refine ⟨fun hsr hns hp => ?_, fun hnot => ?_⟩
  · have hlisten := (hr2_hit hitI).2.1 ⟨f1.trans hsr, by rw [hreopI]; exact hns,
      by rw [hopI]; exact hp⟩
    obtain ⟨_, rowL, _, hla', hrowL, _⟩ :=
      TcpLayerTopTimersTickRto.listen_again_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
    have hr2'_eq : r2' = rowL := ok_inj (hlisten.symm.trans hla')
    rw [hrow_st_eq, hr2_eq', hr2'_eq, hrowL]
  · obtain ⟨_, _, hr2_cl⟩ := (hr2_hit hitI).2.2 (by
      rintro ⟨hsrI, hsp⟩
      apply hnot
      refine ⟨f1.symm.trans hsrI, ?_⟩
      rcases hsp with hs | hp
      · rw [hreopI] at hs; exact Or.inl hs
      · rw [hopI] at hp; exact Or.inr hp)
    rw [hrow_st_eq, hr2_eq', hr2_cl]

/-- Full 8-way due-tick `RowsInvPlus` dispatch mirroring `tick_row_due_records`:
covers `TwDue`, `IdleUt`, `ReturnTw`, `ReturnListen`, `CloseR2`, `TickRtoBackoff`,
`TickEcnRelease` (`.None` and `.Deferred`), and `TickCalm`. -/
theorem tick_row_due_records_plus {s s' : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn} {closed : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (tick : Tcp.tick_row_for_take mem s i s.clock = ok (closed, s'))
    (due : TcpLayerTopTimersTickEarly.TickDue r s.clock)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
    TickRowRecordsPlus laws config key s' cs l h (slotRecordId i r) s.clock := by
  have inputs := TcpLayerTopTimersTickRecordInputs.tickRecordInputsCs_of_rowsInvPlus
    (clk := s.clock) rel reads rows present
  have calmOut (calm : TcpLayerTopTimersTickCalm.TickCalm
      { r with now := if s.clock > r.now then s.clock else r.now } s.clock) :
      TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key s l h i r s.clock closed s' ∧
      TickRowRecordsPlus laws config key s' cs l h (slotRecordId i r) s.clock := by
    obtain ⟨out, kept, newRows, newNotBefore, newDue⟩ :=
      tick_row_out_calm_plus rel reads rows notBefore dueBefore rfl present due calm tick
    refine ⟨out, [], ?_, ?_, ?_, cs, ?_, ?_, ?_, ?_, (fun _ _ => rfl), ?_⟩
    · simpa only [List.append_nil] using kept
    · intro _ found; cases found
    · intro _ found; cases found
    · simpa only [List.append_nil] using reads
    · simpa only [List.append_nil] using newRows
    · simpa only [List.append_nil] using newNotBefore
    · simpa only [List.append_nil] using newDue
    · intro hrec; simpa only [List.append_nil] using hrec
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv due
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i =
      ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead
    rw [readMut, ok_inj slotRead]
  obtain ⟨row, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  by_cases tw : TcpLayerTopTimersTickReturnRun.TwDue r s.clock
  · have hH := TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
      reads rows.1 notBefore dueBefore rel rfl present (Or.inl tw) tick
    have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
      obtain ⟨_, _, _, _, _, _, r0, slot0, _, stateCases⟩ := hH.1
      intro r' hslot'
      obtain ⟨_, _, _, hr0⟩ := slot0
      obtain ⟨_, _, _, hr'⟩ := hslot'
      obtain rfl := Option.some.inj (ok_inj (hr0.symm.trans hr'))
      rcases stateCases with _ | hcl | ⟨hsr, _⟩
      · obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
          TcpLayerTopTimersTickCloseRow.tick_premises inv four
        have hspec := TcpLayerTopTimersTickRto.output_tick_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          r s.clock p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
        obtain ⟨row', htick_sp, _, htw_cl, _⟩ := hspec
        obtain rfl := ok_inj (run.symm.trans htick_sp)
        have hdue_raw : (r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val) ∨
            (s.clock = seq.FAR ∧ r.incarnation.tw_at_far = true) := by
          rcases due with hw | ⟨_, reached | far⟩
          · exact Or.inl hw
          · have leWait : r.timers.wake.val ≤ r.timers.time_wait.val := by
              rw [inv.timers_wake_eq]
              exact (Nat.min_le_right ..).trans ((Nat.min_le_right ..).trans (Nat.min_le_left ..))
            exact Or.inl ⟨leWait.trans reached.1, Nat.lt_of_le_of_lt leWait reached.2⟩
          · exact Or.inr far
        have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
          unfold TcpLayerTopTimersTickTake.TickRun
          simp only [hdue_raw, ↓reduceIte]
          exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
        have hcl_st : ¬ HasFourTuple row.state :=
          TcpLayerTopRowsInvPlusTimers.closed_of_close_row (htw_cl tw)
        have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
          rw [tw.1]; rfl
        have ht_eq := tick
        rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
          hnb] at ht_eq
        simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
        obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
        have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
        rw [← hs'_eq] at hr0
        obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr0))
        exact hcl_st
      · rw [hcl]; exact id
      · rw [tw.1] at hsr; cases hsr
    exact TcpLayerTopRowsInvPlusTimers.tick_row_out_close_with_timing_plus present hH rows.2 hgone
  · have wake : r.timers.wake.val ≤ s.clock.val ∧ r.timers.wake.val < seq.FAR.val :=
      due.resolve_right tw
    by_cases idle : (r.user_timeout_at.val ≤ s.clock.val ∧ r.user_timeout_at.val < seq.FAR.val) ∨
        TcpLayerTopTimersTickRow.idleUtAtFar r s.clock
    · have hH := TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        reads rows.1 notBefore dueBefore rel rfl present (Or.inr ⟨wake, tw, idle⟩) tick
      have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
        intro r' hslot'
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ :=
          TcpLayerTopTimersTickCloseRow.tick_premises inv four
        have hspec := TcpLayerTopTimersTickRto.output_tick_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          r s.clock p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
        obtain ⟨row', htick_sp, _, _, hwake_sp⟩ := hspec
        obtain rfl := ok_inj (run.symm.trans htick_sp)
        obtain ⟨closedI, rowI, hidl, hcl_true, _⟩ := hwake_sp ⟨wake, tw⟩
        have hnow_eq : (if r.now.val < s.clock.val then s.clock else r.now) = s.clock := by
          have := inv.row_now_le; split <;> [rfl; exact UScalar.eq_of_val_eq (by omega)]
        obtain ⟨cl2, rI2, hidl_sp, htrue_sp, hfalse_sp⟩ := TcpLayerTopTimersTickRow.idle_due_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          ({ r with now := if r.now.val < s.clock.val then s.clock else r.now, owes := true } : conn.Conn Bf Rn)
          s.clock p1
          (by simpa [hnow_eq, keepAliveDeadline, userTimeoutDeadline] using p10)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hidl.symm.trans hidl_sp))
        cases closedI with
        | false =>
          obtain ⟨⟨hut, hfar⟩, _⟩ := hfalse_sp rfl
          rcases idle with h1 | h2
          · exact (hut h1).elim
          · exact (hfar (by simpa [TcpLayerTopTimersTickRow.idleUtAtFar, hnow_eq] using h2)).elim
        | true =>
          obtain rfl := hcl_true rfl
          obtain ⟨_, _, hrow_eq⟩ := (htrue_sp rfl).2
          have hrow_closed : row.state = .Closed := by rw [hrow_eq]
          have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
            unfold TcpLayerTopTimersTickTake.TickRun
            simp only [Or.inl wake, ↓reduceIte]
            exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
          have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
            rw [hrow_closed]; cases r.state <;> rfl
          have ht_eq := tick
          rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
            hnb] at ht_eq
          simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
          obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
          have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
          obtain ⟨_, _, _, hr'⟩ := hslot'
          rw [← hs'_eq] at hr'
          obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
          rw [hrow_closed]; exact id
      exact TcpLayerTopRowsInvPlusTimers.tick_row_out_close_with_timing_plus present hH rows.2 hgone
    · have noIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose r s.clock :=
        ⟨fun x => idle (Or.inl x), fun x => idle (Or.inr x)⟩
      by_cases retransmit : r.timers.retransmit.val ≤ s.clock.val ∧
          r.timers.retransmit.val < seq.FAR.val
      · by_cases outstanding : r.send.una.val < r.send.max.val
        · by_cases hit : TcpLayerTopTimersTickRtoShape.RtoR2Hit r s.clock
          · obtain ⟨hr2_listen_st, hr2_close_st⟩ :=
              tick_r2_post_state inv four tw wake noIdle retransmit outstanding hit run
            by_cases synReceived : r.state = .SynReceived
            · have returnDue : TcpLayerTopTimersTickReturnRun.ReturnDue r s.clock :=
                ⟨synReceived, wake, noIdle, retransmit, outstanding, hit⟩
              by_cases saved : r.reopen.from_tw = true ∧ r.reopen.saved.isSome = true
              · have hH := TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_with_timing_records
                  rel reads rows.1 notBefore dueBefore rfl present ⟨returnDue, saved⟩
                  (inputs.2.1 four outstanding hit).1 tick
                obtain ⟨out, es, kept, atNow, own, _, cs', postReads, postReadsRows, postNb, postDue,
                  off, _, timed⟩ :=
                  TcpLayerTopRowsInvPlusReturns.tick_row_out_return_tw_with_timing_plus
                    present hH rows.2 (fun r' _ _ _ hr' tw' hL _ savedEst => by
                      have hrunT : TcpLayerTopTimersTickTake.TickRun
                          mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                        unfold TcpLayerTopTimersTickTake.TickRun
                        simp only [Or.inl wake, ↓reduceIte]
                        exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                      have hpre := TcpLayerTopRowsInvPlusReturns.runPre_of_slotInv inv four
                      have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
                        unfold TcpLayerTopTimersTickTake.backToListen
                        rcases TcpLayerTopRowsInvPlusReturns.return_tw_run_state inv.row_now_le hpre
                            ⟨returnDue, saved⟩ run with hst | hst <;>
                          rw [hst] <;> simp
                      have ht_eq := tick
                      rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back
                        mutable hrunT, hnb] at ht_eq
                      simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
                      obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                      have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row)
                        mutable
                      obtain ⟨_, _, _, hr0⟩ := hr'
                      rw [← hs'_eq] at hr0
                      obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr0))
                      exact TcpLayerTopRowsInvPlusReturns.rowRecords_return_tw_of_run rows.1 inv present
                        inv.row_now_le ⟨returnDue, saved⟩ run tw' hL savedEst)
                exact ⟨out, es, kept, atNow, own, cs', postReads, postReadsRows, postNb, postDue, off, timed⟩
              · by_cases passive : r.opened = conn.Opened.Passive
                · have hH := TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                    rel reads rows.1 notBefore dueBefore rfl present ⟨returnDue, saved, passive⟩
                    (inputs.2.1 four outstanding hit).1 tick
                  have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
                    intro r' hslot'
                    have hrow_st : row.state = .Listen := hr2_listen_st synReceived saved passive
                    have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                      unfold TcpLayerTopTimersTickTake.TickRun
                      simp only [Or.inl wake, ↓reduceIte]
                      exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                    have hbtl : TcpLayerTopTimersTickTake.backToListen r.state row.state = true := by
                      rw [synReceived, hrow_st]; rfl
                    have ht_eq := tick
                    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
                      hbtl] at ht_eq
                    simp only [↓reduceIte] at ht_eq
                    obtain ⟨⟨clS, sSet⟩, hset, ht_eq⟩ := bind_ok_inv ht_eq
                    simp only [uncurry_apply_pair] at ht_eq
                    obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                    obtain ⟨cnt0, hcnt0, hlt0, _⟩ := present
                    obtain ⟨sameCntB, readBackB⟩ := laws.rows.2.1 s.rows i r back mutable row
                    have hslotB : SlotSome mem { s with rows := back (some row) } i row :=
                      ⟨cnt0, sameCntB.trans hcnt0, hlt0, by
                        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) i = _
                        rw [readBackB]; simp⟩
                    by_cases hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem
                        { s with rows := back (some row) } i row.ends.local_port row.bound
                    · obtain ⟨_, rowCl, _, hclRow, _⟩ := TcpLayerTopTimersTickRow.close_row_spec
                        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
                      obtain ⟨backCl, mutCl, hsetCl⟩ :=
                        TcpLayerTopHandshakeSynRecvSettle.settle_listen_close_spec laws
                          { s with rows := back (some row) } i row rowCl hslotB hconf hclRow
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hsetCl.symm.trans hset))
                      obtain ⟨_, readCl⟩ := laws.rows.2.1 (back (some row)) i row backCl mutCl rowCl
                      obtain ⟨_, _, _, hr'⟩ := hslot'
                      rw [← hs'_eq] at hr'
                      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backCl (some rowCl)) i = _ at hr'
                      rw [readCl] at hr'; simp at hr'
                      subst hr'
                      exact TcpLayerTopRowsInvPlusTimers.closed_of_close_row hclRow
                    · have hsetKp := TcpLayerTopHandshakeSynRecvSettle.settle_listen_keep_spec laws
                        { s with rows := back (some row) } i row hslotB hconf
                      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj (hsetKp.symm.trans hset))
                      obtain ⟨_, _, _, hr'⟩ := hslot'
                      rw [← hs'_eq] at hr'
                      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) i = _ at hr'
                      rw [readBackB] at hr'; simp at hr'
                      subst hr'
                      rw [hrow_st]; exact id
                  obtain ⟨out, es, kept, atNow, own, _, rest⟩ :=
                    TcpLayerTopRowsInvPlusTimers.tick_row_out_return_listen_with_timing_plus
                      present hH rows.2 hgone
                  exact ⟨out, es, kept, atNow, own, rest⟩
                · have hH := TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                    reads rows.1 notBefore dueBefore rel rfl present wake noIdle retransmit outstanding hit
                    (inputs.2.1 four outstanding hit).2
                    (by rintro ⟨_, savedOrPassive⟩; exact savedOrPassive.elim saved passive) tick
                  have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
                    intro r' hslot'
                    have hrow_st : row.state = .Closed := hr2_close_st
                      (by rintro ⟨_, savedOrPassive⟩; exact savedOrPassive.elim saved passive)
                    have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                      unfold TcpLayerTopTimersTickTake.TickRun
                      simp only [Or.inl wake, ↓reduceIte]
                      exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                    have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
                      rw [hrow_st]; cases r.state <;> rfl
                    have ht_eq := tick
                    rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
                      hnb] at ht_eq
                    simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
                    obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                    have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
                    obtain ⟨_, _, _, hr'⟩ := hslot'
                    rw [← hs'_eq] at hr'
                    obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
                    rw [hrow_st]; exact id
                  exact TcpLayerTopRowsInvPlusTimers.tick_row_out_r2_with_timing_plus
                    present hH rows.2 hgone
            · have hH := TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                reads rows.1 notBefore dueBefore rel rfl present wake noIdle retransmit outstanding hit
                (inputs.2.1 four outstanding hit).2
                (by rintro ⟨same, _⟩; exact synReceived same) tick
              have hgone : ∀ r', SlotSome mem s' i r' → ¬ HasFourTuple r'.state := by
                intro r' hslot'
                have hrow_st : row.state = .Closed := hr2_close_st
                  (by rintro ⟨same, _⟩; exact synReceived same)
                have hrunT : TcpLayerTopTimersTickTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst r s.clock row := by
                  unfold TcpLayerTopTimersTickTake.TickRun
                  simp only [Or.inl wake, ↓reduceIte]
                  exact (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ r s.clock).trans run
                have hnb : TcpLayerTopTimersTickTake.backToListen r.state row.state = false := by
                  rw [hrow_st]; cases r.state <;> rfl
                have ht_eq := tick
                rw [TcpLayerTopTimersTickTake.tick_row_for_take_spec mem s i s.clock r row back mutable hrunT,
                  hnb] at ht_eq
                simp only [Bool.false_eq_true, ↓reduceIte] at ht_eq
                obtain ⟨_, hs'_eq⟩ := Prod.mk.inj (ok_inj ht_eq)
                have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row) mutable
                obtain ⟨_, _, _, hr'⟩ := hslot'
                rw [← hs'_eq] at hr'
                obtain rfl := Option.some.inj (ok_inj (hup.at_row.symm.trans hr'))
                rw [hrow_st]; exact id
              exact TcpLayerTopRowsInvPlusTimers.tick_row_out_r2_with_timing_plus
                present hH rows.2 hgone
          · have branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff r s.clock :=
              ⟨tw, wake, noIdle, retransmit, outstanding, hit⟩
            have wf := inv.slot_wf.connected
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
              inc, latest, _, _⟩ := wf four
            obtain ⟨init, last⟩ := List.getLast?_eq_some_iff.mp latest
            obtain ⟨out, _, _, _, _, kept, atNow, own, _, timed, cs', postReads,
              postRows, postNotBefore, postDue, otherRecords⟩ :=
                tick_row_out_backoff_plus rel reads rows notBefore dueBefore present mutable last
                  branch run tick (inputs.1 branch init inc last).1 (inputs.1 branch init inc last).2
            exact ⟨out, _, kept, atNow, own, cs', postReads, postRows,
              postNotBefore, postDue, otherRecords, timed⟩
        · by_cases held : r.ecn.timer_hold = true
          · have release : TcpLayerTopTimersTickEcnShape.TickEcnRelease r s.clock :=
              ⟨tw, wake, noIdle.1, retransmit, outstanding, held⟩
            cases marker : r.retrans.first_handoff with
            | None =>
              have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                r s.clock).trans run
              obtain ⟨out, es, kept, atNow, own, timed, _, cs', postReads,
                postRows, postNotBefore, postDue, otherRecords, _, _, _⟩ :=
                  tick_row_out_ecn_release_plus rel reads rows notBefore dueBefore rfl present
                    mutable release marker bumped tick
              exact ⟨out, es, kept, atNow, own, cs', postReads, postRows,
                postNotBefore, postDue, otherRecords, timed⟩
            | Deferred =>
              by_cases dueDef : TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue r s.clock
              · exact deferred.heldExpiry s s' cs l h i r closed rel reads rows notBefore dueBefore
                  present ⟨⟨release, marker⟩, dueDef⟩ tick
              · obtain ⟨out, es, _, records⟩ := deferred.heldFuture s s' cs l h i r closed rel reads
                  rows notBefore dueBefore present ⟨⟨release, marker⟩, dueDef⟩ tick
                exact ⟨out, es, records⟩
          · have noHold : r.ecn.timer_hold = false := Bool.eq_false_iff.mpr held
            exact deferred.unheld s s' cs l h i r closed rel reads rows notBefore dueBefore present
              ⟨tw, wake, noIdle, retransmit, outstanding, noHold⟩ tick
      · apply calmOut
        change TcpLayerTopTimersTickCalm.TickCalm r s.clock
        exact ⟨tw, fun _ => ⟨noIdle.1, noIdle.2, retransmit⟩⟩

/-- `RowsInvPlus` upgrade of `offer_after_tick_records`. -/
theorem offer_after_tick_records_plus {s : Tcp M Bf Rn Rw Ow} {now : U64}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i r)
    (wake : r.timers.wake.val ≤ s.clock.val ∧ TcpLayerTier1.offerWakeActive r = true)
    (ready : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    ∃ ticked planned back,
      Tcp.offer_after_tick mem s i (TcpLayerStepClock.clockAt now) s.clock =
        TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned back ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, back) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s ticked i ∧
      TickRowRecordsPlus laws config key ticked cs l h (slotRecordId i r) s.clock := by
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have wakeCases := TcpLayerTopTimersProgress.offerWakeDue_cases wake.1 wake.2
  have due : TcpLayerTopTimersTickEarly.TickDue r s.clock :=
    wakeCases.imp id (fun h => ⟨h.1, Or.inr h.2⟩)
  obtain ⟨_, _, _, ticked, native, read, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv present due
  obtain ⟨out, records⟩ :=
    tick_row_due_records_plus rel reads rows notBefore dueBefore present tick due deferred
  obtain ⟨_, _, _, _, tickFrame, _, planned, plannedSlot, _, _⟩ := out
  have ⟨_, _, _, observed⟩ := plannedSlot
  obtain ⟨_, back, again, mutable⟩ := laws.rows.1 ticked.rows i
  rw [observed] at again
  cases ok_inj again
  exact ⟨ticked, planned, back,
    TcpLayerTopTimersProgress.offer_after_tick_of_row_tick mem laws.rows read
      (wakeCases.imp id And.right) ready native
      tick mutable, plannedSlot, mutable, tickFrame, records⟩

/-- `RowsInvPlus` upgrade of `offer_due_records`. -/
theorem offer_due_records_plus {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rows : RowsInvPlus mem laws config key s cs l)
    (notBefore : NotBeforeInv mem laws s cs l) (dueBefore : DueInv mem laws s cs l)
    (present : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (wake : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true)
    (ready : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (deferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    let eff := effNow s now
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack,
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem { s with clock := eff } ticked i ∧
      TickRowRecordsPlus laws config key ticked cs (l ++ clockEvents) h (slotRecordId i row) eff ∧
      (tcpHostForm config.receive_bytes key).At t clockEvents ∧
      Machines.Calls.OnTime (tcpHostForm config.receive_bytes key) l clockEvents t t := by
  dsimp only
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  obtain ⟨sameCount, writeReads⟩ := laws.rows.2.1 s.rows i row back mutable row
  obtain ⟨count, counted, inside, selected⟩ := present
  have sameRead (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
    rw [writeReads j]
    split
    · rename_i same; simpa only [same] using selected.symm
    · rfl
  have observed : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := ⟨rfl, sameCount, sameRead⟩
  obtain ⟨writtenRel, writtenRows, writtenNotBefore, writtenDue⟩ :=
    TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
      observed rel reads rows notBefore dueBefore
  let clocked := stepped written now
  obtain ⟨_, rowsSame, clockSame, _, clockedRel, clockedReads, clockedRows0, clockedNotBefore,
    clockedDue, atClock, timely⟩ := TcpLayerTopTimersReset.step_clock_rel_with_reads now
      writtenRel reads writtenRows.1 writtenNotBefore writtenDue
  have clockedRows : RowsInvPlus mem laws config key clocked cs
      (l ++ (if TcpLayerStepClock.clockAt now > written.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) :=
    ⟨clockedRows0, recordsInv_of_rows writtenRows.2
      (by rw [rowsSame]) (fun j => by rw [rowsSame])⟩
  have clockedEq : clocked = { written with clock := effNow s now } := by
    unfold clocked stepped effNow
    change (if TcpLayerStepClock.clockAt now > s.clock then { written with clock := TcpLayerStepClock.clockAt now } else written) =
      { written with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock }
    split <;> rfl
  have clockedSlot : SlotSome mem clocked i row := by
    unfold SlotSome
    rw [show clocked.rows = written.rows from rowsSame, sameCount, sameRead i]
    exact ⟨count, counted, inside, selected⟩
  obtain ⟨ticked, planned, planBack, tail, slot, writer, frame, records⟩ :=
    offer_after_tick_records_plus (now := now) clockedRel clockedReads clockedRows clockedNotBefore
      clockedDue clockedSlot (by rw [clockSame]; exact wake) ready deferred
  obtain ⟨_, writtenBack, rowRead, rowWrite⟩ := laws.rows.1 written.rows i
  rw [sameRead i, selected] at rowRead
  cases ok_inj rowRead
  have callAtClock : Tcp.offer_after_tick mem clocked i (TcpLayerStepClock.clockAt now) clocked.clock =
      Tcp.offer_after_tick mem written i (TcpLayerStepClock.clockAt now) (effNow s now) := by
    rw [clockedEq]
    exact TcpLayerTopTimersProgress.offer_after_tick_clock_update mem now _ rowWrite
  have call := (TcpLayerTopTimersProgress.offer_of_active_wake mem now mutable wake.1 wake.2).trans
    (callAtClock.symm.trans tail)
  change TcpLayerTopTimersTickRelOut.TickFrame mem clocked ticked i at frame
  rw [clockedEq] at frame
  have originalFrame : TcpLayerTopTimersTickRelOut.TickFrame mem
      { s with clock := effNow s now } ticked i :=
    { clock := frame.clock, key_eq := frame.key_eq, turn := frame.turn, owed := frame.owed,
      owed_start := frame.owed_start, owed_len := frame.owed_len, deferred_mask := frame.deferred_mask,
      deferred_at := frame.deferred_at, prepared := frame.prepared, built := frame.built,
      count := frame.count.trans sameCount, other := fun j different => (frame.other j different).trans (sameRead j) }
  rw [clockSame] at records
  exact ⟨ticked, planned, planBack, call, slot, writer, originalFrame, records, atClock, timely⟩

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersOfferRow.DueOfferReceipt`. -/
def DueOfferReceiptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (now : U64),
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back) →
    (row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true) →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    let eff := effNow s now
    let r := tcpHostForm config.receive_bytes key
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack esTick cs',
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      ticked.clock = eff ∧
      TcpTopRel mem laws config key ticked ((l ++ clockEvents) ++ esTick) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog ((l ++ clockEvents) ++ esTick)) cs' ∧
      RowsInvPlus mem laws config key ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      NotBeforeInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      DueInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      r.At eff.val esTick ∧
      OnTime r (l ++ clockEvents) esTick eff.val eff.val ∧
      r.At (r.clock l now) clockEvents ∧
      OnTime r l clockEvents (r.clock l now) (r.clock l now)

/-- Close `DueOfferReceiptPlus` from `TickDeferredReceiptPlus`. -/
theorem dueOfferPlus_of_plus_inputs
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config key) :
    DueOfferReceiptPlus mem laws config key := by
  intro s cs l h i row back now rel reads rows notBefore due slot mutable hDue hDef
  obtain ⟨ticked, planned, planBack, hCall, hSlot, hMut, hFrame, hRecords, hAtClk, hOnClk⟩ :=
    offer_due_records_plus now rel reads rows notBefore due slot mutable hDue hDef
      tickDeferred
  obtain ⟨esTick, hRel, hAtTick, _, cs', hReads', hRows', hNb', hDue', _, hOnTick⟩ := hRecords
  have hClock : ticked.clock = effNow s now := by
    simpa only using hFrame.clock
  exact ⟨ticked, planned, planBack, esTick, cs', hCall, hSlot, hMut, hClock,
    hRel, hReads', hRows', hNb', hDue', hAtTick, hOnTick, hAtClk, hOnClk⟩

end RowTickOfferAndPreparePlus

#print axioms tick_row_due_records_plus

#print axioms offer_after_tick_records_plus

#print axioms offer_due_records_plus

#print axioms dueOfferPlus_of_plus_inputs

end TcpLayerTopRowsInvPlusPrepare
