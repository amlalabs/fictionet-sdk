import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Lemmas.Timers.OfferRow.ResumeTotal
import TcpLayer.Lemmas.Timers.OfferRow.StoppedProbeSlot
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Tail.OfferTailSinglePassPlus.SynUnsent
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Prepare.IdleRestart.RestartAfterIdleTotalLocal
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Tail.LossDetectedOfTrace
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Tail.Plan
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Seat
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SlotUpdate
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.OfferRow.BuiltLengthTotal
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvSeatSynIss
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferFreshRecords
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.PlanSynReceived
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Lemmas.PathRetry.Empty
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Output.Probing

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
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Single-pass `plan_row` + `offerTail` classification over `RowsInvPlus` / `TcpTopInvPlus`,
for a row whose clock is the offer's time. -/
theorem offer_tail_single_pass_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (inputs : OfferRowPlusInputs row (effNow s now)) (atTime : row.now = effNow s now)
    (past : ProbePast (effNow s now) row)
    (settled : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    (∃ flags selected nextBuilt length after events,
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
          ok (flags, selected, nextBuilt) ∧
      (flags = 0#u8 ∨ flags = 1#u8) ∧
      (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
        after = { s with rows := back (some selected), clock := effNow s now }) ∧
      (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
        after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
      TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now)) ∨
    (∃ plan restarted,
      user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false ∧
      output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) ∧
      plan.text > 0#u64 ∧
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) ∧
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
          ok (PLAN_AGAIN, restarted, s.built) ∧
      restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
      restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      restarted.owes = true ∧ restarted.reset = .None ∧ restarted.now = row.now) := by
  intro r
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows0, nextNotBefore, nextDue,
    atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows.1 notBefore due
  replace atClock := MadeAt.of_clock atClock
  let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  have nextRows : RowsInvPlus mem laws config key cookieKey deviceMtu (stepped s now) cs (l ++ es) :=
    ⟨nextRows0, recordsInv_of_rows rows.2 (by rw [sameRows]) (fun _ => by rw [sameRows])⟩
  have nextSlot : SlotSome mem (stepped s now) i row := by
    unfold SlotSome; rw [sameRows]; exact slot
  have nextMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (stepped s now).rows i =
      ok (some row, back) := by rwa [sameRows]
  have clockSettled : effNow (stepped s now) now = (stepped s now).clock :=
    TcpLayerStepClock.effNow_of_le _ now (by rw [nextClock, effNow_val]; exact Nat.le_max_left _ _)
  have rowNowLe : row.now.val ≤ (effNow s now).val := by
    have prior := rel.clock_inv.row_now_le i row slot
    rw [effNow_val]; exact prior.trans (Nat.le_max_right _ _)
  have atStepped : row.now = effNow (stepped s now) now :=
    atTime.trans (clockSettled.trans nextClock).symm
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs nextRel.clock_inv nextRel.host_queue
    nextRows.1 nextNotBefore nextDue nextSlot
  have synSpec := TcpLayerTopTimersEmitRow.syn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  by_cases hSeats : row.isn = .Due ∧ (row.state = .SynSent ∨ row.state = .SynReceived) ∧
      row.send.max = row.send.iss
  · exact offer_tail_single_pass_plus_syn_unsent now rel reads rows notBefore due slot mutable owes noReset inputs atTime hSeats
  · -- Branch 2: `syn_unsent = false`.
    have hSynFalse : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false := by
      simpa [hSeats] using synSpec
    have records (four : HasFourTuple row.state) : ∃ inc, RowRecovery row inc ∧ RowReads deviceMtu row inc := by
      obtain ⟨inc, last, _⟩ := (inv.slot_wf.connected four).matched
      have read := (nextRows.2.records i row nextSlot).last inc last
      exact ⟨inc, read.1, read.2.1⟩
    obtain ⟨p, hp⟩ := TcpLayerTopTimersPlan.planOf_total mem laws config key nextRows.1 nextSlot
    cases p with
    | Nothing =>
      left
      have nextRto : HasFourTuple row.state → row.ecn.timer_hold = false → row.send.una.val < row.send.max.val →
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∨
          row.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ (stepped s now).clock.val + max 1000 row.rtt.rto.val := by
        rw [nextClock]; exact inputs.rto
      obtain ⟨_, rel', rows', nb', due', _, _⟩ :=
        TcpLayerTopTimersProgress.offer_tail_planned_nothing_records mem now nextRel nextReads
          nextRows.1 nextNotBefore nextDue nextSlot nextMut clockSettled owes noReset atStepped hSynFalse settled hp nextRto records
      have updateN : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now)
          { stepped s now with rows := back (some { row with owes := false }) }
          i { row with owes := false } := by
        obtain ⟨sameCountN, readBackN⟩ :=
          laws.rows.2.1 (stepped s now).rows i row back nextMut { row with owes := false }
        refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
                 key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
                 count := sameCountN, other := ?_, at_row := ?_ }
        · intro j dj
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some { row with owes := false })) j = _
          rw [readBackN]; simp only [dj, ↓reduceIte]
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some { row with owes := false })) i = _
          rw [readBackN]; simp
      obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
        ⟨rel', rows', nb', due'⟩ nextRows.2 nextSlot updateN rfl
        (fun _ hr0 => rowRecords_of_same_fields hr0 rfl (Nat.le_refl _)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun hss => (hr0.2.1.syn_sent hss).ack_far)
          (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
          rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
          rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
          (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
            ok (0#u8, { row with owes := false }, s.built) := by
        obtain ⟨_, kept, planned⟩ :=
          TcpLayerTopTimersPlan.plan_row_nothing_any_time (key := s.key) (built := s.built) (effNow s now)
            (TcpLayerTopTimersOfferRow.open_edge_fits rows.1 slot) hSynFalse settled hp
        obtain rfl := kept atTime
        exact planned
      have afterEq : ({ stepped s now with rows := back (some { row with owes := false }) } : Tcp M Bf Rn Rw Ow) =
          { s with rows := back (some { row with owes := false }), clock := effNow s now } := by
        unfold stepped effNow; split <;> rfl
      have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu
          { s with rows := back (some { row with owes := false }), clock := effNow s now } (l ++ es) h := by
        rw [← afterEq]
        exact ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.only_logged, relP.opened⟩
      exact ⟨0#u8, { row with owes := false }, s.built, none,
        { s with rows := back (some { row with owes := false }), clock := effNow s now }, es,
        hPlanRun, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩,
        fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
    | Held =>
      left
      obtain ⟨_, _, heldNotSs, _, four⟩ := TcpLayerTopTimersOfferRow.plan_held_four_tuple mem row hp
      have heldNotSr := TcpLayerTopTimersOfferRow.plan_held_not_synReceived mem row hp
      have hPrevFloor : row.timers.persist ≠ seq.FAR →
          ∃ armedAt, armedAt ≤ (effNow (stepped s now) now).val ∧
            min (armedAt + 1) seq.FAR.val ≤ row.timers.persist.val := by
        intro hfin
        have bounds := inv.slot_wf.connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          inc, last, matched, _⟩ := bounds four
        obtain ⟨at_, before, fl⟩ := inv.persist_floor inc
          ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩ hfin
        exact ⟨at_, before.trans (by rw [clockSettled, nextClock]; exact rowNowLe), fl⟩
      have hRtFloor : row.ecn.timer_hold = true → row.timers.retransmit ≠ seq.FAR →
          ∃ armedAt, armedAt ≤ (effNow (stepped s now) now).val ∧
            min (armedAt + 1) seq.FAR.val ≤ row.timers.retransmit.val := by
        intro _ hfin
        have bounds := inv.slot_wf.connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          inc, last, matched, _⟩ := bounds four
        obtain ⟨at_, before, fl⟩ := inv.rto_floor inc
          ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft four, last, matched⟩ hfin
        exact ⟨at_, before.trans (by rw [clockSettled, nextClock]; exact rowNowLe), (min_le_min_right seq.FAR.val
          (Nat.add_le_add_left ((by decide : 1 ≤ 1000).trans (le_rtoFloorOf row)) _)).trans fl⟩
      have hRtoPos : 1 ≤ row.rtt.rto.val := by
        have bounds := inv.slot_wf.connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlo, _⟩ := bounds four
        omega
      obtain ⟨persist, wake, hHold, hSettled, hFloor, hArmed, _, _, hWake, hRmi, hSpent⟩ :=
        TcpLayerTopTimersProgress.offer_tail_held_timers_spec mem (stepped s now) i now row row back false
          owes noReset atStepped hSynFalse rfl settled hp hPrevFloor hRtFloor hRtoPos
      rw [clockSettled] at hHold hFloor hArmed hWake hSpent
      let nextRow : conn.Conn Bf Rn :=
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some nextRow), clock := effNow s now }
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
            ok (0#u8, nextRow, s.built) := by
        simp only [TcpEffect.plan_row_eq, TcpEffect.probing_eq, Aeneas.Std.bind_ok]
        have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Held := hp
        rw [TcpEffect.plan_row_clock atTime, bind_ok, hSynFalse, bind_ok, ite_eq_right (by decide), bind_ok, settled, bind_ok, hPlanEq, bind_ok]
        rw [nextClock] at hHold
        exact hHold.symm ▸ by simp [nextRow, bind_ok]
      have hTail : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, after) :=
        offer_tail_plan_row_none_local now owes noReset hPlanRun
      obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, generation := ?_, cookies := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_,
                 deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
        unfold after stepped; split <;> exact id
      have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
        unfold after stepped; split <;> exact id
      have H_held :=
        TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
          nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl
          (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
          (fun invariant =>
            TcpLayerTopTimersTickFrame.slotInv_host
              (TcpLayerTopTimersOfferRow.slotInv_held mem nextReads nextRows.1 invariant nextSlot noReset hp
                hSettled hFloor hArmed hWake
                (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
                (by rw [nextClock]; exact inputs.rto)
                (atTime.trans nextClock.symm) records nextRel.clock_inv.clock_lt_far
                (by rw [nextClock]; exact past) hSpent settled hHold)
              update.clock hro hao)
          (hdtw := fun _ old _ _ le => old.frame rfl rfl rfl rfl id fun _ =>
            (TcpLayerTopTimersOfferRow.probePast_held inv hp (atTime.trans nextClock.symm) nextRel.clock_inv.clock_lt_far
              (by rw [nextClock]; exact past) hHold).mono le)
      obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
        H_held nextRows.2 nextSlot update rfl
        (fun _ hr0 => rowRecords_of_same_fields
          (hsynTimers := fun _ => TcpLayerTopRowReads.synTimersQuiet_of_state ⟨heldNotSs, heldNotSr⟩) hr0 rfl (Nat.le_refl _)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun hss => (hr0.2.1.syn_sent hss).ack_far)
          (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
          rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
          rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
          (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
      have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h :=
        ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.only_logged, relP.opened⟩
      exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        hTail, plus', atClock, timely⟩
    | Segment plan =>
      have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
      obtain ⟨hRing, hEarly, hShift, hWnd, _, hCold, hTx⟩ := build_inputs_of_slotInv_local inv four
      have hNxt := next_lim_of_slotInv_local inv four
      have hCongMss : row.incarnation.congestion.mss.val ≤ 65535 := by
        have bounds := inv.slot_wf.connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw, _⟩ := bounds four
        exact hcw.1
      have hGuard :
          (∃ cc : conn.Cc,
            let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
            (cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic) ∧
            ((¬ plan.text > 0#u64 ∧ row = row2) ∨
              (plan.text > 0#u64 ∧ ∃ idle rto : U64,
                seq.sub0 (effNow s now) row.incarnation.last_send = ok idle ∧
                conn.Conn.rto_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok rto ∧
                ((¬ idle > rto ∧ row = row2) ∨
                  (idle > rto ∧ output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (false, row2)))))) ∨
          (∃ restarted : conn.Conn Bf Rn,
            plan.text > 0#u64 ∧
            output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) ∧
            plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                ok (PLAN_AGAIN, restarted, s.built) ∧
            restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
            restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
            restarted.owes = true ∧ restarted.reset = .None ∧ restarted.now = row.now) := by
        by_cases hPos : plan.text > 0#u64
        · obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists (effNow s now) row.incarnation.last_send
          obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
          by_cases hgt : idle > rto
          · obtain ⟨reduced, row2, hRest, hFalse, hTrue, _⟩ :=
              restart_after_idle_total_local row (effNow s now) hCongMss
            cases reduced with
            | false =>
              obtain ⟨cc, rfl, epoch⟩ := hFalse rfl
              exact Or.inl ⟨cc, epoch, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inr ⟨hgt, hRest⟩⟩⟩
            | true =>
              obtain ⟨hcw, hme, how, hrs, hnw⟩ := hTrue rfl
              have hPlanAgain : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                    ok (PLAN_AGAIN, row2, s.built) := by
                simp only [TcpEffect.plan_row_eq]
                rw [TcpEffect.plan_row_clock atTime, bind_ok]
                simp only [hSynFalse, settled, bind_ok, Bool.false_eq_true, ↓reduceIte]
                have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
                rw [hPlanEq, bind_ok]
                simp only [hPos, ↓reduceIte, hidle, hrto, hgt, hRest, bind_ok, uncurry_apply_pair]
              exact Or.inr ⟨row2, hPos, hRest, hPlanAgain, hcw, hme, by rwa [owes] at how, by rwa [noReset] at hrs, hnw⟩
          · exact Or.inl ⟨row.incarnation.cc, fun _ => rfl, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inl ⟨hgt, rfl⟩⟩⟩
        · exact Or.inl ⟨row.incarnation.cc, fun _ => rfl, Or.inl ⟨hPos, rfl⟩⟩
      rcases hGuard with ⟨cc, epoch, hCont⟩ | ⟨restarted, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2, hnw2⟩
      · left
        let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
        have hStay : ({ row2 with now := effNow s now } : conn.Conn Bf Rn) = row2 :=
          congrArg (fun t => ({ row2 with now := t } : conn.Conn Bf Rn)) atTime.symm
        have hBuildPlan : ∃ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob := by
          refine TcpLayerTopTimersOfferRow.build_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws)
            { row2 with now := effNow s now } plan hRing hEarly hShift hWnd
            hNxt
        have finishNowBump :
            (∀ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob →
              match ob with
              | none => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                    ok (0#u8, { row2 with now := effNow s now }, s.built)
              | some b => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                    ok (1#u8, { row2 with now := effNow s now }, b)) →
            ∃ flags selected nextBuilt length after events,
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                  ok (flags, selected, nextBuilt) ∧
              (flags = 0#u8 ∨ flags = 1#u8) ∧
              (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
                after = { s with rows := back (some selected), clock := effNow s now }) ∧
              (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
                after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
              TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
              TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
              MadeAt r (r.clock l now) events ∧
              OnTime r l events (r.clock l now) (r.clock l now) := by
          intro hPlanBranch
          obtain ⟨ob, hob⟩ := hBuildPlan
          let nextRow : conn.Conn Bf Rn := { row2 with now := effNow s now }
          obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
          obtain ⟨sameCountCC, readBackCC⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut row2
          let sCC : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some row2) }
          have updCC : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) sCC i row2 := by
            refine { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl,
                     key_eq := rfl, turn := rfl, deferred_mask := rfl, deferred_at := rfl,
                     count := sameCountCC, other := ?_, at_row := ?_ }
            · intro j dj
              change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row2)) j = _
              rw [readBackCC]; simp only [dj, ↓reduceIte]
            · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row2)) i = _
              rw [readBackCC]; simp
          have H_cc :=
            TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
              nextNotBefore nextDue nextSlot updCC id id rfl rfl rfl rfl rfl rfl rfl rfl
              (fun _ matched => rmi_update_cc_local matched cc epoch)
              (fun invariant => slotInv_update_cc_local invariant cc epoch)
          obtain ⟨relCC, rowsCC, nbCC, dueCC⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same
            H_cc nextRows.2 nextSlot updCC rfl
            (fun _ hr0 => rowRecords_of_same_fields hr0 rfl (Nat.le_refl _)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
              (fun hss => (hr0.2.1.syn_sent hss).ack_far)
              (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
              rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
              rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
              (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
          obtain ⟨cntN, hCntN, hLtN, _⟩ := nextSlot
          have slotCC : SlotSome mem sCC i row2 :=
            ⟨cntN, sameCountCC.trans hCntN, hLtN, updCC.at_row⟩
          cases ob with
          | none =>
            let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some nextRow), clock := effNow s now }
            have update : TcpLayerTopTimersTickFrame.SlotUpdate mem sCC after i nextRow := by
              refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                       key_eq := ?_, generation := ?_, cookies := ?_, device_mtu := ?_, turn := ?_,
                       deferred_mask := ?_, deferred_at := ?_,
                       count := sameCount.trans sameCountCC.symm, other := ?_, at_row := ?_ }
              all_goals first
                | intro j dj
                  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j =
                    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row2)) j
                  rw [readBack, readBackCC]; simp only [dj, ↓reduceIte]
                | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
                  rw [readBack]; simp
                | unfold after sCC stepped; split <;> rfl
            have keptPlus := rel_row_now_bump_plus relCC nextReads rowsCC nbCC dueCC slotCC update
              (by unfold after sCC stepped; split <;> exact id) (by unfold after sCC stepped; split <;> exact id)
              rowNowLe (by rw [show sCC.clock = (stepped s now).clock from rfl, nextClock])
            exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanBranch none hob, Or.inl rfl,
              fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
              offer_tail_plan_row_none_local now owes noReset (hPlanBranch none hob), keptPlus, atClock, timely⟩
          | some built =>
            obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              nextRow plan built hCold hTx hob
            let after : Tcp M Bf Rn Rw Ow :=
              { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
            have update : TcpLayerTopTimersTickFrame.SlotUpdate mem sCC after i nextRow := by
              refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                       key_eq := ?_, generation := ?_, cookies := ?_, device_mtu := ?_, turn := ?_,
                       deferred_mask := ?_, deferred_at := ?_,
                       count := sameCount.trans sameCountCC.symm, other := ?_, at_row := ?_ }
              all_goals first
                | intro j dj
                  change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j =
                    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row2)) j
                  rw [readBack, readBackCC]; simp only [dj, ↓reduceIte]
                | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
                  rw [readBack]; simp
                | unfold after sCC stepped; split <;> rfl
            have keptPlus := rel_row_now_bump_plus relCC nextReads rowsCC nbCC dueCC slotCC update
              (by unfold after sCC stepped; split <;> exact id) (by unfold after sCC stepped; split <;> exact id)
              rowNowLe (by rw [show sCC.clock = (stepped s now).clock from rfl, nextClock])
            exact ⟨1#u8, nextRow, built, some len, after, es, hPlanBranch (some built) hob, Or.inr rfl,
              fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
              fun _ => ⟨len, hlen, rfl, rfl⟩,
              offer_tail_plan_row_some_local now owes noReset (hPlanBranch (some built) hob) hlen, keptPlus, atClock, timely⟩
        by_cases hEarlier : plan.seq < row2.send.max
        · by_cases hHeld : (((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) ||
              TcpEffect.probing row2) = true
          · obtain ⟨allow, hCheck, hBlocked, -⟩ :=
              TcpLayerRetransAllowed.retransmission_allowed_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row2 plan.flags (effNow s now)
            cases allow with
            | true =>
              apply finishNowBump
              intro ob hob
              rw [hStay] at hob
              cases ob <;> (
                rw [hStay]
                simp only [TcpEffect.plan_row_eq]
                rw [TcpEffect.plan_row_clock atTime, bind_ok]
                simp only [hSynFalse, settled, bind_ok, Bool.false_eq_true, ↓reduceIte]
                have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
                rw [hPlanEq, bind_ok]
                rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
                · have hrow2 : row2 = row := hreq.symm
                  rw [hrow2] at hEarlier hHeld hCheck hob ⊢
                  simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, TcpEffect.probing_eq, hHeld, hCheck,
                    uncurry_apply_pair, hob, ite_self]
                · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
                  · have hrow2 : row2 = row := hreq.symm
                    rw [hrow2] at hEarlier hHeld hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, lift, bind_ok, TcpEffect.probing_eq, hHeld, hCheck,
                      uncurry_apply_pair, hob, ite_self]
                  · dsimp only [row2] at hEarlier hHeld hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                      Bool.false_eq_true, hEarlier, lift, TcpEffect.probing_eq, hHeld, hCheck, hob, ite_self])
            | false =>
              obtain ⟨wake, whenReached, whenNotReached, hDeniedPlan⟩ :=
                TcpLayerTopTimersEmitRow.plan_row_denied_shape
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row row2 s.key s.built (effNow s now) false plan
                  atTime hSynFalse rfl settled hp hCont hEarlier hHeld hCheck
              have flight : row2.send.una.val < row2.send.max.val ∨
                  (¬ plan.text > 0#u64 ∧ TcpEffect.probing row = true ∧ TcpEffect.askDue row = true) :=
                TcpLayerTopTimersOfferRow.flight_or_probe (row := row) inv four hp hHeld hEarlier
              let reached : Prop := row2.timers.persist.val ≤ (effNow s now).val ∧ row2.timers.persist.val < seq.FAR.val
              let current : conn.Conn Bf Rn :=
                { row2 with
                  incarnation.timers := { row2.timers with
                    persist := if reached then seq.FAR else row2.timers.persist,
                    wake := wake } }
              have deniedPast : ProbePast (stepped s now).clock current := by
                rw [nextClock]
                exact TcpLayerTopTimersOfferRow.probePast_denied (row := row2) (past.frame rfl id rfl rfl rfl (.inl rfl))
              obtain ⟨ackOpt, hAckRun, hAckSome⟩ := TcpLayerTopTimersPlan.plan_ack_total
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst current
              have hClkEq : (if effNow s now > current.now then effNow s now else current.now) = current.now := by
                rw [show current.now = effNow s now from atTime, ite_self]
              cases ackOpt with
              | none =>
                have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                      ok (0#u8, { current with owes := false }, s.built) := by
                  rw [hDeniedPlan, hAckRun, bind_ok]
                have hNoAckOwed : row2.state ≠ .Closed → row2.state ≠ .Listen → row2.state ≠ .SynSent →
                    row2.ack_owed = false := by
                  intro h1 h2 h3
                  cases ha : row2.ack_owed with
                  | false => rfl
                  | true =>
                    obtain ⟨p', hp'⟩ := hAckSome ha h1 h2 h3
                    cases hp'
                let nextRow : conn.Conn Bf Rn := { current with owes := false }
                let after : Tcp M Bf Rn Rw Ow :=
                  { s with rows := back (some nextRow), clock := effNow s now }
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                  refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                           key_eq := ?_, generation := ?_, cookies := ?_, device_mtu := ?_, turn := ?_,
                           deferred_mask := ?_, deferred_at := ?_,
                           count := sameCount, other := ?_, at_row := ?_ }
                  all_goals first
                    | intro j dj
                      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j = _
                      rw [readBack]; simp only [dj, ↓reduceIte]
                    | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
                      rw [readBack]; simp
                    | unfold after stepped; split <;> rfl
                have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                  unfold after stepped; split <;> exact id
                have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                  unfold after stepped; split <;> exact id
                have hRmiNoAck : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local (rmi_update_cc_local matched cc epoch)
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).1
                have hRmiNoAck2 : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row2) row2 inc →
                    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row2) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local matched
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).1
                have H_den :=
                  TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
                    nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiNoAck
                    (fun invariant => by
                      have invEq : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId i row2)) key cookieKey deviceMtu cs (l ++ es) (effNow s now)
                          (stepped s now).reports_owed (stepped s now).advice_owed i row2 := by
                        rw [nextClock] at invariant
                        exact slotInv_update_cc_local invariant cc epoch
                      refine TcpLayerTopTimersTickFrame.slotInv_host ?_ rfl hro hao
                      rcases flight with hUnaLtMax | ⟨noText, probing, asks⟩
                      · exact TcpLayerTopTimersOfferRow.slotInv_denied_no_ack mem nextReads invEq noReset four hUnaLtMax
                          hNoAckOwed whenReached whenNotReached hRmiNoAck2
                          inputs.rto (fun _ last syn => ((nextRows.reads nextSlot last).syn_sent syn).hold_clear)
                          (fun _ last state una member mark =>
                            (((nextRows.reads nextSlot last).synack_ack state una).1 member mark))
                          (fun _ last notTw member =>
                            ((nextRows.reads nextSlot last).synack_head four notTw).before_fin member)
                          (hBlocked rfl)
                      · have same : row2 = row := (hCont.resolve_right fun text => noText text.1).2.symm
                        exact TcpLayerTopTimersOfferRow.slotInv_stopped_probe nextReads nextRows.1 (by rw [same]; exact nextSlot)
                          invEq (fun e found t time =>
                            (nextRel.clock_inv.host_time_le e found t time).trans_eq (congrArg UScalar.val nextClock)) noReset atTime
                          (by rw [same]; exact past) (by rw [same]; exact records) (by rw [same]; exact hp) hEarlier
                          (by rw [same]; exact probing) (by rw [same]; exact asks) hNoAckOwed
                            (hBlocked rfl) whenReached whenNotReached
                          hRmiNoAck2)
                    (hdtw := fun _ old _ _ le => old.frame rfl rfl rfl rfl id fun _ => deniedPast.mono le)
                obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same_last
                  H_den nextRows.2 nextSlot update rfl
                  (fun inc last hr0 => rowRecords_of_same_fields
                    (hsynTimers := fun o st => by
                      -- a denied send stops a reached persist deadline or keeps it
                      obtain ⟨a0, p0, q0⟩ := o st
                      refine ⟨a0, ?_, q0⟩
                      show (if reached then seq.FAR else row2.timers.persist) = seq.FAR
                      split
                      · rfl
                      · exact p0) hr0 rfl (Nat.le_refl _)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                    (fun hss => (hr0.2.1.syn_sent hss).ack_far)
                    (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
                    rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                    rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                    (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
                have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h :=
                  ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.only_logged, relP.opened⟩
                exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                  fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                  offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
              | some ack =>
                let nextRow : conn.Conn Bf Rn := current
                have deniedWaits {clock : U64} {reports advice : Bool} (is : clock = effNow s now)
                    (invariant : TcpLayerTopTimersTickSlot.SlotInv laws (config.places (slotRecordId i row2)) key cookieKey
                      deviceMtu cs (l ++ es) clock reports advice i row2) :
                    ∀ inc, TcpLayerTopTimersTickSlot.ActiveAt deviceMtu laws cs (l ++ es) i row2 inc →
                      WindowWaits current inc.agreed (entries inc.log) := fun inc active => by
                  subst is
                  rcases flight with flight | ⟨noText, probing, asks⟩
                  · exact .of_flight active.2.2 four (invariant.slot_wf.connected four) flight
                      fun opens => ite_eq_left_iff.mpr fun _ => (invariant.window_waits inc active).opening opens
                  · have same : row2 = row := (hCont.resolve_right fun text => noText text.1).2.symm
                    exact TcpLayerTopTimersOfferRow.windowWaits_stopped_probe invariant (by rw [same]; exact atTime)
                      (by rw [same]; exact past) (by rw [same]; exact hp) hEarlier (by rw [same]; exact probing)
                      (by rw [same]; exact asks) (hBlocked rfl) active
                have hNotSyn : row.state ≠ .SynSent := by
                  intro hss
                  cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp hAckRun with
                  | owed _ state => exact state (by simp [TcpEffect.BeforeSync, current, row2, hss])
                obtain ⟨ob, hob⟩ := TcpLayerTopTimersOfferRow.build_total
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  (runsLaw laws) nextRow ack hRing hEarly hShift hWnd
                  hNxt
                have hRmiAck : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local (rmi_update_cc_local matched cc epoch)
                    (if reached then seq.FAR else row2.timers.persist) wake row.now (Nat.le_refl _)).2
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                cases ob with
                | none =>
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                        ok (0#u8, nextRow, s.built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, generation := ?_, cookies := ?_, device_mtu := ?_, turn := ?_,
                             deferred_mask := ?_, deferred_at := ?_,
                             count := sameCount, other := ?_, at_row := ?_ }
                    all_goals first
                      | intro j dj
                        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j = _
                        rw [readBack]; simp only [dj, ↓reduceIte]
                      | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
                        rw [readBack]; simp
                      | unfold after stepped; split <;> rfl
                  have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                    unfold after stepped; split <;> exact id
                  have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                    unfold after stepped; split <;> exact id
                  have H_den :=
                    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
                      nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiAck
                      (fun invariant => by
                        have tr := TcpLayerTopTimersProgress.slotInv_denied_ack_selected mem
                          (slotInv_update_cc_local invariant cc epoch) owes four
                          (effNow s now) wake (by rw [nextClock]) whenReached whenNotReached
                        dsimp only at tr; rw [hClkEq] at tr
                        exact TcpLayerTopTimersTickFrame.slotInv_host
                          (tr (deniedWaits nextClock (slotInv_update_cc_local invariant cc epoch))) rfl hro hao)
                      (hdtw := fun _ old _ _ le => old.frame rfl rfl rfl rfl id fun _ => deniedPast.mono le)
                  obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same_last
                    H_den nextRows.2 nextSlot update rfl
                    (fun inc last hr0 => rowRecords_of_same_fields
                      (hsynTimers := fun o st => by
                        -- a denied send stops a reached persist deadline or keeps it
                        obtain ⟨a0, p0, q0⟩ := o st
                        refine ⟨a0, ?_, q0⟩
                        show (if reached then seq.FAR else row2.timers.persist) = seq.FAR
                        split
                        · rfl
                        · exact p0) hr0 rfl (Nat.le_refl _)
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (fun hss => (hNotSyn hss).elim)
                      (fun hss => (hNotSyn hss).elim)
                      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
                  have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h :=
                    ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.only_logged, relP.opened⟩
                  exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                    fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                    offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
                | some built =>
                  obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
                    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                    nextRow ack built hCold hTx hob
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
                        ok (1#u8, nextRow, built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, generation := ?_, cookies := ?_, device_mtu := ?_, turn := ?_,
                             deferred_mask := ?_, deferred_at := ?_,
                             count := sameCount, other := ?_, at_row := ?_ }
                    all_goals first
                      | intro j dj
                        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) j = _
                        rw [readBack]; simp only [dj, ↓reduceIte]
                      | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some nextRow)) i = _
                        rw [readBack]; simp
                      | unfold after stepped; split <;> rfl
                  have hro : (stepped s now).reports_owed = true → after.reports_owed = true := by
                    unfold after stepped; split <;> exact id
                  have hao : (stepped s now).advice_owed = true → after.advice_owed = true := by
                    unfold after stepped; split <;> exact id
                  have H_den :=
                    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records nextRel nextReads nextRows.1
                      nextNotBefore nextDue nextSlot update hro hao rfl rfl rfl rfl rfl rfl rfl rfl hRmiAck
                      (fun invariant => by
                        have tr := TcpLayerTopTimersProgress.slotInv_denied_ack_selected mem
                          (slotInv_update_cc_local invariant cc epoch) owes four
                          (effNow s now) wake (by rw [nextClock]) whenReached whenNotReached
                        dsimp only at tr; rw [hClkEq] at tr
                        exact TcpLayerTopTimersTickFrame.slotInv_host
                          (tr (deniedWaits nextClock (slotInv_update_cc_local invariant cc epoch))) rfl hro hao)
                      (hdtw := fun _ old _ _ le => old.frame rfl rfl rfl rfl id fun _ => deniedPast.mono le)
                  obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same_last
                    H_den nextRows.2 nextSlot update rfl
                    (fun inc last hr0 => rowRecords_of_same_fields
                      (hsynTimers := fun o st => by
                        -- a denied send stops a reached persist deadline or keeps it
                        obtain ⟨a0, p0, q0⟩ := o st
                        refine ⟨a0, ?_, q0⟩
                        show (if reached then seq.FAR else row2.timers.persist) = seq.FAR
                        split
                        · rfl
                        · exact p0) hr0 rfl (Nat.le_refl _)
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (fun hss => (hNotSyn hss).elim)
                      (fun hss => (hNotSyn hss).elim)
                      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
                  have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h :=
                    ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.only_logged, relP.opened⟩
                  exact ⟨1#u8, nextRow, built, some len, after, es, hPlanRun, Or.inr rfl,
                    fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
                    fun _ => ⟨len, hlen, rfl, rfl⟩,
                    offer_tail_plan_row_some_local now owes noReset hPlanRun hlen, plus', atClock, timely⟩
          · obtain ⟨hOccF, hProbing⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hHeld)
            have hTextNotPos : ¬ plan.text > 0#u64 := by
              intro hpos; simp [hpos] at hOccF
            have hFlagsZero : ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) = false := by
              simpa [hTextNotPos] using hOccF
            apply finishNowBump
            intro ob hob
            rw [hStay] at hob
            cases ob <;> (
              rw [hStay]
              simp only [TcpEffect.plan_row_eq]
              rw [TcpEffect.plan_row_clock atTime, bind_ok]
              simp only [hSynFalse, settled, bind_ok, Bool.false_eq_true, ↓reduceIte]
              have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
              rw [hPlanEq, bind_ok]
              rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, _, _, _, _, _⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hProbing hob ⊢
                simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hFlagsZero, TcpEffect.probing_eq, hProbing, decide_false,
                  Bool.false_or, Bool.false_eq_true, hob]
              · exact (hTextNotPos ht).elim)
        · apply finishNowBump
          intro ob hob
          rw [hStay] at hob
          cases ob <;> (
            rw [hStay]
            simp only [TcpEffect.plan_row_eq]
            rw [TcpEffect.plan_row_clock atTime, bind_ok]
            simp only [hSynFalse, settled, bind_ok, Bool.false_eq_true, ↓reduceIte]
            have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
            rw [hPlanEq, bind_ok]
            rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
            · have hrow2 : row2 = row := hreq.symm
              rw [hrow2] at hEarlier hob ⊢
              simp only [hnt, ↓reduceIte, hEarlier, bind_ok, hob]
            · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, bind_ok, hob]
              · dsimp only [row2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                  Bool.false_eq_true, hEarlier, hob])
      · exact Or.inr ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2, hnw2⟩

end RowTickOfferAndPreparePlus

#print axioms offer_tail_single_pass_plus

end TcpLayerTopRowsInvPlusPrepare
