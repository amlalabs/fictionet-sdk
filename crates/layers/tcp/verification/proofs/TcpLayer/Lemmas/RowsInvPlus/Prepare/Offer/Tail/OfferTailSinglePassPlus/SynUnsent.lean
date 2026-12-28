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
import TcpLayer.Lemmas.Timers.Tick.TimerMade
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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SeatStep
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
import TcpLayer.Lemmas.Timers.OfferRow.ResumeSettled
import TcpLayer.Lemmas.PathRetry.Empty
import TcpLayer.Lemmas.Cookie.Tag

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
open TcpLayerStepClock (effNow effNow_val stepped stepped_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Single-pass `plan_row` + `offerTail` classification over `RowsInvPlus` / `TcpTopInvPlus`. -/
theorem offer_tail_single_pass_plus_syn_unsent
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (inputs : OfferRowPlusInputs row (effNow s now)) (atTime : row.now = effNow s now)
    (hSeats : row.isn = .Due ∧ (row.state = .SynSent ∨ row.state = .SynReceived) ∧ row.send.max = row.send.iss) :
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
  have synSpec := TcpLayerTopTimersEmitRow.syn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  left
  have hSynTrue : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok true := by
    simpa [hSeats] using synSpec
  obtain ⟨iss1, start, seated, hSeatRun, hStartEq, hStartLo, hStartHi, _, hSeatLt, hSeatEq⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s.key s.micros (effNow s now)
  have hNoHandoff := inputs.seatNoHandoff hSeats.1 hSeats.2.1 hSeats.2.2
  have four0 : HasFourTuple row.state := by
    rcases hSeats.2.1 with hs | hs <;> rw [hs] <;> trivial
  obtain ⟨seatedInv, seats⟩ := seat_syn_iss_step (seated := seated) (micros := s.micros) nextRel nextReads nextRows.1
    nextNotBefore nextDue nextSlot (nextRows.2 i row nextSlot).1 owes ((TcpEffect.synUnsent_true _).mpr hSeats)
    (atTime.trans nextClock.symm) (by rw [stepped_eq]; exact hSeatRun)
  have four : HasFourTuple seated.state := by
    rw [hSeatEq]; exact four0
  obtain ⟨hRing, hEarly, hShift, hWnd, _, hCold, hTx⟩ := build_inputs_of_slotInv_local seatedInv four
  have hNxt := next_lim_of_slotInv_local seatedInv four
  let synFlags : U8 := match row.incarnation.state with
    | .SynSent => arrive.SYN
    | _ => arrive.SYN ||| arrive.ACK
  let synPlan : output.Plan := { seq := start, text := 0#u64, flags := synFlags }
  have hPlanSeated : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst seated = ok (.Segment synPlan) := by
    rcases hSeats.2.1 with hs | hs
    · have hs' : row.incarnation.state = .SynSent := hs
      rw [hSeatEq]
      refine (TcpEffect.plan_effect _ _ _ _ _ _).mpr
        (.syn (by simp [hs']) (TcpEffect.plan_syn_at_iss _ _ _ _ _ (by simp)) ?_)
      rw [TcpEffect.segment_or_nothing_eq]
      simp [synPlan, synFlags, hs', TcpEffect.planned]
    · have hs' : row.incarnation.state = .SynReceived := hs
      rw [hSeatEq]
      refine (TcpEffect.plan_effect _ _ _ _ _ _).mpr (.synReceived (by simp [hs'])
        ((TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mpr
          (.syn (by simp) (TcpEffect.plan_syn_at_iss _ _ _ _ _ (by simp)) ?_)))
      rw [TcpEffect.segment_or_nothing_eq]
      simp [synPlan, synFlags, hs', TcpEffect.planned]
  have settled : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst seated = ok seated := by
    rw [hSeatEq]
    exact TcpLayerTopTimersOfferRow.resume_wait_unacked rfl hNoHandoff
  have hNoText : ¬ (synPlan.text > 0#u64) := by dsimp only [synPlan]; decide
  obtain ⟨ob, hob⟩ := TcpLayerTopTimersOfferRow.build_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) (runsLaw laws) seated synPlan hRing hEarly hShift hWnd
    hNxt
  have hNotLt : ¬ (synPlan.seq < seated.incarnation.send.max) := by
    rw [hSeatEq]; exact Nat.lt_irrefl _
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut seated
  have wrote (prepared : Prepared) (built : output.Built) :
      TcpTopInvPlus mem laws config key cookieKey deviceMtu
        { s with rows := back (some seated), prepared := prepared, built := built, clock := effNow s now } (l ++ es) h := by
    have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now)
        { s with rows := back (some seated), prepared, built, clock := effNow s now } i seated := by
      constructor
      case clock => exact nextClock.symm
      case count => exact sameCount
      case other => exact fun j elsewhere => (readBack j).trans (ite_eq_right elsewhere)
      case at_row => exact (readBack i).trans (ite_eq_left rfl)
      all_goals unfold stepped; split <;> rfl
    obtain ⟨rel', step⟩ := seats _ update (by unfold stepped; split <;> rfl) (by unfold stepped; split <;> rfl)
    exact .of_step rel' step nextRows.2
  cases ob with
  | none =>
    have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
          ok (0#u8, seated, s.built) := by
      simp only [TcpEffect.plan_row_eq]
      rw [TcpEffect.plan_row_clock atTime, bind_ok]
      simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, settled, hPlanSeated, hNoText, hNotLt, hob]
    let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some seated), clock := effNow s now }
    exact ⟨0#u8, seated, s.built, none, after, es, hPlanRun, Or.inl rfl,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
      offer_tail_plan_row_none_local now owes noReset hPlanRun, wrote s.prepared s.built, atClock, timely⟩
  | some built =>
    obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      seated synPlan built hCold hTx hob
    have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.micros s.built (effNow s now) =
          ok (1#u8, seated, built) := by
      simp only [TcpEffect.plan_row_eq]
      rw [TcpEffect.plan_row_clock atTime, bind_ok]
      simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, settled, hPlanSeated, hNoText, hNotLt, hob]
    let after : Tcp M Bf Rn Rw Ow :=
      { s with rows := back (some seated), prepared := .Row i, built := built, clock := effNow s now }
    exact ⟨1#u8, seated, built, some len, after, es, hPlanRun, Or.inr rfl,
      fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
      fun _ => ⟨len, hlen, rfl, rfl⟩,
      offer_tail_plan_row_some_local now owes noReset hPlanRun hlen, wrote (.Row i) built, atClock, timely⟩

end RowTickOfferAndPreparePlus

end TcpLayerTopRowsInvPlusPrepare
