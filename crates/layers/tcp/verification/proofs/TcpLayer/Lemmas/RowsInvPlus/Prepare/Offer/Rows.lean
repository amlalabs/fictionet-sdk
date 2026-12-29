import TcpLayer.Top.Join.ResolutionOffer
import TcpLayer.Top.Join.WaitersHeld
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
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.IdleRestart.RestartAfterIdleTotalLocal
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Reset.OfferTailResetOrQuietPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Reset.TcpTopInvPlusOfObsEq
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Tail.OfferTailSinglePassPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Tail.Plan
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.OfferRow.SlotInvHeld
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.OfferTailMoved
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Resume
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SlotUpdate
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Row.TwLive.RowTw
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: offerTail and Tcp.offer records -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopJoin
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
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `offerTail` on a row that owes a segment, whose clock is the offer's time and whose wait is settled,
keeps `TcpTopInvPlus` on every planner branch. -/
theorem offer_tail_records_plus_at_time
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey deviceMtu)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0))
    (owes : row.owes = true) (noReset : row.reset = .None) (atTime : row.now = effNow s now)
    (past : ProbePast (effNow s now) row)
    (settled : output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ length after events,
      TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  have H_s : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h :=
    ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, reads, rows, notBefore, due⟩,
      rel.only_logged, rel.opened⟩
  rcases offer_tail_single_pass_plus now rel reads rows notBefore due slot mutable owes noReset
      (offerInputs now H_s slot) atTime past settled with
    ⟨_, _, _, length, after, events, _, _, _, _, hTail, hPlus, hAt, hOn⟩ |
    ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hCwndInit, hMssEq, hOwes2, hNoReset2, hNow2⟩
  · exact ⟨length, after, events, hTail, hPlus, hAt, hOn⟩
  · obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows0, nextNotBefore, nextDue,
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
    have hEffStep : effNow (stepped s now) now = effNow s now := clockSettled.trans nextClock
    obtain ⟨esIdle, csIdle, hRel2, hReads2, hRows2, hNb2, hDue2, hAtIdle, hOnIdle⟩ :=
      idleRestart now nextRel nextReads nextRows nextNotBefore nextDue nextSlot nextMut
        clockSettled.symm owes noReset hSynFalse hp hPos (by rwa [hEffStep])
    have H_rest : TcpTopInvPlus mem laws config key cookieKey deviceMtu
        { stepped s now with rows := back (some restarted) } ((l ++ es) ++ esIdle) h :=
      ⟨hRel2.kept, hRel2.clock_inv, hRel2.host_queue, ⟨csIdle, hReads2, hRows2, hNb2, hDue2⟩,
        hRel2.only_logged, hRel2.opened⟩
    -- The planner starts again from the row the idle restart left, once it waited.
    have restartedPast : ProbePast (effNow s now) restarted := by
      obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape _ _ _ _ hRest
      exact past
    obtain ⟨waited, settled2, owes2, noReset2, now2, sameCong, past2, plans, H_s2, hSlot2, back2, mut2⟩ :=
      resumed_row nextSlot nextMut H_rest hOwes2 hNoReset2 (hNow2.trans (atTime.trans nextClock.symm))
        (offerInputs now H_rest)
    rw [nextClock] at plans now2
    let s2 : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some waited) }
    obtain ⟨sameCountR, readBackR⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut waited
    have hEff2 : effNow s2 now = effNow s now := by
      change effNow { stepped s now with rows := back (some waited) } now = _
      unfold effNow; exact hEffStep
    have hEffClk : (effNow s now).val = r.clock l now :=
      TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
    have hClk2 : r.clock ((l ++ es) ++ esIdle) now = r.clock l now := by
      have hlt := TcpLayerTopTimersReset.effNow_eq_clock now H_s2.clock_inv
      rw [← hlt, hEff2, hEffClk]
    obtain ⟨cs2, reads2, rows2, notBefore2, due2⟩ := H_s2.witness
    rcases offer_tail_single_pass_plus now H_s2.toRel reads2 rows2 notBefore2 due2 hSlot2 mut2 owes2 noReset2
        (offerInputs now H_s2 hSlot2) (now2.trans hEff2.symm)
        (by rw [hEff2]; exact past2 _ restartedPast) settled2 with
      ⟨_, selected2, nextBuilt2, _, after2, events2, hPlan2, hF01, hF0, hF1, _, hPlusF, hAtF, hOnF⟩ |
      ⟨_, _, _, _, _, hRest2, _, _, _, _, _, _⟩
    · have hS2Key : s2.key = s.key := by unfold s2 stepped; split <;> rfl
      have hS2Micros : s2.micros = s.micros := by unfold s2 stepped; split <;> rfl
      have hS2Built : s2.built = s.built := by unfold s2 stepped; split <;> rfl
      rw [hEff2, hS2Key, hS2Micros, hS2Built, ← plans] at hPlan2
      rw [hClk2] at hAtF hOnF
      obtain ⟨sameCount1, readBack1⟩ := laws.rows.2.1 s.rows i row back mutable selected2
      obtain ⟨sameCount2, readBack2⟩ := laws.rows.2.1 s2.rows i waited back2 mut2 selected2
      have hObsRows : ∀ (prep : Prepared) (blt : output.Built),
          TcpLayerTopDataGeneralDefs.TcpObsEq mem
            { s with rows := back (some selected2), prepared := prep, built := blt, clock := effNow s now }
            { s2 with rows := back2 (some selected2), prepared := prep, built := blt, clock := effNow s2 now } := by
        intro prep blt
        refine ⟨?_, ?_, fun j => ?_⟩
        · rw [hEff2]; unfold s2 stepped; split <;> rfl
        · rw [sameCount1, sameCount2, sameCountR, sameRows]
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some selected2)) j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some selected2)) j
          rw [readBack1, readBack2]
          by_cases hj : j = i
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            change _ = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some waited)) j
            rw [readBackR]; simp only [hj, ↓reduceIte, sameRows]
      have hEventsAt : MadeAt r (r.clock l now) (es ++ esIdle ++ events2) :=
        (atClock.append (by rw [← hEffClk, ← hEffStep]; exact hAtIdle)).append hAtF
      have hEventsOn : OnTime r l (es ++ esIdle ++ events2) (r.clock l now) (r.clock l now) := by
        intro hrec
        have h1 := timely hrec
        have h2 := hOnIdle (by rwa [hEffStep, hEffClk])
        have h3 := hOnF (by simpa only [List.append_assoc, hEffStep, hEffClk] using h2)
        simpa only [List.append_assoc] using h3
      rcases hF01 with rfl | rfl
      · obtain ⟨hBuiltEq, rfl, hAfter2Eq⟩ := hF0 rfl
        rw [hS2Built] at hBuiltEq
        subst hBuiltEq
        let afterFinal : Tcp M Bf Rn Rw Ow :=
          { s with rows := back (some selected2), clock := effNow s now }
        have hObs : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterFinal after2 := by
          rw [hAfter2Eq]
          have h1 := hObsRows s.prepared s.built
          refine ⟨?_, h1.2.1, h1.2.2⟩
          change { s with rows := back2 (some selected2), clock := effNow s now } =
            { s2 with rows := back2 (some selected2), clock := effNow s2 now }
          rw [hEff2]; unfold s2 stepped; split <;> rfl
        have hPlusFinal := tcpTopInvPlus_of_obsEq hObs hPlusF
        exact ⟨none, afterFinal, es ++ esIdle ++ events2,
          offer_tail_plan_row_replan_none_local now owes noReset hPlanAgain hPlan2,
          by simpa only [List.append_assoc] using hPlusFinal, hEventsAt, hEventsOn⟩
      · obtain ⟨len, hlen, rfl, hAfter2Eq⟩ := hF1 rfl
        let afterFinal : Tcp M Bf Rn Rw Ow :=
          { s with rows := back (some selected2), prepared := .Row i, built := nextBuilt2, clock := effNow s now }
        have hObs : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterFinal after2 := by
          rw [hAfter2Eq]
          exact hObsRows (.Row i) nextBuilt2
        have hPlusFinal := tcpTopInvPlus_of_obsEq hObs hPlusF
        exact ⟨some len, afterFinal, es ++ esIdle ++ events2,
          offer_tail_plan_row_replan_some_local now owes noReset hPlanAgain hPlan2 hlen,
          by simpa only [List.append_assoc] using hPlusFinal, hEventsAt, hEventsOn⟩
    · exfalso
      have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
      have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
        rows.1 notBefore due slot
      have hMssLe : waited.incarnation.congestion.mss.val ≤ 65535 := by
        rw [sameCong, hMssEq]
        have bounds := inv.slot_wf.connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcw, _⟩ := bounds four
        exact hcw.1
      obtain ⟨red2, _, hRun2, _, _, hFalseOfLe⟩ :=
        restart_after_idle_total_local waited (effNow s2 now) hMssLe
      have hEqRed : red2 = true := (Prod.mk.inj (ok_inj (hRun2.symm.trans hRest2))).1
      have hFalse : red2 = false := hFalseOfLe (by rw [sameCong]; exact Nat.le_of_eq hCwndInit)
      rw [hEqRed] at hFalse; cases hFalse

/-- Complete `offerTail` `TcpTopInvPlus` discharge across every planner branch. -/
theorem offer_tail_records_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (past : ProbePast (effNow s now) row)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey deviceMtu)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ length after events,
      TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  have H_s : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h :=
    ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, reads, rows, notBefore, due⟩,
      rel.only_logged, rel.opened⟩
  by_cases quiet : row.owes = false ∨ row.reset ≠ .None
  · exact offer_tail_reset_or_quiet_plus now H_s slot mutable quiet
  have owes : row.owes = true := by
    cases ho : row.owes with
    | true => rfl
    | false => exact (quiet (Or.inl ho)).elim
  have noReset : row.reset = .None := by
    by_contra hne; exact quiet (Or.inr hne)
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
  have before : row.now.val ≤ (effNow s now).val := by
    rw [effNow_val]
    exact (rel.clock_inv.row_now_le i row slot).trans (Nat.le_max_right _ _)
  -- The row's clock first goes up to the offer's time, and the row waits on from there.
  have H_moved := rel_row_now_bump_plus nextRel nextReads nextRows nextNotBefore nextDue nextSlot
    (TcpLayerTopTimersProgress.offer_slot_update mem (laws := laws) nextMut) id id before nextClock.symm
  obtain ⟨waited, settled, owesT, noResetT, nowT, -, pastT, plans, H_t, slotT, backT, mutT⟩ :=
    resumed_row nextSlot nextMut H_moved owes noReset nextClock.symm (offerInputs now H_moved)
  rw [nextClock] at plans nowT
  let t : Tcp M Bf Rn Rw Ow := { stepped s now with rows := back (some waited) }
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) t i waited :=
    TcpLayerTopTimersProgress.offer_slot_update mem (laws := laws) nextMut
  obtain ⟨csT, readsT, rowsT, nbT, dueT⟩ := H_t.witness
  have sameTime : effNow t now = effNow s now :=
    (TcpLayerStepClock.effNow_of_le t now (by
      change callTime now ≤ (stepped s now).clock.val
      rw [nextClock, effNow_val]; exact Nat.le_max_left _ _)).trans nextClock
  have sameKey : t.key = s.key := by unfold t stepped; split <;> rfl
  have sameMicros : t.micros = s.micros := by unfold t stepped; split <;> rfl
  have sameBuilt : t.built = s.built := by unfold t stepped; split <;> rfl
  obtain ⟨length, after, events, run, plus, atEvents, onEvents⟩ :=
    offer_tail_records_plus_at_time now H_t.toRel readsT rowsT nbT dueT slotT mutT idleRestart
      offerInputs owesT noResetT (nowT.trans sameTime.symm)
      (by rw [sameTime]; exact pastT _ past) settled
  have sameClock : r.clock (l ++ es) now = r.clock l now := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now H_t.toRel.clock_inv, sameTime,
      TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv]
  change MadeAt r (r.clock (l ++ es) now) events at atEvents
  change OnTime r (l ++ es) events (r.clock (l ++ es) now) (r.clock (l ++ es) now) at onEvents
  rw [sameClock] at atEvents onEvents
  have allAt : MadeAt r (r.clock l now) (es ++ events) := atClock.append atEvents
  have allOn : OnTime r l (es ++ events) (r.clock l now) (r.clock l now) := by
    intro recoverable
    have := onEvents (timely recoverable)
    simpa only [List.append_assoc] using this
  -- Both tails store the same row, from hosts that differ in that row alone.
  have sameHost (selected : conn.Conn Bf Rn) (prep : Prepared) (blt : output.Built) :
      TcpLayerTopDataGeneralDefs.TcpObsEq mem
        { s with rows := back (some selected), prepared := prep, built := blt, clock := effNow s now }
        { t with rows := backT (some selected), prepared := prep, built := blt, clock := effNow s now } := by
    obtain ⟨count1, read1⟩ := laws.rows.2.1 s.rows i row back mutable selected
    obtain ⟨count2, read2⟩ := laws.rows.2.1 t.rows i waited backT mutT selected
    refine ⟨?_, ?_, fun j => ?_⟩
    · unfold t stepped; split <;> rfl
    · rw [count1, count2, update.count, sameRows]
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some selected)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backT (some selected)) j
      rw [read1, read2]
      by_cases here : j = i
      · simp [here]
      · simp only [here, ↓reduceIte]
        rw [update.other j here, sameRows]
  have samePrepared : t.prepared = s.prepared := by unfold t stepped; split <;> rfl
  obtain ⟨selected, built, ⟨tail, rfl⟩ | ⟨tail, rfl⟩⟩ :=
    TcpLayerTopTimersProgress.offer_tail_moved mem (back := back) owes noReset owesT noResetT
      ((TcpEffect.plan_row_moved before).trans (plans s.key s.micros s.built)) sameKey sameMicros sameBuilt sameTime run
  · refine ⟨length, _, es ++ events, tail, ?_, allAt, allOn⟩
    have same := sameHost selected s.prepared built
    rw [← List.append_assoc]
    exact tcpTopInvPlus_of_obsEq (b := { t with rows := backT (some selected), built := built, clock := effNow s now })
      (by simpa only [← samePrepared] using same) plus
  · refine ⟨length, _, es ++ events, tail, ?_, allAt, allOn⟩
    rw [← List.append_assoc]
    exact tcpTopInvPlus_of_obsEq (sameHost selected (.Row i) built) plus

include laws in
private theorem offer_tail_waits
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {now : U64} {length : Option Usize}
    {events : List (CallsEv Msg)}
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows i = ok (some row, back))
    (run : TcpLayerTopTimersProgress.offerTail mem before i now row back = ok (length, after)) :
    RowsKept mem before after ∧ ClearsWaits mem before after events :=
  ⟨(PrepareSteps.holders (mem := mem)).toOfferPlanSteps.offer_plan (laws := laws)
      (RowsKept.refl before) mutable run,
    .of_stable ((OfferPlanSteps.markers (mem := mem)).offer_plan (laws := laws)
      (.of_rows (fun _ _ => rfl) rfl) mutable run)⟩

/-- Complete `Tcp.offer` `TcpTopInvPlus` discharge at `(s, l, h, now, i, row)`. A row put off was put off at the
offer's time. -/
theorem offer_row_records_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (slot : SlotSome mem s i row)
    (putOff : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (dueOffer : DueOfferReceiptPlus mem laws config key cookieKey deviceMtu)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey deviceMtu)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ length after events,
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (length, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      RowsKept mem s after ∧ ClearsWaits mem s after events := by
  intro r
  have rel := H.toRel
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  have ⟨count, counted, inside, read⟩ := slot
  obtain ⟨_, back, actual, mutable⟩ := laws.rows.1 s.rows i
  rw [read] at actual; obtain rfl := ok_inj actual
  have before := TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
  have timers := TcpLayerTopTimersRowTwLive.rowTw_of_rel rel (effNow s now)
    (by rw [effNow_val]; exact Nat.le_max_right _ _) before putOff i row slot
  by_cases hDue : row.timers.wake.val ≤ (effNow s now).val ∧ TcpLayerTier1.offerWakeActive row = true
  · by_cases hDef : TcpEffect.TickRuns row (effNow s now)
    · obtain ⟨ticked, planned, planBack, esTick, csT, hCall, hTicked, hSlotT, hMutT, hTickClock,
        hRelT, hReadsT, hRowsT, hNbT, hDueT, hAtTick, hOnTick, hAtClk, hOnClk, tickFrame, tickLogged⟩ :=
        dueOffer now rel reads rows notBefore due slot mutable hDue hDef
      have sameTime : effNow ticked now = effNow s now :=
        (TcpLayerStepClock.effNow_of_le ticked now (by
          rw [hTickClock, effNow_val]; exact Nat.le_max_left _ _)).trans hTickClock
      have hEffClk : (effNow s now).val = r.clock l now :=
        TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
      have hClockTickEq : r.clock (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []) ++ esTick) now =
          r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now hRelT.clock_inv
        rw [← hlt, sameTime, hEffClk]
      obtain ⟨length, after, esTail, hTail, hPlusA, hAtTail, hOnTail⟩ :=
        offer_tail_records_plus now hRelT hReadsT hRowsT hNbT hDueT hSlotT hMutT
          (by rw [sameTime]; exact ((timers.2.2 hDef hDue.2 hDue.1).2 planned hTicked).probe)
          idleRestart offerInputs
      rw [hClockTickEq] at hAtTail hOnTail
      let clkEv : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
      have tickKept : RowsKept mem s ticked := .of_reads tickFrame.count fun j => by
        by_cases selected : j = i
        · subst j
          obtain ⟨_, _, _, tickRead⟩ := hSlotT
          exact .inr ⟨row, planned, read, tickRead, .of_waiter (TcpEffect.tick_waiter hTicked)⟩
        · exact .inl (tickFrame.other j selected)
      have tickCleared : ClearsWaits mem s ticked (clkEv ++ esTick) :=
        .of_slot slot hSlotT tickFrame.other fun id live changed => by
          have listening := ((TcpEffect.tick_marker hTicked).resolve_left changed).resolve_left live
          obtain ⟨tag, member, event⟩ := tickLogged planned hSlotT listening
          exact (show ReturnedToListen (slotRecordId i planned) esTick from
            ⟨tag, by rw [id]; exact member, event.symm ▸ ReturnsToListenEv.timeout _⟩).of_right
      obtain ⟨tailKept, tailCleared⟩ := offer_tail_waits (laws := laws) (events := esTail) hMutT hTail
      refine ⟨length, after, clkEv ++ esTick ++ esTail, hCall.trans hTail, ?_,
        (hAtClk.append (by rw [← hEffClk]; exact hAtTick)).append hAtTail, ?_,
        tickKept.trans tailKept, tickCleared.append tailCleared tailKept⟩
      · simpa only [List.append_assoc] using hPlusA
      · intro hrec
        have h1 := hOnClk hrec
        have h2 := hOnTick (by rwa [hEffClk])
        have h3 := hOnTail (by simpa only [List.append_assoc, hEffClk] using h2)
        simpa only [List.append_assoc] using h3
    · let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
      obtain ⟨sameCnt1, readBack1⟩ := laws.rows.2.1 s.rows i row back mutable row
      have hObs1 : TcpLayerTopDataGeneralDefs.TcpObsEq mem written s := by
        refine ⟨rfl, sameCnt1, fun j => ?_⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
        rw [readBack1]; split <;> [rename_i same; rfl]
        rw [same, read]
      have hRead1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows i = ok (some row) :=
        (hObs1.2.2 i).trans read
      obtain ⟨rel1, rows1, nb1, due1⟩ :=
        TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
          hObs1 rel reads rows notBefore due
      obtain ⟨_, sameRowsC, _, _, relC, readsC, rowsC0, nbC, dueC, atClk, onClk⟩ :=
        TcpLayerTopTimersReset.step_clock_rel_with_reads now rel1 reads rows1.1 nb1 due1
      let clocked := stepped written now
      have rowsC : RowsInvPlus mem laws config key cookieKey deviceMtu clocked cs
          (l ++ (if TcpLayerStepClock.clockAt now > written.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) :=
        ⟨rowsC0, recordsInv_of_rows rows1.2 (by rw [sameRowsC]) (fun _ => by rw [sameRowsC])⟩
      have hClockedEq : clocked = { written with clock := effNow s now } := by
        unfold clocked stepped effNow
        change (if TcpLayerStepClock.clockAt now > s.clock then { written with clock := TcpLayerStepClock.clockAt now } else written) =
          { written with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock }
        split <;> rfl
      obtain ⟨_, back1, act1, mut1⟩ := laws.rows.1 written.rows i
      rw [hRead1] at act1; obtain rfl := ok_inj act1
      obtain ⟨sameCnt2, readBack2⟩ := laws.rows.2.1 written.rows i row back1 mut1 row
      have hObs2 : TcpLayerTopDataGeneralDefs.TcpObsEq mem { written with rows := back1 (some row) } written := by
        refine ⟨rfl, sameCnt2, fun j => ?_⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row)) j = _
        rw [readBack2]; split <;> [rename_i same; rfl]
        rw [same, hRead1]
      have hRead2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back1 (some row)) i = ok (some row) :=
        (hObs2.2.2 i).trans hRead1
      obtain ⟨_, back2, act2, mut2⟩ := laws.rows.1 (back1 (some row)) i
      rw [hRead2] at act2; obtain rfl := ok_inj act2
      let ready : Tcp M Bf Rn Rw Ow := { written with rows := back1 (some row), clock := effNow s now }
      have hObsReady : TcpLayerTopDataGeneralDefs.TcpObsEq mem ready clocked := by
        rw [hClockedEq]
        exact ⟨rfl, hObs2.2.1, hObs2.2.2⟩
      obtain ⟨relR, rowsR, nbR, dueR⟩ :=
        TcpLayerTopRowsInvPlusSteps.tcpTopRel_of_obsEq_with_records_plus
          hObsReady relC readsC rowsC nbC dueC
      have hSlotR : SlotSome mem ready i row :=
        ⟨count, (hObs2.2.1.trans hObs1.2.1).trans counted, inside, hRead2⟩
      have hCall : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) =
          TcpLayerTopTimersProgress.offerTail mem ready i (TcpLayerStepClock.clockAt now) row back2 := by
        rw [TcpLayerTopTimersProgress.offer_of_active_wake mem now mutable hDue.1 hDue.2,
          TcpLayerTopTimersProgress.offer_after_tick_of_deferred_row mem mut1 hDef mut2]
      have sameTime : effNow ready now = effNow s now :=
        TcpLayerStepClock.effNow_of_le ready now (by
          change _ ≤ (effNow s now).val
          rw [effNow_val]; exact Nat.le_max_left _ _)
      have hClockReady : r.clock (l ++ (if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else [])) now =
          r.clock l now := by
        have hlt := TcpLayerTopTimersReset.effNow_eq_clock now relR.clock_inv
        have hEffClk := TcpLayerTopTimersReset.effNow_eq_clock now rel.clock_inv
        rw [← hlt, sameTime, hEffClk]
      obtain ⟨length, after, esTail, hTail, hPlusA, hAtTail, hOnTail⟩ :=
        offer_tail_records_plus now relR readsC rowsR nbR dueR hSlotR mut2
          (by rw [sameTime]; exact (timers.2.1 fun clear => hDef (.inl clear)).probe) idleRestart offerInputs
      rw [hClockReady] at hAtTail hOnTail
      let clkEv : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
      have readyRows (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ready.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
        (hObs2.2.2 j).trans (hObs1.2.2 j)
      have readyKept : RowsKept mem s ready :=
        .of_reads (hObs2.2.1.trans hObs1.2.1) fun j => .inl (readyRows j)
      have readyClears : ClearsWaits mem s ready clkEv :=
        .of_stable (.of_reads (fun _ _ => rfl) (hObs2.2.1.trans hObs1.2.1)
          fun j => .inl (readyRows j))
      obtain ⟨tailKept, tailCleared⟩ := offer_tail_waits (laws := laws) (events := esTail) mut2 hTail
      refine ⟨length, after, clkEv ++ esTail, hCall.trans hTail, ?_,
        (MadeAt.of_clock atClk).append hAtTail, ?_,
        readyKept.trans tailKept, readyClears.append tailCleared tailKept⟩
      · simpa only [List.append_assoc] using hPlusA
      · intro hrec
        simpa only [List.append_assoc] using hOnTail (onClk hrec)
  · have hNotDue : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake := fun active =>
      Nat.lt_of_not_ge (fun hle => hDue ⟨hle, active⟩)
    obtain ⟨length, after, events, hTail, hPlusA, hAt, hOn⟩ :=
      offer_tail_records_plus now rel reads rows notBefore due slot mutable
        (timers.probe_of_early before hDue) idleRestart offerInputs
    exact ⟨length, after, events,
      (TcpLayerTopTimersProgress.offer_of_not_due mem now mutable hNotDue).trans hTail,
      hPlusA, hAt, hOn, offer_tail_waits (laws := laws) mutable hTail⟩

/-- `TcpTopInvPlus` upgrade of `offer_row_records_at_prior`. -/
theorem offer_row_records_at_prior_plus
    {s current : Tcp M Bf Rn Rw Ow} {l prior : List (CallsEv Msg)} {h : List LayerEv}
    (now asked : U64) {i : Usize} {row : conn.Conn Bf Rn}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hAsked : asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now)
    (currPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h)
    (priorAt : MadeAt (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) prior)
    (putOff : current.deferred_mask ≠ 0#u8 → current.deferred_at = effNow s now)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row current.rows i = ok (some row))
    (dueOffer : DueOfferReceiptPlus mem laws config key cookieKey deviceMtu)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey deviceMtu)
    (offerInputs : ∀ {s0 : Tcp M Bf Rn Rw Ow} {l0 : List (CallsEv Msg)} {h0 : List LayerEv}
      (now0 : U64) {j : Usize} {r0 : conn.Conn Bf Rn},
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s0 l0 h0 →
      SlotSome mem s0 j r0 →
      OfferRowPlusInputs r0 (effNow s0 now0)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu next ((l ++ prior) ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
      RowsKept mem current next ∧ ClearsWaits mem current next events := by
  intro r
  obtain ⟨_, _, rowsC, _, _⟩ := currPlus.witness
  obtain ⟨cntC, countedC, _⟩ := rowsC.1.count_ok
  have hBound : i < cntC := by
    change i.val < cntC.val
    by_contra hge
    have hab := laws.rows.2.2.1 current.rows cntC i countedC (Nat.le_of_not_lt hge)
    rw [read] at hab; cases ok_inj hab
  have hSlot : SlotSome mem current i row := ⟨cntC, countedC, hBound, read⟩
  have hClkEq := TcpLayerTopTimersOfferRow.r_clock_append_of_at mem now asked H.toRel hAsked priorAt.at
  have sameTime : effNow current asked = effNow s now := UScalar.eq_of_val_eq (by
    rw [TcpLayerTopTimersReset.effNow_eq_clock asked currPlus.clock_inv, hClkEq,
      TcpLayerTopTimersReset.effNow_eq_clock now H.clock_inv])
  obtain ⟨length, next, events, run, kept, timed, onTime, waits⟩ :=
    offer_row_records_plus asked currPlus hSlot (sameTime ▸ putOff) dueOffer idleRestart offerInputs
  have hfix : TcpLayerStepClock.clockAt asked = asked := by
    rcases hAsked with rfl | rfl
    · exact TcpLayerStepClock.clockAt_clockAt now
    · have hlt := TcpLayerStepClock.effNow_lt_far s now H.toRel.clock_inv.clock_lt_far
      have hmax : U64.max = 18446744073709551615 := U64.max_eq
      have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
      exact TcpLayerStepClock.clockAt_of_lt _ (by omega)
  rw [hfix] at run
  rw [hClkEq] at timed onTime
  exact ⟨length, next, events, run, kept, timed, onTime, waits⟩

end RowTickOfferAndPreparePlus

#print axioms offer_tail_records_plus

#print axioms offer_row_records_plus

#print axioms offer_row_records_at_prior_plus

end TcpLayerTopRowsInvPlusPrepare
