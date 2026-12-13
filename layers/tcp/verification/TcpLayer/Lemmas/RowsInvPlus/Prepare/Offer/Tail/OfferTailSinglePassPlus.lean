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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Single-pass `plan_row` + `offerTail` classification over `RowsInvPlus` / `TcpTopInvPlus`. -/
theorem offer_tail_single_pass_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (inputs : OfferRowPlusInputs row (effNow s now)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    (∃ flags selected nextBuilt length after events,
      plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
          ok (flags, selected, nextBuilt) ∧
      (flags = 0#u8 ∨ flags = 1#u8) ∧
      (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
        after = { s with rows := back (some selected), clock := effNow s now }) ∧
      (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
        after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
      TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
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
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
          ok (PLAN_AGAIN, restarted, s.built) ∧
      restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
      restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      restarted.owes = true ∧ restarted.reset = .None) := by
  intro r
  obtain ⟨_, sameRows, nextClock, _, nextRel, nextReads, nextRows0, nextNotBefore, nextDue,
    atClock, timely⟩ :=
    TcpLayerTopTimersReset.step_clock_rel_with_reads now rel reads rows.1 notBefore due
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
  have clockUpd : (if effNow s now > row.now then ok (effNow s now) else ok row.now) =
      ok (effNow s now) := by
    split
    · rfl
    · rename_i hng; have : ¬ row.now.val < (effNow s now).val := hng
      rw [show row.now = effNow s now from UScalar.eq_of_val_eq (by omega)]
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs nextRel.clock_inv nextRel.host_queue
    nextRows.1 nextNotBefore nextDue nextSlot
  have synSpec := TcpLayerTopTimersEmitRow.syn_unsent_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  by_cases hSeats : row.isn = .Due ∧ (row.state = .SynSent ∨ row.state = .SynReceived) ∧
      row.send.max = row.send.iss
  · -- Branch 1: `syn_unsent = true` -> `seat_syn_iss`.
    left
    have hSynTrue : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok true := by
      simpa [hSeats] using synSpec
    obtain ⟨iss1, start, seated, hSeatRun, hStartEq, hStartLo, hStartHi, _, hSeatLt, hSeatEq⟩ :=
      TcpLayerTopTimersEmitRow.seat_syn_iss_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s.key (effNow s now)
    let seatedNow : conn.Conn Bf Rn := { seated with now := effNow s now }
    have hSeatNowEq : seatedNow = { row with
        now := effNow s now,
        incarnation.send := { row.incarnation.send with
          iss := start, una := start, next := start, max := start, wl2 := start },
        incarnation.congestion := { row.incarnation.congestion with recover := start },
        incarnation.isn := conn.Isn.Seated,
        incarnation.isn_chosen_at := (effNow s now),
        incarnation.send_cold :=
          if row.incarnation.send_cold.urgent_active then
            { row.incarnation.send_cold with
              urgent := core.num.U64.saturating_add
                (core.num.U64.saturating_add start 1#u64)
                (core.num.U64.saturating_sub row.incarnation.send_cold.urgent
                  (core.num.U64.saturating_add row.incarnation.send.iss 1#u64)) }
          else row.incarnation.send_cold } := by
      dsimp only [seatedNow]; rw [hSeatEq]
    obtain ⟨hRed, hUrgBase⟩ := inputs.seatClean hSeats.1 hSeats.2.1 hSeats.2.2
    have hNoHandoff := inputs.seatNoHandoff hSeats.1 hSeats.2.1 hSeats.2.2
    have four0 : HasFourTuple row.state := by
      rcases hSeats.2.1 with hs | hs <;> rw [hs] <;> trivial
    have hPassive : row.state = .SynReceived → row.opened = conn.Opened.Passive := by
      intro hs
      rcases inputs.seatPassive hs hSeats.2.2 hSeats.1 with passive | reopened
      · exact passive
      · obtain ⟨inc0, hlast0, hm0, _⟩ := ((nextRows.1.slot_wf i row nextSlot).connected four0).matched
        exact (nextRows.1.reopen_saved_sync i row inc0
          ⟨nextSlot, by rw [hs]; exact conn.State.noConfusion, hlast0, hm0⟩ reopened).2.1
    have hUnaIss : row.send.una = row.send.iss :=
      (inv.syn_una_iss_sync four0).1 hSeats.2.1
    have hFinUnsent : ∀ at' : U64, row.send.fin ≠ conn.Fin.Sent at' := by
      obtain ⟨inc0, hlast0, hm0, _⟩ := ((nextRows.1.slot_wf i row nextSlot).connected four0).matched
      obtain ⟨_, _, _, trace0⟩ :=
        (nextReads.1 _ hm0.in_names).2.2.2.2.2.2.2.2 inc0 (List.mem_of_getLast? hlast0)
      exact fin_unsent_of_seat hm0 hSeats.2.1 hSeats.2.2 trace0.events_ok
    have invSeated : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs (l ++ es) (effNow s now)
        (stepped s now).reports_owed (stepped s now).advice_owed i seatedNow :=
      TcpLayerTopTimersOfferRow.slotInv_seat_syn_iss nextReads inv owes hSeats.2.1 hSeats.2.2
        hStartLo hStartHi hSeats.1
        (by
          have hi : iss1.val < 4294967296 := by have := iss1.hBounds; simpa using this
          have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
          omega)
        (by rw [nextClock]) hRed
        (fun inc hl => ((nextRows.reads nextSlot hl).seat_reads hSeats.2.1 hSeats.2.2 hSeats.1).2.2.2.1)
        hUrgBase hSeatLt hPassive hSeatNowEq
        (fun fresh => by
          have sel := (TcpLayerTopTimersEmitRow.freshIssSelected_of_seat
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            fresh hSeatRun).1
          rw [rel.clock_inv.key_eq] at sel
          exact sel.frame rfl rfl rfl)
    have four : HasFourTuple seatedNow.state := by
      rw [hSeatNowEq]; exact four0
    obtain ⟨hRing, hEarly, hShift, hWnd, _, hCold, hTx⟩ := build_inputs_of_slotInv_local invSeated four
    have hNxt := next_lim_of_slotInv_local invSeated four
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
    have hSynBit : (synPlan.flags &&& arrive.SYN) ≠ 0#u8 := by
      dsimp only [synPlan, synFlags]
      cases row.incarnation.state <;> simp only [arrive.SYN_eq, arrive.ACK_eq] <;> decide
    have hNoText : ¬ (synPlan.text > 0#u64) := by dsimp only [synPlan]; decide
    obtain ⟨ob, hob⟩ := TcpLayerTopTimersOfferRow.build_total
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) seatedNow synPlan hRing hEarly hShift hWnd
      hNxt
      (fun hz => (hSynBit hz).elim)
    have hNotLt : ¬ (synPlan.seq < seated.incarnation.send.max) := by
      rw [hSeatEq]; exact Nat.lt_irrefl _
    have hSeatedNowEq : (if effNow s now > seated.now then ok (effNow s now) else ok seated.now) =
        ok (effNow s now) := by rw [hSeatEq]; exact clockUpd
    obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut seatedNow
    cases ob with
    | none =>
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, seatedNow, s.built) := by
        simp only [TcpEffect.plan_row_eq]
        simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, hPlanSeated, hNoText, hNotLt,
          hSeatedNowEq, hob, seatedNow]
      let after : Tcp M Bf Rn Rw Ow := { s with rows := back (some seatedNow), clock := effNow s now }
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i seatedNow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some seatedNow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some seatedNow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : after.reports_owed = (stepped s now).reports_owed := by
        unfold after stepped; split <;> rfl
      have hao : after.advice_owed = (stepped s now).advice_owed := by
        unfold after stepped; split <;> rfl
      have plus' := rel_of_slot_update_in_cs_plus
        (arming := fun read => by
          rw [hSeatNowEq]
          exact read.of_frame rfl rfl rfl rfl)
        (hdtw := fun _ h _ _ => by rw [hSeatNowEq]; exact h)
        nextRel nextReads nextRows
        nextNotBefore nextDue nextSlot update hro hao
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by simp [rowPendingReports, hSeatNowEq]) (by rw [hSeatNowEq])
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (nextReads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.events_ok hSeats.2.1 hUnaIss hSeats.2.2
            hStartLo hStartHi rowNowLe hRed
            ((nextRows.reads nextSlot (TcpLayerTopTimersOfferRow.last_of_matched nextReads matched
              hmem)).seat_reads hSeats.2.1 hSeats.2.2 hSeats.1).2.2.2.1
            (hUrgBase inc) hPassive hSeatNowEq)
        (fun _ => TcpLayerTopTimersTickFrame.slotInv_host invSeated rfl
          (by rw [hro]; exact id) (by rw [hao]; exact id))
        (fun _ last hr0 => seat_syn_iss_rowRecords hr0 hSeats.2.1 hSeats.2.2 hUnaIss hNoHandoff hSeats.1 rowNowLe hSeatNowEq
          hFinUnsent (earliestOutstanding_none_of_unsent
            (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last nextRows.1 nextSlot
              (by rcases hSeats.2.1 with e | e <;> rw [e] <;> trivial) last).2.2.2
            (by rcases hSeats.2.1 with e | e <;> rw [e] <;> trivial) hSeats.2.2))
        (by rw [hSeatNowEq])
        (retry := fun retry fourSeat inc0 lastInc0 =>
          have before := (nextRows.1.slot_wf i row nextSlot).flight.beforeSyn hSeats.2.2
          (retry (by rw [hSeatNowEq] at fourSeat; exact fourSeat) inc0 lastInc0).seat
            (by rw [hSeatNowEq]) before.1 before.2 (by rw [hSeatNowEq])
            (fun at_ sent => hFinUnsent at_ (by rw [hSeatNowEq] at sent; exact sent)))
      exact ⟨0#u8, seatedNow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
    | some built =>
      obtain ⟨len, hlen⟩ := TcpLayerTopTimersOfferRow.built_length_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        seatedNow synPlan built hCold hTx hob
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (1#u8, seatedNow, built) := by
        simp only [TcpEffect.plan_row_eq]
        simp only [hSynTrue, bind_ok, ↓reduceIte, hSeatRun, hPlanSeated, hNoText, hNotLt,
          hSeatedNowEq, hob, seatedNow]
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some seatedNow), prepared := .Row i, built := built, clock := effNow s now }
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i seatedNow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
                 count := sameCount, other := ?_, at_row := ?_ }
        all_goals first
          | intro j dj
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some seatedNow)) j = _
            rw [readBack]; simp only [dj, ↓reduceIte]
          | change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some seatedNow)) i = _
            rw [readBack]; simp
          | unfold after stepped; split <;> rfl
      have hro : after.reports_owed = (stepped s now).reports_owed := by
        unfold after stepped; split <;> rfl
      have hao : after.advice_owed = (stepped s now).advice_owed := by
        unfold after stepped; split <;> rfl
      have plus' := rel_of_slot_update_in_cs_plus
        (arming := fun read => by
          rw [hSeatNowEq]
          exact read.of_frame rfl rfl rfl rfl)
        (hdtw := fun _ h _ _ => by rw [hSeatNowEq]; exact h)
        nextRel nextReads nextRows
        nextNotBefore nextDue nextSlot update hro hao
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by rw [hSeatNowEq]) (by rw [hSeatNowEq])
        (by simp [rowPendingReports, hSeatNowEq]) (by rw [hSeatNowEq])
        (fun inc hmem matched => by
          obtain ⟨_, _, _, trace⟩ := (nextReads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc hmem
          exact TcpLayerTopTimersOfferRow.rmi_seat_syn_iss matched trace.1
            trace.events_ok hSeats.2.1 hUnaIss hSeats.2.2
            hStartLo hStartHi rowNowLe hRed
            ((nextRows.reads nextSlot (TcpLayerTopTimersOfferRow.last_of_matched nextReads matched
              hmem)).seat_reads hSeats.2.1 hSeats.2.2 hSeats.1).2.2.2.1
            (hUrgBase inc) hPassive hSeatNowEq)
        (fun _ => TcpLayerTopTimersTickFrame.slotInv_host invSeated rfl
          (by rw [hro]; exact id) (by rw [hao]; exact id))
        (fun _ last hr0 => seat_syn_iss_rowRecords hr0 hSeats.2.1 hSeats.2.2 hUnaIss hNoHandoff hSeats.1 rowNowLe hSeatNowEq
          hFinUnsent (earliestOutstanding_none_of_unsent
            (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last nextRows.1 nextSlot
              (by rcases hSeats.2.1 with e | e <;> rw [e] <;> trivial) last).2.2.2
            (by rcases hSeats.2.1 with e | e <;> rw [e] <;> trivial) hSeats.2.2))
        (by rw [hSeatNowEq])
        (retry := fun retry fourSeat inc0 lastInc0 =>
          have before := (nextRows.1.slot_wf i row nextSlot).flight.beforeSyn hSeats.2.2
          (retry (by rw [hSeatNowEq] at fourSeat; exact fourSeat) inc0 lastInc0).seat
            (by rw [hSeatNowEq]) before.1 before.2 (by rw [hSeatNowEq])
            (fun at_ sent => hFinUnsent at_ (by rw [hSeatNowEq] at sent; exact sent)))
      exact ⟨1#u8, seatedNow, built, some len, after, es, hPlanRun, Or.inr rfl,
        fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
        fun _ => ⟨len, hlen, rfl, rfl⟩,
        offer_tail_plan_row_some_local now owes noReset hPlanRun hlen, plus', atClock, timely⟩
  · -- Branch 2: `syn_unsent = false`.
    have hSynFalse : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false := by
      simpa [hSeats] using synSpec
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
          nextRows.1 nextNotBefore nextDue nextSlot nextMut clockSettled owes noReset hSynFalse hp nextRto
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
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, { row with owes := false }, s.built) :=
        TcpLayerTopTimersProgress.plan_row_nothing_spec mem row s.key s.built (effNow s now) hSynFalse hp
      have afterEq : ({ stepped s now with rows := back (some { row with owes := false }) } : Tcp M Bf Rn Rw Ow) =
          { s with rows := back (some { row with owes := false }), clock := effNow s now } := by
        unfold stepped effNow; split <;> rfl
      have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu
          { s with rows := back (some { row with owes := false }), clock := effNow s now } (l ++ es) h := by
        rw [← afterEq]
        exact ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.no_rtt_cleared, relP.open_first⟩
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
          (Nat.add_le_add_left ((by decide : 1 ≤ 1000).trans (Nat.le_max_left 1000 _)) _)).trans fl⟩
      have hRtoPos : 1 ≤ row.rtt.rto.val := by
        have bounds := inv.slot_wf.connected
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlo, _⟩ := bounds four
        omega
      obtain ⟨persist, wake, hHold, hSettled, hFloor, hArmed, _, _, hWake, hRmi⟩ :=
        TcpLayerTopTimersProgress.offer_tail_held_timers_spec mem (stepped s now) i now row row back false
          owes noReset hSynFalse rfl hp hPrevFloor hRtFloor hRtoPos (by
            have bounds := inv.slot_wf.connected
            exact ⟨(bounds four).una_le_next, (bounds four).next_le_max⟩)
      rw [clockSettled] at hHold hFloor hArmed hWake
      let nextRow : conn.Conn Bf Rn :=
        { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      let after : Tcp M Bf Rn Rw Ow :=
        { s with rows := back (some nextRow), clock := effNow s now }
      have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
            ok (0#u8, nextRow, s.built) := by
        simp only [TcpEffect.plan_row_eq]
        have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Held := hp
        rw [hSynFalse, bind_ok, ite_eq_right (by decide), bind_ok, hPlanEq, bind_ok]
        rw [nextClock] at hHold
        exact hHold.symm ▸ by simp [nextRow, bind_ok]
      have hTail : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, after) :=
        offer_tail_plan_row_none_local now owes noReset hPlanRun
      obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
      have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
        refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                 key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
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
              (TcpLayerTopTimersOfferRow.slotInv_held mem nextRows.1 invariant nextSlot noReset hp
                hSettled hFloor hArmed hWake
                (fun _ matched => hRmi (bufLaw laws) (runsLaw laws) matched)
                (by rw [nextClock]; exact inputs.rto))
              update.clock hro hao)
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
        ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.no_rtt_cleared, relP.open_first⟩
      exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
        hTail, plus', atClock, timely⟩
    | Segment plan =>
      have four := TcpLayerTopTimersOfferRow.plan_segment_four_tuple
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row plan hp
      obtain ⟨hRing, hEarly, hShift, hWnd, hMss, hCold, hTx⟩ := build_inputs_of_slotInv_local inv four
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
              mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                ok (PLAN_AGAIN, restarted, s.built) ∧
            restarted.incarnation.congestion.cwnd.val = initialWindow restarted.incarnation.congestion.mss.val ∧
            restarted.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
            restarted.owes = true ∧ restarted.reset = .None) := by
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
              obtain ⟨hcw, hme, how, hrs⟩ := hTrue rfl
              have hPlanAgain : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (PLAN_AGAIN, row2, s.built) := by
                simp only [TcpEffect.plan_row_eq]
                simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
                have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
                rw [hPlanEq, bind_ok]
                simp only [hPos, ↓reduceIte, hidle, hrto, hgt, hRest, bind_ok, uncurry_apply_pair]
              exact Or.inr ⟨row2, hPos, hRest, hPlanAgain, hcw, hme, by rwa [owes] at how, by rwa [noReset] at hrs⟩
          · exact Or.inl ⟨row.incarnation.cc, fun _ => rfl, Or.inr ⟨hPos, idle, rto, hidle, hrto, Or.inl ⟨hgt, rfl⟩⟩⟩
        · exact Or.inl ⟨row.incarnation.cc, fun _ => rfl, Or.inl ⟨hPos, rfl⟩⟩
      rcases hGuard with ⟨cc, epoch, hCont⟩ | ⟨restarted, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2⟩
      · left
        let row2 : conn.Conn Bf Rn := { row with incarnation.cc := cc }
        have hBuildPlan : ∃ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob := by
          refine TcpLayerTopTimersOfferRow.build_total mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws)
            { row2 with now := effNow s now } plan hRing hEarly hShift hWnd
            hNxt ?_
          intro hnoSyn
          by_cases hss : row.state = .SynSent
          · exact (TcpLayerTopTimersOfferRow.plan_segment_synSent_syn
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              row plan hss hp hnoSyn).elim
          · exact hMss hss
        have finishNowBump :
            (∀ ob, output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := effNow s now } plan = ok ob →
              match ob with
              | none => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (0#u8, { row2 with now := effNow s now }, s.built)
              | some b => plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                    ok (1#u8, { row2 with now := effNow s now }, b)) →
            ∃ flags selected nextBuilt length after events,
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                  ok (flags, selected, nextBuilt) ∧
              (flags = 0#u8 ∨ flags = 1#u8) ∧
              (flags = 0#u8 → nextBuilt = s.built ∧ length = none ∧
                after = { s with rows := back (some selected), clock := effNow s now }) ∧
              (flags = 1#u8 → ∃ len, output.Built.length nextBuilt = ok len ∧ length = some len ∧
                after = { s with rows := back (some selected), prepared := .Row i, built := nextBuilt, clock := effNow s now }) ∧
              TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
              TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
              r.At (r.clock l now) events ∧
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
                       key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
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
                       key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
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
        · by_cases hOcc : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = true
          · obtain ⟨allow, checked, hCheck, hBlocked, hAllowed⟩ :=
              TcpLayerRetransAllowed.retransmission_allowed_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row2 plan.flags (effNow s now)
            cases allow with
            | true =>
              have hEqRow : checked = row2 := (hAllowed rfl).1
              subst checked
              apply finishNowBump
              intro ob hob
              cases ob <;> (
                simp only [TcpEffect.plan_row_eq]
                simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
                have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
                rw [hPlanEq, bind_ok]
                rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
                · have hrow2 : row2 = row := hreq.symm
                  rw [hrow2] at hEarlier hCheck hob ⊢
                  simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hOcc, hCheck,
                    uncurry_apply_pair, clockUpd, hob, ite_self]
                · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
                  · have hrow2 : row2 = row := hreq.symm
                    rw [hrow2] at hEarlier hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, lift, bind_ok, hOcc, hCheck,
                      uncurry_apply_pair, clockUpd, hob, ite_self]
                  · dsimp only [row2] at hEarlier hCheck hob ⊢
                    simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                      Bool.false_eq_true, hEarlier, lift, hOcc, hCheck, clockUpd, hob, ite_self])
            | false =>
              obtain ⟨wake, whenReached, whenNotReached, hDeniedPlan⟩ :=
                TcpLayerTopTimersEmitRow.plan_row_denied_shape
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row row2 checked s.key s.built (effNow s now) false plan
                  hSynFalse rfl hp hCont hEarlier hOcc hCheck
              have hUnaLtMax : row2.send.una.val < row2.send.max.val := by
                have bounds := inv.slot_wf.connected
                obtain ⟨_, hIU, hUN, hNM, _⟩ := bounds four
                have hle := TcpLayerTopTimersOfferRow.plan_segment_occupies_una_le
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  (runsLaw laws) row plan hIU hUN hNM hp hOcc
                have hlt : plan.seq.val < row.incarnation.send.max.val := hEarlier
                change row.incarnation.send.una.val < row.incarnation.send.max.val
                omega
              have blockedPartial (inc : Inc Msg)
                  (last : (cs (slotRecordId i row)).getLast? = some inc)
                  (records : RowRecords deviceMtu (runsLaw laws) row inc)
                  (episode : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
                  (fast : row.congestion.recovery = .Fast) (partialRepair : row.congestion.repair = .Partial) :
                  False := by
                have notClosed : row.state ≠ .Closed := by
                  intro state
                  simp [HasFourTuple, state] at four
                have matched := TcpLayerTopDataGeneralProcHost.activeRowInc_old
                  nextRows.1 nextSlot notClosed last
                obtain ⟨recovery, reads, _, _⟩ := records
                have notSyn : row.state ≠ .SynSent := fun state => (reads.syn_sent state).not_fast fast
                have notTw : row.state ≠ .TimeWait := by
                  intro state
                  have same := matched.tw_una_max state
                  change row.send.una.val < row.send.max.val at hUnaLtMax
                  rw [same] at hUnaLtMax
                  exact (Nat.lt_irrefl _ hUnaLtMax)
                obtain ⟨sackNegotiated, _⟩ := matched.agreed_sack_sync four notSyn notTw
                obtain ⟨_, sackRepair, _, _⟩ := recovery.fast_gate four
                have noSack : sackAgreed inc.proto = false := by
                  have noPeer : (peerSyn inc.proto).any (fun r => r.seg.hasSackPermitted) = false := by
                    apply Bool.eq_false_iff.mpr
                    intro peer
                    have repair := sackRepair notSyn (sackNegotiated.mpr peer)
                    rw [partialRepair] at repair
                    cases repair
                  simp [sackAgreed, noPeer]
                obtain ⟨_, _, _, _, _, _, _, _, connected⟩ := nextReads.1 _ matched.in_names
                obtain ⟨_, _, _, trace⟩ := connected inc (List.mem_of_getLast? last)
                have lossOk := lossDetected_of_trace trace
                have zero := TcpLayerTopRowRecovery.timeouts_of_partial_episode inc.agreed
                  (entries inc.log) (UInt32.ofNat row.send.una.val) lossOk noSack episode
                obtain ⟨_, _, nativeCount⟩ := recovery.retrans_origin_sync four hUnaLtMax
                obtain ⟨_, _, _, _, exceeded⟩ := (hBlocked rfl).1
                change conn.R1_RETRANSMISSIONS.val < row.retrans.retransmissions.val at exceeded
                rw [nativeCount, zero, Nat.zero_min] at exceeded
                exact Nat.not_lt_zero _ exceeded
              let reached : Prop := row2.timers.persist.val ≤ (effNow s now).val ∧ row2.timers.persist.val < seq.FAR.val
              let current : conn.Conn Bf Rn :=
                { row2 with
                  incarnation.resend := .No,
                  incarnation.timers := { row2.timers with
                    persist := if reached then seq.FAR else row2.timers.persist,
                    wake := wake } }
              obtain ⟨ackOpt, hAckRun, hAckSome⟩ := TcpLayerTopTimersPlan.plan_ack_total
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst current
              have hClkEq : (if effNow s now > current.now then effNow s now else current.now) = effNow s now := by
                have hcur : current.now = row.now := rfl
                rw [hcur]
                split
                · rfl
                · rename_i hng; have : ¬ row.now.val < (effNow s now).val := hng
                  exact UScalar.eq_of_val_eq (by omega)
              cases ackOpt with
              | none =>
                have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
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
                           key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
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
                      have invEq : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs (l ++ es) (effNow s now)
                          (stepped s now).reports_owed (stepped s now).advice_owed i row2 := by
                        rw [nextClock] at invariant
                        exact slotInv_update_cc_local invariant cc epoch
                      exact TcpLayerTopTimersTickFrame.slotInv_host
                        (TcpLayerTopTimersOfferRow.slotInv_denied_no_ack mem nextReads invEq noReset four hUnaLtMax
                          hNoAckOwed whenReached whenNotReached hRmiNoAck2
                          inputs.rto (fun _ last syn => ((nextRows.reads nextSlot last).syn_sent syn).hold_clear)
                          (fun _ last state una member mark =>
                            (((nextRows.reads nextSlot last).synack_ack state una).1 member mark))
                          (fun _ last notTw member =>
                            ((nextRows.reads nextSlot last).synack_head four notTw).before_fin member)
                          (hBlocked rfl).1)
                        rfl hro hao)
                obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same_last
                  H_den nextRows.2 nextSlot update rfl
                  (fun inc last hr0 => rowRecords_of_same_fields
                    (hroundResend := fun _ episode fast partialRepair =>
                      (blockedPartial inc last hr0 episode fast partialRepair).elim)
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
                  ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.no_rtt_cleared, relP.open_first⟩
                exact ⟨0#u8, nextRow, s.built, none, after, es, hPlanRun, Or.inl rfl,
                  fun _ => ⟨rfl, rfl, rfl⟩, fun h1 => ((by decide : (0#u8 : U8) ≠ 1#u8) h1).elim,
                  offer_tail_plan_row_none_local now owes noReset hPlanRun, plus', atClock, timely⟩
              | some ack =>
                let nextRow : conn.Conn Bf Rn := { current with now := effNow s now }
                have hNotSyn : row.state ≠ .SynSent := by
                  intro hss
                  cases (TcpEffect.plan_ack_effect _ _ _ _ _ _).mp hAckRun with
                  | owed _ state => exact state (by simp [TcpEffect.BeforeSync, current, row2, hss])
                obtain ⟨ob, hob⟩ := TcpLayerTopTimersOfferRow.build_total
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  (bufLaw laws) (runsLaw laws) nextRow ack hRing hEarly hShift hWnd
                  hNxt (fun _ => hMss hNotSyn)
                have hRmiAck : ∀ inc, RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) row inc →
                    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i row) nextRow inc :=
                  fun _ matched => (rmi_denied_shape_update_local (rmi_update_cc_local matched cc epoch)
                    (if reached then seq.FAR else row2.timers.persist) wake (effNow s now) rowNowLe).2
                obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 (stepped s now).rows i row back nextMut nextRow
                cases ob with
                | none =>
                  have hPlanRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                        ok (0#u8, nextRow, s.built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hClkEq, hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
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
                        exact TcpLayerTopTimersTickFrame.slotInv_host tr rfl hro hao)
                  obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same_last
                    H_den nextRows.2 nextSlot update rfl
                    (fun inc last hr0 => rowRecords_of_same_fields
                      (hroundResend := fun _ episode fast partialRepair =>
                        (blockedPartial inc last hr0 episode fast partialRepair).elim)
                      (hsynTimers := fun o st => by
                        -- a denied send stops a reached persist deadline or keeps it
                        obtain ⟨a0, p0, q0⟩ := o st
                        refine ⟨a0, ?_, q0⟩
                        show (if reached then seq.FAR else row2.timers.persist) = seq.FAR
                        split
                        · rfl
                        · exact p0) hr0 rfl rowNowLe
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (fun hss => (hNotSyn hss).elim)
                      (fun hss => (hNotSyn hss).elim)
                      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl rowNowLe))
                  have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h :=
                    ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.no_rtt_cleared, relP.open_first⟩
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
                      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) =
                        ok (1#u8, nextRow, built) := by
                    rw [hDeniedPlan, hAckRun, bind_ok]
                    dsimp only
                    rw [hClkEq, hob, bind_ok]
                  let after : Tcp M Bf Rn Rw Ow :=
                    { s with rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
                  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem (stepped s now) after i nextRow := by
                    refine { clock := nextClock.symm, owed := ?_, owed_start := ?_, owed_len := ?_,
                             key_eq := ?_, generation := ?_, cookies := ?_, cookie_ack_mtu := ?_, device_mtu := ?_, turn := ?_, deferred_mask := ?_, deferred_at := ?_,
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
                        exact TcpLayerTopTimersTickFrame.slotInv_host tr rfl hro hao)
                  obtain ⟨relP, rowsP, nbP, dueP⟩ := TcpLayerTopRowsInvPlusSteps.lift_update_same_last
                    H_den nextRows.2 nextSlot update rfl
                    (fun inc last hr0 => rowRecords_of_same_fields
                      (hroundResend := fun _ episode fast partialRepair =>
                        (blockedPartial inc last hr0 episode fast partialRepair).elim)
                      (hsynTimers := fun o st => by
                        -- a denied send stops a reached persist deadline or keeps it
                        obtain ⟨a0, p0, q0⟩ := o st
                        refine ⟨a0, ?_, q0⟩
                        show (if reached then seq.FAR else row2.timers.persist) = seq.FAR
                        split
                        · rfl
                        · exact p0) hr0 rfl rowNowLe
                      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                      (fun hss => (hNotSyn hss).elim)
                      (fun hss => (hNotSyn hss).elim)
                      rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
                      rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
                      (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl rowNowLe))
                  have plus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h :=
                    ⟨relP.kept, relP.clock_inv, relP.host_queue, ⟨cs, nextReads, rowsP, nbP, dueP⟩, relP.no_wire_close, relP.no_rtt_cleared, relP.open_first⟩
                  exact ⟨1#u8, nextRow, built, some len, after, es, hPlanRun, Or.inr rfl,
                    fun h0 => ((by decide : (1#u8 : U8) ≠ 0#u8) h0).elim,
                    fun _ => ⟨len, hlen, rfl, rfl⟩,
                    offer_tail_plan_row_some_local now owes noReset hPlanRun hlen, plus', atClock, timely⟩
          · have hOccF : ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false :=
              Bool.eq_false_iff.mpr hOcc
            have hTextNotPos : ¬ plan.text > 0#u64 := by
              intro hpos; simp [hpos] at hOccF
            have hFlagsZero : ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8) = false := by
              simpa [hTextNotPos] using hOccF
            apply finishNowBump
            intro ob hob
            cases ob <;> (
              simp only [TcpEffect.plan_row_eq]
              simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
              have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
              rw [hPlanEq, bind_ok]
              rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, _, _, _, _, _⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [hnt, ↓reduceIte, hEarlier, lift, bind_ok, hFlagsZero, decide_false,
                  Bool.false_or, Bool.false_eq_true, clockUpd, hob]
              · exact (hTextNotPos ht).elim)
        · apply finishNowBump
          intro ob hob
          cases ob <;> (
            simp only [TcpEffect.plan_row_eq]
            simp only [hSynFalse, bind_ok, Bool.false_eq_true, ↓reduceIte]
            have hPlanEq : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) := hp
            rw [hPlanEq, bind_ok]
            rcases hCont with ⟨hnt, hreq⟩ | ⟨ht, idle, rto, hidle, hrto, hbr⟩
            · have hrow2 : row2 = row := hreq.symm
              rw [hrow2] at hEarlier hob ⊢
              simp only [hnt, ↓reduceIte, hEarlier, clockUpd, bind_ok, hob]
            · rcases hbr with ⟨hngt, hreq⟩ | ⟨hgt, hrest⟩
              · have hrow2 : row2 = row := hreq.symm
                rw [hrow2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hngt, hEarlier, clockUpd, bind_ok, hob]
              · dsimp only [row2] at hEarlier hob ⊢
                simp only [ht, ↓reduceIte, hidle, hrto, hgt, hrest, bind_ok, uncurry_apply_pair,
                  Bool.false_eq_true, hEarlier, clockUpd, hob])
      · exact Or.inr ⟨plan, restarted, hSynFalse, hp, hPos, hRest, hPlanAgain, hcw, hme, how2, hrs2⟩

end RowTickOfferAndPreparePlus

#print axioms offer_tail_single_pass_plus

end TcpLayerTopRowsInvPlusPrepare
