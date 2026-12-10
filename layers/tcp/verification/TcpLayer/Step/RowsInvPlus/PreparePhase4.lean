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
import TcpLayer.Lemmas.Phases.PrepareStep
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Plus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.IdleRestart.RestartAfterIdleTotalLocal
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Inputs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Offer.Rows
import TcpLayer.Lemmas.RowsInvPlus.Prepare.PrepareRecords
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.TimerResetColdFallbackPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.RowsInvPlus.Prepare.TimerRowEmit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.IdleRestart.IdleRestartReceiptPlus
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.PlanNothingExcludesQueuedFin
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.TickEcnDeferredNotDueStep
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.TickRowOutHeldFutureWithLast
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.WakeStep
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: PrepareStepPlus, Phase4TimersPlus and the live producer bridges -/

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

variable {cookieKey : Option TcpCookieKey}

/-! ## Section 6: Unified `PrepareStepPlus` & `Phase4TimersPlus` -/

section PrepareStepPlusAndPhase4TimersPlus

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- `TcpTopInvPlus` analogue of `TcpLayerTopPhases.PrepareStep`: preserves `TcpTopInvPlus`
across `Layer.prepare` and its `emit`, `unsent`, `deferred`, and `none` continuations. -/
def PrepareStepPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopInvPlus mem laws config key cookieKey s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let Rel := TcpTopInvPlus mem laws config key cookieKey
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))

/-- Project `PrepareStepPlus` onto `TcpTopRel` given a `RecordsInv` bridge. -/
theorem PrepareStepPlus.toPrepareStep
    (hprep : PrepareStepPlus mem laws config key cookieKey)
    (hplus : ∀ {s l h}, TcpTopRel mem laws config key cookieKey s l h → TcpTopInvPlus mem laws config key cookieKey s l h) :
    TcpLayerTopPhases.PrepareStep mem laws config key cookieKey := by
  intro s l h now rel
  obtain ⟨o, s', es, hrun, hP', hat, hsome, hnone⟩ := hprep now (hplus rel)
  refine ⟨o, s', es, hrun, hP'.toRel, hat, fun hd ho => ?_, hnone⟩
  obtain ⟨hb, _, hot, hemit, huns, hdef⟩ := hsome hd ho
  refine ⟨hb, trivial, hot, fun out hout => ?_, fun f => ?_, ?_⟩
  · obtain ⟨s'', out', es', he, hl, hP'', ha, ho'⟩ := hemit out hout
    exact ⟨s'', out', es', he, hl, hP''.toRel, ha, ho'⟩
  · obtain ⟨s'', es', hu, hP'', ha, ho'⟩ := huns f
    exact ⟨s'', es', hu, hP''.toRel, ha, ho'⟩
  · obtain ⟨s'', es', hd', hP'', ha, ho'⟩ := hdef
    exact ⟨s'', es', hd', hP''.toRel, ha, ho'⟩

/-- `TcpTopInvPlus` analogue of `TcpLayerTopTimersProgressWrap.TimerProgress`. -/
abbrev TimerProgressPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  let m := tcpTakes mem
  let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
  let Rel := TcpTopInvPlus mem laws config key cookieKey
  ∃ (rk bs : Tcp M Bf Rn Rw Ow → Nat),
    (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rk s' < rk s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rk s' ≤ rk s) ∧
    (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rk s' ≤ rk s) ∧
    (∀ {s l h} (now : U64) s' s'' (w : U64),
      Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
      m.pull s' now = ok (.Nothing, s'') →
      m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
      r.clock l now < w.val ∧
        ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
          (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
            (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
              m.pull s3 w = ok (.Nothing, s4)) ∨
            rk s3 < rk s')) ∧
    (∀ {s l h} (now : U64) hd s' out s'' out',
      Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
      out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
      bs s'' < bs s) ∧
    (∀ {s l h} (now : U64) hd s' f s'',
      Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
      m.LayerInst.unsent s' now f = ok s'' →
      bs s'' < bs s)

/-- Assemble `TimerProgressPlus` from `TcpTopInvPlus` preservation across `Layer.prepare`. -/
theorem progress_step_of_prepare_step_plus
    (hprep_plus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey s l h →
      ∃ o s' es, (tcpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
        TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h)
    [noCookie : NoCookieKey cookieKey] :
    TimerProgressPlus mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  refine ⟨TcpLayerTopTimersProgress.rank, TcpLayerTopTimersBurst.retryBurst mem,
    fun now _ H hpull => TcpLayerTopTimersProgress.progress_clause1 now H.toRel hpull,
    fun now _ H hpull => TcpLayerTopTimersProgress.progress_clause2 now H.toRel hpull,
    fun now _ H hprep => TcpLayerTopTimersProgress.progress_clause3 now H.toRel hprep,
    ?_,
    fun now hd _ out _ out' H hprep hlen hemit => by
      obtain ⟨o0, s0, es0, hprep0, hPlus0⟩ := hprep_plus now H
      rw [hprep] at hprep0
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      exact TcpLayerTopTimersBurstHost.prepare_emit_burst_lt now hd out out' H.toRel hprep hPlus0.toRel hlen hemit,
    fun now hd _ f _ H hprep hunsent => by
      obtain ⟨o0, s0, es0, hprep0, hPlus0⟩ := hprep_plus now H
      rw [hprep] at hprep0
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      exact TcpLayerTopTimersBurstHost.prepare_unsent_burst_lt now hd f H.toRel hprep hPlus0.toRel hunsent⟩
  intro s l h now s' _ w H hprep _ hwake hw_ne hclk_lt
  obtain ⟨o0, s0, es0, hprep0, hPlus0⟩ := hprep_plus now H
  rw [hprep] at hprep0
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
  obtain ⟨_, _, hRowsP', _, _⟩ := hPlus0.witness
  have hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, TcpLayerTopTimersWake.planOf mem row = ok p :=
    fun _ _ hslot => TcpLayerTopTimersPlan.planOf_total mem laws config key hRowsP'.1 hslot
  obtain ⟨hlt_w, hadv⟩ :=
    TcpLayerTopTimersQuiet.progress_clause4_quiet now w H.toRel hprep hwake hw_ne hclk_lt hplan_s'
  obtain ⟨o'', s3, _, hprep3, _⟩ := hprep_plus w hPlus0
  refine ⟨hlt_w, o'', s3, hprep3, ?_⟩
  rcases hadv o'' s3 hprep3 with hsome | hrk
  · exact Or.inl hsome
  · exact Or.inr (Or.inr (Or.inr hrk))

/-- `TcpTopInvPlus` analogue of `TcpLayerTopAssembly.Phase4Timers`: complete Phase 4 interface
over `Rel := TcpTopInvPlus mem laws config key`. -/
structure Phase4TimersPlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop where
  prepare_step : PrepareStepPlus mem laws config key cookieKey
  unblocked_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key cookieKey s l h →
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key cookieKey s' l h
  wake_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key cookieKey s l h →
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress_step : TimerProgressPlus mem laws config key cookieKey

/-- Build `Phase4TimersPlus` directly from `PrepareStepPlus`: `unblocked_step_plus` (Section 1),
`wake_step`, and `progress_step_of_prepare_step_plus` are all unconditional! -/
theorem phase_four_timers_plus (prepare : PrepareStepPlus mem laws config key cookieKey)
    [noCookie : NoCookieKey cookieKey] :
    Phase4TimersPlus mem laws config key cookieKey where
  prepare_step := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (prepare
  unblocked_step := unblocked_step_plus
  wake_step := fun H => TcpLayerTopTimersWakeStep.wake_step H.toRel
  progress_step :=
    progress_step_of_prepare_step_plus (fun now H => by
      obtain ⟨o, s', es, run, kept, _⟩ := prepare now H
      exact ⟨o, s', es, run, kept⟩))

/-- Unified `PrepareStepPlus` assembly over `TcpTopInvPlus`: wires
`prepare_owed_reset_step_plus` (Section 2), `prepare_records_of_offers_at_prior_plus` &
`offer_row_records_at_prior_plus` & `dueOfferPlus_of_plus_inputs` (Section 4),
`timerResetColdFallback_plus` (Section 2), `timer_row_emit_plus` (Section 5),
`timerRowDeferred_plus` (**100% unconditional**, Section 3), and
`prepare_none_continuations_plus` (Section 4)! -/
theorem prepareStepPlus_of_plus_inputs
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config cookieKey key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey)
    (rowEmitResidual : RowEmitPlusResidual mem laws config key cookieKey)
    (timerRowUnsent : TimerRowUnsentPlus mem laws config key cookieKey)
    [noCookie : NoCookieKey cookieKey] :
    PrepareStepPlus mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have dueOffer : DueOfferReceiptPlus mem laws config key none :=
    dueOfferPlus_of_plus_inputs tickDeferred
  intro s l h now H
  have rel := H.toRel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      prepare_owed_reset_step_plus now H hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, rest, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 :=
          Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rowsP, _, _⟩ := H.witness
    obtain ⟨count, counted, _⟩ := rowsP.1.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      prepare_records_of_offers_at_prior_plus now H count counted
        (fun asked current prior i hAsked currPlus priorAt _ => by
          obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
          cases present with
          | none =>
            have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
              simp only [TcpEffect.Tcp.offer_eq]
              rw [write, bind_ok]
              have hback := laws.rows.2.2.2 current.rows i back write
              simp [hback]
            exact ⟨none, current, [], offerNone,
              by simpa only [List.append_nil] using currPlus,
              (fun _ hmem => nomatch hmem),
              (fun hrec => by simpa only [List.append_nil] using hrec)⟩
          | some row =>
            exact offer_row_records_at_prior_plus now asked H hAsked currPlus priorAt actual
              dueOffer idleRestart (fun {_ _ _} now0 {_ _} plus0 slot0 =>
                offerRowPlusInputs_of_residual now0 plus0 slot0))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq
      subst o
      obtain ⟨_, hreset | ⟨at_, row, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          timerResetColdFallback_plus now hd H hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow,
          trivial, onTime,
          timer_row_emit_plus rowEmitResidual now hd at_ H run hrow kept,
          timerRowUnsent now hd at_ H run hrow kept,
          timerRowDeferred_plus now hd at_ H run hrow kept⟩
    · intro eq
      subst o
      exact prepare_none_continuations_plus now H run kept onTime

/-- Complete `Phase4TimersPlus` builder from the minimal Phase 4 `RowsInvPlus` inputs. -/
theorem phaseFourTimersPlus_of_plus_inputs
    (tickDeferred : TickDeferredReceiptPlus (mem := mem) laws config cookieKey key)
    (idleRestart : IdleRestartReceiptPlus mem laws config key cookieKey)
    (rowEmitResidual : RowEmitPlusResidual mem laws config key cookieKey)
    (timerRowUnsent : TimerRowUnsentPlus mem laws config key cookieKey)
    [noCookie : NoCookieKey cookieKey] :
    Phase4TimersPlus mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (phase_four_timers_plus
    (prepareStepPlus_of_plus_inputs tickDeferred idleRestart
      rowEmitResidual timerRowUnsent))

/-! ### Live Phase-4 Producer Bridges (`IdleRestart`, `HeldFuture`, & `MeetsRfc`) -/

/-- `IdleRestartReceiptPlus`, from `TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus`. -/
theorem idleRestartReceiptPlus
    [noCookie : NoCookieKey cookieKey] : IdleRestartReceiptPlus mem laws config key cookieKey := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s cs l h i row restarted back plan now hRel hR hPlus hnb hdue hslot hmut hclk _ _ _
    hplan hpos hrun
  exact TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus now hRel hR hPlus hnb hdue hslot hmut
    hclk hplan hpos hrun

/-- Record the pacing expiry without recording a retransmission timeout. -/
theorem heldFuturePlus
    [noCookie : NoCookieKey cookieKey] :
    SelectedTickReceiptPlus (mem := mem) laws config cookieKey key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t,
        TcpLayerTopTimersTickCloseLog.closeEv nm pair (.timerExpired t) ∉ es) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro s s' cs l h i r closed rel reads rows notBefore dueBefore present guard tick
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue
    rows.1 notBefore dueBefore present
  have four := TcpLayerTopTimersTickRelCalm.hasFourTuple_of_due inv (Or.inl guard.1.1.wake_due)
  obtain ⟨_, back, read, readMut⟩ := laws.rows.1 s.rows i
  have mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some r, back) := by
    obtain ⟨_, _, _, slotRead⟩ := present
    rw [read] at slotRead; rw [readMut, ok_inj slotRead]
  obtain ⟨row1, run⟩ := TcpLayerTopTimersTickRelCalm.output_tick_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    s.clock inv four
  have bumped := (TcpLayerTopTimersTickHost.output_tick_bumped
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r s.clock).trans run
  have live := inv.slot_wf.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, last, _, _⟩ :=
    live four
  have notTimeWait := TcpLayerTopTimersTickHeldFuture.no_timeWait_of_rowReads_deferred
    (rows.reads present last) guard.1.2
  obtain ⟨out, _, kept, atNow, own, timed, ⟨cs', reads', rows', nb', due', other, recStep⟩, -, -, -⟩ :=
    TcpLayerTopTimersTickHeldFuture.tick_row_out_held_future_with_last
      rel reads rows.1 notBefore dueBefore rfl present mutable guard.1 guard.2 notTimeWait bumped tick
  refine ⟨out, _, ?_, kept, atNow, own, cs', reads', ⟨rows', recStep rows.2⟩,
    nb', due', other, timed⟩
  intro nm pair t present
  have eq := List.mem_singleton.mp present
  cases eq

end PrepareStepPlusAndPhase4TimersPlus

#print axioms progress_step_of_prepare_step_plus

#print axioms phase_four_timers_plus

#print axioms prepareStepPlus_of_plus_inputs

#print axioms phaseFourTimersPlus_of_plus_inputs

#print axioms idleRestartReceiptPlus

#print axioms heldFuturePlus

end TcpLayerTopRowsInvPlusPrepare
