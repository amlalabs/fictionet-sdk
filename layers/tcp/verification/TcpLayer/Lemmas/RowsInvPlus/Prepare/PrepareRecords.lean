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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Reset.TimerResetColdFallbackPlus
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.WithPrepared
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Finished.PrepareNoneContinuations
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareFullDeferredOwedResetStep
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.LayerPrepare

/-! # TcpLayerTopRowsInvPlusPrepare: Layer.prepare records -/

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

/-- `TcpTopInvPlus` upgrade of `prepare_records_of_empty_queue_offers_at_prior`. -/
theorem prepare_records_of_empty_queue_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Selected : Usize → Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop)
    (offer : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∀ current prior i, TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h →
      MadeAt r (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next ((l ++ prior) ++ events) h ∧
        MadeAt r (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        ∀ len, length = some len → Selected len next ((l ++ prior) ++ events)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      ∀ hd, header = some hd → Selected hd.len after (l ++ events) := by
  intro m r
  let time := r.clock l now
  let Ready (length : Option Usize) (state : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopInvPlus mem laws config key cookieKey deviceMtu state (l ++ events) h ∧
      MadeAt r time events ∧ OnTime r l events time time ∧
      ∀ len, length = some len → Selected len state (l ++ events)
  have initial : Ready none s := by
    refine ⟨[], by simpa only [List.append_nil] using H, ?_, ?_, fun _ impossible => nomatch impossible⟩
    · intro _ member; cases member
    · intro recoverable; simpa only [List.append_nil] using recoverable
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨clockPlus, clockAt, clockOnTime⟩ := step_clock_plus now H
  replace clockAt := MadeAt.of_clock clockAt
  have clocked : Ready none (stepped s now) :=
    ⟨clockEvents, clockPlus, clockAt, clockOnTime, fun _ impossible => nomatch impossible⟩
  have cleared (next : Tcp M Bf Rn Rw Ow)
      (run : Tcp.clear_deferred mem (stepped s now) = ok next) :
      Ready none next := by
    obtain ⟨clearedState, actual, keptPlus⟩ := clear_deferred_keeps_plus clockPlus
    have same := ok_inj (actual.symm.trans run)
    subst next
    exact ⟨clockEvents, keptPlus, clockAt, clockOnTime, fun _ impossible => nomatch impossible⟩
  have advance (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (ready : Ready none current) (inside : i < count) :
      ∃ length next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧ Ready length next := by
    obtain ⟨prior, priorPlus, priorAt, priorOnTime, _⟩ := ready
    obtain ⟨length, next, events, run, kept, timed, onTime, selected⟩ :=
      offer current prior i priorPlus priorAt inside
    refine ⟨length, next, run, prior ++ events, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using kept
    · intro e member
      exact (List.mem_append.1 member).elim (priorAt e) (timed e)
    · intro recoverable
      simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
    · intro len chosen
      simpa only [List.append_assoc] using selected len chosen
  obtain ⟨header, after, run, events, kept, timed, onTime, selected⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_of_row_offers_when_empty mem now H.toRel count counted
      empty Ready initial clocked cleared advance
  cases header with
  | none =>
    obtain ⟨cs, reads, rows, notBefore, due⟩ := kept.witness
    have keptFinal : TcpTopInvPlus mem laws config key cookieKey deviceMtu { after with prepared := .Nothing } (l ++ events) h :=
      { kept := kept.kept
        clock_inv := { kept.clock_inv with }
        host_queue := { kept.host_queue with }
        witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
        only_logged := kept.only_logged
        open_first := kept.open_first }
    exact ⟨none, _, events, run, keptFinal, timed, onTime, fun _ impossible => nomatch impossible⟩
  | some hd =>
    exact ⟨some hd, after, events, run, kept, timed, onTime, fun _ same =>
      by cases (Option.some.inj same); exact selected hd.len rfl⟩

/-- `TcpTopInvPlus` upgrade of `prepare_records_of_deferred_owed_offers_at_prior`. -/
theorem prepare_records_of_deferred_owed_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∀ current prior i, TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h →
      MadeAt r (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i (effNow s now) = ok (length, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next ((l ++ prior) ++ events) h ∧
        MadeAt r (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  let time := r.clock l now
  let Ready (current : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ events) h ∧
      MadeAt r time events ∧ OnTime r l events time time
  let clocked := stepped s now
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨clockPlus, clockAt, clockOnTime⟩ := step_clock_plus now H
  replace clockAt := MadeAt.of_clock clockAt
  have initial : Ready clocked := ⟨clockEvents, clockPlus, clockAt, clockOnTime⟩
  have clockedCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows =
      ok count := by
    unfold clocked stepped
    split <;> exact counted
  obtain ⟨choice, scanned, scan, ⟨events, scannedPlus, atNow, timely⟩, _⟩ :=
    TcpLayerTopTimersProgressWrap.choose_rows_cold_of_offer mem clocked (effNow s now)
      count clockedCount Ready (fun _ => True) initial trivial (by
        intro current i sound inside
        obtain ⟨prior, priorPlus, priorAt, priorOnTime⟩ := sound
        obtain ⟨length, next, events, actual, kept, timed, onTime⟩ :=
          offer current prior i priorPlus priorAt inside
        have kept' : TcpTopInvPlus mem laws config key cookieKey deviceMtu next (l ++ (prior ++ events)) h := by
          simpa only [List.append_assoc] using kept
        have timed' : MadeAt r time (prior ++ events) := by
          intro e member
          exact (List.mem_append.1 member).elim (priorAt e) (timed e)
        have onTime' : OnTime r l (prior ++ events) time time := by
          intro recoverable
          simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
        exact ⟨length, next, actual, ⟨_, kept', timed', onTime'⟩,
          fun _ _ _ => ⟨_, TcpLayerTopRowsInvPlus.TcpTopInvPlus.with_prepared kept' .Nothing, timed', onTime'⟩, fun _ _ _ _ => trivial⟩)
  have selected := TcpLayerTopTimersProgressWrap.choose_len_of_deferred_owed_of_cold_walk
    mem now H.toRel positive mask deferred scan
  have finish (len : Usize) (prepared : Prepared)
      (chosen : Tcp.choose_len mem s now = ok (some len, { scanned with prepared := prepared })) :
      ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
        MadeAt r time events ∧ OnTime r l events time time := by
    obtain ⟨header, run, _⟩ := TcpLayerTopTimersProgressWrap.prepare_some_of_choose_len
      mem now len H.toRel chosen
    obtain ⟨cs, reads, rows, notBefore, due⟩ := scannedPlus.witness
    exact ⟨some header, _, events, run,
      { kept := scannedPlus.kept
        clock_inv := { scannedPlus.clock_inv with }
        host_queue := { scannedPlus.host_queue with }
        witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
        only_logged := scannedPlus.only_logged
        open_first := scannedPlus.open_first },
      atNow, timely⟩
  cases choice with
  | none =>
    rcases selected with ⟨_, waits⟩ | ⟨_, head, _, chosen⟩
    · have run : (tcpTakes mem).LayerInst.prepare s now = ok (none, { scanned with prepared := .Nothing }) := by
        show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now = _
        exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet waits)
      obtain ⟨cs, reads, rows, notBefore, due⟩ := scannedPlus.witness
      exact ⟨none, _, events, run,
        { kept := scannedPlus.kept
          clock_inv := { scannedPlus.clock_inv with }
          host_queue := { scannedPlus.host_queue with }
          witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩
          only_logged := scannedPlus.only_logged
          open_first := scannedPlus.open_first },
        atNow, timely⟩
    · exact finish (TcpEffect.wireLen head) .Reset chosen
  | some row =>
    obtain ⟨i, len⟩ := row
    exact finish len (.Row i) selected

/-- `prepare` keeps `TcpTopInvPlus`, given that each row's offer does. -/
theorem prepare_records_of_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h →
      MadeAt r (r.clock l now) prior → i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next ((l ++ prior) ++ events) h ∧
        MadeAt r (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now)) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  intro r
  by_cases empty : s.owed_len = 0#usize
  · obtain ⟨header, after, events, run, kept, timed, onTime, _⟩ :=
      prepare_records_of_empty_queue_offers_at_prior_plus now H count counted empty (fun _ _ _ => True)
        (by
          dsimp only
          intro current prior i sound priorAt inside
          obtain ⟨length, next, events, run, kept, timed, onTime⟩ :=
            offer (TcpLayerStepClock.clockAt now) current prior i (Or.inl rfl) sound priorAt inside
          exact ⟨length, next, events, run, kept, timed, onTime, fun _ _ => trivial⟩)
    exact ⟨header, after, events, run, kept, timed, onTime⟩
  · have positive : 0 < s.owed_len.val :=
      Nat.pos_of_ne_zero (fun zero => empty (UScalar.eq_of_val_eq zero))
    by_cases blocked : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
        s.deferred_at = effNow s now
    · obtain ⟨header, after, events, run, kept, timed, onTime⟩ :=
        prepare_records_of_deferred_owed_offers_at_prior_plus now H positive blocked.1 blocked.2 count counted
          (fun current prior i sound priorAt inside =>
            offer _ current prior i (Or.inr rfl) sound priorAt inside)
      exact ⟨header, after, events, run, kept, timed, onTime⟩
    · have immediate : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
          s.deferred_at ≠ effNow s now := by
        by_cases bit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact Or.inl bit
        · exact Or.inr (fun same => blocked ⟨bit, same⟩)
      obtain ⟨header, after, events, run, chosen, kept, timed, continues, _⟩ :=
        prepare_owed_reset_step_plus now H positive immediate
      cases header with
      | none => cases chosen
      | some hd => exact ⟨some hd, after, events, run, kept, timed, (continues hd rfl).2.2.1⟩

/-- `TcpTopInvPlus` upgrade of `prepare_none_continuations`. -/
theorem prepare_none_continuations_plus
    {s after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (none, after))
    (kept : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es) h)
    (timed : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      OnTime r l es (r.clock l now) (r.clock l now)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
      ((∃ next, m.pull after now = ok (.Nothing, next)) →
        (∀ w : U64, m.LayerInst.wake after = ok w → r.clock l now < w.val →
          ¬ r.Due (l ++ es) (r.clock l now)) ∧
        ∀ w : U64, m.LayerInst.wake after = ok w → w.val = U64.max →
          r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)) :=
  TcpLayerTopTimersFinished.prepare_none_continuations mem now H.toRel run kept.toRel timed

end RowTickOfferAndPreparePlus

#print axioms prepare_records_of_empty_queue_offers_at_prior_plus

#print axioms prepare_records_of_deferred_owed_offers_at_prior_plus

#print axioms prepare_records_of_offers_at_prior_plus

#print axioms prepare_none_continuations_plus

end TcpLayerTopRowsInvPlusPrepare
