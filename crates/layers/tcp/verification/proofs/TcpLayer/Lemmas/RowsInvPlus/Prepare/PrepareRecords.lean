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
import TcpLayer.Lemmas.RowsInvPlus.Prepare.OwedRecords
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.WithUnread
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame
import TcpLayer.Lemmas.Timers.Finished.PrepareNoneContinuations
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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `prepare` keeps `TcpTopInvPlus` with no reply owed, given that each row's offer does. -/
theorem prepare_records_of_empty_queue_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Selected : Usize → Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop)
    (offer : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∀ current prior i, TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h →
      MadeAt r (r.clock l now) prior → (current.deferred_mask ≠ 0#u8 → current.deferred_at = effNow s now) →
      i < count →
      ∃ length next events, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next ((l ++ prior) ++ events) h ∧
        MadeAt r (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        RowsKept mem current next ∧ ClearsWaits mem current next events ∧
        ∀ len, length = some len → Selected len next ((l ++ prior) ++ events)) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      ClearsWaits mem s after events ∧
      ∀ hd, header = some hd → Selected hd.len after (l ++ events) := by
  intro m r
  let time := r.clock l now
  let Ready (length : Option Usize) (state : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopInvPlus mem laws config key cookieKey deviceMtu state (l ++ events) h ∧
      MadeAt r time events ∧ OnTime r l events time time ∧
      ClearsWaits mem s state events ∧
      (state.deferred_mask ≠ 0#u8 → state.deferred_at = effNow s now) ∧
      ∀ len, length = some len → Selected len state (l ++ events)
  have initial (clear : s.deferred_mask = 0#u8) : Ready none s := by
    refine ⟨[], by simpa only [List.append_nil] using H, ?_, ?_, .of_rows rfl, fun late => absurd clear late, fun _ impossible => nomatch impossible⟩
    · intro _ member; cases member
    · intro recoverable; simpa only [List.append_nil] using recoverable
  let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
  obtain ⟨clockPlus, clockAt, clockOnTime⟩ := step_clock_plus now H
  replace clockAt := MadeAt.of_clock clockAt
  have clocked (same : s.deferred_at = effNow s now) : Ready none (stepped s now) :=
    ⟨clockEvents, clockPlus, clockAt, clockOnTime,
      .of_rows (by rw [TcpLayerStepClock.stepped_eq]),
      fun _ => (congrArg Tcp.deferred_at (TcpLayerStepClock.stepped_eq s now)).trans same, fun _ impossible => nomatch impossible⟩
  have cleared (next : Tcp M Bf Rn Rw Ow)
      (run : Tcp.clear_deferred mem (stepped s now) = ok next) :
      Ready none next := by
    obtain ⟨clearedState, actual, keptPlus⟩ := clear_deferred_keeps_plus clockPlus
    have same := ok_inj (actual.symm.trans run)
    subst next
    have clear : clearedState.deferred_mask = 0#u8 := by
      obtain ⟨_, table, _⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows (stepped s now)
        fun _ => ⟨count, (congrArg (fun t : Tcp M Bf Rn Rw Ow =>
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows)
            (TcpLayerStepClock.stepped_eq s now)).trans counted⟩
      rw [ok_inj (run.symm.trans table)]
    exact ⟨clockEvents, keptPlus, clockAt, clockOnTime, clearsWaits_of_prepare_clear (laws := laws) counted run,
      fun late => absurd clear late, fun _ impossible => nomatch impossible⟩
  have advance (current : Tcp M Bf Rn Rw Ow) (i : Usize)
      (ready : Ready none current) (inside : i < count) :
      ∃ length next, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧ Ready length next := by
    obtain ⟨prior, priorPlus, priorAt, priorOnTime, priorCleared, putOff, _⟩ := ready
    obtain ⟨length, next, events, run, kept, timed, onTime, rows, cleared, selected⟩ :=
      offer current prior i priorPlus priorAt putOff inside
    have frame := TcpLayerColdWalk.offer_frame mem current i _ _ _ run
    refine ⟨length, next, run, prior ++ events, ?_, ?_, ?_, priorCleared.append cleared rows, fun late => frame.at_eq.trans (putOff (frame.mask ▸ late)), ?_⟩
    · simpa only [List.append_assoc] using kept
    · intro e member
      exact (List.mem_append.1 member).elim (priorAt e) (timed e)
    · intro recoverable
      simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
    · intro len chosen
      simpa only [List.append_assoc] using selected len chosen
  obtain ⟨header, after, run, events, kept, timed, onTime, cleared, _, selected⟩ :=
    TcpLayerTopTimersProgressWrap.prepare_of_row_offers_when_empty mem now H.toRel count counted
      empty Ready initial clocked cleared advance
  cases header with
  | none =>
    exact ⟨none, _, events, run, kept.with_unread _ _ _ _ _, timed, onTime, cleared, fun _ impossible => nomatch impossible⟩
  | some hd =>
    exact ⟨some hd, after, events, run, kept, timed, onTime, cleared, fun _ same =>
      by cases (Option.some.inj same); exact selected hd.len rfl⟩

/-- `prepare` keeps `TcpTopInvPlus`, given that each row's offer does. -/
theorem prepare_records_of_offers_at_prior_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∀ asked current prior i, (asked = TcpLayerStepClock.clockAt now ∨ asked = effNow s now) →
      TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h →
      MadeAt r (r.clock l now) prior → (current.deferred_mask ≠ 0#u8 → current.deferred_at = effNow s now) →
      i < count →
      ∃ length next events, Tcp.offer mem current i asked = ok (length, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next ((l ++ prior) ++ events) h ∧
        MadeAt r (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        RowsKept mem current next ∧ ClearsWaits mem current next events) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) ∧
      ClearsWaits mem s after events := by
  intro r
  by_cases empty : s.owed_len = 0#usize
  · obtain ⟨header, after, events, run, kept, timed, onTime, cleared, _⟩ :=
      prepare_records_of_empty_queue_offers_at_prior_plus now H count counted empty (fun _ _ _ => True)
        (by
          dsimp only
          intro current prior i sound priorAt putOff inside
          obtain ⟨length, next, events, run, kept, timed, onTime, rows, cleared⟩ :=
            offer (TcpLayerStepClock.clockAt now) current prior i (Or.inl rfl) sound priorAt putOff inside
          exact ⟨length, next, events, run, kept, timed, onTime, rows, cleared, fun _ _ => trivial⟩)
    exact ⟨header, after, events, run, kept, timed, onTime, cleared⟩
  · exact prepare_records_of_owed_plus now H
      (Nat.pos_of_ne_zero fun zero => empty (UScalar.eq_of_val_eq zero)) count counted
      fun current prior i => offer _ current prior i (Or.inr rfl)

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

#print axioms prepare_records_of_offers_at_prior_plus

#print axioms prepare_none_continuations_plus

end TcpLayerTopRowsInvPlusPrepare
