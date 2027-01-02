import TcpLayer.Top.Join.WaitersHeld
import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.NextOwed
import TcpLayer.Effect.Tcp.RowWaits
import TcpLayer.Lemmas.Queue.ChosenEntry
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.WithUnread
import TcpLayer.Lemmas.Timers.ColdWalk.OfferFrame
import TcpLayer.Lemmas.Timers.Deferred.Settled
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Tick.TimerMade

/-! # `prepare` keeps the invariant while a reply is owed

It chooses the first reply that does not wait. When every one waits, or a reply
was the last to go, the rows are asked, and then the queue again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open TcpLayerStepClock (effNow stepped stepped_eq)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusPrepare

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- `next_owed` writes no field the invariant reads. -/
private theorem next_owed_plus (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    ∃ answer s', Tcp.next_owed mem s = ok (answer, s') ∧ s'.rows = s.rows ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l h := by
  obtain ⟨answer, s', run⟩ := TcpEffect.Tcp.next_owed_total H.clock_inv.owed_ring
  refine ⟨answer, s', run, ?_⟩
  cases TcpEffect.Tcp.next_owed_run run <;> exact ⟨rfl, rfl, rfl, H.with_unread _ _ _ _ _⟩

/-- What `choose_len` answers is what `prepare` leaves. -/
private theorem prepare_of_choose_len (now : U64)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {answer : Option Usize} {after : Tcp M Bf Rn Rw Ow}
    (chosen : Tcp.choose_len mem s now = ok (answer, after)) :
    ∃ header, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) := by
  cases answer with
  | none => exact ⟨none, (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet chosen)⟩
  | some len =>
    obtain ⟨header, run, -⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_some_of_choose_len mem now len H.toRel chosen
    exact ⟨some header, run⟩

include laws in
/-- Moving the clock and clearing scheduling deferrals keep each wait marker. -/
theorem clearsWaits_of_prepare_clear {next : Tcp M Bf Rn Rw Ow}
    {events : List (CallsEv Msg)} {now : U64} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (clear : Tcp.clear_deferred mem (stepped s now) = ok next) :
    ClearsWaits mem s next events := by
  have stable := RowsRel.of_clear_deferred laws
    (R := fun old row => row.incarnation.wait_v6 = old.incarnation.wait_v6)
    (fun marked row => by
      obtain ⟨_, _, shaped⟩ := TcpLayerTopTimersDeferred.walkRow_eq marked row
      rw [shaped]) (by rw [stepped_eq]; exact counted) clear
  exact (ClearsWaits.of_stable stable).before_rows
    (congrArg Tcp.rows (stepped_eq s now)).symm

include laws in
private theorem clearsWaits_of_prepare_clock {next : Tcp M Bf Rn Rw Ow}
    {events : List (CallsEv Msg)} {now : U64} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (shape : TcpLayerTopTimersDeferred.Settled mem s now next) :
    ClearsWaits mem s next events := by
  rcases shape with ⟨rfl, _⟩ | ⟨clear, _⟩
  · exact .of_rows rfl
  · exact clearsWaits_of_prepare_clear (laws := laws) counted clear

/-- `prepare` keeps the invariant while a reply is owed, given that each row's offer does. -/
theorem prepare_records_of_owed_plus
    (now : U64) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (owing : 0 < s.owed_len.val) (count : Usize)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
      ∀ current prior i, TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ prior) h →
      MadeAt r (r.clock l now) prior → (current.deferred_mask ≠ 0#u8 → current.deferred_at = effNow s now) →
      i < count →
      ∃ length next events, Tcp.offer mem current i (effNow s now) = ok (length, next) ∧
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
  let Ready (current : Tcp M Bf Rn Rw Ow) : Prop :=
    ∃ events, TcpTopInvPlus mem laws config key cookieKey deviceMtu current (l ++ events) h ∧
      MadeAt r (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) ∧
      ClearsWaits mem s current events ∧
      (current.deferred_mask ≠ 0#u8 → current.deferred_at = effNow s now)
  have finish {answer : Option Usize} {after : Tcp M Bf Rn Rw Ow}
      (chosen : Tcp.choose_len mem s now = ok (answer, after)) (ready : Ready after) :
      ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (header, after) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
        MadeAt r (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) ∧
      ClearsWaits mem s after events := by
    obtain ⟨header, run⟩ := prepare_of_choose_len now H chosen
    obtain ⟨events, kept, made, onTime, cleared, _⟩ := ready
    exact ⟨header, after, events, run, kept, made, onTime, cleared⟩
  obtain ⟨clocked, atClock, onClock⟩ := step_clock_plus now H
  obtain ⟨s₂, counted₂, shape, native⟩ :=
    TcpLayerTopTimersDeferred.choose_len_owing laws.rows now owing counted
  have kept₂ : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₂
      (l ++ if TcpLayerStepClock.clockAt now > s.clock then
        [.clockTick (TcpLayerStepClock.clockAt now).val] else []) h := by
    rcases shape with ⟨rfl, -⟩ | ⟨clear, -⟩
    · exact stepped_eq s now ▸ clocked
    · obtain ⟨_, run, kept⟩ := clear_deferred_keeps_plus clocked
      exact ok_inj (run.symm.trans clear) ▸ kept
  have putOff₂ : s₂.deferred_mask ≠ 0#u8 → s₂.deferred_at = effNow s now := by
    rcases shape with ⟨rfl, same⟩ | ⟨-, _, rfl⟩
    · exact same
    · exact fun late => absurd rfl late
  obtain ⟨answer, s₃, next, rows₃, mask₃, at₃, kept₃⟩ := next_owed_plus kept₂
  have ready₃ : Ready s₃ :=
    ⟨_, kept₃, .of_clock atClock, onClock, (clearsWaits_of_prepare_clock (laws := laws) counted shape).after_rows rows₃,
      fun late => at₃.trans (putOff₂ (mask₃ ▸ late))⟩
  rcases TcpEffect.Tcp.chooseOwing_next next with choice | choice <;> rw [choice] at native
  · exact finish native ready₃
  · obtain ⟨choice, s₄, scan, ⟨events, kept₄, made, onTime, cleared₄, putOff₄⟩, -⟩ :=
      TcpLayerTopTimersProgressWrap.choose_rows_cold_of_offer mem s₃ (effNow s now) answer.isSome count
        (rows₃ ▸ counted₂) Ready (fun _ => True) ready₃ trivial
        (fun _ at_ ready => TcpEffect.Tcp.row_waits_total laws.rows ready.choose_spec.1.clock_inv.owed_ring at_)
        (by
          rintro current i ⟨prior, priorKept, priorMade, priorOnTime, priorCleared, putOff⟩ inside
          obtain ⟨length, next, events, run, kept, made, onTime, rows, cleared⟩ :=
            offer current prior i priorKept priorMade putOff inside
          have frame := TcpLayerColdWalk.offer_frame mem current i _ _ _ run
          have putOff' : next.deferred_mask ≠ 0#u8 → next.deferred_at = effNow s now :=
            fun late => frame.at_eq.trans (putOff (frame.mask ▸ late))
          rw [List.append_assoc] at kept
          have made' : MadeAt r (r.clock l now) (prior ++ events) := fun e among =>
            (List.mem_append.1 among).elim (priorMade e) (made e)
          have onTime' : OnTime r l (prior ++ events) (r.clock l now) (r.clock l now) :=
            fun recoverable => by
              simpa only [List.append_assoc] using onTime (priorOnTime recoverable)
          have cleared' := priorCleared.append cleared rows
          exact ⟨length, next, run, ⟨_, kept, made', onTime', cleared', putOff'⟩,
            fun _ _ _ => ⟨_, kept.with_unread _ _ _ _ _, made', onTime', cleared', putOff'⟩,
            fun _ _ _ _ => trivial⟩)
    rw [TcpEffect.Tcp.chooseAfterRows, scan, bind_ok] at native
    simp only [uncurry_apply_pair] at native
    cases choice with
    | some => exact finish native ⟨events, kept₄.with_unread _ _ _ _ _, made, onTime, cleared₄, putOff₄⟩
    | none =>
      obtain ⟨_, _, last, rows₅, mask₅, at₅, kept₅⟩ := next_owed_plus kept₄
      exact finish (native.trans last) ⟨events, kept₅, made, onTime, cleared₄.after_rows rows₅,
        fun late => at₅.trans (putOff₄ (mask₅ ▸ late))⟩

end TcpLayerTopRowsInvPlusPrepare
