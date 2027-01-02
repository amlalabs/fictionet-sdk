import LinkLayer.Lemmas.Progress.FirstSolicit
import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Top.Deps.CallRan
import LinkLayer.Top.Deps.Deferred

/-! # `prepare` at the top, with the `emit`, `unsent` or `deferred` that may follow it -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect LinkDriven
open LinkLayerForm (LinkCrossed)

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config}

section Planned

variable {s : lm.State} {l : List _root_.Link.Calls.Ev} {h : LinkCrossed} {now : U64}
  {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

/-- `emit` of the frame planned. -/
private theorem emit_keeps (rel : TopRel c s l h) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest s hd) (out : Slice U8) (size : out.length = hd.len.val) :
    ∃ s' out' es, lm.layer.emit s now out = ok (s', out') ∧ out'.length = hd.len.val ∧
      TopRel c s' (l ++ es) (h ++ [.down (.unit hd.requested out'.val)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, rel⟩ := rel
  obtain ⟨q1, _, start⟩ := call_start rel.inv le_rfl
  obtain ⟨s', out', _, _, went, -⟩ := plan_emits start.inv rel.solicit_at held plan size
  have ran := went.ran (h := h) hd.requested
  rw [← advancedLink_at held] at ran
  rw [← congrArg Link.now (advancedLink_at held)] at start
  obtain ⟨all, _, done⟩ := ran.finish rel start (LinkLayerResCap.emit_preserves_resolution_capacity rel.cap_fresh.1 went.run)
  exact ⟨s', out', all, went.run, went.out_len.trans size, done.rel, done.at_time, done.on_time⟩

/-- `unsent` of the frame planned. -/
private theorem unsent_keeps (rel : TopRel c s l h) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest s hd) (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ s' es, lm.layer.unsent s now f = ok s' ∧
      TopRel c s' (l ++ es) (h ++ [.down (.request hd.requested), .unsent f]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, rel⟩ := rel
  obtain ⟨q1, _, start⟩ := call_start rel.inv le_rfl
  obtain ⟨s', _, _, went⟩ := plan_unsent start.inv rel.solicit_at rel.cap_fresh.1 held plan f
  have ran := went.ran (h := h) hd.requested
  rw [← advancedLink_at held] at ran
  rw [← congrArg Link.now (advancedLink_at held)] at start
  obtain ⟨all, _, done⟩ := ran.finish rel start
    (LinkLayerWakeProgress.unsent_preserves_resolution_capacity rel.inv rel.cap_fresh.1 went.run)
  exact ⟨s', all, went.run, done.rel, done.at_time, done.on_time⟩

end Planned

/-- `MeetsRfc.prepare` for `lm.State` (including `emit`, `unsent`, `deferred`, unconditional `OnTime (t+1) t`,
`¬ Due`, and quiescence `Finished`). -/
theorem link_prepare_spec (deps : TopDeps (lm := lm) c)
    {s : lm.State} {l h} (now : U64) (hrel : TopRel c s l h) :
    ∃ o s' es, lm.layer.prepare s now = ok (o, s') ∧
      TopRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) linkReading (TopRel c) s'' (l ++ es) es' h
            hd.requested now ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', lm.takes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, lm.layer.wake s' = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
            ¬ (_root_.Link.Calls.rfc c).Due (l ++ es) ((_root_.Link.Calls.rfc c).clock l now)) ∧
          ∀ w : U64, lm.layer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, rel⟩ := hrel
  obtain ⟨q1, _, start⟩ := call_start rel.inv (le_advancedNow s.now now)
  obtain ⟨o, s', _, _, run, went, settled⟩ := prepare_runs deps rel.inv start.inv
  have cap := LinkLayerWakeProgress.prepare_preserves_resolution_capacity rel.inv rel.cap_fresh.1 run
  obtain ⟨all, _, done⟩ := (went.ran (h := h) rel.solicit_at).finish rel start cap
  have now' : s'.now.val = max s.now.val (min now.val (U64.max - 1)) :=
    (congrArg UScalar.val went.clock).trans (advancedLink_clock s now)
  have clock : (_root_.Link.Calls.rfc c).clock l now = s'.now.val := (clock_eq_max rel.runs rel.inv now).trans now'.symm
  have after : TopRel c s' (l ++ all) h := by simpa using done.rel
  refine ⟨o, s', all, run, after, done.at_time, fun hd is => ?_, fun is => ?_⟩ <;> subst is
  · obtain ⟨plan, held⟩ := plan_of_prepare rel.inv run cap
    have short := plan_short went.inv plan
    have mtu : 1280 ≤ c.station.deviceMtu := by
      rw [went.inv.station_device_mtu_eq]; exact went.inv.device_mtu_bounds.1
    have fits : hd.len.val ≤ max 60 (14 + c.station.deviceMtu) := by omega
    exact ⟨fits, fits, done.on_time, emit_keeps after held plan, unsent_keeps after held plan,
      deferred_keeps_top _ held after plan.rest.fresh settled⟩
  · refine ⟨?_, fun _ => ⟨fun w wake later ⟨_, runs, owed⟩ => ?_, fun w wake never => ?_⟩⟩
    · rw [clock]
      refine onTime_of_cleanAt rel.runs done.runs rel.inv done.inv rel.quiet (by rw [now']; exact le_max_left _ _)
        (by rw [done.inv.clock_eq]; exact Nat.le_succ _) fun clean => ?_
      rw [now'] at clean
      exact deps.prepare_none_not_overdue now rel.inv rel.cap_fresh.1 done.inv run done.qnext (now' ▸ done.clean clean)
    · rw [clock] at later owed
      exact LinkLayerProgress.solicitation_not_owed done.inv done.solicit_at wake later
        ((LinkLayerProgress.runs_agree runs (runs_append rel.runs done.runs)).solicitationOwed owed)
    · exact LinkLayerProgress.quiescent_finished done.inv (runs_append rel.runs done.runs) wake never done.table_fresh

end LinkLayerTop
