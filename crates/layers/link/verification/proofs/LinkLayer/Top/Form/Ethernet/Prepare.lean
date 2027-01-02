import LinkLayer.Lemmas.PlacesKeeper
import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.Ethernet.Emit
import LinkLayer.Top.Form.FirstSolicit

/-! # `prepare` on Ethernet with IPv6 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop LinkEffect LinkDriven
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.prepare` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_prepare_spec {c₀ : _root_.Link.Calls.Config}
    (hdeps : ∀ c : _root_.Link.Calls.Config, TopDeps (lm := lm) c)
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s l h) :
    ∃ o s' es, lm.layer.prepare s now = ok (o, s') ∧
      LinkConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      (∀ hd, o = some hd →
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
            LinkConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
              ((linkConfigRfc c₀).clock (l ++ es) now)
              ((linkConfigRfc c₀).clock (l ++ es) now) ∧
            ∀ e ∈ es', ¬ e.IsSetting) ∧
        (∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (linkConfigRfc c₀) linkReading (LinkConfigRel c₀) s'' (l ++ es) es' h
            hd.requested now ∧
          (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
            ((linkConfigRfc c₀).clock (l ++ es) now)
            ((linkConfigRfc c₀).clock (l ++ es) now) ∧
          ∀ e ∈ es', ¬ e.IsSetting)) ∧
      (o = none →
        Machines.Calls.OnTime (linkConfigRfc c₀) l es
          ((linkConfigRfc c₀).clock l now + 1) ((linkConfigRfc c₀).clock l now) ∧
        ((∃ s'', lm.takes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, lm.layer.wake s' = ok w → (linkConfigRfc c₀).clock l now < w.val →
            ¬ (linkConfigRfc c₀).Due (l ++ es) ((linkConfigRfc c₀).clock l now)) ∧
          ∀ w : U64, lm.layer.wake s' = ok w → w.val = U64.max →
            (linkConfigRfc c₀).Recoverable (l ++ es) ((linkConfigRfc c₀).latest (l ++ es)) →
            (linkConfigRfc c₀).Finished (l ++ es))) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨cs, body⟩ := hrel
  have deps := hdeps (effectiveConfig c₀ cs)
  obtain ⟨q1, _, start⟩ := call_start body.inv (le_advancedNow s.now now)
  obtain ⟨o, s', _, _, run, went, settled⟩ := prepare_runs deps body.inv start.inv
  have cap := LinkLayerWakeProgress.prepare_preserves_resolution_capacity body.inv body.cap_fresh.1 run
  obtain ⟨all, last, done, ordinary⟩ := finish_linkConfigRan (went.ran (h := h) body.solicit_at) body start cap
  have now' : s'.now.val = max s.now.val (min now.val (U64.max - 1)) :=
    (congrArg UScalar.val went.clock).trans (advancedLink_clock s now)
  have clock : (linkConfigRfc c₀).clock l now = s'.now.val :=
    (linkConfig_clock_eq_max body.runs body.inv now).trans now'.symm
  have after : LinkConfigRel c₀ s' (l ++ all.map .normal) h := by simpa using done.rel
  refine ⟨o, s', _, run, after, done.at_time, fun hd is => ?_, fun is => ?_, ordinary⟩ <;> subst is
  · obtain ⟨plan, held⟩ := plan_of_prepare body.inv run cap
    have short := plan_short went.inv plan
    have mtu : 1280 ≤ c₀.station.deviceMtu := by
      change 1280 ≤ (effectiveConfig c₀ cs).station.deviceMtu
      rw [went.inv.station_device_mtu_eq]; exact went.inv.device_mtu_bounds.1
    have fits : hd.len.val ≤ max 60 (14 + c₀.station.deviceMtu) := by omega
    exact ⟨fits, fits, done.on_time, linkConfig_emit_keeps after held plan, linkConfig_unsent_keeps after held plan,
      linkConfig_deferred_keeps _ held after plan.rest.fresh settled⟩
  · have runs := linkConfigRuns_append_normal body.runs done.runs
    refine ⟨?_, fun _ => ⟨fun w wake later => ?_, fun w wake never => ?_⟩⟩
    · rw [clock]
      refine linkConfig_onTime_of_cleanAt body.runs done.runs body.inv done.inv body.quiet (by rw [now']; exact le_max_left _ _)
        (by rw [done.inv.clock_eq]; exact Nat.le_succ _) fun clean => ?_
      rw [now'] at clean
      exact deps.prepare_none_not_overdue now body.inv body.cap_fresh.1 done.inv run done.body.quiet_next (now' ▸ done.clean clean)
    · rw [clock] at later ⊢
      exact linkConfig_not_due_before_wake runs done.inv done.solicit_at wake later
    · exact linkConfigRel_quiescent_finished done.inv runs wake never done.table_fresh

/-- The exact prepared Link and chosen log keep the reached ARP record. -/
theorem LinkConfigRel.prepare_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : LinkConfigRel c₀ before start crossed)
    (returned : LinkConfigRel c₀ after (start ++ events) crossed)
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.prepare before now = ok (offer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  have kept := here.kept
  have keptAfter := there.kept
  rw [linkReading_eq_core] at kept keptAfter
  refine arp_record_of_no_frame (tail := []) kept (by simpa only [List.append_nil] using keptAfter)
    normal (by simp) ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.cap_fresh.2 entry member
    have bound : after.now.val < entry.2.merged + before.keep_ms.val := by
      rw [← here.inv.station_timeout, ← there.inv.clock_eq]
      exact fresh
    exact (prepare_keeps_arp_rows ran).1 _ entry
      (here.inv.arp_entry_held_at earlier held bound within)
  · intro old _ _ _ asked known row member at_ stamp
    exact asked ((prepare_keeps_arp_rows ran).2 _ known row member at_ stamp)

end LinkLayerForm
