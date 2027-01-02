import LinkLayer.Lemmas.NoHangs.Tight
import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Top.Deps.PlanDrops
import LinkLayer.Top.Deps.PrepareRuns

/-! # The work left after a call

What `wake` answers, and that every frame `prepare` offers leaves less work once it went (`emit_burst_lt`) or could not go
(`unsent_burst_lt`, `unsent_tight_lt`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress LinkEffect LinkDriven

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config}

/-- `MeetsRfc.wake` for `lm.State`. -/
theorem link_wake_spec {s : lm.State} {l h} (hrel : TopRel c s l h) :
    ∃ w : U64, lm.layer.wake s = ok w ∧
      ((_root_.Link.Calls.rfc c).Recoverable l ((_root_.Link.Calls.rfc c).latest l) →
        ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  obtain ⟨_, body⟩ := hrel
  exact LinkLayerProgress.wake_spec body.inv body.runs body.quiet_next

variable {s s' s'' : lm.State} {q : _root_.Link.Calls.State} {now : U64}
  {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {f : fictionet_interface_datagrams.SendRefusal}

/-- What `prepare` leaves with the frame it offers. -/
private theorem offered_plan (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (prepared : lm.layer.prepare s now = ok (some hd, s')) :
    (∃ q', StateInv c s' q') ∧ (SolicitAtInv s → SolicitAtInv s') ∧ ResolutionCapacity s' ∧ PlanAt AlmostRest s' hd ∧
      min now.val (U64.max - 1) ≤ s'.now.val := by
  obtain ⟨_, _, _, _, run, went, -⟩ := prepare_runs deps inv (inv.tick _ (le_advancedNow s.now now))
  cases Library.ok_inj (run.symm.trans prepared)
  have kept := prepare_preserves_resolution_capacity inv cap prepared
  exact ⟨⟨_, went.inv⟩, went.solicit_at, kept, plan_of_prepare inv prepared kept⟩

/-- **`emit` lowers the burst.** -/
theorem emit_burst_lt (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) (cap : ResolutionCapacity s)
    (prepared : lm.layer.prepare s now = ok (some hd, s')) {out out' : Slice U8} (size : out.length = hd.len.val)
    (run : lm.layer.emit s' now out = ok (s'', out')) : linkBurst s'' < linkBurst s := by
  obtain ⟨⟨_, valid⟩, -, -, plan, held⟩ := offered_plan deps inv cap prepared
  exact (plan_emit_drops valid held plan size run).1.trans_le (prepare_no_more inv prepared).1.burst_le

/-- **`unsent` lowers the burst**, or keeps it and lowers the rank of the address tests. -/
theorem unsent_burst_lt (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) (timed : SolicitAtInv s) (cap : ResolutionCapacity s)
    (prepared : lm.layer.prepare s now = ok (some hd, s')) (run : lm.layer.unsent s' now f = ok s'') :
    linkBurst s'' < linkBurst s ∨ (linkBurst s'' ≤ linkBurst s ∧ dadRetryRank s'' < dadRetryRank s) := by
  obtain ⟨⟨_, valid⟩, timely, room, plan, held⟩ := offered_plan deps inv cap prepared
  have less := (prepare_no_more inv prepared).1
  obtain ⟨at_, ready, inside, refused⟩ | ⟨_, least, -, dropped⟩ :=
    plan_unsent_drops valid (timely timed) room held plan run
  · obtain ⟨_, tested⟩ := LinkLayerNdWire.ready_dad_spec s' s'.now valid.own_len_le
    obtain rfl := Library.ok_inj (tested.run.symm.trans ready)
    obtain ⟨_, there, state, unsent, -, passed⟩ := tested.found inside
    obtain ⟨same, lower⟩ := dad_refused_burst valid _ inside _ there state unsent passed refused
    exact .inr ⟨same.trans_le less.burst_le, lower.trans_le (less.own_le _ dadRetryWeight_tentOnly)⟩
  · exact .inl (dropped.burst_lt.trans_le (less.trans least).burst_le)

/-- **`unsent` lowers the frames the link can still offer at one time**, at the clock the call moves the link to. -/
theorem unsent_tight_lt (deps : TopDeps (lm := lm) c) (inv : StateInv c s q) (timed : SolicitAtInv s) (cap : ResolutionCapacity s)
    (prepared : lm.layer.prepare s now = ok (some hd, s')) (run : lm.layer.unsent s' now f = ok s'') :
    LinkNoHangs.tightAt (advancedNow s.now now) s'' < LinkNoHangs.tightAt (advancedNow s.now now) s ∧
      s''.now = advancedNow s.now now := by
  obtain ⟨⟨_, valid⟩, timely, room, plan, held⟩ := offered_plan deps inv cap prepared
  obtain ⟨less, clock⟩ := prepare_no_more inv prepared
  rw [← clock]
  unfold LinkNoHangs.tightAt
  have tent := LinkNoHangs.unrefusedAt_tentOnly s'.now
  obtain ⟨at_, ready, inside, refused⟩ | ⟨_, least, same, dropped⟩ :=
    plan_unsent_drops valid (timely timed) room held plan run
  · obtain ⟨_, tested⟩ := LinkLayerNdWire.ready_dad_spec s' s'.now valid.own_len_le
    obtain rfl := Library.ok_inj (tested.run.symm.trans ready)
    obtain ⟨_, there, state, unsent, -, passed⟩ := tested.found inside
    obtain ⟨fewer, clock⟩ := LinkNoHangs.dad_refused_unrefused valid _ inside _ there state unsent passed refused
    have core := LinkNoHangs.dad_refused_core_eq valid _ inside _ there state unsent passed refused
    have := less.tight_le
    have := less.own_le _ tent
    exact ⟨by omega, clock⟩
  · have := dropped.core_lt
    have := dropped.own_eq (LinkNoHangs.unrefusedAt s'.now)
    have := (less.trans least).tight_le
    have := (less.trans least).own_le _ tent
    exact ⟨by omega, dropped.now_eq.trans same⟩

end LinkLayerTop
