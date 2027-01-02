import LinkLayer.Lemmas.Progress.FirstSolicit
import LinkLayer.Step.DisabledV6Eth.Arrive
import LinkLayer.Step.DisabledV6Eth.Sends
import LinkLayer.Top.Deps.CallRan

/-! # Disabled Ethernet proof: Prepare -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open LinkLayerForm (LinkCrossed)
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What a call did, added to the log `l` and the history `h`. -/
private theorem DisabledRan.logged {c : _root_.Link.Calls.Config} {t : lm.State} {clock : Nat} {q r : _root_.Link.Calls.State}
    {below down es l} {h xs : LinkCrossed} (ran : DisabledRan c clock q below down t es r)
    (runs : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (kept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (tookBelow : below = Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (tookAbove : [] = Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs) (ups : Machines.Calls.ups xs = [])
    (downs : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs) down) :
    Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) (l ++ es) r ∧
      Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es) (h ++ xs) ∧
      (_root_.Link.Calls.rfc c).At clock es :=
  ⟨runs_append runs ran.runs,
    disabled_kept_extend runs ran.runs kept (ran.below.trans tookBelow) (ran.above.trans tookAbove)
      (by rw [ran.up, ups]; exact .nil) (ran.down ▸ downs),
    fun e there at_ is => by
      rcases ran.times e there with none_ | some_
      · rw [none_] at is; cases is
      · rw [some_] at is; exact (Option.some.inj is).symm⟩

/-- `MeetsRfc.prepare` for `DisabledV6EthRel`. -/
theorem disabled_prepare {c : _root_.Link.Calls.Config} {s : lm.State} {l h} (now : U64)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ o s' es, lm.layer.prepare s now = ok (o, s') ∧
      DisabledV6EthRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
            (DisabledV6EthRel c) s'' (l ++ es) es' h hd.requested now ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', lm.takes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, lm.layer.wake s' = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
            ¬ (_root_.Link.Calls.rfc c).Due (l ++ es) ((_root_.Link.Calls.rfc c).clock l now)) ∧
          ∀ w : U64, lm.layer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, runs, kept, inv⟩ := hrel
  obtain ⟨header, t, es, r, run, ran, clock, plan⟩ := inv.prepares now
  have held : min now.val (U64.max - 1) ≤ t.now.val := by rw [clock, advancedLink_clock]; exact le_max_right _ _
  obtain ⟨runs1, kept1, at1⟩ := ran.logged (xs := []) runs kept rfl rfl rfl .nil
  rw [List.append_nil] at kept1
  have rel1 : DisabledV6EthRel c t (l ++ es) h := ⟨r, runs1, kept1, ran.inv⟩
  have next : (_root_.Link.Calls.rfc c).clock (l ++ es) now = t.now.val := by
    rw [disabled_clock_eq_max runs1 ran.inv, Nat.max_eq_left held]
  refine ⟨header, t, es, run, rel1, ?_, fun hd offered => ?_, fun _ => ⟨disabled_onTime runs1 ran.inv _ _,
    fun _ => ⟨fun _ _ _ ⟨_, runs', owed⟩ => ?_, fun w wakes never _ => ⟨r, runs1, ran.inv.done wakes never⟩⟩⟩⟩
  · rwa [disabled_clock_eq_max runs inv, ← advancedLink_clock]
  · have plan := plan hd offered
    have short : hd.len.val ≤ max 60 (14 + c.station.deviceMtu) := by rw [ran.inv.plan_sixty plan]; exact le_max_left _ _
    rw [next]
    refine ⟨short, short, disabled_onTime runs1 ran.inv _ _, fun out size => ?_, fun f => ?_, next ▸ disabled_deferred _ held rel1⟩
    · obtain ⟨t', out', es', r', run', sixty, ran'⟩ := ran.inv.emits held plan size
      obtain ⟨runs2, kept2, at2⟩ := ran'.logged (xs := [.down (.unit hd.requested out'.val)]) runs1 kept1
        (by simp [Machines.Calls.tookBelow]) (by simp [Machines.Calls.tookAbove]) (by simp [Machines.Calls.ups])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.linkReading])
      exact ⟨t', out', es', run', sixty.trans (ran.inv.plan_sixty plan).symm, ⟨r', runs2, kept2, ran'.inv⟩, at2,
        disabled_onTime runs2 ran'.inv _ _⟩
    · obtain ⟨t', es', r', run', ran'⟩ := ran.inv.unsents held plan f
      obtain ⟨runs2, kept2, at2⟩ := ran'.logged (xs := [.down (.request hd.requested), .unsent f]) runs1 kept1
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.linkReading]; cases f <;> rfl) (by simp [Machines.Calls.tookAbove])
        (by simp [Machines.Calls.ups]) (by simp [Machines.Calls.downs, _root_.Link.Calls.linkReading])
      exact ⟨t', es', run', ⟨r', runs2, kept2, ran'.inv⟩, at2, disabled_onTime runs2 ran'.inv _ _⟩
  · have on := ((LinkLayerProgress.runs_agree runs' runs1).solicitationOwed owed).1
    rw [ran.inv.q_ipv6_disabled] at on
    cases on

end LinkLayerDisabledV6Eth
