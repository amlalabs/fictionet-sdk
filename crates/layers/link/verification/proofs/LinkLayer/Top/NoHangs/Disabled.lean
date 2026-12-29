import LinkLayer.Lemmas.NoHangs.Obligations
import LinkLayer.Lemmas.NoHangs.Places
import LinkLayer.Lemmas.NoHangs.ShadowKeeps
import LinkLayer.Step.NoHangs.Lowers

/-! # The Ethernet link with IPv6 disabled does not hang

A link with `device_mtu < 1280` (`DisabledV6EthRel`) is read through its
shadow (`shadowLink`, the same link with a 1500-octet MTU), which is
`NhGround` and makes the same moves (`Lemmas/NoHangs/Shadow.lean`), and
whose every move lands on the shadow of a related link
(`Lemmas/NoHangs/ShadowKeeps.lean`). So the
work and the rank are the shadow's (`work now (shadowLink s)`,
`nhRank (shadowLink s)`), and the `NhGround` lemmas (`Obligations.lean`)
read on the shadow give each clause. A poll that finds nothing leaves a
wake after `now` (`RestLater`), so no `Rest` has its wake come; and a pull
never answers `Taken`, so a `Quiet` run is empty. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **The Ethernet link with IPv6 disabled does not hang**, given the
`NhGround` lemmas, whatever the places of its tables. -/
theorem disabled_no_hangs (c : _root_.Link.Calls.Config) (places : Nat × Nat × Nat)
    (restLater : RestLater (lm := lm)) (rankStep : RankStep (lm := lm)) (rankRest : RankRest (lm := lm))
    (rankWake : RankWake (lm := lm)) (silentLe : SilentLe (lm := lm)) :
    NoHangs lm.takes (fun s => ∃ l h, DisabledV6EthRel c s l h ∧ tablePlaces s = places)
      (silentTicks places.1 places.2.1) := by
  have hm := (disabled_meets (lm := lm) c).restrict (places_keep _ places)
  have links {s : lm.State} : (∃ l h, DisabledV6EthRel c s l h ∧ tablePlaces s = places) → DisabledLinks c s :=
    fun ⟨l, h, rel, _⟩ => ⟨l, h, rel⟩
  have noDueRest : ∀ {now : U64} {s s' : lm.State} {w : U64}, now.val < U64.max / 2 →
      DisabledLinks c s → Rest lm.takes now s s' → lm.takes.LayerInst.wake s' = ok w →
      w.val ≤ now.val → False := by
    intro now s s' w early p re ew le
    have := restLater (disabled_ground p) early (rest_shadow p re) ew
    omega
  refine { keepsStep := fun p st => keepsStep_of_meetsRfc hm p st,
           keepsRest := fun p re => keepsRest_of_meetsRfc hm p re,
           silent := ?_, ends := ?_, wakes := ?_ }
  · intro now s s' early p run
    have bound := silentLe (G := DisabledShadows c) shadows_ground early
      (fun g st => shadow_step_keeps g st)
      (fun g re ew => restLater (shadows_ground g) early re ew)
      ⟨s, links p, rfl⟩ (silent_shadow (links p) run)
    obtain ⟨_, _, _, rfl⟩ := p
    exact Nat.not_succ_le_self _ bound
  · refine ⟨fun now s => work (pullsBound places.1 places.2.1 places.2.2) now (shadowLink s), ?_, ?_⟩
    · intro now s s' sent _ p st
      obtain ⟨l', h', rel, rfl⟩ := keepsStep_of_meetsRfc hm p st
      obtain ⟨q', inv'⟩ := disabled_inv ⟨l', h', rel⟩
      exact ground_step_lowers (disabled_ground (links p)) (LinkDriven.pullsLeft_le inv'.shadow.owed_up_len_le)
        (step_shadow (links p) st)
    · intro now s s' w early p re ew le _
      exact (noDueRest early (links p) re ew le).elim
  · refine ⟨fun s => nhRank (shadowLink s), ?_, ?_, ?_⟩
    · intro now s s' w early p ew le st
      exact rankStep (disabled_ground (links p)) early ew le (step_shadow (links p) st)
    · intro now s s' w early p ew le re
      exact rankRest (disabled_ground (links p)) early ew le (rest_shadow (links p) re)
    · intro now s s₁ s' n w w' early p ew le run re ew' lt
      cases run with
      | nil => exact rankWake (disabled_ground (links p)) early ew le (rest_shadow (links p) re) ew' lt
      | taken e _ => exact (LinkLayerTop.pull_ne_taken _ _ _ e).elim
      | rest re' ew'' le' _ _ => exact (noDueRest early (links p) re' ew'' le').elim

#print axioms disabled_no_hangs

end LinkNoHangs
