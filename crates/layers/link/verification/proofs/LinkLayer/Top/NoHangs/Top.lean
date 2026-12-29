import LinkLayer.Step.NoHangs.Lowers
import LinkLayer.Step.NoHangs.RankRest
import LinkLayer.Step.NoHangs.RankStep
import LinkLayer.Step.NoHangs.RestWake
import LinkLayer.Step.NoHangs.Silent
import LinkLayer.Lemmas.NoHangs.Obligations
import LinkLayer.Lemmas.NoHangs.Places
import LinkLayer.Top.Nd.Bridge

/-! # The Ethernet link with IPv6 does not hang

The links `TopRel c` relates (`device_mtu ≥ 1280`) are `NhGround`
(`top_ground`: the invariant, `solicit_at` and the resolution capacity of
`TopRelBody`), and every move keeps the relation (`link_meets_rfc_inner`,
`keepsStep_of_meetsRfc`). So the `NhGround` lemmas give each clause: the
silent moves are bounded (`silent_le`, on the related links), every move
lowers `work` (`ground_step_lowers`), and the rank is `nhRank`
(`rank_step`, `rank_rest`, and `RankWake`, taken as a hypothesis). A poll
that finds nothing leaves a wake after `now` (`rest_wake_later`), so no
`Rest` has its wake come; and a pull never answers `Taken`, so a `Quiet`
run is empty. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState Machines Machines.Calls

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **The links `TopRel` relates are `NhGround`.** -/
theorem top_ground {c : _root_.Link.Calls.Config} {s : lm.State}
    (p : ∃ l h, LinkLayerTop.TopRel c s l h) : NhGround s := by
  obtain ⟨l, h, q, body⟩ := p
  exact ⟨c, q, body.inv, body.solicit_at, body.cap_fresh.1⟩

/-- **The Ethernet link with IPv6 does not hang**, given `RankWake`, whatever the places of its tables. -/
theorem top_no_hangs (c : _root_.Link.Calls.Config) (places : Nat × Nat × Nat) (rankWake : RankWake (lm := lm)) :
    NoHangs lm.takes (fun s => ∃ l h, LinkLayerTop.TopRel c s l h ∧ tablePlaces s = places)
      (silentTicks places.1 places.2.1) := by
  have hm := (LinkLayerTop.link_meets_rfc_inner_but_arrive c (LinkLayerNdBridge.topDeps (lm := lm) c)).restrict (places_keep _ places)
  have ground {s : lm.State} : (∃ l h, LinkLayerTop.TopRel c s l h ∧ tablePlaces s = places) → NhGround s :=
    fun ⟨l, h, rel, _⟩ => top_ground ⟨l, h, rel⟩
  have noDueRest : ∀ {now : U64} {s s' : lm.State} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, LinkLayerTop.TopRel c s l h ∧ tablePlaces s = places) → Rest lm.takes now s s' →
      lm.takes.LayerInst.wake s' = ok w → w.val ≤ now.val → False := by
    intro now s s' w early p re ew le
    have := rest_wake_later (ground p) early re ew
    omega
  refine { keepsStep := fun p st => keepsStep_of_meetsRfc hm p st,
           keepsRest := fun p re => keepsRest_of_meetsRfc hm p re,
           silent := ?_, ends := ?_, wakes := ?_ }
  · intro now s s' early p run
    have bound := silent_le ground early (fun g st => keepsStep_of_meetsRfc hm g st)
      (fun g re ew => rest_wake_later (ground g) early re ew) p run
    obtain ⟨_, _, _, rfl⟩ := p
    exact Nat.not_succ_le_self _ bound
  · refine ⟨work (pullsBound places.1 places.2.1 places.2.2), ?_, ?_⟩
    · intro now s s' sent _ p st
      obtain ⟨l', h', ⟨q', body'⟩, rfl⟩ := keepsStep_of_meetsRfc hm p st
      exact ground_step_lowers (ground p) (LinkDriven.pullsLeft_le body'.inv.owed_up_len_le) st
    · intro now s s' w early p re ew le _
      exact (noDueRest early p re ew le).elim
  · refine ⟨nhRank, ?_, ?_, ?_⟩
    · intro now s s' w early p ew le st
      exact rank_step (ground p) early ew le st
    · intro now s s' w early p ew le re
      exact rank_rest (ground p) early ew le re
    · intro now s s₁ s' n w w' early p ew le run re ew' lt
      cases run with
      | nil => exact rankWake (ground p) early ew le re ew' lt
      | taken e _ => exact (LinkLayerTop.pull_ne_taken _ _ _ e).elim
      | rest re' ew'' le' _ _ => exact (noDueRest early p re' ew'' le').elim

#print axioms top_no_hangs

end LinkNoHangs
