import LinkLayer.Lemmas.WakeProgress.SettlePost
import LinkLayer.Top.Deps.TopDeps

/-! # A `prepare` that offers nothing

After its prefix it may store the next deadline, and a look for an ARP request finds none. The rank does not rise. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s t : lm.State}
  {q : _root_.Link.Calls.State} {now : U64}

/-- The prefix leaves `p`, the deadline stored gives `u`, and the look for a request `t`. -/
theorem prepare_nothing (inv : StateInv c s q) (run : lm.layer.prepare s now = ok (none, t)) :
    ∃ timed p u r, PrepareSettle lm.mem s now (advancedLink s now) timed p ∧ SettlePost c (advancedLink s now) p r ∧
      StateInv c u r ∧ (u = p ∨ ∃ due, discovery.Link.next_due lm.mem p = ok due ∧ u = { p with due }) ∧
      (t = u ∨ ¬ p.now < u.arp_due ∧ Link.request_header lm.mem u = ok (none, t)) := by
  obtain ⟨_, _, _, _, settle, stored, tail⟩ := ((prepare_effect lm.mem _ _ _ _).mp run).nothing
  obtain rfl := Library.ok_inj ((advance_eq lm.mem s now).symm.trans settle.advance)
  obtain ⟨r, post⟩ := settle_post inv settle
  refine ⟨_, _, _, r, settle, post, ?_, stored, tail⟩
  obtain rfl | ⟨_, next, rfl⟩ := stored
  · exact post.inv
  · obtain ⟨_, next', bound, -⟩ := LinkLayerNdCore.next_due_spec _ post.inv.own_len_le
    obtain rfl := Library.ok_inj (next.symm.trans next')
    exact post.inv.with_due bound

theorem TopDeps.rank_prepare_none_le (deps : TopDeps (lm := lm) c) (inv : StateInv c s q)
    (run : lm.layer.prepare s now = ok (none, t)) : deps.rank t ≤ deps.rank s := by
  obtain ⟨timed, p, u, _, settle, post, inv', stored, tail⟩ := prepare_nothing inv run
  have moves := le_advancedNow s.now now
  obtain ⟨_, inv2, clock, ran⟩ : ∃ r, StateInv c timed r ∧ timed.now = (advancedLink s now).now ∧
      deps.rank timed ≤ deps.rank (advancedLink s now) := by
    cases settle.timers with
    | early => exact ⟨_, inv.tick _ moves, rfl, le_rfl⟩
    | due late ran =>
      obtain ⟨_, -, r, again, -, -, -, -, -, -, inv2, -, clock, -, -, -, -, -, less, -⟩ :=
        deps.timers_spec (inv.tick _ moves) late
      obtain rfl := Library.ok_inj (again.symm.trans ran)
      exact ⟨r, inv2, clock, less⟩
  have pruned : deps.rank p ≤ deps.rank timed := by
    cases settle.prune with
    | empty => exact le_rfl
    | owed _ ran =>
      obtain ⟨_, -, _, again, -, -, -, -, -, -, -, -, -, -, -, -, -, -, less, -⟩ := deps.prune_owed_spec inv2
      rw [clock] at again
      obtain rfl := Library.ok_inj (again.symm.trans ran)
      exact less
  have rested : deps.rank u ≤ deps.rank p := by
    obtain rfl | ⟨_, next, rfl⟩ := stored
    · exact le_rfl
    · exact deps.rank_next_due_le post.inv.own_len_le next
  refine .trans ?_ (rested.trans (pruned.trans (ran.trans (deps.rank_advance_le s _ moves))))
  obtain rfl | ⟨-, request⟩ := tail
  · exact le_rfl
  · exact deps.rank_request_header_none_le inv' request

end LinkLayerTop
