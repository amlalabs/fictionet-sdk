import LinkLayer.Effect.Pull
import LinkLayer.Effect.Wake
import LinkLayer.Top.PrepareQuiet

/-! # Before the time it asks to be woken at, the link has nothing to do

At a time before its `wake`, a `pull` hands nothing up and leaves the link as it is, and a `prepare` offers no frame and
does no more than `Link::advance`. The device must not have put a frame off at the link's own clock: `wake` then answers the
next millisecond, also when a timer of the link is due already. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {s s' : ArrayLink} {t w : U64}

private theorem nothing_before (free : deferredAt s.deferred s.now = false) (woke : linkLayer.wake s = ok w)
    (early : t.val < w.val) :
    s.owed_len = 0#usize ∧ s.owed_up_len = 0#usize ∧ t.val < s.due.val ∧ t.val < s.arp_due.val := by
  obtain rfl := Library.ok_inj ((wake_plain Mem s free).symm.trans woke)
  unfold plainWake at early
  split at early
  · simp at early
  · rename_i none_
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at none_
    split at early <;> exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩

theorem pull_before_wake (free : deferredAt s.deferred s.now = false) (woke : linkLayer.wake s = ok w)
    (early : t.val < w.val) : linkTakes.pull s t = ok (.Nothing, s) :=
  have ⟨_, up, due, arp⟩ := nothing_before free woke early
  pull_quiet Mem (by simp [Quiet, up, due, arp])

theorem prepare_before_wake {offer} (free : deferredAt s.deferred s.now = false) (woke : linkLayer.wake s = ok w)
    (behind : s.now.val ≤ t.val) (early : t.val < w.val) (ran : linkLayer.prepare s t = ok (offer, s')) :
    offer = none ∧ Link.advance Mem s t = ok s' := by
  obtain ⟨owed, _, due, arp⟩ := nothing_before free woke early
  have clock := advancedNow_val s.now t
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((prepare_quiet owed (by scalar_tac) (by scalar_tac)).symm.trans ran)
  exact ⟨rfl, advance_eq Mem s t⟩

#print axioms pull_before_wake
#print axioms prepare_before_wake

end LinkLayerTop
