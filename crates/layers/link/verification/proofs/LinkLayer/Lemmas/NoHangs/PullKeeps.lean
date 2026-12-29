import LinkLayer.Effect.Pull
import LinkLayer.Lemmas.NoHangs.PullBurst

/-! # A pull that finds nothing keeps the deferral mark

From a link already at the call's clock, a `pull` that answers `Nothing`
keeps the clock and the deferral mark, and leaves nothing owed up: the
fast path keeps the link, and `pull_owed`'s passes (the timers and the ARP
failure pass) change neither (`pull_nothing_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A link already at the clock of a call keeps it. -/
theorem advancedLink_self {s : lm.State} {now : U64} (le : min now.val (U64.max - 1) ≤ s.now.val) :
    LinkEffect.advancedLink s now = s := by
  unfold LinkEffect.advancedLink LinkEffect.advancedNow
  have h : ¬ (Machines.callNow now > s.now) := Machines.not_callNow_gt le
  simp only [h, ↓reduceIte]

/-- **A pull that finds nothing keeps the clock and the deferral mark** and
leaves nothing owed up. -/
theorem pull_nothing_keeps {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (le : min now.val (U64.max - 1) ≤ s.now.val)
    (run : lm.takes.pull s now = ok (.Nothing, s')) :
    s'.deferred = s.deferred ∧ s'.now = s.now ∧ s'.owed_up_len = 0#usize := by
  rcases LinkEffect.pull_nothing_read lm.mem s now run with ⟨up, -, e⟩ | owed
  · subst e
    exact ⟨rfl, rfl, up⟩
  · obtain ⟨s2, h2, h3, up⟩ := LinkEffect.pull_owed_nothing lm.mem s now owed
    rw [advancedLink_self le] at h2 h3
    obtain ⟨d2, n2, start2, cap2⟩ : s2.deferred = s.deferred ∧ s2.now = s.now ∧
        s2.owed_up_start.val < s2.owed_up.val.length ∧ s2.owed_up_len.val ≤ s2.owed_up.val.length := by
      split_ifs at h2 with hge
      · obtain ⟨t, es, q', post⟩ := LinkLayerNdCore.timers_spec inv
        have e := post.run.symm.trans h2
        rw [ok.injEq] at e
        subst e
        exact ⟨post.deferred_eq, post.now_eq, post.inv.owed_up_start_lt, post.inv.owed_up_len_le⟩
      · rw [ok.injEq] at h2
        subst h2
        exact ⟨rfl, rfl, inv.owed_up_start_lt, inv.owed_up_len_le⟩
    split_ifs at h3
    · obtain ⟨final, failed, read, scan⟩ := fail_due_arp_read s2 s.now start2 cap2
      rw [read, ok.injEq] at h3
      subst h3
      have fr := arp_scan_frame scan
      refine ⟨?_, ?_, up⟩
      · rw [fr]; exact d2
      · rw [fr]; exact n2
    · rw [ok.injEq] at h3
      subst h3
      exact ⟨d2, n2, up⟩

#print axioms pull_nothing_keeps

end LinkNoHangs
