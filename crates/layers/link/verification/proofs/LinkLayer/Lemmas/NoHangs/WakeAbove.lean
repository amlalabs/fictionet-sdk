import LinkLayer.Effect.Wake
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.U64

/-! # When the wake is after a call's time

A link at or after the time `now` of a call (`now` short of
`u64::MAX - 1`) with nothing owed up wakes after `now` when the layer below
deferred a frame at the link's clock (the wake is then the next time or a
timer to come) or when no frame is owed and both timers are after `now`
(`wake_gt`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **The wake is after the call's time.** -/
theorem wake_gt {s : lm.State} {now w : U64}
    (up : s.owed_up_len = 0#usize) (le : now.val ≤ s.now.val) (top : now.val < U64.max - 1)
    (h : LinkEffect.deferredAt s.deferred s.now = true ∨
      (s.owed_len = 0#usize ∧ now.val < s.arp_due.val ∧ now.val < s.due.val))
    (ew : lm.layer.wake s = ok w) : now.val < w.val := by
  obtain ⟨w0, hw0, wrun⟩ := LinkEffect.wake_effect lm.mem s
  have ew' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok w := ew
  rw [ew', ok.injEq] at hw0
  subst hw0
  cases wrun with
  | held _ d =>
    cases d with
    | up hpos => rw [up] at hpos; simp at hpos
    | next _ _ hv => omega
    | timer _ hnow =>
      simp only [LinkEffect.owedNow, not_or] at hnow
      obtain ⟨-, ha, hd⟩ := hnow
      have ha' : s.now.val < s.arp_due.val := by
        have : ¬ (s.arp_due.val ≤ s.now.val) := ha
        omega
      have hd' : s.now.val < s.due.val := by
        have : ¬ (s.due.val ≤ s.now.val) := hd
        omega
      split <;> omega
  | plain hdef =>
    rcases h with h | ⟨owed, ha, hd⟩
    · rw [hdef] at h; cases h
    · have e : LinkEffect.plainWake s = (if s.arp_due < s.due then s.arp_due else s.due) := by
        simp [LinkEffect.plainWake, owed, up]
      rw [e]
      split <;> omega

end LinkNoHangs
