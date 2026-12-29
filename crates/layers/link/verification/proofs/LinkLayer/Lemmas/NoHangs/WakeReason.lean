import LinkLayer.Effect.Wake
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.U64

/-! # Why a link is due

A link with nothing owed up whose wake has come by a time `now` (short of
`u64::MAX - 1`) owes a frame, or its ARP or ND deadline is by `now`; and when
the layer below deferred a frame at its clock, that clock is before `now`:
the wake is then the next time or a timer still to come (`due_reason`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkNoHangs

variable {lm : _root_.Link.Calls.LinkMemory}

/-- **Why a link with nothing owed up is due at `now`.** -/
theorem due_reason {s : lm.State} {now w : U64}
    (up : s.owed_up_len = 0#usize) (top : now.val < U64.max - 1)
    (ew : lm.layer.wake s = ok w) (due : w.val ≤ now.val) :
    (0 < s.owed_len.val ∨ s.arp_due.val ≤ now.val ∨ s.due.val ≤ now.val) ∧
      (LinkEffect.deferredAt s.deferred s.now = true → s.now.val < now.val) := by
  obtain ⟨w0, hw0, wrun⟩ := LinkEffect.wake_effect lm.mem s
  have ew' : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok w := ew
  rw [ew', ok.injEq] at hw0
  subst hw0
  cases wrun with
  | held _ d =>
    cases d with
    | up hpos => rw [up] at hpos; simp at hpos
    | next _ hnow hv =>
      have lt : s.now.val < now.val := by omega
      refine ⟨?_, fun _ => lt⟩
      simp only [LinkEffect.owedNow] at hnow
      rcases hnow with h | h | h
      · exact .inl (by scalar_tac)
      · exact .inr (.inl (by have : s.arp_due.val ≤ s.now.val := h; omega))
      · exact .inr (.inr (by have : s.due.val ≤ s.now.val := h; omega))
    | timer _ hnow =>
      simp only [LinkEffect.owedNow, not_or] at hnow
      obtain ⟨-, ha, hd⟩ := hnow
      have ha' : s.now.val < s.arp_due.val := by
        have : ¬ (s.arp_due.val ≤ s.now.val) := ha
        omega
      have hd' : s.now.val < s.due.val := by
        have : ¬ (s.due.val ≤ s.now.val) := hd
        omega
      split at due
      · exact ⟨.inr (.inl due), fun _ => by omega⟩
      · exact ⟨.inr (.inr due), fun _ => by omega⟩
  | plain hdef =>
    refine ⟨?_, fun h => by rw [hdef] at h; cases h⟩
    by_cases ho : s.owed_len.val = 0
    · have owed : s.owed_len = 0#usize := UScalar.eq_of_val_eq (by rw [ho]; rfl)
      have e : LinkEffect.plainWake s = (if s.arp_due < s.due then s.arp_due else s.due) := by
        simp [LinkEffect.plainWake, owed, up]
      rw [e] at due
      split at due
      · exact .inr (.inl due)
      · exact .inr (.inr due)
    · exact .inl (by omega)

end LinkNoHangs
