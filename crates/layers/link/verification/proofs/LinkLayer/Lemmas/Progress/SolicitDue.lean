import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Lemmas.Progress.StateAgree

/-! # Until the first Router Solicitation goes, the link's timers run out by the end of its delay

RFC 4861 6.3.7. The delay the link drew is at most MAX_RTR_SOLICITATION_DELAY; an advertisement before the solicitation
changes nothing. -/

open Aeneas Aeneas.Std fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerProgress

variable {lm : _root_.Link.Calls.LinkMemory}

theorem due_by_solicitation {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    {e : Nat} (inv : StateInv c s q) (sol : LinkLayerTop.SolicitAtInv s) (enabled : q.nd.enabled = some e)
    (none_ : q.nd.rs = []) : s.due.val ≤ activeAt (e + 1000) := by
  obtain ⟨on, rfl⟩ : s.nd.enabled = .Yes ∧ s.nd.enabled_at.val = e := by
    have read := inv.enabled_eq
    rw [enabled] at read
    cases h : s.nd.enabled <;> rw [h] at read
    · cases read
    · exact ⟨rfl, (Option.some.inj read).symm⟩
  have unsent : s.nd.solicitations = 0#u8 :=
    UScalar.eq_of_val_eq (by have := inv.rs_len.1; rw [none_] at this; exact this.symm)
  obtain ⟨-, planned⟩ := (sol (inv.rs_asked on unsent)).resolve_right fun sent => by
    have := sent.1; rw [unsent] at this; exact absurd this (by decide)
  refine inv.due_bound.1.trans (planned.trans_le (activeAt_mono ?_))
  have := (inv.enabled_inv.2 on).2.2
  omega

end LinkLayerProgress
