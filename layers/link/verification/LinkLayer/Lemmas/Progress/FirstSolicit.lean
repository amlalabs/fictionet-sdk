import LinkLayer.Lemmas.Progress.StateAgree
import LinkLayer.Lemmas.Nd.NowRs
import LinkLayer.Effect.Wake
import LinkLayer.Effect.DeferredNow

/-! # The first Router Solicitation is not owed while `wake` is still to come

RFC 4861 6.3.7. The link asks to be woken no later than the end of the delay it drew,
which is at most MAX_RTR_SOLICITATION_DELAY; only a router's advertisement calls the
solicitation off. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerProgress

/-- Two states a log leaves owe the solicitation at the same times. -/
theorem StateAgree.solicitationOwed {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) {t : Nat}
    (owed : q₁.SolicitationOwed t) : q₂.SolicitationOwed t := by
  unfold _root_.Link.Calls.State.SolicitationOwed at owed ⊢
  rwa [← h.ipv6Disabled_eq, ← h.enabled_eq, ← h.rs_eq, ← h.ras_eq, ← h.deferrals_eq]

/-- The solicitation is not owed at the link's time when `wake` is later. -/
theorem solicitation_not_owed {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {w : U64} (inv : StateInv c s q) (sol : LinkLayerTop.SolicitAtInv s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = ok w)
    (later : s.now.val < w.val) : ¬ q.SolicitationOwed s.now.val := by
  rintro ⟨-, ⟨e, enabled, rs, ras, over⟩, notDeferred⟩
  have on : s.nd.enabled = .Yes ∧ s.nd.enabled_at.val = e := by
    have read := inv.enabled_eq
    rw [enabled] at read
    cases h : s.nd.enabled <;> rw [h] at read
    · cases read
    · exact ⟨rfl, (Option.some.inj read).symm⟩
  have none_sent : s.nd.solicitations = 0#u8 :=
    UScalar.eq_of_val_eq (by have := inv.rs_len.1; rw [rs] at this; exact this.symm)
  have planned : s.nd.solicit_at ≠ core.num.U64.MAX :=
    fun never => inv.rs_asked on.1 none_sent never ras
  have at_delay : s.nd.solicit_at.val = activeAt (s.nd.enabled_at.val + s.nd.rs_delay.val) := by
    rcases sol planned with first | ⟨some_sent, -⟩
    · exact first.2
    · rw [none_sent] at some_sent; exact absurd some_sent (by decide)
  have delay := (inv.enabled_inv.2 on.1).2.2
  have due := inv.due_bound.1
  have reached : s.due.val ≤ s.now.val := by
    simp only [_root_.Link.Nd.Host.maxRtrSolicitationDelay] at over
    unfold activeAt at at_delay
    omega
  obtain ⟨w', run', answer⟩ := LinkEffect.wake_effect Mem s
  rw [run, ok.injEq] at run'
  subst run'
  cases answer with
  | held deferred _ =>
    have last := inv.deferred_last _ (LinkEffect.deferredAt_true.mp deferred)
    have told := inv.deferrals_rel s.now.val (Nat.le_succ _)
    rw [notDeferred, last] at told
    simp [LinkEffect.whenAt] at told
  | plain _ =>
    unfold LinkEffect.plainWake at later
    split at later
    · exact absurd later (by simp)
    · split at later
      · rename_i earlier
        have : s.arp_due.val < s.due.val := earlier
        omega
      · omega

end LinkLayerProgress
