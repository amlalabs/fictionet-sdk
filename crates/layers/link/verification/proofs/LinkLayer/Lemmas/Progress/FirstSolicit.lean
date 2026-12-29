import LinkLayer.Lemmas.Progress.SolicitDue
import LinkLayer.Effect.Wake
import LinkLayer.Effect.DeferredNow

/-! # The first Router Solicitation is not owed while `wake` is still to come

RFC 4861 6.3.7. The link asks to be woken no later than the end of the delay it drew,
which is at most MAX_RTR_SOLICITATION_DELAY; an advertisement before it changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerProgress

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Two states a log leaves owe the solicitation at the same times. -/
theorem StateAgree.solicitationOwed {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) {t : Nat}
    (owed : q₁.SolicitationOwed t) : q₂.SolicitationOwed t := by
  unfold _root_.Link.Calls.State.SolicitationOwed at owed ⊢
  rwa [← h.ipv6Disabled_eq, ← h.enabled_eq, ← h.rs_eq, ← h.ras_eq, ← h.deferrals_eq]

/-- The solicitation is not owed at the link's time when `wake` is later. -/
theorem solicitation_not_owed {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} {w : U64} (inv : StateInv c s q) (sol : LinkLayerTop.SolicitAtInv s)
    (run : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake lm.mem s = ok w)
    (later : s.now.val < w.val) : ¬ q.SolicitationOwed s.now.val := by
  rintro ⟨-, ⟨e, enabled, rs, -, over⟩, notDeferred⟩
  have due := due_by_solicitation inv sol enabled rs
  have reached : s.due.val ≤ s.now.val := by
    simp only [_root_.Link.Nd.Host.maxRtrSolicitationDelay] at over
    exact due.trans ((activeAt_le _).trans over)
  obtain ⟨w', run', answer⟩ := LinkEffect.wake_effect lm.mem s
  rw [run, ok.injEq] at run'
  subst run'
  cases answer with
  | held deferred _ =>
    have last := inv.deferred_last _ (LinkEffect.deferredAt_true.mp deferred)
    have told := inv.deferrals_rel s.now.val (Nat.le_succ _) (by simp [last, LinkEffect.whenAt])
    simp [notDeferred] at told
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
