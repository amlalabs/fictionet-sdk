import LinkLayer.Effect.Deferred
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.DeferredNowFresh

/-! # `StateInv` after the layer below answered "later"

`Link::deferred` sets the deferral mark and the last "later" at the link's
time, keeping the one before as the prior "later" when it was earlier
(`LinkEffect.markDeferred`); the RFC state records the deferral at the same
time (`NdState.withDeferral`) and whether a deadline was missed then
(`missedAt`). The fields reading these keep holding: the RFC state's
deferrals from the time before on are the link's two "later" times, and
an advertisement the link dropped was missed. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `markDeferred` keeps whether the layer below answered "later" at the
time before the link's. -/
theorem deferredBefore_markDeferred (s : lm.State)
    (hlast : ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val)
    (hprior : ∀ u : U64, s.prior_deferral = .At u →
      ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val) :
    LinkEffect.deferredBefore (LinkEffect.markDeferred s) s.now =
      LinkEffect.deferredBefore s s.now := by
  unfold LinkEffect.deferredBefore LinkEffect.markDeferred
  dsimp only
  by_cases h0 : s.now.val = 0
  · simp [h0]
  · have hp : ∀ u : U64, s.prior_deferral = .At u → s.last_deferral ≠ .At s.now →
        u.val ≠ s.now.val - 1 := by
      intro u hu hne heq
      obtain ⟨v, hv, huv⟩ := hprior u hu
      have := hlast v hv
      have hvn : v.val ≠ s.now.val := fun h => hne (by rw [hv, UScalar.eq_of_val_eq h])
      omega
    cases hld : s.last_deferral with
    | Never =>
      cases hpd : s.prior_deferral with
      | Never => simp [LinkEffect.whenAt, LinkEffect.deferredAt]; omega
      | At u => obtain ⟨v, hv, -⟩ := hprior u hpd; rw [hld] at hv; cases hv
    | At u =>
      by_cases hun : u = s.now
      · subst hun
        simp [LinkEffect.whenAt, LinkEffect.deferredAt]
      · have hne : u.val ≠ s.now.val := fun h => hun (UScalar.eq_of_val_eq h)
        have hnn : s.now.val ≠ s.now.val - 1 := by omega
        cases hpd : s.prior_deferral with
        | Never => simp [LinkEffect.whenAt, LinkEffect.deferredAt, hun, hnn]
        | At w =>
          have hw := hp w hpd (by rw [hld]; intro h; cases h; exact hun rfl)
          simp [LinkEffect.whenAt, LinkEffect.deferredAt, hun, hnn, hw]

/-- From the time before the link's on, the two "later"s of `markDeferred` are the ones before it and the link's time. -/
theorem told_markDeferred (s : lm.State)
    (hlast : ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val)
    (hprior : ∀ u : U64, s.prior_deferral = .At u → ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val)
    {t : Nat} (ht : s.now.val ≤ t + 1) (htn : t ≠ s.now.val) :
    (LinkEffect.whenAt (LinkEffect.markDeferred s).last_deferral t ||
        LinkEffect.whenAt (LinkEffect.markDeferred s).prior_deferral t) =
      (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t) := by
  simp only [LinkEffect.markDeferred]
  have hl : LinkEffect.whenAt (.At s.now) t = false := by
    simp only [LinkEffect.whenAt, decide_eq_false_iff_not]; exact fun h => htn h.symm
  rw [hl, Bool.false_or]
  split
  · rename_i hat
    cases hld : s.last_deferral with
    | Never => rw [hld] at hat; cases hat
    | At v =>
      rw [hld] at hat
      simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hat
      subst hat
      rw [hl, Bool.false_or]
  · rename_i hat
    have hp : LinkEffect.whenAt s.prior_deferral t = false := by
      cases hpd : s.prior_deferral with
      | Never => rfl
      | At w =>
        obtain ⟨v, hv, hwv⟩ := hprior w hpd
        have hvle := hlast v hv
        rw [hv] at hat
        simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hat
        have hvn : v.val ≠ s.now.val := fun h => hat (UScalar.eq_of_val_eq h)
        simp only [LinkEffect.whenAt, decide_eq_false_iff_not]
        omega
    rw [hp, Bool.or_false]

theorem StateInv.markDeferred {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (src m : Bool)
    (hm : q.nd.missedDeadline = true ∨ q.nd.Overdue c s.now.val → m = true)
    (hfresh : ∀ out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s s.now = true) :
    StateInv c (LinkEffect.markDeferred s)
      { q with nd := { q.nd.withDeferral s.now.val src with missedDeadline := m } } :=
  LinkStateFrame.inv_frame inv [.deferred, .lastDeferral, .priorDeferral]
    [.ndMissedDeadline, .ndDeferrals]
    (by frame_same)
    (by frame_same)
    (by
      state_frame_rest
      case deferredLe =>
        intro t ht
        simp only [LinkEffect.markDeferred] at ht ⊢
        cases ht
        exact le_refl _
      case deferredLast =>
        intro t ht
        simp only [LinkEffect.markDeferred] at ht ⊢
        exact ht
      case lastDeferralLe =>
        intro t ht
        simp only [LinkEffect.markDeferred] at ht ⊢
        cases ht
        exact le_refl _
      case priorDeferralLt =>
        intro u hu
        simp only [LinkEffect.markDeferred] at hu ⊢
        refine ⟨s.now, rfl, ?_⟩
        split at hu
        · rename_i hat
          obtain ⟨v, hv, huv⟩ := inv.prior_deferral_lt u hu
          rw [hv] at hat
          simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hat
          rw [← hat]; exact huv
        · rename_i hat
          have hle := inv.last_deferral_le u hu
          rw [hu] at hat
          simp only [LinkEffect.deferredAt, decide_eq_true_eq] at hat
          have hne : u.val ≠ s.now.val := fun h => hat (UScalar.eq_of_val_eq h)
          omega
      case deferralsRel =>
        intro t ht known
        show (if t = s.now.val then some src else q.nd.deferrals t).isSome
        split
        · rfl
        · rename_i other
          rw [told_markDeferred s inv.last_deferral_le inv.prior_deferral_lt ht other] at known
          exact inv.deferrals_rel t ht known
      case deferredNowFresh =>
        refine ⟨fun _ out hout t0 hat => ?_, fun t ht some_ untold => ?_⟩
        · show _ ∨ LinkEffect.deferredBefore (LinkEffect.markDeferred s) s.now = true
          rw [deferredBefore_markDeferred s inv.last_deferral_le inv.prior_deferral_lt]
          exact hfresh out hout t0 hat
        · have other : t ≠ s.now.val := by
            rintro rfl
            simp [LinkEffect.markDeferred, LinkEffect.whenAt] at untold
          rw [told_markDeferred s inv.last_deferral_le inv.prior_deferral_lt ht other] at untold
          refine inv.deferred_now_fresh.2 t ht ?_ untold
          simpa [_root_.Link.Calls.NdState.withDeferral, other] using some_
      case owedNdRel =>
        obtain ⟨dropped, live, heq, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dropped, live, heq, fun x hx => ?_,
          hlive.imp fun _ _ h => by
            simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.withDeferral,
              LinkEffect.markDeferred] using h⟩
        refine ⟨(hdrop x hx).1, .inl ?_⟩
        rcases hdrop x hx with ⟨⟨-, hany⟩, hmd | ⟨hsrc, hlate, hnone⟩⟩
        · exact hm (Or.inl hmd)
        · refine hm (Or.inr ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩)
          refine ⟨x, heq.mem_iff.mpr (List.mem_append_left _ hx), hany, hsrc, hlate, ?_⟩
          rintro ⟨b, hb, -, -⟩
          rw [hnone (s.now.val - 1) (by omega)] at hb
          cases hb)

end LinkLayerState
