import Link.Facts.NdHost
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.RemoveRouter
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Inv.State.DeferredNowFresh

/-! # Link layer Neighbor Discovery receive cleanliness preservation

This file: `step_recv_clean_preserves`, `runs_recv_clean_preserves`,
`no_expired_of_clean_noExpiredAnycast`, `active_existing_of_find`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

theorem step_recv_clean_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q₁ e q₂) (he : IsRecvCleanEv t e)
    (hnm : q₁.nd.missedDeadline = false) (hnod : ¬ Late c q₁.nd t)
    (hcomp : OwedNsReachCompat q₁.nd)
    (hnoexp : NaFresh q₁.nd t) :
    q₂.nd.missedDeadline = false ∧ ¬ Late c q₂.nd t ∧
    OwedNsReachCompat q₂.nd ∧
    (NaFresh q₂.nd t) := by
  have hm_false_of : ∀ {m : Bool}, _root_.Link.Calls.missedAt c q₁.nd t m → m = false := by
    intro m hm
    cases hm_v : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hm_v with h1 | h2
      · rw [hnm] at h1; cases h1
      · exact hnod (Late.of_overdue h2)
  cases e with
  | evict t' cl a =>
    subst he
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hmf := hm_false_of hstep.missed
    have hb := hstep.body
    cases cl with
    | peer =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · refine ⟨hmf, fun hov => hnod (overdue_after_collect hov),
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
      · exact ⟨hmf, hnod, hcomp, hnoexp⟩
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · refine ⟨hmf, fun hov => hnod (overdue_after_collect hov),
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
      · refine ⟨hmf, fun hov => hnod (overdue_after_collect (m := m)
            (by simpa [Late, _root_.Link.Calls.NdState.test,
              _root_.Link.Calls.NdState.dadRetryAt] using hov)),
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
      · exact ⟨hmf, hnod, hcomp, hnoexp⟩
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · refine ⟨hmf, fun hov => hnod (overdue_after_collect (m := m)
            (by simpa [Late, _root_.Link.Calls.NdState.test,
              _root_.Link.Calls.NdState.dadRetryAt] using hov)),
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
      · refine ⟨hmf, fun hov => hnod (overdue_after_collect hov),
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
      · exact ⟨hmf, hnod, hcomp, hnoexp⟩
  | retargetNa sol mac =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨pre, post, hstep⟩ := hstep
    have hmf : q₁.nd.missedDeadline = false := hnm
    have hsplit := hstep.owed_split
    obtain rfl := hstep.next
    refine ⟨hmf, fun hov => hnod (overdue_after_retargetNa hsplit hov), hcomp, ?_⟩
    intro s hs ha
    rcases List.mem_append.mp hs with hpre | hcons
    · exact hnoexp s (by rw [hsplit]; exact List.mem_append_left _ hpre) ha
    · rcases List.mem_cons.mp hcons with rfl | hpost
      · exact hnoexp sol (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self) ha
      · exact hnoexp s (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)) ha
  | nsUnsendable t' a act =>
    subst he
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    exact ⟨hmf, fun hov => hnod (late_after_refresh_since hov), hcomp, hnoexp⟩
  | collectRouter t' a =>
    subst he
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    have hmf := hm_false_of hm
    refine ⟨hmf, ?_, hcomp, hnoexp⟩
    rintro ⟨enabled, late⟩
    apply hnod
    refine ⟨enabled, late.imp_right (Or.imp_right (Or.imp_right (Or.imp_right ?_)))⟩
    rintro ⟨x, deadline, listed, due⟩
    change (if x = a then none else q₁.nd.routers x) = some deadline at listed
    refine ⟨x, deadline, ?_, due⟩
    split at listed
    · cases listed
    · exact listed
  | dropUnresolvedNa t' sol =>
    subst he
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hona := hstep.owed_split
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    have hsub : ∀ x ∈ pre ++ post, x ∈ q₁.nd.owedNa := fun x hx => by
      rw [hona]; rcases List.mem_append.mp hx with h | h <;> simp [h]
    refine ⟨hmf, ?_, hcomp, fun s hs ha => hnoexp s (hsub s hs) ha⟩
    intro hov; apply hnod; refine ⟨hov.1, ?_⟩
    rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, hrest⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hsub s hs, ha, hrest⟩)))
  | expireUnresolvedAnycastNa t' sol =>
    subst he
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hona := hstep.owed_split
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    have hsub : ∀ x ∈ pre ++ post, x ∈ q₁.nd.owedNa := fun x hx => by
      rw [hona]; rcases List.mem_append.mp hx with h | h <;> simp [h]
    refine ⟨hmf, ?_, hcomp, fun s hs ha => hnoexp s (hsub s hs) ha⟩
    intro hov; apply hnod; refine ⟨hov.1, ?_⟩
    rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, hrest⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hsub s hs, ha, hrest⟩)))
  | resolve t' a =>
    subst he
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hnone := hstep.uncached
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    refine ⟨hmf, ?_, ?_, hnoexp⟩
    · intro hov
      obtain ⟨hen, hbody⟩ := hov
      rcases _root_.Link.Calls.or5_last hbody with h5 | h1 | ⟨x, en, hcx, hor⟩ | ⟨x, act, hmem, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
      · apply hnod; refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
        obtain ⟨b, d, hb, hlt⟩ := h5
        refine ⟨b, d, ?_, hlt⟩
        simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, _root_.Link.Nd.Host.nudStep] using hb
      · exact hnod ⟨hen, Or.inl h1⟩
      · simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep] at hcx hor
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte, Option.some.injEq] at hcx
          subst hcx
          rcases hor with ⟨h, -⟩ | ⟨-, hnm_ns, -, -⟩
          · cases h
          · apply hnm_ns; simp
        · simp only [hxa, ↓reduceIte, false_and] at hcx hor
          apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨x, en, hcx, ?_⟩)⟩
          rcases hor with ⟨hd, hlt⟩ | ⟨hact, hnm_ns, hnu_ns, hlt⟩
          · exact Or.inl ⟨hd, hlt⟩
          · refine Or.inr ⟨hact, ?_, ?_, hlt⟩
            · intro hm; apply hnm_ns; simp [List.mem_filter, hm, hxa]
            · intro hm; apply hnu_ns; simp [List.mem_filter, hm, hxa]
      · simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          _root_.Link.Nd.Host.nudStep, List.mem_append, List.mem_filter] at hmem hlt
        rcases hmem with ⟨hm, -⟩ | hm
        · by_cases hxa : x = a
          · subst hxa; simp [hnone] at hlt; omega
          · simp [hxa] at hlt
            exact hnod ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt.1,
              fun ⟨b, hb, hd, hsrc⟩ => by subst hsrc; exact absurd hd (Nat.not_le.mpr (hlt.2 hb))⟩))⟩
        · simp only [List.mem_map, List.mem_filter] at hm
          obtain ⟨act', ⟨hact', -⟩, hpair⟩ := hm
          have hxa : x = a := (Prod.mk.inj hpair).1.symm
          subst hxa; simp [hnone] at hlt; omega
      · have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
        rcases hnoexp s hs ha with hle | hmv <;> [(have := hgt.1; omega); exact hgt.2 hmv]
    · intro x act hmem
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Nd.Host.nudStep, List.mem_append] at hmem ⊢
      rcases hmem with h1 | h2
      · exact owedNsReachCompat_setEntry hcomp x act h1
      · simp only [List.mem_map, List.mem_filter, List.mem_singleton] at h2
        obtain ⟨_, ⟨rfl, -⟩, hpair⟩ := h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        simp [_root_.Link.Calls.NdState.setEntry]
  | nd b f t' ip icmp out dis declined =>
    subst he
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    have hrest := hstep.outcome
    have hmf := hm_false_of hm
    cases out with
    | routerRedirect => cases hrest
    | discard =>
      obtain rfl := hstep.discard_next
      exact ⟨hmf, hnod, hcomp, hnoexp⟩
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      have ends_frame {base : _root_.Link.Calls.NdState} {a : Ip6} {v : DadVerdict}
          (ends : base.Ends c a v n') (clean : base.missedDeadline = false)
          (compat : OwedNsReachCompat base) : n'.missedDeadline = false ∧ OwedNsReachCompat n' := by
        obtain ⟨_, _, _, rfl⟩ := ends
        refine ⟨clean, ?_⟩
        intro x act member
        split at member
        · cases member
        · rename_i enabled
          simp only [enabled]
          exact compat x act member
      cases body with
      | rs =>
        have hd : declined = false := by cases declined <;> simp_all [_root_.Link.Calls.Accepts]
        simp only [_root_.Link.Calls.Accepts, hd, Bool.false_eq_true, ↓reduceIte] at hacc
        rw [hacc]
        exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
      | ns target =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        cases htest : q₁.nd.test target with
        | some d =>
          rw [htest] at hacc
          have hd : declined = false := by cases declined <;> simp_all
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hacc
          by_cases hed : c.enhancedDad = true
          · simp only [hed, ↓reduceIte] at hacc
            cases hvr : _root_.Link.Nd.Host.dadOnNsNonce ip.src (_root_.Link.Nd.Host.firstNonceSix os) (q₁.nd.dadNonce target) d.sent with
            | pending =>
              rw [hvr] at hacc; subst hacc
              exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
            | unique | duplicate =>
              rw [hvr] at hacc
              obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hnod hnoexp
              obtain ⟨hmd_n', hcomp'⟩ := ends_frame hacc hnm hcomp
              exact ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
          · simp only [hed] at hacc
            cases hvr : (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).2 with
            | pending =>
              rw [hvr] at hacc; subst hacc
              refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setTest], ?_, hcomp,
                fun s hs ha => hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)⟩
              intro hov
              obtain ⟨hen, hbody⟩ := hov
              apply hnod; refine ⟨hen, ?_⟩
              rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, dx, htx, hdt⟩ | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
              · left
                dsimp only at htx
                by_cases hxt : x = target
                · subst hxt
                  have htx' : (q₁.nd.setTest x (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).test x = some dx := htx
                  rw [test_setTest_eq q₁.nd x d _ htest] at htx'
                  cases htx'
                  rw [dadOnNs_sent_eq] at hdt
                  exact ⟨x, d, htest, hdt⟩
                · have htx' : (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).test x = some dx := htx
                  rw [test_setTest_ne q₁.nd target x _ hxt] at htx'
                  exact ⟨x, dx, htx', hdt⟩
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exfalso
                have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
                rcases hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha) with hle | hmv <;> [(have := hgt.1; omega); exact hgt.2 hmv]
            | unique | duplicate =>
              rw [hvr] at hacc
              have hst_nod : ¬ Late c (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1) t' := by
                intro hov
                obtain ⟨hen, hbody⟩ := hov
                apply hnod; refine ⟨hen, ?_⟩
                rcases _root_.Link.Calls.or5_last hbody with h5 | ⟨x, dx, htx, hdt⟩ | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
                · left
                  by_cases hxt : x = target
                  · subst hxt
                    rw [test_setTest_eq q₁.nd x d _ htest] at htx
                    cases htx
                    rw [dadOnNs_sent_eq] at hdt
                    exact ⟨x, d, htest, hdt⟩
                  · rw [test_setTest_ne q₁.nd target x _ hxt] at htx
                    exact ⟨x, dx, htx, hdt⟩
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (Or.inl h3))
                · exfalso
                  have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
                  rcases hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha) with hle | hmv <;> [(have := hgt.1; omega); exact hgt.2 hmv]
              have hst_noexp : NaFresh (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1) t' :=
                fun s hs ha => hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
              obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hst_nod hst_noexp
              obtain ⟨hmd_n', hcomp'⟩ := ends_frame hacc hnm hcomp
              refine ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
        | none =>
          rw [htest] at hacc
          by_cases hass : q₁.nd.assigned target = true
          · simp only [hass, ↓reduceIte, _root_.Link.Calls.NdState.WithObservation] at hacc
            obtain ⟨_, hacc⟩ := hacc
            have hstab : ∀ en, _root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q₁.nd.cache ip.src) = some en →
                en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, q₁.nd.cache ip.src = some en0 ∧ en0.reach = en.reach := by
              intro en hns
              unfold _root_.Link.Nd.Host.nsLearn at hns
              split at hns
              · exact Or.inr (Or.inr ⟨en, hns, rfl⟩)
              · cases hs : _root_.Link.Calls.slla os with
                | none => rw [hs] at hns; exact Or.inr (Or.inr ⟨en, hns, rfl⟩)
                | some mac =>
                  cases h0 : q₁.nd.cache ip.src with
                  | none => simp only [hs, h0, Option.some.injEq] at hns; subst hns; exact Or.inl rfl
                  | some en0 =>
                    simp only [hs, h0] at hns
                    split at hns
                    · exact Or.inr (Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hns)⟩)
                    · cases hns; exact Or.inl rfl
            obtain ⟨hnod_se, hcomp_se⟩ := observation_clean declined hnod hcomp hnoexp hstab
            let n1 := q₁.nd.observe t' ip.src (_root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q₁.nd.cache ip.src)) declined
            have hfinish : ∀ owedNa', (∀ sol ∈ owedNa', sol ∈ q₁.nd.owedNa ∨ sol.received = t') →
                n' = { n1 with owedNa := owedNa' } →
                (n'.missedDeadline || m) = false ∧
                ¬ Late c ({ n' with missedDeadline := n'.missedDeadline || m } : _root_.Link.Calls.NdState) t' ∧
                OwedNsReachCompat { n' with missedDeadline := n'.missedDeadline || m } ∧
                (NaFresh n' t') := by
              intro owedNa' hsub hn'
              subst hn'
              have hnoexp' : ∀ sol ∈ owedNa',
                  (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
                    t' ≤ sol.received + 1000 ∨
                      q₁.nd.Moved t' (sol.received + _root_.Link.Nd.Host.maxAnycastDelayTime) (fun _ => True) := by
                intro sol hsol ha
                rcases hsub sol hsol with h1 | h2
                · exact hnoexp sol h1 ha
                · exact Or.inl (by omega)
              refine ⟨by simp [n1, hnm, hmf], ?_, hcomp_se, fun s hs ha => (hnoexp' s (by simpa [n1] using hs) (by simpa [n1] using ha)).imp id (fun h => by simpa [n1, setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using h)⟩
              intro hov
              rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
              · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
              · exact hnod_se ⟨hov.1, Or.inl h1⟩
              · exact hnod_se ⟨hov.1, Or.inr (Or.inl h2)⟩
              · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inl h3))⟩
              · have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
                rcases hnoexp' s hs (by simpa [n1] using ha) with hle | hmv <;> [(have := hgt.1; omega); exact hgt.2 (by simpa [n1, setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using hmv)]
            have hsub_app : ∀ (rmac : Option _root_.Link.Eth.Mac),
                ∀ sol ∈ q₁.nd.owedNa ++ [⟨t', ip, icmp, target, rmac⟩],
                  sol ∈ q₁.nd.owedNa ∨ sol.received = t' := by
              intro rmac sol hsol
              rcases List.mem_append.mp hsol with h1 | h2
              · exact Or.inl h1
              · simp only [List.mem_singleton] at h2; subst h2; exact Or.inr rfl
            by_cases hkn : c.answerOnlyKnownNs = true
            · simp only [hkn, ↓reduceIte] at hacc
              by_cases hu : _root_.Link.Nd.isUnspecified ip.src = true
              · simp only [hu, ↓reduceIte] at hacc
                exact hfinish _ (hsub_app none) hacc
              · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hacc
                cases hrm : _root_.Link.Calls.nsReplyMac os (q₁.nd.cache ip.src) with
                | some mac => rw [hrm] at hacc; exact hfinish _ (hsub_app (some mac)) hacc
                | none =>
                  rw [hrm] at hacc
                  have hn : n' = n1 := hacc
                  apply hfinish q₁.nd.owedNa (fun _ h => Or.inl h)
                  rw [← show n1.owedNa = q₁.nd.owedNa from by simp [n1]]
                  exact hn
            · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hacc
              exact hfinish _ (hsub_app none) hacc
          · cases declined <;> simp only [hass, Bool.false_eq_true, ↓reduceIte] at hacc
            subst hacc
            exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
      | na router solicited overrides target =>
        have hd : declined = false := by cases declined <;> simp_all [_root_.Link.Calls.Accepts]
        simp only [_root_.Link.Calls.Accepts, hd, Bool.false_eq_true, ↓reduceIte] at hacc
        cases htest : q₁.nd.test target with
        | some d =>
          rw [htest] at hacc
          obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hnod hnoexp
          obtain ⟨hmd_n', hcomp'⟩ := ends_frame hacc hnm hcomp
          exact ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
        | none =>
          rw [htest] at hacc
          by_cases hass : q₁.nd.assigned target = true
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
          · simp only [hass] at hacc
            obtain ⟨_, _, hacc⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged hacc
            subst hacc
            have hnod_se := overdue_after_setEntry_stable
              (conf := solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable))
              hnod hcomp hnoexp
              (naUpdate_reach_stable router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target))
            have hna_act := naUpdate_actions_mem router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)
            have hact_filt : ((_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2.filter
                fun x => x == .multicastNs || x == .unicastNs) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              obtain ⟨h1, h2, -⟩ := hna_act x hx
              simp [h1, h2]
            have hno_unreach_mem : _root_.Link.Nd.Host.Action.addressUnreachable ∉
                (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2 :=
              fun hx => (hna_act _ hx).2.2 rfl
            let n_se := q₁.nd.setObservedEntry t' target
              (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1
              (solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable))
            have hnod_se' : ¬ Late c n_se t' := hnod_se
            have hcomp_se : OwedNsReachCompat n_se :=
              owedNsReachCompat_setEntry (t := t')
                (conf := solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides
                  (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable)) hcomp
            have hmd_se : n_se.missedDeadline = false := hnm
            have hnoexp_se : NaFresh n_se t' := hnoexp
            change ((n_se.act target (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2).missedDeadline || m) = false ∧ _
            refine ⟨by simp [_root_.Link.Calls.NdState.act, hmd_se, hmf], ?_, ?_, ?_⟩
            · intro hov; apply hnod_se'
              exact overdue_of_act_quiet (n := n_se) (a := target) (cap := none) hact_filt hno_unreach_mem hov
            · simpa [OwedNsReachCompat, _root_.Link.Calls.NdState.act, hact_filt, n_se] using hcomp_se
            · exact fun s hs ha => (hnoexp_se s (by simpa [_root_.Link.Calls.NdState.act, hno_unreach_mem, n_se] using hs)
                (by simpa [_root_.Link.Calls.NdState.act, n_se] using ha)).imp id (fun h => by simpa [n_se, setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using h)
      | ra hop _ _ lifetime reachable retrans =>
        obtain ⟨sample, vars', -, hvars', hbr⟩ := hacc
        rw [_root_.Link.Calls.NdState.WithObservation] at hbr
        obtain ⟨_, hbr⟩ := hbr
        have hstab : ∀ en, _root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q₁.nd.cache ip.src) = some en →
            en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, q₁.nd.cache ip.src = some en0 ∧ en0.reach = en.reach := by
          intro en hra
          unfold _root_.Link.Nd.Host.raLearn at hra
          cases hs : _root_.Link.Calls.slla os with
          | none =>
            cases h0 : q₁.nd.cache ip.src with
            | none => simp [hs, h0] at hra
            | some en0 => simp [hs, h0] at hra; rw [← hra]; exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩)
          | some mac =>
            cases h0 : q₁.nd.cache ip.src with
            | none => simp [hs, h0] at hra; rw [← hra]; exact Or.inl rfl
            | some en0 =>
              simp only [hs, h0] at hra
              split at hra <;> (cases hra; first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩))
        obtain ⟨hnod_se, hcomp_se⟩ := observation_clean declined hnod hcomp hnoexp hstab
        have hfinish : ∀ (routers' : _root_.Link.Nd.Ip6 → Option Nat)
            (places' : List (Option _root_.Link.Nd.Ip6)) (dest' : _root_.Link.Nd.Host.DestinationCache)
            (o : List _root_.Link.Calls.Up) (r : Option _root_.Link.Nd.Ip6),
            (∀ ra rd, routers' ra = some rd → rd + c.timerSlack < t' →
              q₁.nd.ipv6Disabled = false → False) →
            let n_ra : _root_.Link.Calls.NdState :=
              { q₁.nd.observe t' ip.src (_root_.Link.Nd.Host.raLearn (_root_.Link.Calls.slla os) (q₁.nd.cache ip.src)) declined with
                vars := vars'
                routers := routers'
                routerPlaces := places'
                dest := dest'
                ras := if lifetime = 0 then q₁.nd.ras else q₁.nd.ras ++ [t']
                retransChangedAt := if vars'.retransTimer ≠ q₁.nd.vars.retransTimer then t' else q₁.nd.retransChangedAt
                owedUp := o
                routerTold := r }
            (n_ra.missedDeadline || m) = false ∧ ¬ Late c n_ra t' ∧ OwedNsReachCompat n_ra ∧
              NaFresh n_ra t' := by
          intro routers' places' dest' o r hrouter
          refine ⟨by simp [hnm, hmf], ?_, hcomp_se, fun s hs ha => (hnoexp s (by simpa using hs) (by simpa using ha)).imp id (fun h => by simpa [setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using h)⟩
          intro hov
          by_cases hrt_eq : vars'.retransTimer = q₁.nd.vars.retransTimer
          · apply hnod_se
            refine ⟨hov.1, ?_⟩
            rcases _root_.Link.Calls.or5_last hov.2 with ⟨ra, rd, hra, hrlt⟩ | ⟨x, d, htx, hdt⟩ | ⟨x, en, hcx, hor⟩ | ⟨x, act, hm, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
            · exact (hrouter ra rd hra hrlt (by simpa using hov.1)).elim
            · left; refine ⟨x, d, htx, ?_⟩; simpa [hrt_eq] using hdt
            · right; left; refine ⟨x, en, hcx, ?_⟩; simpa [hrt_eq] using hor
            · right; right; left; refine ⟨x, act, hm, ?_⟩; simpa [hrt_eq] using hlt
            · exfalso; have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl; rcases hnoexp s (by simpa using hs) (by simpa using ha) with hle | hmv <;> [(have := hgt.1; omega); exact hgt.2 (by simpa [setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using hmv)]
          · rcases _root_.Link.Calls.or5_last hov.2 with ⟨ra, rd, hra, hrlt⟩ | ⟨_, _, _, ⟨_, hlt⟩ | ⟨_, hlt⟩⟩ | ⟨x, en, hcx, ⟨hd, hlt⟩ | ⟨_, _, _, hlt⟩⟩ | ⟨_, _, _, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
            · exact (hrouter ra rd hra hrlt (by simpa using hov.1)).elim
            · simp [hrt_eq] at hlt; omega
            · simp [hrt_eq] at hlt; omega
            · exact hnod_se ⟨hov.1, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨hd, hlt⟩⟩)⟩
            · simp [hrt_eq] at hlt; omega
            · simp [hrt_eq] at hlt; omega
            · have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl; rcases hnoexp s (by simpa using hs) (by simpa using ha) with hle | hmv <;> [(have := hgt.1; omega); exact hgt.2 (by simpa [setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using hmv)]
        have currentRouter (ra : _root_.Link.Nd.Ip6) (rd : Nat) (hra : q₁.nd.routers ra = some rd)
            (late : rd + c.timerSlack < t') (enabled : q₁.nd.ipv6Disabled = false) : False :=
          hnod ⟨enabled, Or.inr (Or.inr (Or.inr (Or.inr ⟨ra, rd, hra, late⟩)))⟩
        rcases hbr with ⟨-, -, -, -, hbr⟩ | ⟨-, -, hbr⟩ <;>
          obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.NdState.eq_of_tellIf hbr
        · exact hfinish q₁.nd.routers _ q₁.nd.dest _ _ currentRouter
        · exact hfinish _ _ _ _ _ fun ra rd hra hrlt hen => by
            dsimp only at hra
            split at hra
            · revert hra; unfold _root_.Link.Nd.Host.routerUpdate
              cases q₁.nd.routers ip.src <;> dsimp only <;> split <;> intro hra <;> cases hra <;> omega
            · exact currentRouter ra rd hra hrlt hen
      | redirect target destination =>
        rw [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at hacc
        obtain ⟨_, rfl⟩ := hacc
        have hstab : ∀ en, _root_.Link.Nd.Host.redirectLearn target destination (_root_.Link.Calls.tlla os) (q₁.nd.cache target) = some en →
            en.reach = .stale ∨ en.reach = .reachable ∨ ∃ en0, q₁.nd.cache target = some en0 ∧ en0.reach = en.reach := by
          intro en hrd
          unfold _root_.Link.Nd.Host.redirectLearn at hrd
          cases ht : _root_.Link.Calls.tlla os with
          | none =>
            cases h0 : q₁.nd.cache target with
            | none => simp [ht, h0] at hrd
            | some en0 => simp [ht, h0] at hrd; rw [← hrd]; exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩)
          | some mac =>
            cases h0 : q₁.nd.cache target with
            | none => simp [ht, h0] at hrd; rw [← hrd]; exact Or.inl rfl
            | some en0 =>
              simp only [ht, h0] at hrd
              split at hrd <;> (cases hrd; first | exact Or.inl rfl | exact Or.inr (Or.inr ⟨en0, rfl, rfl⟩))
        obtain ⟨hnod_se, hcomp_se⟩ := observation_clean declined hnod hcomp hnoexp hstab
        exact ⟨by simp [hnm, hmf], hnod_se, hcomp_se, fun s hs ha => (hnoexp s (by simpa using hs) (by simpa using ha)).imp id (fun h => by simpa [setEntry_deferrals, setObservedEntry_deferrals, observe_deferrals, act_deferrals, setTest_deferrals] using h)⟩
  | _ => cases he

theorem runs_recv_clean_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hclean : ∀ e ∈ es, IsRecvCleanEv t e)
    (hnm : q₁.nd.missedDeadline = false) (hnod : ¬ Late c q₁.nd t)
    (hcomp : OwedNsReachCompat q₁.nd)
    (hnoexp : NaFresh q₁.nd t) :
    q₂.nd.missedDeadline = false ∧ ¬ Late c q₂.nd t ∧
    OwedNsReachCompat q₂.nd ∧
    (NaFresh q₂.nd t) := by
  induction hrun with
  | nil h => subst h; exact ⟨hnm, hnod, hcomp, hnoexp⟩
  | snoc _ hstep ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun e he => hclean e (List.mem_append_left _ he))
    exact step_recv_clean_preserves hstep (hclean _ (List.mem_append_right _ (List.mem_singleton_self _))) h1 h2 h3 h4

theorem no_expired_of_clean_noExpiredAnycast {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hnoexp : NoExpiredAnycast s)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd s.now.val) :
    NaFresh q.nd s.now.val := by
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdnil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hxm : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      rcases hdrop x hxm with ⟨⟨-, ha⟩, hmd | ⟨hres, hgt, hnd⟩⟩
      · rw [hnm] at hmd; cases hmd
      · apply hnod
        refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, ha, hres, hgt, ?_⟩)))⟩
        · exact hperm.symm.subset (List.mem_append_left live hxm)
        · rintro ⟨s', hs', -⟩
          rw [hnd _ (by omega)] at hs'
          cases hs'
  rw [hdnil, List.nil_append] at hperm
  intro sol hsol hany
  have hsol_live : sol ∈ live := hperm.subset hsol
  have hfor : ∀ {l1 : List ndwire.NdOut} {l2 : List _root_.Link.Calls.Solicited},
      List.Forall₂ (NdNaRel c q s.address) l1 l2 → ∀ y ∈ l2, ∃ x ∈ l1, NdNaRel c q s.address x y := by
    intro l1 l2 hf
    induction hf with
    | nil => intro _ hy; cases hy
    | cons h _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨o, ho, hr⟩ := ih _ hm; exact ⟨o, List.mem_cons_of_mem _ ho, hr⟩
  obtain ⟨out, hout_mem, hrel⟩ := hfor hlive sol hsol_live
  have hany_if := hrel.anycast_at_ok
  simp only [hany, ↓reduceIte] at hany_if
  obtain ⟨t0, ht0, ht0_val⟩ := hany_if
  rcases hnoexp out hout_mem t0 ht0 with hlt | hdb
  · left; omega
  · by_cases hwin : s.now.val ≤ sol.received + 1000
    · exact Or.inl hwin
    · right
      have hnow0 : s.now.val ≠ 0 := by omega
      have hrel_d := inv.deferrals_rel (s.now.val - 1) (by omega)
      simp only [LinkEffect.deferredBefore, ne_eq, hnow0, not_false_eq_true, decide_true,
        Bool.true_and] at hdb
      rw [hdb] at hrel_d
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hrel_d
      exact ⟨b, hb, by unfold _root_.Link.Nd.Host.maxAnycastDelayTime; omega, trivial⟩

theorem active_existing_of_find {s : ArrayLink} {addr : U128} {after : Option nd.Entry}
    (hres : ∀ en, after = some en → en.reach = .Stale ∨ en.reach = .Reachable ∨
      ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
        (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧ en0.reach = en.reach) :
    ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
  intro en ha hact
  rcases hres en ha with hst | hrch | ⟨en0, hfind, hreq⟩
  · rcases hact with h | h | h <;> rw [hst] at h <;> cases h
  · rcases hact with h | h | h <;> rw [hrch] at h <;> cases h
  · rw [Option.bind_eq_some_iff] at hfind
    obtain ⟨nb, hnb_f, hnb_e⟩ := hfind
    have hlive : nb.failed = false := by
      cases hfl : nb.failed
      · rfl
      · simp [hfl] at hnb_e
    have hnb_e : nb.entry = en0 := by simpa [hlive] using hnb_e
    have hnb_mem := List.mem_of_find?_eq_some hnb_f
    have hnb_pred := List.find?_some hnb_f
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnb_pred
    exact ⟨nb, hnb_mem, ip6Of_inj hnb_pred.2, hlive, by rw [hnb_e, hreq]⟩

end LinkLayerNdRecv
