import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: `step_recv_clean_preserves`, `runs_recv_clean_preserves`, `no_expired_of_clean_noExpiredAnycast`, `owe_nd_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

theorem step_recv_clean_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q₁ e q₂) (he : IsRecvCleanEv t e)
    (hnm : q₁.nd.missedDeadline = false) (hnod : ¬ q₁.nd.Overdue c t)
    (hcomp : OwedNsReachCompat q₁.nd)
    (hnoexp : ∀ sol ∈ q₁.nd.owedNa, (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    q₂.nd.missedDeadline = false ∧ ¬ q₂.nd.Overdue c t ∧
    OwedNsReachCompat q₂.nd ∧
    (∀ sol ∈ q₂.nd.owedNa, (q₂.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  have hm_false_of : ∀ {m : Bool}, _root_.Link.Calls.missedAt c q₁.nd t m → m = false := by
    intro m hm
    cases hm_v : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hm_v with h1 | h2
      · rw [hnm] at h1; cases h1
      · exact hnod h2
  cases e with
  | collect t' a =>
    subst he
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨_, m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    refine ⟨hmf, fun hov => hnod (overdue_after_collect hov),
      owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
  | nsUnsendable t' a act =>
    subst he
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    refine ⟨hmf, fun hov => hnod (overdue_after_nsUnsendable hov), ?_, hnoexp⟩
    intro x act' hmem
    exact hcomp x act' (List.mem_of_mem_erase hmem)
  | collectRouter t' a =>
    subst he
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hmf := hm_false_of hm
    refine ⟨hmf, fun hov => hnod (_root_.Link.Calls.overdue_of_routers_sub c q₁.nd t'
      (fun x => if x = a then none else q₁.nd.routers x) (q₁.nd.dest.dropRouter a)
      (fun x dd h => by split at h <;> first | exact h | cases h) hov), hcomp, hnoexp⟩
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
          · simp [hxa] at hlt; exact hnod ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hm, hlt⟩))⟩
        · simp only [List.mem_map, List.mem_filter] at hm
          obtain ⟨act', ⟨hact', -⟩, hpair⟩ := hm
          have hxa : x = a := (Prod.mk.inj hpair).1.symm
          subst hxa; simp [hnone] at hlt; omega
      · have hle := hnoexp s hs ha
        have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
        omega
    · intro x act hmem
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Nd.Host.nudStep, List.mem_append] at hmem ⊢
      rcases hmem with h1 | h2
      · exact owedNsReachCompat_setEntry hcomp x act h1
      · simp only [List.mem_map, List.mem_filter, List.mem_singleton] at h2
        obtain ⟨_, ⟨rfl, -⟩, hpair⟩ := h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        simp [_root_.Link.Calls.NdState.setEntry]
  | nd b f t' ip icmp out dis =>
    subst he
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    have hrest := hstep.outcome
    have hmf := hm_false_of hm
    cases out with
    | routerRedirect => cases hrest
    | discard =>
      obtain ⟨-, rfl⟩ := hrest
      exact ⟨hmf, hnod, hcomp, hnoexp⟩
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      cases body with
      | rs =>
        rw [hacc]
        exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
      | ns target =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        cases htest : q₁.nd.test target with
        | some d =>
          rw [htest] at hacc
          dsimp only at hacc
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
              have hle := hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
              have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
              omega
          | unique | duplicate =>
            rw [hvr] at hacc
            have hst_nod : ¬ (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).Overdue c t' := by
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
                have hle := hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
                have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
                omega
            have hst_noexp : ∀ sol ∈ (q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).owedNa,
                ((q₁.nd.setTest target (_root_.Link.Nd.Host.dadOnNs c.loopback ip.src d).1).own.any fun o => o.address == sol.target && o.anycast) = true →
                t' ≤ sol.received + 1000 := fun s hs ha => hnoexp s hs (own_any_anycast_of_setTest _ _ _ _ ha)
            obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hst_nod hst_noexp
            have hmd_n' : n'.missedDeadline = false := by
              obtain ⟨_, _, _, rfl⟩ := hacc; exact hnm
            have hcomp' : OwedNsReachCompat n' := by
              obtain ⟨_, _, _, rfl⟩ := hacc
              intro x act hm
              split at hm
              · cases hm
              · rename_i hndis; simp only [hndis, ↓reduceIte]; exact hcomp x act hm
            refine ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
        | none =>
          rw [htest] at hacc
          by_cases hass : q₁.nd.assigned target = true
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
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
            have hnod_se := overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstab
            have hnoexp' : ∀ sol ∈ q₁.nd.owedNa ++ [⟨t', ip, icmp, target⟩],
                (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true → t' ≤ sol.received + 1000 := by
              intro sol hsol ha
              rcases List.mem_append.mp hsol with h1 | h2
              · exact hnoexp sol h1 ha
              · simp only [List.mem_singleton] at h2; subst h2; dsimp only; omega
            refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_,
              owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp'⟩
            intro hov
            rcases _root_.Link.Calls.or5_last hov.2 with h5 | h1 | h2 | h3 | ⟨s, hs, ha, -, hgt⟩
            · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
            · exact hnod_se ⟨hov.1, Or.inl h1⟩
            · exact hnod_se ⟨hov.1, Or.inr (Or.inl h2)⟩
            · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inl h3))⟩
            · have hle := hnoexp' s hs ha
              have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl
              omega
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
      | na router solicited overrides target =>
        simp only [_root_.Link.Calls.Accepts] at hacc
        cases htest : q₁.nd.test target with
        | some d =>
          rw [htest] at hacc
          obtain ⟨hnod', hnoexp'⟩ := overdue_of_ends_step hacc hnod hnoexp
          have hmd_n' : n'.missedDeadline = false := by obtain ⟨_, _, _, rfl⟩ := hacc; exact hnm
          have hcomp' : OwedNsReachCompat n' := by
            obtain ⟨_, _, _, rfl⟩ := hacc
            intro x act hm
            split at hm
            · cases hm
            · rename_i hndis; simp only [hndis, ↓reduceIte]; exact hcomp x act hm
          exact ⟨by simp [hmd_n', hmf], hnod', hcomp', hnoexp'⟩
        | none =>
          rw [htest] at hacc
          by_cases hass : q₁.nd.assigned target = true
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
            exact ⟨by simp [hnm, hmf], hnod, hcomp, hnoexp⟩
          · simp only [hass, ↓reduceIte] at hacc; subst hacc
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
            have hnod_se' : ¬ n_se.Overdue c t' := hnod_se
            have hcomp_se : OwedNsReachCompat n_se :=
              owedNsReachCompat_setEntry (t := t')
                (conf := solicited && (_root_.Link.Nd.Host.naUpdate router solicited overrides
                  (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).1.any (·.reach == .reachable)) hcomp
            have hmd_se : n_se.missedDeadline = false := hnm
            have hnoexp_se : ∀ sol ∈ n_se.owedNa, (n_se.own.any fun o => o.address == sol.target && o.anycast) = true → t' ≤ sol.received + 1000 := hnoexp
            change ((n_se.act target (_root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (q₁.nd.cache target)).2).missedDeadline || m) = false ∧ _
            refine ⟨by simp [_root_.Link.Calls.NdState.act, hmd_se, hmf], ?_, ?_, ?_⟩
            · intro hov; apply hnod_se'
              exact overdue_of_act_quiet (n := n_se) (a := target) (cap := none) hact_filt hno_unreach_mem hov
            · simpa [OwedNsReachCompat, _root_.Link.Calls.NdState.act, hact_filt, n_se] using hcomp_se
            · simpa [_root_.Link.Calls.NdState.act, hno_unreach_mem, n_se] using hnoexp_se
      | ra hop _ _ lifetime reachable retrans =>
        obtain ⟨sample, vars', -, hvars', rfl⟩ := hacc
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
        have hnod_se := overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstab
        refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_,
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
        intro hov
        have hrouter : ∀ ra rd, (if ra = ip.src then _root_.Link.Nd.Host.routerUpdate t' lifetime (q₁.nd.routers ip.src) else q₁.nd.routers ra) = some rd →
            rd + c.timerSlack < t' → False := by
          intro ra rd hra hrlt
          split at hra
          · revert hra; unfold _root_.Link.Nd.Host.routerUpdate
            cases q₁.nd.routers ip.src <;> dsimp only <;> split <;> intro hra <;> cases hra <;> omega
          · exact hnod_se ⟨hov.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨ra, rd, hra, hrlt⟩)))⟩
        by_cases hrt_eq : vars'.retransTimer = q₁.nd.vars.retransTimer
        · apply hnod_se
          refine ⟨hov.1, ?_⟩
          rcases _root_.Link.Calls.or5_last hov.2 with ⟨ra, rd, hra, hrlt⟩ | ⟨x, d, htx, hdt⟩ | ⟨x, en, hcx, hor⟩ | ⟨x, act, hm, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
          · exact (hrouter ra rd hra hrlt).elim
          · left; refine ⟨x, d, htx, ?_⟩; simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hrt_eq] using hdt
          · right; left; refine ⟨x, en, hcx, ?_⟩; simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hrt_eq] using hor
          · right; right; left; refine ⟨x, act, hm, ?_⟩; simpa [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hrt_eq] using hlt
          · exfalso; have hle := hnoexp s hs ha; have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl; omega
        · rcases _root_.Link.Calls.or5_last hov.2 with ⟨ra, rd, hra, hrlt⟩ | ⟨_, _, _, ⟨_, hlt⟩ | ⟨_, hlt⟩⟩ | ⟨x, en, hcx, ⟨hd, hlt⟩ | ⟨_, _, _, hlt⟩⟩ | ⟨_, _, _, hlt⟩ | ⟨s, hs, ha, -, hgt⟩
          · exact (hrouter ra rd hra hrlt).elim
          · simp [hrt_eq] at hlt; omega
          · simp [hrt_eq] at hlt; omega
          · exact hnod_se ⟨hov.1, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨hd, hlt⟩⟩)⟩
          · simp [hrt_eq] at hlt; omega
          · simp [hrt_eq] at hlt; omega
          · have hle := hnoexp s hs ha; have : _root_.Link.Nd.Host.maxAnycastDelayTime = 1000 := rfl; omega
      | redirect target destination =>
        subst hacc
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
        have hnod_se := overdue_after_setEntry_stable (conf := false) hnod hcomp hnoexp hstab
        refine ⟨by simp [hnm, hmf, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_,
          owedNsReachCompat_setEntry (t := t') (conf := false) hcomp, hnoexp⟩
        intro hov; exact hnod_se hov
  | _ => cases he

theorem runs_recv_clean_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hclean : ∀ e ∈ es, IsRecvCleanEv t e)
    (hnm : q₁.nd.missedDeadline = false) (hnod : ¬ q₁.nd.Overdue c t)
    (hcomp : OwedNsReachCompat q₁.nd)
    (hnoexp : ∀ sol ∈ q₁.nd.owedNa, (q₁.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) :
    q₂.nd.missedDeadline = false ∧ ¬ q₂.nd.Overdue c t ∧
    OwedNsReachCompat q₂.nd ∧
    (∀ sol ∈ q₂.nd.owedNa, (q₂.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      t ≤ sol.received + 1000) := by
  induction hrun with
  | nil h => subst h; exact ⟨hnm, hnod, hcomp, hnoexp⟩
  | snoc _ hstep ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun e he => hclean e (List.mem_append_left _ he))
    exact step_recv_clean_preserves hstep (hclean _ (List.mem_append_right _ (List.mem_singleton_self _))) h1 h2 h3 h4

theorem no_expired_of_clean_noExpiredAnycast {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hnoexp : NoExpiredAnycast s)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c s.now.val) :
    ∀ sol ∈ q.nd.owedNa, (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true →
      s.now.val ≤ sol.received + 1000 := by
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdnil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x xs =>
      exfalso
      have hxm : x ∈ dropped := by rw [hd]; exact List.mem_cons_self
      rcases hdrop x hxm with hmd | ⟨ha, hres, hgt⟩
      · rw [hnm] at hmd; cases hmd
      · apply hnod
        refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, ha, hres, hgt⟩)))⟩
        exact hperm.symm.subset (List.mem_append_left live hxm)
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
  have hlt := hnoexp out hout_mem t0 ht0
  omega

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

/-! ## Section 3: `owe_nd_spec`, `advertised_spec`, and `redirected_spec` -/

/-- `discovery.Link.owe_nd` queues an NA `out` matching `sol` when `s.owed_len < 8`. -/
theorem owe_nd_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited)
    (hlen : s.owed_len.val < 8)
    (hrel : NdNaRel c q s.address out sol) :
    ∃ s', discovery.Link.owe_nd Mem s out = ok (true, s') ∧
      s' = { s with owed := s'.owed, owed_len := s'.owed_len } ∧
      StateInv c s' { q with nd := { q.nd with owedNa := q.nd.owedNa ++ [sol] } } := by
  unfold discovery.Link.owe_nd
  have hwr := deps.owe_nd_na_writable inv out sol hrel
  rw [hwr, Std.bind_ok]
  simp only [↓reduceIte]
  obtain ⟨s', owe_post⟩ :=
    LinkLayerArp.owe_spec s (Owed.Nd out) inv.owed_start_lt hlen
  have howe := owe_post.run
  have hst' := owe_post.owed_start_eq
  have hlen' := owe_post.len_inc
  have hs'_eq := owe_post.frame
  have hring' := owe_post.ring
  refine ⟨s', howe, hs'_eq, ?_⟩
  have hf_fields : LinkLayerNdCore.LinkFieldsKept s s' ∧
      s'.nd = s.nd ∧ s'.owed_start = s.owed_start ∧ s'.due = s.due := by
    rw [hs'_eq]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  obtain ⟨hf, hf_nd, hf_owed_start, hf_due⟩ := hf_fields
  refine
    { medium := hf.medium.trans inv.medium
      bareIp_false := inv.bareIp_false
      maxAddrs4_eq := inv.maxAddrs4_eq
      maxAddrs6_eq := inv.maxAddrs6_eq
      maxOwedUp_eq := inv.maxOwedUp_eq
      maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
      supportsLifetimes_eq := inv.supportsLifetimes_eq
      station_hrd := inv.station_hrd
      station_hw := by rw [hf.address]; exact inv.station_hw
      station_mac := by rw [hf.address]; exact inv.station_mac
      station_active := inv.station_active
      station_promisc := inv.station_promisc
      station_timeout := by rw [hf.keep_ms]; exact inv.station_timeout
      keep_ms_eq := hf.keep_ms.trans inv.keep_ms_eq
      transmits_eq := by rw [hf_nd]; exact inv.transmits_eq
      dad_one := by rw [hf_nd]; exact inv.dad_one
      loopback_c := inv.loopback_c
      loopback_s := by rw [hf_nd]; exact inv.loopback_s
      timerSlack_eq := inv.timerSlack_eq
      clock_eq := by rw [hf.now]; exact inv.clock_eq
      addrs4_len := by rw [hf.addresses_len]; exact inv.addrs4_len
      addrs4_nodup := by rw [hf.addresses, hf.addresses_len]; exact inv.addrs4_nodup
      addrs4_eq := by rw [hf.addresses, hf.addresses_len]; exact inv.addrs4_eq
      nb_nodup := by rw [hf.neighbours]; exact inv.nb_nodup
      nb_resolved_in_table := by
        rw [hf.neighbours, hf.keep_ms, hf.now]; exact inv.nb_resolved_in_table
      table_in_nb := by
        rw [hf.neighbours, hf.keep_ms, hf.now, hf.unheld_since]
        exact inv.table_in_nb
      table_pro := by rw [hf.now]; exact inv.table_pro
      table_nodup := inv.table_nodup
      asked_bound := by rw [hf.neighbours, hf.now]; exact inv.asked_bound
      asked_spacing := inv.asked_spacing
      nb_asked_le := by rw [hf.neighbours, hf.now]; exact inv.nb_asked_le
      unheld_le := by rw [hf.now, hf.unheld_since]; exact inv.unheld_le
      arp_due_bound := by
        rw [hf.addresses_len, hf.neighbours, hf.keep_ms, hf.unheld_since,
          hf.arp_due]; exact inv.arp_due_bound
      nb_want_unicast := by rw [hf.neighbours]; exact inv.nb_want_unicast
      station_broadcasts := by rw [hs'_eq]; exact inv.station_broadcasts
      nb_arp_unresolved_wanted := by rw [hs'_eq]; exact inv.nb_arp_unresolved_wanted
      nb_arp_attempts := by rw [hs'_eq]; exact inv.nb_arp_attempts
      nb_arp_waiting := by rw [hs'_eq]; exact inv.nb_arp_waiting
      nb_arp_cooldown := by rw [hs'_eq]; exact inv.nb_arp_cooldown
      owed_start_lt := by rw [hst']; exact inv.owed_start_lt
      owed_len_le := by omega
      owed_arp_rel := by
        rw [hf.address, hring']
        have : owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [Owed.Nd out]) =
            owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
          simp [owedArps]
        rw [this]; exact inv.owed_arp_rel
      owed_nd_rel := by
        obtain ⟨dr, lv, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
        refine ⟨dr, lv ++ [sol], ?_, ?_, ?_⟩
        · rw [← List.append_assoc]
          exact hperm.append_right [sol]
        · rw [hf.now]; exact hdrop
        · rw [hf.address, hring']
          have : owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ++ [Owed.Nd out]) =
              owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ++ [out] := by
            simp [owedNds]
          rw [this]
          have happ2 : ∀ {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β},
              List.Forall₂ R l1 r1 → List.Forall₂ R l2 r2 → List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
            intro α β R l1 l2 r1 r2 h1 h2
            induction h1 with
            | nil => exact h2
            | cons hx _ ih => exact .cons hx ih
          exact happ2 (hlive.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h)
            (.cons (by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using hrel) .nil)
      owed_up_start_lt := by rw [hf.owed_up_start]; exact inv.owed_up_start_lt
      owed_up_len_le := by rw [hf.owed_up_len]; exact inv.owed_up_len_le
      owed_up_eq := by
        rw [hf.owed_up, hf.owed_up_start, hf.owed_up_len]; exact inv.owed_up_eq
      ipv6_enabled := inv.ipv6_enabled
      own_len_le := by rw [hf_nd]; exact inv.own_len_le
      own_nonzero := by rw [hf_nd]; exact inv.own_nonzero
      own_nodup := by rw [hf_nd]; exact inv.own_nodup
      own_eq := by rw [hf_nd]; exact inv.own_eq
      dups_mem := by rw [hf_nd]; exact inv.dups_mem
      dups_false := inv.dups_false
      own_dad_inv := by rw [hf_nd, hf.now]; exact inv.own_dad_inv
      own_refused_inv := by (try rw [hf_nd]); (try rw [hf.now]); exact inv.own_refused_inv
      active_count_lt := by rw [hf_nd]; exact inv.active_count_lt
      cache_nodup := by rw [hf_nd]; exact inv.cache_nodup
      cache_nonmcast := by rw [hf_nd]; exact inv.cache_nonmcast
      cache_failed := by rw [hf_nd]; exact inv.cache_failed
      nd_cooldown := by rw [hf_nd, hf.now]; exact inv.nd_cooldown
      cache_eq := by rw [hf_nd]; exact inv.cache_eq
      cache_fields := by rw [hf_nd, hf.now]; exact inv.cache_fields
      owedNs_perm := by rw [hf_nd]; exact inv.owedNs_perm
      nsTimes_bound := by rw [hf_nd]; exact inv.nsTimes_bound
      ns_unheld_le := by rw [hf_nd, hf.now]; exact inv.ns_unheld_le
      cache_spaced_le_since := by rw [hf_nd]; exact inv.cache_spaced_le_since
      retransChangedAt_le := by rw [hf.now]; exact inv.retransChangedAt_le
      routers_nodup := by rw [hf_nd]; exact inv.routers_nodup
      routers_eq := by rw [hf_nd]; exact inv.routers_eq
      routers_fields := by rw [hf_nd, hf.now]; exact inv.routers_fields
      dests_nodup := by rw [hf_nd]; exact inv.dests_nodup
      dests_nonmcast := by rw [hf_nd]; exact inv.dests_nonmcast
      dest_next_lt := by rw [hf_nd]; exact inv.dest_next_lt
      dests_eq := by rw [hf_nd]; exact inv.dests_eq
      vars_eq := by rw [hf_nd]; exact inv.vars_eq
      mtu_bounds := by rw [hf_nd]; exact inv.mtu_bounds
      retrans_bounds := by rw [hf_nd]; exact inv.retrans_bounds
      reachable_bounds := by rw [hf_nd]; exact inv.reachable_bounds
      enabled_eq := by rw [hf_nd]; exact inv.enabled_eq
      enabled_inv := by rw [hf_nd, hf.now]; exact inv.enabled_inv
      rs_len := by rw [hf_nd, hf.now]; exact inv.rs_len
      rs_last := by rw [hf_nd, hf.now]; exact inv.rs_last
      rs_solicit_at := by rw [hf_nd]; exact inv.rs_solicit_at
      due_bound := by unfold dueBound; rw [hf_nd, hf_due]; exact inv.due_bound }

private theorem naUpdate_reach_nonact (router solicited overrides : Bool)
    (tlla : Option _root_.Link.Eth.Mac) (en0 en : _root_.Link.Nd.Host.Entry)
    (hrs : en0.reach = .reachable ∨ en0.reach = .stale)
    (h : (_root_.Link.Nd.Host.naUpdate router solicited overrides tlla (some en0)).1 = some en) :
    en.reach = .reachable ∨ en.reach = .stale := by
  unfold _root_.Link.Nd.Host.naUpdate at h
  cases tlla with
  | none =>
    rcases hrs with hr0 | hr0 <;> cases solicited <;>
      simp only [hr0, Option.isSome_none, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at h <;>
      (rw [← h]; simp [hr0])
  | some m =>
    cases hne : (some m != en0.linkAddr) <;> cases overrides <;> cases solicited <;>
      rcases hrs with hr0 | hr0 <;>
      simp only [hr0, hne, Option.isSome_some, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, reduceCtorEq, Option.some.injEq] at h <;>
      (rw [← h]; simp [hr0])

private theorem setEntry_act_missed (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (conf : Bool)
    (acts : List _root_.Link.Nd.Host.Action) (m : Bool) (hm : n.missedDeadline = true → m = true) :
    { ((n.setObservedEntry t a e conf).act a acts) with
      missedDeadline := ((n.setObservedEntry t a e conf).act a acts).missedDeadline || m } =
    (({ n with missedDeadline := m } : _root_.Link.Calls.NdState).setObservedEntry t a e conf).act a acts := by
  have hm_or : (n.missedDeadline || m) = m := by cases h : n.missedDeadline <;> simp [hm, h]
  simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm_or]

private theorem na_update_after_lb {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option _root_.Link.Eth.Mac) (after : Option nd.Entry) (acts : nd.Actions)
    (hna_eq : (after.map readEntry, readActions acts) =
      _root_.Link.Nd.Host.naUpdate router solicited overrides tlla (q.nd.cache (ip6Of target))) :
    ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → target ≠ 1#u128 := by
  intro en ha hact h1; subst h1
  have hbefore_nonact : ∀ en0, q.nd.cache (ip6Of 1#u128) = some en0 →
      en0.reach = .reachable ∨ en0.reach = .stale := by
    intro en0 hc1
    rw [inv.cache_eq] at hc1
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 1#u128)) with
    | none => rw [hf] at hc1; cases hc1
    | some nb =>
      rw [hf] at hc1; simp only [Option.bind_some] at hc1
      split at hc1
      · cases hc1
      simp only [Option.some.injEq] at hc1
      have hmem := List.mem_of_find?_eq_some hf
      have hpred := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hnb1 : nb.address = 1#u128 := ip6Of_inj hpred.2
      have hcf := inv.cache_fields nb hmem hpred.1
      have hna_lb := hcf.2.2.2.2.2.2.2.1
      rw [← hc1]
      cases hr : nb.entry.reach with
      | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
      | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
      | Incomplete => exact absurd hnb1 (hna_lb (Or.inl hr))
      | Delay => exact absurd hnb1 (hna_lb (Or.inr (Or.inl hr)))
      | Probe => exact absurd hnb1 (hna_lb (Or.inr (Or.inr hr)))
  have hna_r := congrArg Prod.fst hna_eq
  rw [ha] at hna_r
  cases hc1 : q.nd.cache (ip6Of 1#u128) with
  | none =>
    rw [hc1] at hna_r; simp only [_root_.Link.Nd.Host.naUpdate, Option.map_some] at hna_r; cases hna_r
  | some en0 =>
    have hrs := hbefore_nonact en0 hc1
    rw [hc1] at hna_r
    have hre_not : (readEntry en).reach = .reachable ∨ (readEntry en).reach = .stale :=
      naUpdate_reach_nonact router solicited overrides tlla en0 (readEntry en) hrs hna_r.symm
    simp only [readEntry, readReach] at hre_not
    rcases hact with h | h | h <;> rw [h] at hre_not <;> simp at hre_not

private theorem setEntry_act_ipv6Disabled (n : _root_.Link.Calls.NdState) (t : Nat)
    (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry) (conf : Bool)
    (acts : List _root_.Link.Nd.Host.Action) :
    ((n.setObservedEntry t a e conf).act a acts).ipv6Disabled = n.ipv6Disabled := by
  simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]

private theorem accepts_na_cache {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes}
    {router solicited overrides : Bool}
    {target : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'}
    {e : Option _root_.Link.Nd.Host.Entry} {acts : List _root_.Link.Nd.Host.Action}
    (htest : n.test target = none) (hass : n.assigned target = false)
    (hna : (e, acts) = _root_.Link.Nd.Host.naUpdate router solicited overrides (_root_.Link.Calls.tlla os) (n.cache target)) :
    _root_.Link.Calls.Accepts c n t ip icmp (.na router solicited overrides target) os
      ((n.setObservedEntry t target e (solicited && e.any (·.reach == .reachable))).act target acts) := by
  simp only [_root_.Link.Calls.Accepts, htest, hass, Bool.false_eq_true, ↓reduceIte]
  rw [← hna]

/-- What `advertised_cache_branch` gives about `s'`, `es`, `q'`. -/
structure AdvertisedCacheBranchPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (router : Bool) (solicited : Bool) (overrides : Bool) (target : U128) (tlla : Option (Std.Array U8 6#usize)) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : (do
      let before ← nd.Nd.entry Mem s.nd target
      let (after1, actions) ← nd.na_update router solicited overrides tlla before
      let confirmed ← if solicited then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No
      discovery.Link.apply6 Mem s s.now target after1 actions confirmed) = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

theorem advertised_cache_branch {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (router solicited overrides : Bool) (target : U128)
    (tlla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp
      (.accept (.na router solicited overrides (ip6Of target)) os))
    (htlla : tlla.map macOf = _root_.Link.Calls.tlla os)
    (htest_none : q.nd.test (ip6Of target) = none)
    (hass_false : q.nd.assigned (ip6Of target) = false) :
    ∃ s' es q', AdvertisedCacheBranchPost c s q b router solicited overrides target tlla s' es q' := by
  have htar_nm : target.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff target).mp (receives_accept_na hrec)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm_mono : q.nd.missedDeadline = true → m = true := fun h => hm.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd target
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of target) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of target))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, acts, na_update_ok_post⟩ :=
    na_update_ok router solicited overrides tlla before
  have hna_ok := na_update_ok_post.run
  have hna_eq := na_update_ok_post.read_eq
  have hno_sol := na_update_ok_post.no_solicit
  have hno_unreach := na_update_ok_post.no_unreach
  rw [hbefore_map, htlla] at hna_eq
  have hafter_nz : after.isSome → target ≠ 0#u128 ∧ target.val / 2 ^ 120 ≠ 0xff := by
    intro hsome
    refine ⟨?_, htar_nm⟩
    intro h0; subst h0
    have hnone : q.nd.cache (ip6Of 0#u128) = none := by
      rw [inv.cache_eq]
      have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
        rw [List.find?_eq_none]
        intro nb _ h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        exact h.1 (ip6Of_inj h.2)
      rw [hf]; rfl
    rw [hnone] at hna_eq
    have h1 := congrArg Prod.fst hna_eq
    simp only [_root_.Link.Nd.Host.naUpdate] at h1
    cases h : after <;> simp [h] at hsome h1
  have hafter_lb := na_update_after_lb inv router solicited overrides target (_root_.Link.Calls.tlla os) after acts hna_eq
  have hafter_existing : ∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = target ∧ nb.failed = false ∧ nb.entry.reach = en.reach := by
    apply active_existing_of_find
    intro en ha
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    have h1 := congrArg Prod.fst hna_eq
    rw [ha, Option.map_some] at h1
    rcases naUpdate_reach_stable router solicited overrides (_root_.Link.Calls.tlla os) (q.nd.cache (ip6Of target)) (readEntry en) h1.symm with
      hst | hrch | ⟨en0', hca0, hr0⟩
    · exact Or.inl (hreach_inj en.reach .Stale hst)
    · exact Or.inr (Or.inl (hreach_inj en.reach .Reachable hrch))
    · rw [← hbefore_map, Option.map_eq_some_iff] at hca0
      obtain ⟨en0, hb0, rfl⟩ := hca0
      exact Or.inr (Or.inr ⟨en0, by rw [← hbefore_eq, hb0], hreach_inj en0.reach en.reach hr0⟩)
  let conf : discovery.Confirmed := if solicited then .Yes else .No
  let q_m : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
  have inv_m : StateInv c s q_m := inv.with_missedDeadline m hm_mono
  obtain ⟨s', es2, q', happ_ok, hs'_eq, _, hrun2, hkind2, inv'⟩ :=
    deps.apply6_spec inv_m (fun h => hm.mpr (Or.inr h)) target after acts conf hafter_nz hafter_lb
      hno_unreach hno_sol hafter_existing (fun en ha hnorow => by
        exfalso
        have hnone : q.nd.cache (ip6Of target) = none := by
          rw [inv.cache_eq]
          have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of target)) = none := by
            rw [List.find?_eq_none]
            intro nb hnb h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
            exact hnorow nb hnb (ip6Of_inj h.2)
          rw [hf]; rfl
        have h1 := congrArg Prod.fst hna_eq
        rw [hnone] at h1
        simp only [_root_.Link.Nd.Host.naUpdate] at h1
        rw [ha] at h1; simp at h1)
  let confBool : Bool := (match conf with | .Yes => true | .No => false) &&
    after.any (fun e => match e.reach with | .Reachable => true | _ => false)
  have hconf_eq : confBool = (solicited && (after.map readEntry).any (·.reach == .reachable)) := by
    have hany : after.any (fun e => match e.reach with | .Reachable => true | _ => false) =
        (after.map readEntry).any (·.reach == .reachable) := by
      cases after with
      | none => rfl
      | some en => cases hr : en.reach <;> simp [readEntry, readReach, hr]
    cases solicited <;> simp [confBool, conf, hany]
  let n_nd : _root_.Link.Calls.NdState :=
    (q.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry)
      (solicited && (after.map readEntry).any (·.reach == .reachable))).act
      (ip6Of target) (readActions acts)
  let q_app : _root_.Link.Calls.State :=
    { q_m with nd :=
        ((q_m.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry) confBool).act
          (ip6Of target) (readActions acts)) }
  have hnd_eq_qapp :
      { q.at s.now.val with nd := { n_nd with missedDeadline := n_nd.missedDeadline || m } } = q_app := by
    rw [hqat]
    dsimp only [q_app, q_m]
    rw [hconf_eq]
    exact congrArg (fun x => { q with nd := x })
      (setEntry_act_missed q.nd s.now.val (ip6Of target) (after.map readEntry)
        (solicited && (after.map readEntry).any (·.reach == .reachable)) (readActions acts) m hm_mono)
  have hacc_nd : _root_.Link.Calls.Accepts c q.nd s.now.val ip icmp
      (.na router solicited overrides (ip6Of target)) os n_nd :=
    accepts_na_cache htest_none hass_false hna_eq
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.na router solicited overrides (ip6Of target)) os) false) q_app := by
    refine LinkStep.nd_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm, outcome := ⟨n_nd, hacc_nd, ?_, ?_⟩ }⟩
    · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
    · rw [Bool.or_false]
      exact setEntry_act_ipv6Disabled q.nd s.now.val (ip6Of target) (after.map readEntry)
        (solicited && (after.map readEntry).any (·.reach == .reachable)) (readActions acts)
    · simp only [_root_.Link.Calls.NdState.tentative, htest_none, Option.isSome_none,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hnd_eq_qapp.symm
  have hsil2 : ∀ e ∈ es2, SilentAt c s.now.val e := by
    intro e he
    rcases hkind2 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact nd_step_silent_of_collect
    · exact nd_step_silent_of_nsUnsendable
  let ev_nd := _root_.Link.Calls.Ev.nd b f s.now.val ip icmp
    (.accept (.na router solicited overrides (ip6Of target)) os) false
  have hconf_ok : (if solicited then ok discovery.Confirmed.Yes else ok discovery.Confirmed.No) = ok conf := by
    cases solicited <;> rfl
  have hrun2' : Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es2 q' := by
    have hruns_eq : ∀ {s1 s2 : _root_.Link.Calls.State}, s1 = s2 →
        Machines.Rfc.Runs (fun x => x = s1) (_root_.Link.Calls.Step c) es2 q' →
        Machines.Rfc.Runs (fun x => x = s2) (_root_.Link.Calls.Step c) es2 q' :=
      fun heq h => heq ▸ h
    refine hruns_eq ?_ hrun2
    dsimp only [q_app, confBool]
    refine congrArg (fun x => { q_m with nd := x }) ?_
    refine congrArg (fun (y : _root_.Link.Calls.NdState) => y.act (ip6Of target) (readActions acts)) ?_
    refine congrArg (fun b => q_m.nd.setObservedEntry s.now.val (ip6Of target) (after.map readEntry) b) ?_
    dsimp only [conf]
    cases solicited <;> (cases after with | none => rfl | some e => cases e.reach <;> rfl)
  refine ⟨s', [ev_nd] ++ es2, q', { run := ?_,
                                    runs := runs_append (runs_single hstep_nd) hrun2',
                                    below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil2]; rfl,
                                    above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil2]; rfl,
                                    up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil2]; rfl,
                                    down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil2]; rfl,
                                    time_ok := ?_,
                                    clean := ?_,
                                    preserved := by rw [hs'_eq]; exact rsFieldsPreserved_refl s,
                                    inv := inv' }⟩
  · rw [hbefore_ok, Std.bind_ok, hna_ok, bind_ok_pair, hconf_ok, Std.bind_ok]
    exact happ_ok
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
    · exact (hsil2 e h2).time_eq
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases hkind2 e h2 with ⟨a, rfl⟩ | ⟨act, rfl⟩ <;> rfl

end LinkLayerNdRecv
