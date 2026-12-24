import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt.Base

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

local instance : DecidableEq nd.Solicit := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

local instance : DecidableEq nd.Routers := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

local instance : DecidableEq nd.Queued := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

local instance : DecidableEq nd.Reach := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- Any single `Link.Calls.Step` with empty `above`, `up`, `down`, timestamp `none` or `some t`,
and not `.nd` preserves `missedDeadline = false ∧ ¬ Overdue c t ∧ OwedNsMatched`. -/
theorem step_no_nd_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hab : (_root_.Link.Calls.rfc c).above e = [])
    (hup : (_root_.Link.Calls.rfc c).up e = [])
    (hdn : (_root_.Link.Calls.rfc c).down e = [])
    (htm : (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hnot_nd : ∀ b f t' ip icmp out d declined router, e ≠ .nd b f t' ip icmp out d declined router)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hmatch : OwedNsMatched q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧ OwedNsMatched q'.nd := by
  have htime_eq : ∀ t', (_root_.Link.Calls.rfc c).time e = some t' → t' = t := fun t' ht' => by
    rcases htm with h | h <;> rw [h] at ht'
    · cases ht'
    · exact Option.some.inj ht'.symm
  cases e with
  | station se =>
    replace hstep := LinkStep.station_iff.mp hstep
    obtain ⟨arp', m, hstep⟩ := hstep
    have hmiss := hstep.missed
    obtain rfl := hstep.next
    cases se with
    | arp _ _ t' _ _ | flush t' _ _ =>
      have ht' : t' = t := htime_eq t' rfl; subst t'
      have hm_f := missedAt_false hmiss hnm hnod
      exact ⟨hm_f, hnod, hmatch⟩
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | forget _ _ =>
      subst hmiss; exact ⟨hnm, hnod, hmatch⟩
    | request _ _ _ _ _ | reply _ _ | send _ _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hdn
    | taken => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hab
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep; obtain rfl := hstep.next; exact ⟨hnm, hnod, hmatch⟩
  | tick t' =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, m, hm, rfl⟩ := hstep
    exact ⟨missedAt_false hm hnm hnod, hnod, hmatch⟩
  | deferred t' =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, m, hm, src, -, rfl⟩ := hstep
    exact ⟨missedAt_false hm hnm hnod, fun h => hnod ((overdue_withDeferral c q.nd _ src m).mp h), hmatch⟩
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep
    obtain rfl := hstep.next
    exact ⟨hnm, hnod, hmatch⟩
  | nd b f t' ip icmp out d declined router => exact absurd rfl (hnot_nd b f t' ip icmp out d declined router)
  | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ _ _ _ _ _ | rs _ _ _ _ _ _ | send6 _ _ _ _ _
  | deviceRefusedSend _ _ _ | deviceRefusedOwn _ _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hdn
  | address4 _ | request _ _ _ _ | confirm _ _ | queryReport _ _ | queryParameters _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hab
  | sendRefused _ _ _ | up _ _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | bareIpIn _ _ =>
    obtain ⟨-, rfl, -⟩ := hstep; exact ⟨hnm, hnod, hmatch⟩
  | dropUnresolvedNa t' sol =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hsplit := hstep.owed_split
    have hm := hstep.missed
    obtain rfl := hstep.next
    refine ⟨missedAt_false hm hnm hnod, fun ⟨hen, hc⟩ => hnod ⟨hen, ?_⟩, hmatch⟩
    rcases hc with h1 | h2 | h3 | ⟨s0, hs0, hany, hr, hlt⟩ | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, ?_, hany, hr, hlt⟩)))
      rw [hsplit]
      rcases List.mem_append.mp hs0 with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | expireUnresolvedAnycastNa t' sol =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep
    obtain ⟨pre, post, m, hstep⟩ := hstep
    have hsplit := hstep.owed_split
    have hm := hstep.missed
    obtain rfl := hstep.next
    refine ⟨missedAt_false hm hnm hnod, fun ⟨hen, hc⟩ => hnod ⟨hen, ?_⟩, hmatch⟩
    rcases hc with h1 | h2 | h3 | ⟨s0, hs0, hany, hr, hlt⟩ | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, ?_, hany, hr, hlt⟩)))
      rw [hsplit]
      rcases List.mem_append.mp hs0 with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | nsUnsendable t' target act =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain rfl := hstep.next
    refine ⟨missedAt_false hm hnm hnod, fun ⟨hen, hc⟩ => ?_,
      ⟨fun b act' hmb => hmatch.1 b act' (List.mem_of_mem_erase hmb), hmatch.2⟩⟩
    rcases hc with h1 | ⟨b, en, hcb, hcase⟩ | ⟨b, act', hmb, hlt⟩ | h4
    · exact hnod ⟨hen, Or.inl h1⟩
    · by_cases hbt : b = target
      · subst hbt; simp only [↓reduceIte] at hcase
        rcases hcase with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩ <;> omega
      · apply hnod; refine ⟨hen, Or.inr (Or.inl ⟨b, en, hcb, ?_⟩)⟩
        rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnM, hnU, hlt⟩
        · exact Or.inl ⟨hr, by simpa [hbt] using hlt⟩
        · refine Or.inr ⟨hr, fun h => hnM ?_, fun h => hnU ?_, by simpa [hbt] using hlt⟩
          · exact List.mem_erase_of_ne (fun e => hbt (Prod.mk.inj e).1) |>.mpr h
          · exact List.mem_erase_of_ne (fun e => hbt (Prod.mk.inj e).1) |>.mpr h
    · by_cases hbt : b = target
      · subst hbt; simp only [↓reduceIte] at hlt; omega
      · apply hnod
        exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨b, act', List.mem_of_mem_erase hmb, by simpa [hbt] using hlt⟩))⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr h4))⟩
  | dadEnd t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨d, n', m, hstep⟩ := hstep
    obtain ⟨own', reports, ⟨_, _, _, hown'⟩, rfl⟩ := hstep.ends
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hm_f := missedAt_false hm hnm hnod
    have hown'_pw : own'.Pairwise (fun x y => x.address ≠ y.address) := by
      rw [hown']
      have hmap_pw : ∀ (xs : List _root_.Link.Nd.Host.OwnAddress),
          xs.Pairwise (fun x y => x.address ≠ y.address) →
          (xs.map (fun o => if o.address = a then { o with status := .assigned false } else o)).Pairwise
            (fun x y => x.address ≠ y.address) := by
        intro xs hpw; induction hpw with
        | nil => exact .nil
        | @cons x rest hrel _ ih =>
          simp only [List.map_cons]
          refine .cons ?_ ih
          intro y hy; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          have hne := hrel z hz
          split_ifs <;> exact hne
      exact hmap_pw q.nd.own hmatch.2
    refine ⟨by simp [hnm, hm_f], ?_, ?_⟩
    · intro hov
      obtain ⟨hen, hc⟩ := hov
      dsimp only [_root_.Link.Calls.NdState.Overdue, _root_.Link.Calls.NdState.test] at hen hc
      generalize hdis_eq : (q.nd.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) = dis at hen hc
      subst hen
      have hen0 : q.nd.ipv6Disabled = false := (Bool.or_eq_false_iff.mp hdis_eq).1
      apply hnod; refine ⟨hen0, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hc
      rcases hc with ⟨b, d', htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩  | h5
      · left
        have hmap_none : ∀ xs : List _root_.Link.Nd.Host.OwnAddress,
            (xs.map (fun o => if o.address = a then { o with status := .assigned false } else o)).findSome?
              (fun o => if o.address = a then match o.status with | .tentative d0 => some d0 | .assigned _ => none else none) = none := by
          intro xs; induction xs with
          | nil => rfl
          | cons x rest ih =>
            simp only [List.map_cons, List.findSome?_cons]
            by_cases hxa : x.address = a
            · simp [hxa, ih]
            · simp [hxa, ih]
        have hmap_ne : ∀ (hba : b ≠ a) (xs : List _root_.Link.Nd.Host.OwnAddress),
            (xs.map (fun o => if o.address = a then { o with status := .assigned false } else o)).findSome?
              (fun o => if o.address = b then match o.status with | .tentative d0 => some d0 | .assigned _ => none else none) =
            xs.findSome?
              (fun o => if o.address = b then match o.status with | .tentative d0 => some d0 | .assigned _ => none else none) := by
          intro hba xs; induction xs with
          | nil => rfl
          | cons x rest ih =>
            simp only [List.map_cons, List.findSome?_cons]
            by_cases hxa : x.address = a
            · simp [hxa, hba.symm, ih]
            · simp only [hxa, ↓reduceIte]
              by_cases hxb : x.address = b
              · cases x.status <;> simp only [hxb, ↓reduceIte, ih]
              · simp only [hxb, ↓reduceIte, ih]
        dsimp only at hown'
        rw [hown'] at htb
        by_cases hba : b = a
        · subst hba
          obtain ⟨o, ho, hpo⟩ := List.exists_of_findSome?_eq_some htb
          obtain ⟨o0, -, rfl⟩ := List.mem_map.mp ho
          by_cases h0 : o0.address = b <;> simp [h0] at hpo
        · refine ⟨b, d', ?_, hcase⟩
          unfold _root_.Link.Calls.NdState.test
          have htb' : (q.nd.own.map (fun o => if o.address = a then { o with status := .assigned false } else o)).findSome?
              (fun o => if o.address = b then match o.status with | .tentative d0 => some d0 | .assigned _ => none else none) = some d' := by
            convert htb
          rw [hmap_ne hba q.nd.own] at htb'
          convert htb'
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol, ?_, hr, hlt⟩)))
        rw [hown', List.any_eq_true] at hany
        rw [List.any_eq_true]
        obtain ⟨_, hm', hp'⟩ := hany
        obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp hm'
        refine ⟨o0, ho0, ?_⟩
        split_ifs at hp' <;> exact hp'
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · refine ⟨?_, ?_⟩
      · intro b act hmem
        dsimp only at hmem ⊢
        generalize (q.nd.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) = dis at hmem ⊢
        cases dis with
        | true => simp at hmem
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢; exact hmatch.1 b act hmem
      · dsimp only
        generalize (q.nd.ipv6Disabled || reports.any fun | .duplicate _ d => d | _ => false) = dis
        cases dis with
        | true => simp only [↓reduceIte]; exact hown'_pw.filter _
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hown'_pw
  | nud t' a ev _ =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.nud_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hev_cases := hstep.kind
    have hm := hstep.missed
    obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    have hm_f := missedAt_false hm hnm hnod
    refine ⟨hm_f, ?_, ?_⟩
    · rw [overdue_with_nud_iff]
      unfold _root_.Link.Calls.NdState.applyNud
      by_cases hcap : ((_root_.Link.Nd.Host.nudStep (q.nd.cache a) ev).2.contains .addressUnreachable &&
          c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) = true
      · simp only [hcap, ↓reduceIte]; exact hnod
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        have hfl_inv : ∀ (n0 : _root_.Link.Calls.NdState),
            ¬ n0.Overdue c t →
            ¬ (if (_root_.Link.Nd.Host.nudStep (q.nd.cache a) ev).2.contains .addressUnreachable = true then
                { n0 with failedUntil := fun x => if x = a then some (min (2 ^ 64 - 2) (t + c.unreachableMs)) else n0.failedUntil x }
              else n0).Overdue c t := fun n0 h0 => by split_ifs <;> exact h0
        apply hfl_inv
        rcases hev_cases with hev_e | hev_e | ⟨hev_e, -, -⟩
        · subst hev_e
          have h0 := (nudStep_preserves_not_overdue (a := a) (ev := .reachableTimeout) hnod hmatch (Or.inl rfl) false (fun h => by cases h) false (by simp)).1
          change ¬ ({ (q.nd.setEntry t a _ false).act a _ with
            owedUp := ((q.nd.setEntry t a _ false).act a _ c.resolutionOwedUp).owedUp } : _root_.Link.Calls.NdState).Overdue c t
          rw [overdue_with_owedUp_iff]; exact h0
        · subst hev_e
          have h0 := (nudStep_preserves_not_overdue (a := a) (ev := .delayTimeout) hnod hmatch (Or.inr (Or.inl rfl)) false (fun h => by cases h) false (by simp)).1
          change ¬ ({ (q.nd.setEntry t a _ false).act a _ with
            owedUp := ((q.nd.setEntry t a _ false).act a _ c.resolutionOwedUp).owedUp } : _root_.Link.Calls.NdState).Overdue c t
          rw [overdue_with_owedUp_iff]; exact h0
        · subst hev_e
          let r := _root_.Link.Nd.Host.nudStep (q.nd.cache a) (.retransTimeout (q.nd.sent a))
          have h0 := (nudStep_preserves_not_overdue (a := a) (ev := .retransTimeout (q.nd.sent a)) hnod hmatch (Or.inr (Or.inr (Or.inl ⟨q.nd.sent a, rfl⟩))) false (fun h => by cases h) true (by simp)).1
          change ¬ ({ ({ (q.nd.setEntry t a r.1 false).act a r.2 with since := fun x => if x = a then t else ((q.nd.setEntry t a r.1 false).act a r.2).since x } : _root_.Link.Calls.NdState) with
            owedUp := ((q.nd.setEntry t a r.1 false).act a r.2 c.resolutionOwedUp).owedUp } : _root_.Link.Calls.NdState).Overdue c t
          rw [overdue_with_owedUp_iff]; exact h0
    · unfold _root_.Link.Calls.NdState.applyNud
      by_cases hcap : ((_root_.Link.Nd.Host.nudStep (q.nd.cache a) ev).2.contains .addressUnreachable &&
          c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) = true
      · simp only [hcap, ↓reduceIte]; exact hmatch
      · simp only [hcap, Bool.false_eq_true, ↓reduceIte]
        have hfl_m : ∀ (n0 : _root_.Link.Calls.NdState),
            OwedNsMatched n0 →
            OwedNsMatched (if (_root_.Link.Nd.Host.nudStep (q.nd.cache a) ev).2.contains .addressUnreachable = true then
                { n0 with failedUntil := fun x => if x = a then some (min (2 ^ 64 - 2) (t + c.unreachableMs)) else n0.failedUntil x }
              else n0) := fun n0 h0 => by split_ifs <;> exact h0
        apply hfl_m
        rcases hev_cases with rfl | rfl | ⟨rfl, -, -⟩
        · exact (nudStep_preserves_not_overdue hnod hmatch (Or.inl rfl) false (fun h => by cases h) false (by simp)).2
        · exact (nudStep_preserves_not_overdue hnod hmatch (Or.inr (Or.inl rfl)) false (fun h => by cases h) false (by simp)).2
        · exact (nudStep_preserves_not_overdue hnod hmatch (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) false (fun h => by cases h) true (by simp)).2
  | resolve t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.resolve_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hca_none := hstep.uncached
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hm_f := missedAt_false hm hnm hnod
    obtain ⟨hnod', hmatch'⟩ := nudStep_preserves_not_overdue (c := c) (n := q.nd) (t := t) (a := a)
      (ev := .send (q.nd.routers a).isSome) hnod hmatch (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))
      false (fun h => by cases h) false (by simp)
    refine ⟨hm_f, ?_, ?_⟩
    · rw [overdue_with_missed_iff]; simpa [← hca_none] using hnod'
    · have h1 : OwedNsMatched ((q.nd.setEntry t a (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).1 false).act a
        (_root_.Link.Nd.Host.nudStep none (.send (q.nd.routers a).isSome)).2) := by
        simpa [← hca_none] using hmatch'
      exact h1
  | collect t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.collect_iff.mp hstep
    obtain ⟨en, m, hstep⟩ := hstep
    have hca := hstep.cache_eq
    have hrc := hstep.collectable
    have hm := hstep.missed
    obtain rfl := hstep.next
    refine ⟨missedAt_false hm hnm hnod, fun ⟨hen, hc⟩ => hnod ⟨hen, ?_⟩, ?_⟩
    · rcases hc with h1 | ⟨b, en', hcb, hcase⟩ | ⟨b, act, hmb, hlt⟩ | ⟨sol, hsol, hany, hr, hlt⟩ | h5
      · exact Or.inl h1
      · by_cases hba : b = a
        · subst hba; simp [_root_.Link.Calls.NdState.setEntry] at hcb
        · refine Or.inr (Or.inl ⟨b, en', by simpa [_root_.Link.Calls.NdState.setEntry, hba] using hcb, ?_⟩)
          rcases hcase with ⟨hr', hlt'⟩ | ⟨hr', hnM, hnU, hlt'⟩
          · exact Or.inl ⟨hr', by simpa [_root_.Link.Calls.NdState.setEntry, hba] using hlt'⟩
          · exact Or.inr ⟨hr', fun h => hnM (by simpa [_root_.Link.Calls.NdState.setEntry, hba] using h),
              fun h => hnU (by simpa [_root_.Link.Calls.NdState.setEntry, hba] using h),
              by simpa [_root_.Link.Calls.NdState.setEntry, hba] using hlt'⟩
      · refine Or.inr (Or.inr (Or.inl ⟨b, act, ?_, ?_⟩))
        · have hm' : (b, act) ∈ q.nd.owedNs ∧ b ≠ a := by
            simpa [_root_.Link.Calls.NdState.setEntry] using hmb
          exact hm'.1
        · have hba : b ≠ a := by
            have hm' : (b, act) ∈ q.nd.owedNs ∧ b ≠ a := by simpa [_root_.Link.Calls.NdState.setEntry] using hmb
            exact hm'.2
          simpa [_root_.Link.Calls.NdState.setEntry, hba] using hlt
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol, hany, ?_, hlt⟩)))
        rcases hr with hu | hcr
        · exact Or.inl hu
        · right
          by_cases hsa : sol.ip.src = a
          · rw [hsa] at hcr; simp [_root_.Link.Calls.NdState.setEntry] at hcr
          · simpa [_root_.Link.Calls.NdState.setEntry, hsa] using hcr
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · refine ⟨fun b act hmb => ?_, hmatch.2⟩
      have hm' : (b, act) ∈ q.nd.owedNs ∧ b ≠ a := by simpa [_root_.Link.Calls.NdState.setEntry] using hmb
      simpa [_root_.Link.Calls.NdState.setEntry, hm'.2] using hmatch.1 b act hm'.1
  | evict t' cl a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.evict_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm_f := missedAt_false hstep.missed hnm hnod
    have hset_nod : ¬ ({ q.nd.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t := by
      rintro ⟨hen, hc⟩; apply hnod; refine ⟨hen, ?_⟩
      rcases hc with h1 | ⟨b, en', hcb, hcase⟩ | ⟨b, act, hmb, hlt⟩ | ⟨sol, hsol, hany, hr, hlt⟩ | h5
      · exact Or.inl h1
      · by_cases hba : b = a
        · subst hba; simp [_root_.Link.Calls.NdState.setEntry] at hcb
        · refine Or.inr (Or.inl ⟨b, en', by simpa [_root_.Link.Calls.NdState.setEntry, hba] using hcb, ?_⟩)
          rcases hcase with ⟨hr', hlt'⟩ | ⟨hr', hnM, hnU, hlt'⟩
          · exact Or.inl ⟨hr', by simpa [_root_.Link.Calls.NdState.setEntry, hba] using hlt'⟩
          · exact Or.inr ⟨hr', fun h => hnM (by simpa [_root_.Link.Calls.NdState.setEntry, hba] using h),
              fun h => hnU (by simpa [_root_.Link.Calls.NdState.setEntry, hba] using h),
              by simpa [_root_.Link.Calls.NdState.setEntry, hba] using hlt'⟩
      · refine Or.inr (Or.inr (Or.inl ⟨b, act, ?_, ?_⟩))
        · exact (by simpa [_root_.Link.Calls.NdState.setEntry] using hmb : (b, act) ∈ q.nd.owedNs ∧ b ≠ a).1
        · have hba := (by simpa [_root_.Link.Calls.NdState.setEntry] using hmb : (b, act) ∈ q.nd.owedNs ∧ b ≠ a).2
          simpa [_root_.Link.Calls.NdState.setEntry, hba] using hlt
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol, hany, ?_, hlt⟩)))
        rcases hr with hu | hcr
        · exact Or.inl hu
        · right
          by_cases hsa : sol.ip.src = a
          · rw [hsa] at hcr; simp [_root_.Link.Calls.NdState.setEntry] at hcr
          · simpa [_root_.Link.Calls.NdState.setEntry, hsa] using hcr
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    have hset_match : OwedNsMatched { q.nd.setEntry t a none false with missedDeadline := m } := by
      refine ⟨fun b act hmb => ?_, hmatch.2⟩
      have hm' : (b, act) ∈ q.nd.owedNs ∧ b ≠ a := by simpa [_root_.Link.Calls.NdState.setEntry] using hmb
      simpa [_root_.Link.Calls.NdState.setEntry, hm'.2] using hmatch.1 b act hm'.1
    have hb := hstep.body
    cases cl with
    | peer =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨hm_f, hset_nod, hset_match⟩
      · exact ⟨hm_f, hnod, hmatch⟩
    | send =>
      rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨hm_f, hset_nod, hset_match⟩
      · exact ⟨hm_f, fun hov => hset_nod (by
          change ({ ({ q.nd.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState) with
            owedUp := _ } : _root_.Link.Calls.NdState).Overdue c t at hov
          rwa [overdue_with_owedUp_iff] at hov), hset_match⟩
      · exact ⟨hm_f, hnod, hmatch⟩
    | router =>
      rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨hm_f, fun hov => hset_nod (by
          change ({ ({ q.nd.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState) with
            owedUp := _ } : _root_.Link.Calls.NdState).Overdue c t at hov
          rwa [overdue_with_owedUp_iff] at hov), hset_match⟩
      · exact ⟨hm_f, hset_nod, hset_match⟩
      · exact ⟨hm_f, hnod, hmatch⟩
  | retargetNa sol mac =>
    replace hstep := LinkStep.retargetNa_iff.mp hstep
    obtain ⟨pre, post, hstep⟩ := hstep
    have hsplit := hstep.owed_split
    obtain rfl := hstep.next
    refine ⟨hnm, fun ⟨hen, hc⟩ => hnod ⟨hen, ?_⟩, hmatch⟩
    rcases hc with h1 | h2 | h3 | ⟨s0, hs0, hany, hr, hlt⟩ | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · rcases List.mem_append.mp hs0 with hpre | hcons
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, by rw [hsplit]; exact List.mem_append_left _ hpre, hany, hr, hlt⟩)))
      · rcases List.mem_cons.mp hcons with rfl | hpost
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self, hany, hr, hlt⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost), hany, hr, hlt⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | collectDest _ =>
    subst hstep; exact ⟨hnm, hnod, hmatch⟩
  | collectRouter t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.collectRouter_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact ⟨missedAt_false hm hnm hnod, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hmatch⟩
  | routerExpires t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.routerExpires_iff.mp hstep
    obtain ⟨_, m, hstep⟩ := hstep
    have hm := hstep.missed
    obtain ⟨_, _, rfl⟩ := hstep.next_eq
    exact ⟨missedAt_false hm hnm hnod, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hmatch⟩
  | age t' own' reports =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    replace hstep := LinkStep.age_iff.mp hstep
    obtain ⟨m, hstep⟩ := hstep
    obtain ⟨hown', -⟩ := hstep.ages
    have hm := hstep.missed
    obtain rfl := hstep.next
    have hown'_pw : own'.Pairwise (fun x y => x.address ≠ y.address) := by
      rw [hown']
      have hfm_pw : ∀ (xs : List _root_.Link.Nd.Host.OwnAddress),
          xs.Pairwise (fun x y => x.address ≠ y.address) →
          (xs.filterMap (fun o => (_root_.Link.Nd.Host.age t o).1)).Pairwise (fun x y => x.address ≠ y.address) := by
        intro xs hpw; induction hpw with
        | nil => exact .nil
        | @cons x rest hrel _ ih =>
          simp only [List.filterMap_cons]
          cases ha : (_root_.Link.Nd.Host.age t x).1 with
          | none => exact ih
          | some x' =>
            refine .cons ?_ ih
            intro y' hy'
            obtain ⟨y, hy, hay⟩ := List.mem_filterMap.mp hy'
            have hx'a := (age_mem_props ha).1
            have hy'a := (age_mem_props hay).1
            rw [hx'a, hy'a]; exact hrel y hy
      exact hfm_pw q.nd.own hmatch.2
    refine ⟨missedAt_false hm hnm hnod, fun ⟨hen, hc⟩ => hnod ⟨hen, ?_⟩, ⟨hmatch.1, hown'_pw⟩⟩
    rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩ | h5
    · left
      have hfind_imp : ∀ (xs : List _root_.Link.Nd.Host.OwnAddress),
          xs.Pairwise (fun x y => x.address ≠ y.address) →
          (xs.filterMap (fun o => (_root_.Link.Nd.Host.age t o).1)).findSome?
            (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) = some d →
          xs.findSome?
            (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) = some d := by
        intro xs hpw
        induction hpw with
        | nil => intro h; cases h
        | @cons x rest hrel _ ih =>
          intro h
          simp only [List.filterMap_cons] at h
          cases ha : (_root_.Link.Nd.Host.age t x).1 with
          | none =>
            rw [ha] at h
            have hrest := ih h
            have hxb : x.address ≠ b := by
              obtain ⟨y, hy, hfy⟩ := List.exists_of_findSome?_eq_some hrest
              by_cases hyb : y.address = b
              · rw [← hyb]; exact hrel y hy
              · simp [hyb] at hfy
            simp [hxb, hrest]
          | some x' =>
            rw [ha, List.findSome?_cons] at h
            obtain ⟨hx'a, _, hx't⟩ := age_mem_props ha
            by_cases hxb : x.address = b
            · have hx'b : x'.address = b := hx'a.trans hxb
              simp only [hx'b, ↓reduceIte] at h
              cases hsx' : x'.status with
              | tentative d0 =>
                rw [hsx'] at h; cases h
                simp [hxb, hx't d hsx']
              | assigned _ =>
                rw [hsx'] at h
                have hrest := ih h
                obtain ⟨y, hy, hfy⟩ := List.exists_of_findSome?_eq_some hrest
                by_cases hyb : y.address = b
                · exact absurd (hxb.trans hyb.symm) (hrel y hy)
                · simp [hyb] at hfy
            · have hx'b : x'.address ≠ b := by rw [hx'a]; exact hxb
              simp only [hx'b, ↓reduceIte] at h
              simp [hxb, ih h]
      refine ⟨b, d, ?_, hcase⟩
      unfold _root_.Link.Calls.NdState.test at htb ⊢
      rw [hown'] at htb
      exact hfind_imp q.nd.own hmatch.2 htb
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, List.mem_of_mem_filter hsol, ?_, hr, hlt⟩)))
      rw [hown', List.any_eq_true] at hany
      rw [List.any_eq_true]
      obtain ⟨o', hm', hp'⟩ := hany
      obtain ⟨o0, ho0, hage⟩ := List.mem_filterMap.mp hm'
      obtain ⟨ha0, hany0, -⟩ := age_mem_props hage
      exact ⟨o0, ho0, by simpa [ha0, hany0] using hp'⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- Multi-step preservation of `missedDeadline = false ∧ ¬ Overdue c t ∧ OwedNsMatched` across any run
with empty `above`/`up`/`down`, timestamps `none` or `some t`, and no `.nd` events. -/
theorem runs_no_nd_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hab : es.flatMap (_root_.Link.Calls.rfc c).above = [])
    (hup : es.flatMap (_root_.Link.Calls.rfc c).up = [])
    (hdn : es.flatMap (_root_.Link.Calls.rfc c).down = [])
    (htm : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some t)
    (hnot_nd : ∀ e ∈ es, ∀ b f t' ip icmp out d declined router, e ≠ .nd b f t' ip icmp out d declined router)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hmatch : OwedNsMatched q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t := by
  suffices h : q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧ OwedNsMatched q'.nd from ⟨h.1, h.2.1⟩
  induction hrun with
  | nil h => subst h; exact ⟨hnm, hnod, hmatch⟩
  | snoc hprev hstep ih =>
    rename_i es0 q0 q1 e
    rw [List.flatMap_append, List.append_eq_nil_iff] at hab hup hdn
    have ⟨hnm0, hnod0, hmatch0⟩ := ih hab.1 hup.1 hdn.1
      (fun x hx => htm x (List.mem_append_left _ hx))
      (fun x hx => hnot_nd x (List.mem_append_left _ hx))
    have he_mem : e ∈ es0 ++ [e] := List.mem_append_right _ (List.mem_singleton_self _)
    exact step_no_nd_preserves_not_overdue hstep
      (by simpa using hab.2) (by simpa using hup.2) (by simpa using hdn.2)
      (htm e he_mem) (hnot_nd e he_mem) hnm0 hnod0 hmatch0

/-- Specialization to silent runs (`∀ e ∈ es, SilentAt c t e`). -/
theorem runs_silent_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hmatch : OwedNsMatched q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t := by
  refine runs_no_nd_preserves_not_overdue hrun
    (List.flatMap_eq_nil_iff.mpr fun e he => (hsil e he).above_nil)
    (List.flatMap_eq_nil_iff.mpr fun e he => (hsil e he).up_nil)
    (List.flatMap_eq_nil_iff.mpr fun e he => (hsil e he).down_nil)
    (fun e he => (hsil e he).time_eq) ?_ hnm hnod hmatch
  intro e he b f t' ip icmp out d declined router hnd
  have hb := (hsil e he).below_nil
  rw [hnd] at hb
  simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb

/-- A cache entry that is live-active at `s.now`: a live failure-cooldown row (`failed = true ∧ now < deadline`),
or a non-failed `.Incomplete`, `.Delay`, or non-expired `.Probe` entry. -/
def IsLiveActive (s : ArrayLink) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 ∧
  ((n.failed = true ∧ s.now.val < n.deadline.val) ∨
   (n.failed = false ∧
    (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
      (n.entry.reach = .Probe ∧
        (n.want_ns ≠ .Nothing ∨ n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val)))))

/-- A tentative own address that will not finish cleanly to quiet state at `s.now`:
either ordinary upward notices are enabled (`0 < s.upward_notices.val`, so promotion
records an `AddressReport.Assigned`), or DAD has not completed at `s.now`. -/
def IsLiveTentative (s : ArrayLink) (o : nd.Own) : Prop :=
  o.state = .Tentative ∧
  (0 < s.upward_notices.val ∨
    o.dad.sent.val = 0 ∨ s.now.val < o.last.val + s.nd.retrans_ms.val)

/-- State has pending upward delivery, a live-active neighbor cache entry,
or a live-tentative own address — all of which guarantee `wake ≠ U64.max` and are preserved across
`timers`, `prune_owed`, `resolve6_now`, and `prepare = none`. -/
def HasActiveOrTentative (s : ArrayLink) : Prop :=
  0 < s.owed_up_len.val ∨
  (∃ j < 8, ∃ n, s.nd.cache.val[j]? = some n ∧ IsLiveActive s n) ∨
  ∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ IsLiveTentative s o

end LinkLayerNdBridge
