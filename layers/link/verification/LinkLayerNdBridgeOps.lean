import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdWire
import LinkLayerNdCore
import LinkLayerNdRecv
import LinkLayerNdBridgeBase
import LinkLayerEthArrive
import LinkLayerProgress
import LinkStationSend
import LinkNdHostRfc
import LinkRfc
import RfcFormLinkCalls
import LayerRfc

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

Bridges `LinkLayerNdCore`, `LinkLayerNdWire`, `LinkLayerNdRecv`, `LinkLayerArp`,
`LinkLayerEthArrive`, and `LinkLayerProgress` into the 7 clean exported theorems
consumed by `LinkLayerTop`:

1. `ndRecvDeps`: instantiates all 17 fields of `LinkLayerNdRecv.NdRecvDeps`.
2. `request_top_spec`: `discovery.Link.request` with `CleanAt` preservation.
3. `confirm6_top_spec`: `discovery.Link.confirm6` with `CleanAt` preservation.
4. `timers_top_spec`: `discovery.Link.timers` (for `s.due ≤ s.now`) with `CleanAt` preservation.
5. `prune_owed_top_spec`: `discovery.Link.prune_owed` with `CleanAt` and post-prune invariants.
6. `resolve6_top_spec`: `discovery.Link.resolve6` with `CleanAt`, `Busy`, and `wake ≠ U64.max`.
7. `arrive_dispatch_top_spec`: `linkTakes.arrive` with `CleanAt` and `Owes` on full queues. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerEthArrive LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge
/-! ## Section 4: `request_top_spec` and `confirm6_top_spec` -/

/-- Single-step `Overdue` preservation for `Step.request`. -/
private theorem step_request_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest}
    {own' : List _root_.Link.Nd.Host.OwnAddress}
    {reports : List StackBoundary.AddressReport}
    (hstep : _root_.Link.Calls.Step c q (.request t rq own' reports) q')
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hown_valid : ∀ o ∈ q.nd.own,
      _root_.Link.Nd.isUnspecified o.address = false ∧
      _root_.Link.Nd.isLoopback o.address = false ∧
      _root_.Link.Nd.isMulticast o.address = false) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t := by
  obtain ⟨_, m, hm, hdisj⟩ := hstep
  have hm_f : m = false := missedAt_false hm hnm hnod
  rcases hdisj with ⟨_, _, _, rfl⟩ | ⟨hall, _, rfl⟩
  · exact ⟨hm_f, fun ⟨hen, hc⟩ => hnod ⟨hen, hc⟩⟩
  refine ⟨hm_f, fun ⟨hen, hc⟩ => ?_⟩
  cases rq with
  | install a anycast preferred valid =>
    rcases hall with ⟨addr, haddr_list, -, -, -, hdad⟩ | ⟨hnvalid, hown_eq, -⟩
    · have hown_cases : (_root_.Link.Nd.Host.NeedsDad c.transmits anycast ∧ own' = _root_.Link.Nd.Host.without q.nd.own addr ++
          [⟨addr, anycast, .tentative ⟨0, 0⟩, _root_.Link.Nd.expiration t (_root_.Link.Nd.Host.lifetimeOf valid),
            _root_.Link.Nd.expiration t (_root_.Link.Nd.Host.lifetimeOf preferred)⟩]) ∨
          (own' = _root_.Link.Nd.Host.without q.nd.own addr ++
          [⟨addr, anycast, .assigned false, _root_.Link.Nd.expiration t (_root_.Link.Nd.Host.lifetimeOf valid),
            _root_.Link.Nd.expiration t (_root_.Link.Nd.Host.lifetimeOf preferred)⟩]) := by
        split_ifs at hdad with hnd
        · exact Or.inl ⟨hnd, hdad.1⟩
        · exact Or.inr hdad.1
      have hwo_none : ∀ (p : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
          (∀ o, o.address ≠ addr → p o = none) →
          (_root_.Link.Nd.Host.without q.nd.own addr).findSome? p = none := by
        intro p hp
        rw [List.findSome?_eq_none_iff]
        intro o ho
        simp only [_root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at ho
        exact hp o ho.2
      rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩ | h5
      · by_cases hba : b = addr
        · subst hba
          have hst : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then t else q.nd.started x) b = t := by
            simp [haddr_list]
          have hdt : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then [] else q.nd.dadTimes x) b = [] := by
            simp [haddr_list]
          unfold _root_.Link.Calls.NdState.test at htb
          rcases hown_cases with ⟨hnd, h⟩ | h
          · rw [h, List.findSome?_append, hwo_none _ (fun o ho => by simp [ho]), Option.none_or] at htb
            simp only [List.findSome?_cons, ↓reduceIte, Option.some.injEq] at htb
            subst htb
            have htr_pos : 0 < c.transmits := by
              unfold _root_.Link.Nd.Host.NeedsDad at hnd; simp at hnd; omega
            rcases hcase with ⟨_, hlt⟩ | ⟨heq0, _⟩
            · dsimp only at hlt
              simp only [haddr_list, ↓reduceIte, List.getLast?_nil] at hlt; omega
            · dsimp only at heq0; omega
          · rw [h, List.findSome?_append, hwo_none _ (fun o ho => by simp [ho]), Option.none_or] at htb
            simp at htb
        · have hbal : b.toList ≠ a := fun h => hba (Vector.ext fun i hi => by
            have := congrArg (fun l => l[i]?) (h.trans haddr_list.symm)
            simpa [hi] using this)
          have htb0 : q.nd.test b = some d := by
            unfold _root_.Link.Calls.NdState.test at htb ⊢
            have hfind_app : ∀ (e : _root_.Link.Nd.Host.OwnAddress)
                (p : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
                e.address = addr → (∀ o, o.address = addr → p o = none) →
                (_root_.Link.Nd.Host.without q.nd.own addr ++ [e]).findSome? p = q.nd.own.findSome? p := by
              intro e p hea hpa
              have h1 : ([e]).findSome? p = none := by simp [hpa e hea]
              rw [List.findSome?_append, h1, Option.or_none]
              unfold _root_.Link.Nd.Host.without
              induction q.nd.own with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.filter_cons, List.findSome?_cons]
                by_cases hxa : x.address = addr
                · simp [hxa, hpa x hxa, ih]
                · have hne_b : (x.address != addr) = true := bne_iff_ne.mpr hxa
                  simp only [hne_b, ↓reduceIte, List.findSome?_cons, ih]
            rcases hown_cases with ⟨_, h⟩ | h <;>
              (rw [h] at htb; rw [hfind_app _ _ rfl (fun o ho => by have hne : o.address ≠ b := fun hb => hba (hb.symm.trans ho); simp [hne])] at htb; exact htb)
          apply hnod; refine ⟨hen, Or.inl ⟨b, d, htb0, ?_⟩⟩
          dsimp only at hcase
          simp only [hbal, ↓reduceIte, _root_.Link.Calls.NdState.dadRetryAt] at hcase ⊢; exact hcase
      · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
      · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
      · -- `sol ∈ filterAssignedNa own' (q.nd.owedNa.filter ...)`
        have hsol_f : sol ∈ q.nd.owedNa.filter (fun s =>
            if s.target.toList == a then
              q.nd.own.any fun o => o.address == s.target && o.anycast == anycast &&
                match o.status with | .assigned _ => true | .tentative _ => false
            else true) := by
          unfold _root_.Link.Calls.filterAssignedNa at hsol
          exact (List.mem_filter.mp hsol).1
        obtain ⟨hsol_mem, hsol_pred⟩ := List.mem_filter.mp hsol_f
        have hany0 : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
          by_cases hta : sol.target = addr
          · have htal : (sol.target.toList == a) = true := beq_iff_eq.mpr (hta ▸ haddr_list)
            simp only [htal, ↓reduceIte, List.any_eq_true] at hsol_pred
            obtain ⟨o0, ho0, hp0⟩ := hsol_pred
            have hany_true : anycast = true := by
              rw [List.any_eq_true] at hany
              obtain ⟨o1, ho1, hp1⟩ := hany
              have hmem_case : o1 ∈ _root_.Link.Nd.Host.without q.nd.own addr ∨
                  (o1.address = addr ∧ o1.anycast = anycast) := by
                rcases hown_cases with ⟨_, h⟩ | h <;> rw [h] at ho1 <;>
                  rcases List.mem_append.mp ho1 with hm | hm
                · exact Or.inl hm
                · simp only [List.mem_singleton] at hm; subst hm; exact Or.inr ⟨rfl, rfl⟩
                · exact Or.inl hm
                · simp only [List.mem_singleton] at hm; subst hm; exact Or.inr ⟨rfl, rfl⟩
              rcases hmem_case with hm | ⟨_, ha1⟩
              · exfalso
                simp only [_root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at hm
                simp only [Bool.and_eq_true, beq_iff_eq] at hp1
                exact hm.2 (hp1.1.trans hta)
              · simp only [Bool.and_eq_true, beq_iff_eq] at hp1; exact ha1.symm.trans hp1.2
            rw [List.any_eq_true]
            simp only [Bool.and_eq_true, beq_iff_eq] at hp0
            exact ⟨o0, ho0, by simp [hp0.1.1, hp0.1.2, hany_true]⟩
          · rw [List.any_eq_true] at hany ⊢
            obtain ⟨o1, ho1, hp1⟩ := hany
            simp only [Bool.and_eq_true, beq_iff_eq] at hp1
            have hm_wo : o1 ∈ _root_.Link.Nd.Host.without q.nd.own addr := by
              rcases hown_cases with ⟨_, h⟩ | h <;> rw [h] at ho1 <;>
                rcases List.mem_append.mp ho1 with hm | hm
              · exact hm
              · simp only [List.mem_singleton] at hm; subst hm; exact absurd hp1.1.symm hta
              · exact hm
              · simp only [List.mem_singleton] at hm; subst hm; exact absurd hp1.1.symm hta
            exact ⟨o1, (List.mem_filter.mp hm_wo).1, by simp [hp1.1, hp1.2]⟩
        exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol_mem, hany0, hr, hlt⟩)))⟩
      · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
    · -- Invalid install: `own' = own`
      subst hown_eq
      rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩ | h5
      · have hbal : b.toList ≠ a := by
          intro hba
          unfold _root_.Link.Calls.NdState.test at htb
          obtain ⟨ob, hob_mem, hob_p⟩ := List.exists_of_findSome?_eq_some htb
          have hba_eq : ob.address = b := by split_ifs at hob_p with h; exact h
          obtain ⟨h1, h2, h3⟩ := hown_valid ob hob_mem
          rw [hba_eq] at h1 h2 h3
          exact hnvalid ⟨b, hba, h1, h2, h3⟩
        dsimp only at hcase
        simp only [hbal, ↓reduceIte, _root_.Link.Calls.NdState.dadRetryAt] at hcase
        exact hnod ⟨hen, Or.inl ⟨b, d, htb, by simpa only [_root_.Link.Calls.NdState.dadRetryAt] using hcase⟩⟩
      · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
      · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
      · have hsol_mem : sol ∈ q.nd.owedNa := by
          unfold _root_.Link.Calls.filterAssignedNa at hsol
          exact (List.mem_filter.mp (List.mem_filter.mp hsol).1).1
        exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol_mem, hany, hr, hlt⟩)))⟩
      · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  | withdraw a =>
    have hsub : ∀ x ∈ own', x ∈ q.nd.own := by
      rcases hall with ⟨addr, -, hwo, -⟩ | ⟨-, hwo, -⟩
      · rw [hwo]; intro x hx; exact (List.mem_filter.mp hx).1
      · rw [hwo]; intro x hx; exact hx
    rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩ | h5
    · have htb0 : q.nd.test b = some d := by
        rcases hall with ⟨addr, -, hwo, -⟩ | ⟨-, hwo, -⟩
        · unfold _root_.Link.Calls.NdState.test at htb ⊢
          rw [hwo] at htb
          have hba : b ≠ addr := by
            intro heq; subst heq
            have hnone : ∀ (p : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
                (∀ o, o.address ≠ b → p o = none) →
                (_root_.Link.Nd.Host.without q.nd.own b).findSome? p = none := by
              intro p hp; rw [List.findSome?_eq_none_iff]
              intro o ho; simp only [_root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at ho
              exact hp o ho.2
            rw [hnone _ (fun o ho => by simp [ho])] at htb; cases htb
          have hfeq : ∀ (p : _root_.Link.Nd.Host.OwnAddress → Option _root_.Link.Nd.Host.Dad),
              (∀ o, o.address = addr → p o = none) →
              (_root_.Link.Nd.Host.without q.nd.own addr).findSome? p = q.nd.own.findSome? p := by
            intro p hpa
            unfold _root_.Link.Nd.Host.without
            induction q.nd.own with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filter_cons, List.findSome?_cons]
              by_cases hxa : x.address = addr
              · simp [hxa, hpa x hxa, ih]
              · have hne_b : (x.address != addr) = true := bne_iff_ne.mpr hxa
                simp only [hne_b, ↓reduceIte, List.findSome?_cons, ih]
          rw [hfeq _ (fun o ho => by have hne : o.address ≠ b := fun hb => hba (hb.symm.trans ho); simp [hne])] at htb
          exact htb
        · rw [hwo] at htb; exact htb
      exact hnod ⟨hen, Or.inl ⟨b, d, htb0, hcase⟩⟩
    · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · have hsol_mem : sol ∈ q.nd.owedNa := by
        unfold _root_.Link.Calls.filterAssignedNa at hsol; exact (List.mem_filter.mp hsol).1
      have hany0 : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨o, ho, hp⟩ := hany; exact ⟨o, hsub o ho, hp⟩
      exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, hsol_mem, hany0, hr, hlt⟩)))⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- Single-step `Overdue` preservation for `Step.confirm`. -/
private theorem step_confirm_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {t : Nat}
    {cf : StackBoundary.Confirm}
    (hstep : _root_.Link.Calls.Step c q (.confirm t cf) q')
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hmatch : OwedNsMatched q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧ OwedNsMatched q'.nd := by
  obtain ⟨_, m, hm, hcases⟩ := hstep
  have hm_f : m = false := missedAt_false hm hnm hnod
  rcases hcases with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
  · have hev : _root_.Link.Nd.Host.Confirm.event cf = .upperConfirm := rfl
    obtain ⟨hnod', hmatch'⟩ := nudStep_preserves_not_overdue hnod hmatch (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      ((_root_.Link.Nd.Host.nudStep (q.nd.cache a) .upperConfirm).1.any (·.reach == .reachable))
      (fun _ => rfl) false (by simp)
    refine ⟨hm_f, ?_, ?_⟩
    · rw [overdue_with_missed_iff, hev]
      change ¬ ({ (q.nd.setEntry t a _ _).act a _ with
        failedUntil := fun x => if x = a then none else q.nd.failedUntil x } : _root_.Link.Calls.NdState).Overdue c t
      rw [overdue_with_failedUntil_iff]; exact hnod'
    · change OwedNsMatched _; rw [hev]; exact hmatch'
  · exact ⟨hm_f, hnod, hmatch⟩

/-- Bridge for `LinkLayerTop.TopDeps.request_spec`. -/
theorem request_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' es q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.request (readAddressRequest rq)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) := by
  obtain ⟨s', own', reports, q', hreq, hstep, _, inv'⟩ := LinkLayerNdCore.request_spec inv rq
  have hs'_now : s'.now.val = s.now.val := by
    have hclk : q'.arp.clock = s.now.val := by
      rcases hstep with ⟨_, _, _, ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> rfl
    rw [← inv'.clock_eq, hclk]
  refine ⟨s', [.request s.now.val (readAddressRequest rq) own' reports], q', hreq,
    runs_single hstep, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    fun e he => by simp at he; subst he; exact Or.inr rfl, inv', ?_⟩
  intro hclean
  have hown_valid : ∀ o ∈ q.nd.own,
      _root_.Link.Nd.isUnspecified o.address = false ∧
      _root_.Link.Nd.isLoopback o.address = false ∧
      _root_.Link.Nd.isMulticast o.address = false := by
    intro o ho
    have hwf := LinkLayerNdWire.sender_wellFormed inv
    have hmem : (q.nd.sender c).assigned o.address ∨ (q.nd.sender c).dadInProgress o.address := by
      unfold _root_.Link.Calls.NdState.sender _root_.Link.Calls.NdState.assigned
      cases hst : o.status with
      | assigned _ => left; exact List.any_eq_true.mpr ⟨o, ho, by simp [hst]⟩
      | tentative d =>
        right
        dsimp only
        unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
        rw [Option.isSome_iff_exists]
        cases hf : q.nd.own.findSome? _ with
        | some d' => exact ⟨d', rfl⟩
        | none =>
          have hnone := List.findSome?_eq_none_iff.mp hf o ho
          simp [hst] at hnone
    exact hwf.2.2.2.1 o.address (hmem.elim Or.inl (fun h => Or.inr (Or.inr h)))
  obtain ⟨hnm', hnod'⟩ := step_request_preserves_not_overdue hstep hclean.1 hclean.2.1 hown_valid
  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now]; exact hnod')
  rwa [hs'_now] at this

/-- Bridge for `LinkLayerTop.TopDeps.confirm6_spec`. -/
theorem confirm6_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (cf : fictionet_interface_packets.Confirm) :
    ∃ s' es q',
      discovery.Link.confirm6 Mem s s.now cf = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [.confirm (readConfirm cf)] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [.answerDone] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) := by
  obtain ⟨s', es_tail, q', hcf, hrun, hsil, _, inv'⟩ := LinkLayerNdCore.confirm6_spec inv cf
  -- Split `Runs _ _ (.confirm ... :: es_tail) q'` into first step `q → q1` and silent tail `q1 → q'`
  have hsplit : ∀ {S E : Type} {Step : S → E → S → Prop} {q0 qf : S} {e0 : E} {tl : List E},
      Machines.Rfc.Runs (fun x => x = q0) Step (e0 :: tl) qf →
      ∃ q1, Step q0 e0 q1 ∧ Machines.Rfc.Runs (fun x => x = q1) Step tl qf := by
    intro S E Step q0 qf e0 tl hr
    generalize hl : e0 :: tl = xs at hr
    induction hr generalizing tl with
    | nil _ => cases hl
    | snoc hpre hst ih =>
      cases tl with
      | nil =>
        have hlen := congrArg List.length hl; simp at hlen
        subst hlen; simp only [List.nil_append, List.cons.injEq, and_true] at hl; subst hl
        generalize h0 : ([] : List E) = l0 at hpre
        cases hpre with
        | nil h => subst h; exact ⟨_, hst, .nil rfl⟩
        | snoc _ _ => simp at h0
      | cons e1 tl' =>
        have h1 := congrArg List.dropLast hl
        simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.append_nil] at h1
        obtain ⟨q1, hst1, hrun1⟩ := ih h1
        have h2 := congrArg (fun l => l.getLast?) hl
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq,
          List.getLast_cons (List.cons_ne_nil e1 tl')] at h2
        have hrecons : (e1 :: tl').dropLast ++ [(e1 :: tl').getLast (List.cons_ne_nil _ _)] = e1 :: tl' :=
          List.dropLast_append_getLast (List.cons_ne_nil _ _)
        rw [h2] at hrecons
        exact ⟨q1, hst1, hrecons ▸ .snoc hrun1 hst⟩
  obtain ⟨q1, hst1, hrun_tail⟩ := hsplit hrun
  have hq1_clk : q1.arp.clock = s.now.val := by
    rcases hst1 with ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;> rfl
  have hs'_now : s'.now.val = s.now.val := by
    rw [← inv'.clock_eq, runs_clock_const hrun_tail (fun e he => (hsil e he).2.2.2.2) hq1_clk]
  refine ⟨s', .confirm s.now.val (readConfirm cf) :: es_tail, q', hcf, hrun,
    by rw [List.flatMap_cons, flatMap_silent_below hsil]; rfl,
    by rw [List.flatMap_cons, flatMap_silent_above hsil]; rfl,
    by rw [List.flatMap_cons, flatMap_silent_up hsil]; rfl,
    by rw [List.flatMap_cons, flatMap_silent_down hsil]; rfl,
    fun e he => by
      rcases List.mem_cons.mp he with rfl | ht
      · exact Or.inr rfl
      · exact (hsil e ht).2.2.2.2,
    inv', ?_⟩
  intro hclean
  obtain ⟨hnm1, hnod1, hmatch1⟩ := step_confirm_preserves_not_overdue hst1 hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hrun_tail hsil hnm1 hnod1 hmatch1
  have := cleanAt_of_not_overdue inv' hnm' (by rw [hs'_now]; exact hnod')
  rwa [hs'_now] at this

/-! ## Section 5: `timers_top_spec` and `prune_owed_top_spec` -/

/-- Bridge for `LinkLayerTop.TopDeps.timers_spec` (all non-rank conjuncts). -/
theorem timers_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val := by
  obtain ⟨s', es, q', htim, hruns, hsil, hnow', _,
    ⟨halen, hnb, hunh, hkm, had, _, hup_mono, _⟩, inv'⟩ := LinkLayerNdCore.timers_spec inv hdue_le
  refine ⟨s', es, q', htim, hruns, flatMap_silent_below hsil, flatMap_silent_above hsil,
    flatMap_silent_up hsil, flatMap_silent_down hsil, fun e he => (hsil e he).2.2.2.2,
    inv', ?_, hnow', halen, hnb, hunh, hkm, had, hup_mono⟩
  intro hclean
  obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns hsil hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
  exact hnow' ▸ cleanAt_of_not_overdue inv' hnm' (hnow'.symm ▸ hnod')

/-- Bridge for `LinkLayerTop.TopDeps.prune_owed_spec` (all non-rank conjuncts, including
all 3 post-prune invariants). -/
theorem prune_owed_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        (∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val ≤ t0.val + 1000) ∧
        (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧
            en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
        (s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize → out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) := by
  obtain ⟨s', es, q', hpr, hruns, hsil, hnow', hnoexp, hknown, hmax_res,
    ⟨halen, hnb, hunh, hkm, had, hup_mono, _, _, _⟩, inv'⟩ := LinkLayerNdCore.prune_owed_spec inv
  refine ⟨s', es, q', hpr, hruns, flatMap_silent_below hsil, flatMap_silent_above hsil,
    flatMap_silent_up hsil, flatMap_silent_down hsil, fun e he => (hsil e he).2.2.2.2,
    inv', ?_, hnow', halen, hnb, hunh, hkm, had, hup_mono, ?_⟩
  · intro hclean
    obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns hsil hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
    exact hnow' ▸ cleanAt_of_not_overdue inv' hnm' (hnow'.symm ▸ hnod')
  · intro out hout
    refine ⟨fun t0 ht0 => by
        have := hnoexp out (list_mem_owedNds_iff.mpr hout) t0 ht0; omega,
      fun hk hnm => hknown out hout hk hnm,
      fun hmax hup0 hres => hmax_res hmax hup0 out hout hres⟩
/-! ## Section 6: `resolve6_top_spec` (`Busy` and `prepare = none → wake ≠ U64.max`) -/

/-- A cache entry that is live-active at `s.now`: a live failure-cooldown row (`failed = true ∧ now < deadline`),
or a non-failed `.Incomplete`, `.Delay`, or non-expired `.Probe` entry. -/
private def IsLiveActive (s : ArrayLink) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 ∧
  ((n.failed = true ∧ s.now.val < n.deadline.val) ∨
   (n.failed = false ∧
    (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
      (n.entry.reach = .Probe ∧
        (n.want_ns ≠ .Nothing ∨ n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val)))))

/-- State has pending upward delivery, a live-active neighbor cache entry,
or a tentative own address — all of which guarantee `wake ≠ U64.max` and are preserved across
`timers`, `prune_owed`, `resolve6_now`, and `prepare = none`. -/
private def HasActiveOrTentative (s : ArrayLink) : Prop :=
  0 < s.owed_up_len.val ∨
  (∃ j < 8, ∃ n, s.nd.cache.val[j]? = some n ∧ IsLiveActive s n) ∨
  ∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Tentative

/-- `HasActiveOrTentative` implies `linkLayer.wake s = ok w` with `w.val ≠ U64.max`. -/
private theorem wake_ne_max_of_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hhat : HasActiveOrTentative s) :
    ∃ w : U64, linkLayer.wake s = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨off, w, -, hw, -, hw_eq, -⟩ := wake_eval s inv.owed_start_lt inv.owed_len_le
  refine ⟨w, hw, ?_⟩
  rw [hw_eq]
  by_cases hnow : ((off < s.owed_len) || (s.owed_up_len > 0#usize)) = true
  · simp only [hnow, ↓reduceIte]; have h0 : (0#u64).val = 0 := rfl; have := u64_max_nat; omega
  · simp only [hnow, Bool.false_eq_true, ↓reduceIte]
    have hup0 : s.owed_up_len.val = 0 := by
      simp only [Bool.or_eq_true, not_or] at hnow
      have hng : ¬ (s.owed_up_len > 0#usize) := by intro h; exact hnow.2 (decide_eq_true h)
      have : ¬ (0 < s.owed_up_len.val) := fun h => hng (by scalar_tac)
      omega
    have hdue_lt : s.due.val < U64.max := by
      rcases hhat with hup | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent⟩
      · omega
      · have hn : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
        have hdb := inv.due_bound.2.2.1 n hn hnz
        rcases hlive with ⟨hfl, _⟩ | ⟨hnf, hlive⟩
        · have hlt := (inv.cache_failed n hn hnz hfl).2.2
          omega
        · have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe :=
            hlive.imp_right (fun h => h.imp_right (fun h2 => h2.1))
          by_cases hwn : n.want_ns = .Nothing
          · have hdl := (inv.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1 hnf
            have hlt : n.deadline.val < U64.max := by
              rw [hdl]; unfold cacheDeadline
              rcases hact with h | h | h <;> simp only [h, hwn] <;>
                (unfold activeAt; have := u64_max_nat; omega)
            omega
          · have hwn_le := hdb.2 hwn
            have hlt : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) < U64.max := by
              unfold activeAt; have := u64_max_nat; omega
            omega
      · have hdb := inv.due_bound.2.1 i hi o ho htent
        have hdad := inv.own_dad_inv i hi o ho htent
        have hlt : o.deadline.val < U64.max := by
          have hle1 : o.dad.sent.val ≤ 1 := hdad.1
          by_cases hs0 : o.dad.sent.val = 0
          · have hd0 := (hdad.2.2.2.1 hs0).2; rw [hd0]; unfold activeAt; have := u64_max_nat; omega
          · have hs1 : o.dad.sent.val = 1 := by omega
            have hd1 := (hdad.2.2.2.2 hs1).2.2; rw [hd1]; unfold activeAt; have := u64_max_nat; omega
        omega
    split_ifs with hlt
    · have : s.arp_due.val < s.due.val := hlt; omega
    · omega

/-- `timers_loop0` preserves `HasActiveOrTentative` (any tentative address that ceases to be
tentative is promoted via `owe_up`, making `owed_up_len > 0`). -/
private theorem timers_loop0_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (at' : Usize), at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem s s.now at' = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
         s'.neighbours, s'.keep_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits, s'.nd.loopback,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.seed,
         s'.nd.generation, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
         s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
         s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
         s'.owed_up_start, s'.owed_up_len, s'.now, s'.due,
         s'.unheld_since, s'.arp_due) →
      HasActiveOrTentative s → HasActiveOrTentative s' := by
  intro m; induction m with
  | zero =>
    intro s s' q inv at' hle hm hl0 hhat
    have hnot : ¬ (at' < s.nd.own_len) := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hl0
    have : s = s' := by
      cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
      cases s' with | mk _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
      cases nd0; cases nd1
      simp only [Prod.mk.injEq] at hl0
      rcases hl0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    subst this; exact hhat
  | succ m ih =>
    intro s s' q inv at' hle hm hl0 hhat
    have hlt : at' < s.nd.own_len := by scalar_tac
    have hlt_nat : at'.val < s.nd.own_len.val := hlt
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [own_len_4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0.eq_1] at hl0
    simp only [ite_eq_left hlt, mem_own_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok, ho] at hl0
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, bind_tc_ok, Bool.true_and] at hl0
      by_cases hdl : o.deadline ≤ s.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hl0
        obtain ⟨s1, -, q1, hdt, -, -, hs1_eq, hup1, hoth1, _, _, inv1⟩ :=
          dad_timer_quiescent inv at' hlt_nat o ho_get hst
        rw [hdt, Std.bind_ok, hat1, Std.bind_ok] at hl0
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_ownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        have hs1_cache : s1.nd.cache = s.nd.cache := by rw [hs1_eq]
        have hhat1 : HasActiveOrTentative s1 := by
          by_cases hup_pos : 0 < s1.owed_up_len.val
          · exact Or.inl hup_pos
          · -- `s1.owed_up_len = 0` -> `dad_timer` did NOT promote `o`!
            unfold discovery.Link.dad_timer at hdt
            simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok, ho, hst, lift] at hdt
            have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by rw [inv.dad_one]; decide
            obtain ⟨v, hv_exec, -⟩ := LinkStationSend.ok_of_spec
              (LinkNdHostRfc.dad_done_rfc 1#u32 s.nd.retrans_ms o.last s.now o.dad)
            simp only [htr, hv_exec, Std.bind_ok, bind_tc_ok] at hdt
            cases hv : v with
            | Pending | Duplicate =>
              rw [hv] at hdt; simp only [Std.bind_ok, bind_tc_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdt
              subst s1; exact hhat
            | Unique =>
              rw [hv] at hdt
              have hlt16 : s.owed_up_len.val < 16 := by omega
              have hlt_up : s.owed_up_len < OWED_UP := by simpa [OWED_UP] using hlt16
              simp only [Std.bind_ok, bind_tc_ok, Bool.true_and, decide_eq_true hlt_up, ↓reduceIte,
                mem_own_mut, array_as_mut_eq] at hdt
              obtain ⟨⟨om, hbm⟩, him, -, hbmv⟩ := LinkStationSend.ok_of_spec
                (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat4))
              let own_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hbm { om with state := nd.OwnState.Assigned })
              obtain ⟨⟨om2, hbm2⟩, him2, -, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_mut_usize_spec own_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, own_len_4]; exact hat4))
              let own1 : Std.Array nd.Own 4#usize := arrayMutBack own_mid (hbm2 { om2 with deadline := core.num.U64.MAX })
              let s_pre : ArrayLink := { s with nd := { s.nd with own := own1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
              obtain ⟨s_up', hsup', -, hlen', -, -⟩ :=
                owe_up_spec s_pre (OwedUp.Address (.Assigned o.address)) inv.owed_up_start_lt hlt16
              dsimp only [own_mid, own1, s_pre] at him2 hsup'
              simp only [him, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, him2, lift, hsup', ok.injEq] at hdt
              subst hdt; omega
        exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0) hhat1
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hl0
        exact ih inv at1 (by omega) (by omega) hl0 hhat
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hl0
      exact ih inv at1 (by omega) (by omega) hl0 hhat

/-- `timers` preserves `HasActiveOrTentative`. -/
private theorem timers_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue_le : s.due.val ≤ s.now.val)
    (htim : discovery.Link.timers Mem s s.now = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  obtain ⟨s1, -, q1, hl0, hs1_eq, _, _, _, _, inv1⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hhat1 := timers_loop0_preserves_hasActiveOrTentative s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0 hhat
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  obtain ⟨s2, hl1, hcp2, hs2_now, hs2_own, hs2_ownl, hs2_ret, _, hup1, _, _, _, _, _, hs2_act⟩ :=
    timers_loop1_quiescent_pure 8 s1 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl
  have hhat2 : HasActiveOrTentative s2 := by
    by_cases hup_pos : 0 < s2.owed_up_len.val
    · exact Or.inl hup_pos
    · have hup_eq : s2.owed_up_len.val = s1.owed_up_len.val := by omega
      rcases hhat1 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
      · omega
      · right; left
        obtain ⟨nb, hnb_get, hnbz, hnbr⟩ := hs2_act (by omega) hup_eq j (Nat.zero_le _) hj8 n hn_get hnz hlive
        exact ⟨j, hj8, nb, hnb_get, hnbz, by simpa [hs2_now, hs2_ret] using hnbr⟩
      · exact Or.inr (Or.inr ⟨i, hs2_ownl.symm ▸ hi, o, hs2_own.symm ▸ ho, ht⟩)
  -- Unfold `timers` to match `s'` with `s2` (timers_loop2, RS window, next_due don't touch `owed_up_len`, `cache`, `own`, `own_len`, `now`, `retrans_ms`!)
  unfold discovery.Link.timers at htim
  rw [hl0, Std.bind_ok] at htim
  have hs1_repack : ({
      medium := s1.medium, address := s1.address, addresses := s1.addresses,
      addresses_len := s1.addresses_len, ipv4_broadcasts := s1.ipv4_broadcasts,
      neighbours := s1.neighbours, keep_ms := s1.keep_ms,
      nd := {
        own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
        base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
        retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
        link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
        loopback := s1.nd.loopback, solicitations := s1.nd.solicitations,
        solicit_at := s1.nd.solicit_at, seed := s1.nd.seed, generation := s1.nd.generation,
        dests := s1.nd.dests, enabled := s1.nd.enabled, enabled_at := s1.nd.enabled_at,
        rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
        dest_next := s1.nd.dest_next }
      owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
      owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
      now := s1.now, due := s1.due, unheld_since := s1.unheld_since, arp_due := s1.arp_due } : ArrayLink) = s1 := by
    cases s1 with | mk _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ => cases nd1; rfl
  simp only [uncurry_apply_pair, hs1_repack, ← hs1_now, hl1, Std.bind_ok] at htim
  obtain ⟨n3, hl2, hn3_own, hn3_ownl, hn3_cache, hn3_ret, -, -, -, -⟩ :=
    timers_loop2_pure 2 s2.nd s1.now 0#usize (by decide) rfl
  rw [hl2, Std.bind_ok] at htim
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s1.now.val)
    then core.num.U64.MAX else n3.solicit_at
  have hsol_step : (if (((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s1.now.val)) = true
      then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
    dsimp only [sol3]; split_ifs <;> rfl
  rw [h1001, Std.bind_ok, elapsed_spec, Std.bind_ok] at htim
  have h1001v : (1001#u64).val = 1001 := rfl
  rw [h1001v, hsol_step, Std.bind_ok] at htim
  have hs2_repack : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
      neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        loopback := n3.loopback, solicitations := n3.solicitations,
        solicit_at := sol3, seed := n3.seed, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; cases n3; rfl
  obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
    (by change n3.own_len.val ≤ 4; rw [hn3_ownl]; exact hcp2.2.2.1)
  rw [hs2_repack, hd', Std.bind_ok] at htim
  have hs'_eq_d' : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
      neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        loopback := n3.loopback, solicitations := n3.solicitations,
        solicit_at := sol3, seed := n3.seed, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := d', unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 }, due := d' } := by cases s2; cases n3; rfl
  rw [hs'_eq_d', ok.injEq] at htim
  subst htim
  rcases hhat2 with h1 | ⟨j, hj8, nb, hnb_get, hnbz, hnbr⟩ | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨j, hj8, nb, by change n3.cache.val[j]? = some nb; rw [hn3_cache]; exact hnb_get,
      hnbz, by simpa [IsLiveActive, hn3_ret] using hnbr⟩)
  · exact Or.inr (Or.inr ⟨i, by change i < n3.own_len.val; rw [hn3_ownl]; exact hi, o,
      by change n3.own.val[i]? = some o; rw [hn3_own]; exact ho, ht⟩)

/-- `resolve6_now` preserves `HasActiveOrTentative` (it only ever evicts a `.Stale` slot or
writes an `.Incomplete` slot, and never touches `own`/`owed_up_len`). -/
private theorem resolve6_now_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (hrn : discovery.Link.resolve6_now Mem s s.now addr = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  obtain ⟨s_r, es, q', hrn', hruns, _, _, _, _, _, _, hf2, inv'⟩ := LinkLayerNdCore.resolve6_now_spec inv addr
  rw [hrn', ok.injEq] at hrn; subst hrn
  have hs'_eq := hf2.2.2.2.2.2.2.2.2.2.2.1
  rcases hhat with hup | ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩ | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl (by rw [hs'_eq]; exact hup)
  · right; left
    have hact_direct : ∃ j < 8, ∃ nb, s_r.nd.cache.val[j]? = some nb ∧ IsLiveActive s_r nb := by
      have hmcast := (is_multicast_spec addr).1
      by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
      · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
          rcases hskip with h | h | h
          · simp [h]
          · simp [h]
          · rw [decide_eq_true h]; simp
        unfold discovery.Link.resolve6_now at hrn'
        rw [hmcast, Std.bind_ok, ite_eq_left hcond, ok.injEq] at hrn'
        subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
      · push Not at hskip; obtain ⟨h0, h1, hm⟩ := hskip
        have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
          rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
        unfold discovery.Link.resolve6_now at hrn'
        simp only [hmcast, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn'
        obtain ⟨pl, hpl, hpl_le, -, -, hpl_ge⟩ := place_spec s.nd addr
        rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at hrn'
        by_cases hpl8 : pl < 8#usize
        · rw [ite_eq_left hpl8] at hrn'
          obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s.nd
          obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by have := hacv.2; omega)))
          have hnot_max : s.due ≠ core.num.U64.MAX := by
            intro hmax
            have hn0_mem := List.mem_of_getElem? hn0_get
            have hdb := inv.due_bound.2.2.1 n0 hn0_mem hnz0
            have hlt : s.due.val < U64.max := by
              rcases hlive0 with ⟨hfl0, _⟩ | ⟨hnf0, hlive0⟩
              · have := (inv.cache_failed n0 hn0_mem hnz0 hfl0).2.2; omega
              · by_cases hwn : n0.want_ns = .Nothing
                · have hdl := (inv.cache_fields n0 hn0_mem hnz0).2.2.2.2.2.2.2.2.1 hnf0
                  have hact0 : n0.entry.reach = .Incomplete ∨ n0.entry.reach = .Delay ∨ n0.entry.reach = .Probe :=
                    hlive0.imp_right (fun h => h.imp_right (fun h2 => h2.1))
                  have hdl_lt : n0.deadline.val < U64.max := by
                    rw [hdl]; unfold cacheDeadline
                    rcases hact0 with h | h | h <;> simp only [h, hwn] <;> (unfold activeAt; have := u64_max_nat; omega)
                  omega
                · have := hdb.2 hwn; unfold activeAt at this; have := u64_max_nat; omega
            rw [hmax, u64_max_val] at hlt; omega
          cases hr : en0.entry.reach <;>
            simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok, hen0, hr, hac_eq, hac1, cache_len_eq,
              decide_eq_false hnot_max, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn' <;>
            (subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩)
        · rw [ite_eq_right hpl8] at hrn'
          have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; omega
          have habs_addr : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
            intro nb hnb heq
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb
            have hk8 : k < 8 := by rw [cache_len_8] at hk; exact hk
            exact hpl_ge h0 k (by omega) _ (List.getElem?_eq_getElem hk) heq
          obtain ⟨asrc, hasrc, hasrc_nz, -⟩ := assigned_source_spec s.nd inv.own_len_le
            (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
          rw [hasrc, Std.bind_ok] at hrn'
          by_cases ha0 : asrc = 0#u128
          · rw [ite_eq_left ha0, ok.injEq] at hrn'; subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
          · rw [ite_eq_right ha0] at hrn'
            have hass_ex : ∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Assigned := by
              obtain ⟨o, ho_mem, ho_st, _⟩ := hasrc_nz ha0
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho_mem
              have h4v : (4#usize).val = 4 := rfl
              have hi_lt : i < s.nd.own_len.val := by
                have := inv.own_len_le; rw [List.length_take, s.nd.own.property] at hi; omega
              exact ⟨i, hi_lt, _, by rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s.nd.own.property]; have := inv.own_len_le; omega)], ho_st⟩
            obtain ⟨bcr, -, hrn'⟩ := result_bind_eq_ok hrn'
            cases bcr with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn'; subst hrn'
              exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
            | true =>
            simp only [↓reduceIte] at hrn'
            obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s.nd
            obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by have := hacv.2; omega)))
            rw [hac_eq, Std.bind_ok, hac1, Std.bind_ok] at hrn'
            by_cases hge : ac1 ≥ 8#usize
            · rw [ite_eq_left hge, ok.injEq] at hrn'; subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
            · rw [ite_eq_right hge] at hrn'
              have hac_lt7 : activeCount s.nd.cache.val + 1 < 8 := by
                have hnot8 : ¬ (8 ≤ ac1.val) := hge
                have hac1e : ac1.val = ac.val + 1 := by simpa using hac1v
                have := hacv.1; omega
              obtain ⟨v, hv, hv_le, hv_lt, -⟩ := victim_spec s.nd
              rw [hv, Std.bind_ok] at hrn'
              by_cases hv8 : v = 8#usize
              · rw [ite_eq_left hv8, ok.injEq] at hrn'; subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
              · rw [ite_eq_right hv8] at hrn'
                have hv_lt8 : v.val < 8 := by have : v.val ≠ 8 := fun h => hv8 (UScalar.eq_of_val_eq h); omega
                rw [is_router_spec, Std.bind_ok] at hrn'
                let b1 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = addr)
                let rtr : nd.IsRouter := if b1 then .Yes else .No
                have hrtr_eq : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                  dsimp only [rtr]; cases b1 <;> rfl
                rw [hrtr_eq, Std.bind_ok] at hrn'
                have hnud : nd.nud_step none (nd.Event.Send rtr) =
                    ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                  unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
                rw [hnud, Std.bind_ok] at hrn'
                change discovery.Link.apply6 Mem s s.now addr
                  (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                  { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s_r at hrn'
                obtain ⟨m_a, hm_a⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
                obtain ⟨sa, es_a, qa, happa, _, hpost_a, _, _, inv_a⟩ := LinkLayerNdCore.apply6_spec inv addr
                  (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                  { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No m_a hm_a
                  h0 hm (fun _ _ _ => h1)
                  ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
                  (fun _ _ _ _ => by simp [nd.NO_ACTIONS])
                  (by simp [nd.NO_ACTIONS])
                  (fun _ _ _ _ => hac_lt7)
                  (fun _ nb hnb heq => absurd heq (habs_addr nb hnb))
                  (fun _ _ _ => let ⟨nbv, hnbv, hcond⟩ := hv_lt hv_lt8; ⟨nbv, List.mem_of_getElem? hnbv, hcond⟩)
                  false (fun _ row hmem heq _ => absurd heq (habs_addr row hmem))
                rw [happa, ok.injEq] at hrn'; subst hrn'
                obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost_a.2.2.2.2.2.1 _ rfl
                obtain ⟨en', hen'_eq, hnb'_entry, _, hnb'_want⟩ := hpost_a.2.2.2.1 nb' hnb'_mem hnb'_addr
                have hwn_mc : nb'.want_ns = .Multicast := hnb'_want hass_ex (by simp [nd.NO_ACTIONS])
                have hnb'_live : nb'.failed = false := by
                  cases hfl : nb'.failed
                  · rfl
                  · have := (inv_a.cache_failed nb' hnb'_mem (hnb'_addr ▸ h0) hfl).2.1
                    rw [hwn_mc] at this; cases this
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'_mem
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnb'_addr ▸ h0, Or.inr ⟨hnb'_live, Or.inl ?_⟩⟩
                rw [hnb'_entry]; cases hen'_eq; rfl
    exact hact_direct
  · exact Or.inr (Or.inr ⟨i, by rw [hs'_eq]; exact hi, o, by rw [hs'_eq]; exact ho, ht⟩)

/-- `prune_owed_loop0` preserves `HasActiveOrTentative`. -/
private theorem prune_owed_loop0_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      HasActiveOrTentative s → HasActiveOrTentative s' := by
  intro m; induction m with
  | zero =>
    intro s s' q inv k hk hm hloop hhat
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hloop
    have : s = s' := by cases s; cases s'; simp only [Prod.mk.injEq] at hloop; rcases hloop with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this; exact hhat
  | succ m ih =>
    intro s s' q inv k hk hm hloop hhat
    have hlt : k < s.owed_len := by scalar_tac
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx8 : idx.val < 8 := by have h8 : (8#usize).val = 8 := rfl; rw [h8] at hidxv; omega
    obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1e : k1.val = k.val + 1 := by simpa using hk1v
    rw [discovery.Link.prune_owed_loop0.eq_1] at hloop
    simp only [ite_eq_left hlt, hidx, Std.bind_ok, bind_tc_ok,
      mem_owed_ref, array_as_ref_eq, hitem] at hloop
    cases item with
    | Arp _ =>
      rw [Std.bind_ok, hk1, Std.bind_ok] at hloop
      exact ih inv k1 (by omega) (by omega) hloop hhat
    | Nd out =>
      dsimp only at hloop
      obtain ⟨oe, hoe, -⟩ := entry_spec s.nd out.destination
      rw [hoe, Std.bind_ok] at hloop
      by_cases hcond : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oe) = true
      · simp only [hcond, ↓reduceIte] at hloop
        obtain ⟨s1, -, q1, hrn, -, -, hs1_now, _, _, hs1_olen, _, _, inv1⟩ := resolve6_now_spec inv out.destination
        rw [hrn, Std.bind_ok, hk1, Std.bind_ok] at hloop
        have hhat1 := resolve6_now_preserves_hasActiveOrTentative inv out.destination hrn hhat
        exact ih inv1 k1 (by rw [hs1_olen]; omega) (by rw [hs1_olen]; omega) (hs1_now ▸ hloop) hhat1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hk1] at hloop
        exact ih inv k1 (by omega) (by omega) hloop hhat

/-- `prune_owed` preserves `HasActiveOrTentative`. -/
private theorem prune_owed_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  have hphase1 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ StateInv c s1 q1 ∧ HasActiveOrTentative s1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, inv1⟩ := LinkLayerNdCore.timers_spec inv hdue
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
        timers_preserves_hasActiveOrTentative inv hdue htim hhat⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hhat⟩
  obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hhat1⟩ := hphase1
  obtain ⟨s2, -, q2, hexp, -, -, hs2_eq, -, hnoexp2, -, inv2⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hhat2 : HasActiveOrTentative s2 := by
    have hnow2 : s2.now = s1.now := by rw [hs2_eq]
    have hnd2 : s2.nd = s1.nd := by rw [hs2_eq]
    rcases hhat1 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
    · exact Or.inl (by rw [hs2_eq]; exact h1)
    · exact Or.inr (Or.inl ⟨j, hj8, n, by rw [hnd2]; exact hn_get, hnz, by simpa [IsLiveActive, hnow2, hnd2] using hlive⟩)
    · exact Or.inr (Or.inr ⟨i, by rw [hnd2]; exact hi, o, by rw [hnd2]; exact ho, ht⟩)
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
  obtain ⟨s3, -, q3, hloop0, -, -, hs3_now, hs3_owed, hs3_os, hs3_ol, hloop0_f, inv3⟩ :=
    prune_owed_loop0_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hhat3 := prune_owed_loop0_preserves_hasActiveOrTentative s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp) hloop0 hhat2
  obtain ⟨s4, -, -, hloop1, -, -, hs4_eq, _, _, _, _, _⟩ :=
    prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (by simp)
      (fun out hout t0 ht0 => by
        rw [hs3_now, hs2_now, ← hs1_now]
        exact hnoexp2 out (by rwa [← hs3_owed, ← hs3_os, ← hs3_ol]) t0 ht0)
      (fun hmax quiet out hout hne => by
        obtain ⟨hs3_s2, hcache3⟩ := hloop0_f.2.2.2.2.2.2.2.2.2 hmax
        rw [hs3_s2] at hout ⊢
        exact hcache3 quiet out (by simpa using hout) hne)
      (fun _ h => by simp at h)
  unfold discovery.Link.prune_owed at hpr
  rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp, Std.bind_ok, mem_owed_ref,
    Std.bind_ok, hlen8] at hpr
  dsimp only at hpr
  rw [hs1_now, ← hs2_now, hloop0, Std.bind_ok] at hpr
  simp only [uncurry_apply_pair, hloop1, Std.bind_ok, ok.injEq] at hpr
  have hs4_repack : ({
      medium := s3.medium, address := s3.address, addresses := s3.addresses,
      addresses_len := s3.addresses_len, ipv4_broadcasts := s3.ipv4_broadcasts,
      neighbours := s3.neighbours, keep_ms := s3.keep_ms,
      nd := s3.nd, owed := s4.owed, owed_start := s3.owed_start, owed_len := s3.owed_len,
      owed_up := s3.owed_up, owed_up_start := s3.owed_up_start, owed_up_len := s3.owed_up_len,
      now := s3.now, due := s3.due, unheld_since := s3.unheld_since, arp_due := s3.arp_due } : ArrayLink) = s4 := by
    rw [hs4_eq]
  rw [hs4_repack] at hpr; subst hpr
  have hnow4 : s4.now = s3.now := by rw [hs4_eq]
  have hnd4 : s4.nd = s3.nd := by rw [hs4_eq]
  rcases hhat3 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl (by rw [hs4_eq]; exact h1)
  · exact Or.inr (Or.inl ⟨j, hj8, n, by rw [hnd4]; exact hn_get, hnz, by simpa [IsLiveActive, hnow4, hnd4] using hlive⟩)
  · exact Or.inr (Or.inr ⟨i, by rw [hnd4]; exact hi, o, by rw [hnd4]; exact ho, ht⟩)

/-- `linkLayer.prepare s s.now = ok (none, s'')` preserves `StateInv` (modulo `q''`) and `HasActiveOrTentative`
and gives `∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max`. -/
private theorem prepare_none_wake_ne_max_of_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s'' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hhat : HasActiveOrTentative s)
    (hprep : linkLayer.prepare s s.now = ok (none, s'')) :
    ∃ w : U64, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now = ok (none, s'') at hprep
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  have hng : ¬ (s.now > s.now) := by scalar_tac
  have hs_id : ({ s with now := if s.now > s.now then s.now else s.now } : ArrayLink) = s := by
    simp only [hng, ↓reduceIte]
  rw [hs_id] at hprep
  -- Phase 1: `timers`
  have hphase1 : ∃ s2 q2,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s2 ∧
      s2.now = s.now ∧ StateInv c s2 q2 ∧ HasActiveOrTentative s2 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s2, -, q2, htim, -, -, hs2_now, _, _, inv2⟩ := LinkLayerNdCore.timers_spec inv hdue
      exact ⟨s2, q2, by rw [ite_eq_left hdue]; exact htim, hs2_now, inv2,
        timers_preserves_hasActiveOrTentative inv hdue htim hhat⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hhat⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2, hhat2⟩ := hphase1
  rw [hs2_exec, Std.bind_ok] at hprep
  -- Phase 2: `prune_owed`
  have hphase2 : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s.now else ok s2) = ok s3 ∧
      s3.now = s.now ∧ StateInv c s3 q3 ∧ HasActiveOrTentative s3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, -, q3, hpr, -, -, hs3_now, _, _, _, _, inv3⟩ := LinkLayerNdCore.prune_owed_spec inv2
      exact ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, hs3_now.trans hs2_now, inv3,
        prune_owed_preserves_hasActiveOrTentative inv2 hpr hhat2⟩
    · exact ⟨s2, q2, by rw [ite_eq_right hpos], hs2_now, inv2, hhat2⟩
  obtain ⟨s3, q3, hs3_exec, hs3_now, inv3, hhat3⟩ := hphase2
  rw [hs3_exec, Std.bind_ok] at hprep
  obtain ⟨ready, hready, -⟩ := LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  rw [hready, Std.bind_ok] at hprep
  by_cases hreq_eq : ready = s3.owed_len
  · rw [ite_eq_left hreq_eq] at hprep
    -- Both branches (`s.now ≥ s3.due` and `¬ s.now ≥ s3.due`) end with optional `due := next_due` + optional `request_header = none`!
    -- Helper: finishing from any `s4` with `StateInv c s4 q3` and `HasActiveOrTentative s4`
    have hfinish : ∀ (s4 : ArrayLink), StateInv c s4 q3 → HasActiveOrTentative s4 →
        (if s.now < s4.arp_due then ok (none, s4) else Link.request_header Mem s4) = ok (none, s'') →
        ∃ w : U64, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
      intro s4 inv4 hhat4 htail
      by_cases harp : s.now < s4.arp_due
      · rw [ite_eq_left harp, ok.injEq, Prod.mk.injEq] at htail
        obtain ⟨-, rfl⟩ := htail; exact wake_ne_max_of_hasActiveOrTentative inv4 hhat4
      · rw [ite_eq_right harp] at htail
        have hreq_none := request_header_none_exact inv4 htail
        have hs''_eq := hreq_none.fields
        have hquiet_s'' := hreq_none.quiet
        obtain ⟨off, w, -, hw, -, hw_eq, -⟩ := wake_eval s'' (by rw [hs''_eq]; exact inv4.owed_start_lt) (by rw [hs''_eq]; exact inv4.owed_len_le)
        obtain ⟨off4, w4, -, hw4, -, hw4_eq, -⟩ := wake_eval s4 inv4.owed_start_lt inv4.owed_len_le
        obtain ⟨w4', hw4', hne4⟩ := wake_ne_max_of_hasActiveOrTentative inv4 hhat4
        rw [hw4, ok.injEq] at hw4'; subst hw4'
        have hs4_due_lt : s4.owed_up_len.val > 0 ∨ s4.due.val < U64.max := by
          rcases hhat4 with hup | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent⟩
          · exact Or.inl hup
          · right
            have hn := List.mem_of_getElem? hn_get
            have hdb := inv4.due_bound.2.2.1 n hn hnz
            rcases hlive with ⟨hfl, _⟩ | ⟨hnf, hlive⟩
            · have := (inv4.cache_failed n hn hnz hfl).2.2; omega
            · have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe :=
                hlive.imp_right (fun h => h.imp_right (fun h2 => h2.1))
              by_cases hwn : n.want_ns = .Nothing
              · have hdl := (inv4.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1 hnf
                have hlt : n.deadline.val < U64.max := by
                  rw [hdl]; unfold cacheDeadline
                  rcases hact with h | h | h <;> simp only [h, hwn] <;> (unfold activeAt; have := u64_max_nat; omega)
                omega
              · have := hdb.2 hwn; unfold activeAt at this; have := u64_max_nat; omega
          · right; have hdb := inv4.due_bound.2.1 i hi o ho htent
            have hdad := inv4.own_dad_inv i hi o ho htent
            have hlt : o.deadline.val < U64.max := by
              have hle1 : o.dad.sent.val ≤ 1 := hdad.1
              by_cases hs0 : o.dad.sent.val = 0
              · rw [(hdad.2.2.2.1 hs0).2]; unfold activeAt; have := u64_max_nat; omega
              · rw [(hdad.2.2.2.2 (by omega)).2.2]; unfold activeAt; have := u64_max_nat; omega
            omega
        refine ⟨w, hw, ?_⟩
        rw [hw_eq]
        split_ifs with h1 h2
        · have h0 : (0#u64).val = 0 := rfl; have := u64_max_nat; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hs''_up0 : s''.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s''.owed_up_len.val) := fun h => hng h
            omega
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hquiet_s'' hs''_up0]
          have hup0 : s4.owed_up_len.val = 0 := by rw [← hup_eq]; exact hs''_up0
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          have : s''.arp_due.val < s''.due.val := h2; rw [hdue_eq] at this; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hs''_up0 : s''.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s''.owed_up_len.val) := fun h => hng h
            omega
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hquiet_s'' hs''_up0]
          have hup0 : s4.owed_up_len.val = 0 := by rw [← hup_eq]; exact hs''_up0
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          rw [hdue_eq]; omega
    by_cases hdue3 : s.now ≥ s3.due
    · rw [ite_eq_left hdue3] at hprep
      obtain ⟨len, hlen, hprep⟩ := result_bind_eq_ok hprep
      by_cases hpos : len > 0#usize
      · rw [ite_eq_left hpos, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      · rw [ite_eq_right hpos] at hprep
        obtain ⟨d4, hd4, hd4_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        rw [hd4, Std.bind_ok] at hprep
        let s4 : ArrayLink := { s3 with due := d4 }
        have inv4 : StateInv c s4 q3 :=
          { inv3 with due_bound := hd4_bound }
        exact hfinish s4 inv4 hhat3 hprep
    · rw [ite_eq_right hdue3] at hprep
      exact hfinish s3 inv3 hhat3 hprep
  · rw [ite_eq_right hreq_eq] at hprep
    -- `else` branch always returns `ok (some _, _)` (or error), never `ok (none, _)`!
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok] at hprep
    obtain ⟨idx, -, hprep⟩ := result_bind_eq_ok hprep
    obtain ⟨o, -, hprep⟩ := result_bind_eq_ok hprep
    obtain ⟨l, -, hprep⟩ := result_bind_eq_ok hprep
    rw [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1

/-- Helper: `has_tentative` returns `ok true` iff some own address `< own_len` is `.Tentative`. -/
private theorem has_tentative_true_iff (n : ArrayNd) (hown : n.own_len.val ≤ 4) :
    nd.Nd.has_tentative Mem n = ok true ↔
      ∃ i < n.own_len.val, ∃ o, n.own.val[i]? = some o ∧ o.state = .Tentative := by
  obtain ⟨sl, hsl, hslv, hsll⟩ := owned_spec n hown
  have hsl_len : sl.val.length = n.own_len.val := by rw [hslv, List.length_take, own_len_4]; omega
  have hloop : ∀ (k : Nat) (i : Usize), sl.val.length - i.val = k → i.val ≤ sl.val.length →
      ∃ b : Bool, nd.Nd.has_tentative_loop sl i = ok b ∧
        (b = true ↔ ∃ j, i.val ≤ j ∧ j < sl.val.length ∧ ∃ o, sl.val[j]? = some o ∧ o.state = .Tentative) := by
    intro k; induction k with
    | zero =>
      intro i hk hle
      refine ⟨false, ?_, by simp; intro j hj1 hj2; omega⟩
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_right (show ¬ (i < sl.len) by simp [Slice.len, Slice.length]; scalar_tac)]
    | succ k ih =>
      intro i hk hle
      have hlt : i < sl.len := by simp [Slice.len, Slice.length]; scalar_tac
      obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl i (by simp [Slice.length]; omega))
      have ho_get : sl.val[i.val]? = some o := by rw [List.getElem?_eq_getElem (by omega), hov]
      cases hst : o.state with
      | Tentative =>
        refine ⟨true, ?_, by simp; exact ⟨i.val, le_refl _, by omega, o, ho_get, hst⟩⟩
        rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho, Std.bind_ok]; simp [hst]
      | Assigned | Duplicate =>
        obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have hi1e : i1.val = i.val + 1 := by simpa using hi1v
        obtain ⟨b, hb, hbi⟩ := ih i1 (by omega) (by omega)
        refine ⟨b, ?_, ?_⟩
        · rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho, Std.bind_ok]; simp only [hst, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hi1]; exact hb
        · rw [hbi]; constructor
          · rintro ⟨j, hj1, hj2, o', ho', ht'⟩; exact ⟨j, by omega, hj2, o', ho', ht'⟩
          · rintro ⟨j, hj1, hj2, o', ho', ht'⟩
            by_cases hje : j = i.val
            · subst hje; rw [ho_get, Option.some.injEq] at ho'; subst ho'; rw [hst] at ht'; cases ht'
            · exact ⟨j, by omega, hj2, o', ho', ht'⟩
  unfold nd.Nd.has_tentative; rw [hsl, Std.bind_ok]
  obtain ⟨b, hb, hbi⟩ := hloop sl.val.length 0#usize (by simp) (Nat.zero_le _)
  rw [hb, ok.injEq, hbi]
  constructor
  · rintro ⟨j, _, hj2, o, ho, ht⟩
    rw [hslv, List.getElem?_take_of_lt (by omega)] at ho
    exact ⟨j, by omega, o, ho, ht⟩
  · rintro ⟨j, hj, o, ho, ht⟩
    exact ⟨j, Nat.zero_le _, by omega, o, by rw [hslv, List.getElem?_take_of_lt hj]; exact ho, ht⟩

/-- `timers` preserves any live `.Stale` or `.Reachable` neighbor cache entry at its slot. -/
private theorem timers_preserves_inactive {c : _root_.Link.Calls.Config}
    {s s1 : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers Mem s s.now = ok s1)
    {k : Nat} (hk8 : k < 8) {nb : nd.Neighbour6}
    (hnb : s.nd.cache.val[k]? = some nb) (hnz : nb.address ≠ 0#u128)
    (hn_live : nb.failed = false)
    (hstale : nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) :
    ∃ nb1, s1.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
      (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
  obtain ⟨s0, -, q0, hl0, hs0_eq, _, _, _, _, inv0⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hs0_now : s0.now = s.now := by rw [hs0_eq]
  have hs0_cache : s0.nd.cache = s.nd.cache := by rw [hs0_eq]
  obtain ⟨s2, hl1, hcp2, hs2_now, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    timers_loop1_quiescent_pure 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
  have hl1_stale : ∀ (m : Nat) (x : ArrayLink) (hcp : CachePure x) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (∃ nb0, x.nd.cache.val[k]? = some nb0 ∧ nb0.address = nb.address ∧ nb0.failed = false ∧
        (nb0.entry.reach = .Stale ∨ nb0.entry.reach = .Reachable)) →
      ∀ (y : ArrayLink), discovery.Link.timers_loop1 Mem x x.now pl =
        ok (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
            y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
            y.now, y.due, y.unheld_since, y.arp_due) →
      ∃ nb1, y.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
        (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
    intro m; induction m with
    | zero =>
      intro x _ pl hle hm hxk y hy
      have hnot : ¬ (pl < 8#usize) := fun h => by have : pl.val < 8 := h; omega
      rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_right hnot, ok.injEq] at hy
      have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hy; rcases hy with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
      subst this; exact hxk
    | succ m ih =>
      intro x hcp pl hle hm hxk y hy
      obtain ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ := hxk
      have hpl8 : pl.val < 8 := by omega
      have hlt : pl < 8#usize := hpl8
      obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
      have hn_get : x.nd.cache.val[pl.val]? = some n := by
        rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
      obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.2.2.1
      obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
      have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
      rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt,
        mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hy
      by_cases hnz_n : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz_n]
        cases hwn : n.want_ns with
        | Nothing =>
          have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
          simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
            not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq] at hy
          by_cases hdl : n.deadline ≤ x.now
          · simp only [decide_eq_true hdl, ↓reduceIte] at hy
            obtain ⟨x1, hnt, hcp1, hx1_now, _, _, _, _, _, hx1_oth, _, _, _, _, _, _⟩ :=
              neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz_n hwn
            rw [hnt, Std.bind_ok, hpl1, Std.bind_ok] at hy
            have hxk1 : ∃ nb1, x1.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
                (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
              by_cases hke : k = pl.val
              · subst hke
                rw [hxk0, Option.some.injEq] at hn_get; subst hn_get
                obtain ⟨nb1, hnb1, hnb1a, hnb1l, hnb1r⟩ :=
                  neighbour_timer_inactive_slot x hcp pl hpl8 nb0 hxk0 hnz_n hnb0l hwn hnb0r x1 hnt
                exact ⟨nb1, hnb1, hnb1a.trans hnb0a, hnb1l, hnb1r⟩
              · exact ⟨nb0, by rw [hx1_oth k hk8 hke]; exact hxk0, hnb0a, hnb0l, hnb0r⟩
            exact ih x1 hcp1 pl1 (by omega) (by omega) hxk1 y (hx1_now ▸ hy)
          · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
            exact ih x hcp pl1 (by omega) (by omega) ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ y hy
        | Multicast | Unicast =>
          obtain ⟨hn_live_n, hrc_ip⟩ := hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz_n (by rw [hwn]; intro h; cases h)
          have hkne : k ≠ pl.val := by
            intro hke; subst hke; rw [hxk0, Option.some.injEq] at hn_get; subst hn_get
            rcases hrc_ip with h | h <;> rcases hnb0r with h' | h' <;> rw [h'] at h <;> cases h
          by_cases ha0 : asrc = 0#u128
          · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
            have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
              rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
            obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
            have hentry_n : entry = n := by rw [hentry_eq]; simp only [Array.val_to_slice] at hnv ⊢; rw [← hnv]
            let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
            have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
              have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by
                rw [hback_val, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
            let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
            simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
              ha0, decide_true, not_false_eq_true, Bool.and_self, mem_cache_mut, array_as_mut_eq,
              hidx_mut, lift, hentry_n] at hy
            rcases hrc_ip with hr | hr <;>
              simp only [hr, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ↓reduceIte, hdl_ns, hpl1,
                not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true] at hy <;>
            ( have hcp1 : CachePure x1 := by
                obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
                refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
                · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                  change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                  rw [hc_val] at hn1 hn2
                  by_cases hip : i = pl.val
                  · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                    rw [List.getElem?_set_ne hij] at hn2
                    exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz_n h2nz
                  · by_cases hjp : j = pl.val
                    · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                      rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                      exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz_n
                    · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                      exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                · intro nb' hnb' hnbz' hnb_live' hnbw'; change nb' ∈ c_arr.val at hnb'; rw [hc_val] at hnb'
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline
                    simp only [nb1, hr, hdl_ns_val]; rfl
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz' hnb_live' hnbw' ⊢
                    exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz' hnb_live' hnbw'
                · intro nb' hnb' hnbz' hnbw'; change nb' ∈ c_arr.val at hnb'; rw [hc_val] at hnb'
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbw'; exact absurd rfl hnbw'
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz' hnbw' ⊢
                    exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz' hnbw'
              have hxk1 : ∃ nb1, x1.nd.cache.val[k]? = some nb1 ∧ nb1.address = nb.address ∧ nb1.failed = false ∧
                  (nb1.entry.reach = .Stale ∨ nb1.entry.reach = .Reachable) := by
                refine ⟨nb0, ?_, hnb0a, hnb0l, hnb0r⟩
                change c_arr.val[k]? = some nb0; rw [hc_val, List.getElem?_set_ne (Ne.symm hkne)]; exact hxk0
              exact ih x1 hcp1 pl1 (by omega) (by omega) hxk1 y (by simpa [x1, c_arr, nb1] using hy) )
          · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
              decide_eq_false ha0, not_false_eq_true, decide_true, Bool.and_false, Bool.false_and,
              Bool.false_eq_true, hpl1] at hy
            exact ih x hcp pl1 (by omega) (by omega) ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ y hy
      · have hnz_f : (n.address != 0#u128) = false := by simp [Classical.not_not.mp hnz_n]
        simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
        exact ih x hcp pl1 (by omega) (by omega) ⟨nb0, hxk0, hnb0a, hnb0l, hnb0r⟩ y hy
  have hs2_k := hl1_stale 8 s0 (cachePure_of_stateInv inv0) 0#usize (by decide) rfl
    ⟨nb, hs0_cache ▸ hnb, rfl, hn_live, hstale⟩ s2 hl1
  unfold discovery.Link.timers at htim
  rw [hl0, Std.bind_ok] at htim
  have hs0_repack : ({
      medium := s0.medium, address := s0.address, addresses := s0.addresses,
      addresses_len := s0.addresses_len, ipv4_broadcasts := s0.ipv4_broadcasts,
      neighbours := s0.neighbours, keep_ms := s0.keep_ms,
      nd := {
        own := s0.nd.own, own_len := s0.nd.own_len, cache := s0.nd.cache, routers := s0.nd.routers,
        base_reachable_ms := s0.nd.base_reachable_ms, reachable_ms := s0.nd.reachable_ms,
        retrans_ms := s0.nd.retrans_ms, cur_hop_limit := s0.nd.cur_hop_limit,
        link_mtu := s0.nd.link_mtu, dad_transmits := s0.nd.dad_transmits,
        loopback := s0.nd.loopback, solicitations := s0.nd.solicitations,
        solicit_at := s0.nd.solicit_at, seed := s0.nd.seed, generation := s0.nd.generation,
        dests := s0.nd.dests, enabled := s0.nd.enabled, enabled_at := s0.nd.enabled_at,
        rs_delay := s0.nd.rs_delay, last_rs := s0.nd.last_rs, ns_unheld := s0.nd.ns_unheld,
        dest_next := s0.nd.dest_next }
      owed := s0.owed, owed_start := s0.owed_start, owed_len := s0.owed_len,
      owed_up := s0.owed_up, owed_up_start := s0.owed_up_start, owed_up_len := s0.owed_up_len,
      now := s0.now, due := s0.due, unheld_since := s0.unheld_since, arp_due := s0.arp_due } : ArrayLink) = s0 := by
    cases s0 with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
  simp only [uncurry_apply_pair, hs0_repack, ← hs0_now, hl1, Std.bind_ok] at htim
  obtain ⟨n3, hl2, _, hn3_ownl, hn3_cache, -, -, -, -, -⟩ :=
    timers_loop2_pure 2 s2.nd s0.now 0#usize (by decide) rfl
  rw [hl2, Std.bind_ok] at htim
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s0.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s0.now.val)
    then core.num.U64.MAX else n3.solicit_at
  have hsol_step : (if (((n3.solicit_at ≤ s0.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s0.now.val)) = true
      then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
    dsimp only [sol3]; split_ifs <;> rfl
  rw [h1001, Std.bind_ok, elapsed_spec, Std.bind_ok] at htim
  have h1001v : (1001#u64).val = 1001 := rfl
  rw [h1001v, hsol_step, Std.bind_ok] at htim
  have hs2_repack : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
      neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        loopback := n3.loopback, solicitations := n3.solicitations,
        solicit_at := sol3, seed := n3.seed, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; cases n3; rfl
  obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
    (by change n3.own_len.val ≤ 4; rw [hn3_ownl]; exact hcp2.2.2.1)
  rw [hs2_repack, hd', Std.bind_ok] at htim
  have hs1_eq_d' : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
      neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        loopback := n3.loopback, solicitations := n3.solicitations,
        solicit_at := sol3, seed := n3.seed, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := d', unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 }, due := d' } := by cases s2; cases n3; rfl
  rw [hs1_eq_d', ok.injEq] at htim; subst htim
  obtain ⟨nb1, hnb1, hnb1a, hnb1l, hnb1r⟩ := hs2_k
  exact ⟨nb1, by change n3.cache.val[k]? = some nb1; rw [hn3_cache]; exact hnb1, hnb1a, hnb1l, hnb1r⟩

private def HasHole (cache : Std.Array nd.Neighbour6 8#usize) : Prop :=
  ∃ j < 8, ∃ n, cache.val[j]? = some n ∧ n.address = 0#u128

private def HasInc (cache : Std.Array nd.Neighbour6 8#usize) : Prop :=
  ∃ j < 8, ∃ n, cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧ n.failed = false ∧ n.entry.reach = .Incomplete

private def NotExpiredProbe (now retrans : U64) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Probe → n.want_ns = .Nothing → n.deadline ≤ now →
  n.sent.val < 3 ∨ now.val < n.since.val + retrans.val

private theorem queue_up_preserves_nd_now {s s' : ArrayLink} {b : Bool} {item : OwedUp} {limit : Usize}
    (h : Link.queue_up Mem s item limit = ok (b, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  unfold Link.queue_up at h
  by_cases hlt : s.owed_up_len < limit
  · rw [ite_eq_left hlt] at h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    obtain ⟨_, _, h⟩ := result_bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt, ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩

private theorem owe_up_preserves_nd_now {s s' : ArrayLink} {b : Bool} {item : OwedUp}
    (h : Link.owe_up Mem s item = ok (b, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  unfold Link.owe_up at h
  exact queue_up_preserves_nd_now h

private theorem pop_owed_preserves_nd_now {s s' : ArrayLink} {item : Owed} {k : Usize}
    (hk : k.val < s.owed_len.val)
    (hpop : Link.pop_owed Mem s k = ok (item, s')) :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due ∧ s'.owed_len.val + 1 = s.owed_len.val := by
  unfold Link.pop_owed at hpop
  obtain ⟨_, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨_, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨_, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨⟨_, _⟩, -, hpop⟩ := result_bind_eq_ok hpop
  obtain ⟨l1, hl1, hpop⟩ := result_bind_eq_ok hpop
  have hl1v : l1.val + 1 = s.owed_len.val := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.owed_len) (y := 1#usize) (by scalar_tac))
    rw [hr, ok.injEq] at hl1; subst hl1; have : (1#usize).val = 1 := rfl; omega
  rw [ok.injEq, Prod.mk.injEq] at hpop; rw [← hpop.2]
  exact ⟨rfl, rfl, rfl, hl1v⟩

private theorem drop_owed_na_to_preserves_nd_now {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.drop_owed_na_to_loop Mem x dst sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
    intro m; induction m with
    | zero =>
      intro x y sz k hle hm hl
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact ⟨hl.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    | succ m ih =>
      intro x y sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.drop_owed_na_to_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨idx, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨b, -, hl⟩ := result_bind_eq_ok hl
      cases b with
      | true =>
        simp only [↓reduceIte] at hl
        obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
        have hp := pop_owed_preserves_nd_now hlt hpop
        have hrec := ih x1 y sz k (by omega) (by omega) hl
        exact ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.trans hp.2.2.1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        have hk1v : k1.val = k.val + 1 := by
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
        exact ih x y sz k1 (by omega) (by omega) hl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop s.owed_len.val s _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem resolve_owed_na_preserves_nd_now {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.nd = s.nd ∧ s'.now = s.now ∧ s'.due = s.due := by
  have hloop : ∀ (m : Nat) (x y : ArrayLink) (link : Std.Array U8 6#usize) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.resolve_owed_na_loop Mem x now dst link sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
    intro m; induction m with
    | zero =>
      intro x y link sz k hle hm hl
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact ⟨hl.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    | succ m ih =>
      intro x y link sz k hle hm hl
      have hlt : k < x.owed_len := by scalar_tac
      rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨idx, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      cases item with
      | Arp _ =>
        dsimp only at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        have hk1v : k1.val = k.val + 1 := by
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
        exact ih x y link sz k1 (by omega) (by omega) hl
      | Nd out =>
        dsimp only at hl
        by_cases hdst : out.destination = dst
        · rw [ite_eq_left hdst] at hl
          obtain ⟨⟨_, expired⟩, -, hl⟩ := result_bind_eq_ok hl
          simp only [uncurry_apply_pair] at hl
          cases expired with
          | true =>
            simp only [↓reduceIte] at hl
            obtain ⟨⟨_, x1⟩, hpop, hl⟩ := result_bind_eq_ok hl
            have hp := pop_owed_preserves_nd_now hlt hpop
            have hrec := ih x1 y link sz k (by omega) (by omega) hl
            exact ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.trans hp.2.2.1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hl
            obtain ⟨⟨_, back⟩, -, hl⟩ := result_bind_eq_ok hl
            obtain ⟨s2, -, hl⟩ := result_bind_eq_ok hl
            obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
            have hk1v : k1.val = k.val + 1 := by
              obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
              rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
            exact ih { x with owed := back s2 } y link sz k1 (by dsimp; omega) (by dsimp; omega) hl
        · rw [ite_eq_right hdst] at hl
          obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
          have hk1v : k1.val = k.val + 1 := by
            obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
          exact ih x y link sz k1 (by omega) (by omega) hl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  by_cases hskip : ((b || decide (s.owed_len = 0#usize)) || decide (dst = nd.ALL_NODES)) = true
  · simp only [hskip, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  · simp only [hskip, ↓reduceIte] at h
    obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
    obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
    rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
    simp only [uncurry_apply_pair, ok.injEq] at h; subst h
    exact hloop s.owed_len.val s _ en.link sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem finish_apply6_cache_slot {s s' : ArrayLink} {now : U64} {at' : Usize} {p : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' p = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ at'.val < 8 ∧
    (∀ j < 8, j ≠ at'.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
    ∃ p', s'.nd.cache.val[at'.val]? = some p' ∧ p'.address = p.address ∧ p'.entry = p.entry ∧ p'.failed = p.failed ∧
      ((p'.want_ns = p.want_ns ∧ p'.since = p.since ∧ p'.sent = p.sent ∧ p'.deadline = p.deadline) ∨
       (p'.since = now ∧ p'.want_ns = .Nothing)) := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨sw, bw⟩, hsw, h⟩ := result_bind_eq_ok h
  obtain ⟨asrc, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨n, e, i1, i2, i3, s1⟩, hbr, h⟩ := result_bind_eq_ok h
  have hbr_prop : n = s.nd ∧ e = p.entry ∧
      ((s1 = p.want_ns ∧ i1 = p.since ∧ i3 = p.sent ∧ i2 = p.deadline) ∨
       (i1 = now ∧ s1 = .Nothing)) := by
    have hsw_eq : sw = p.want_ns := by
      cases hw : p.want_ns <;> rw [hw] at hsw <;> (simp only [ok.injEq, Prod.mk.injEq] at hsw; exact hsw.1.symm)
    split_ifs at hbr
    · obtain ⟨_, -, hbr⟩ := result_bind_eq_ok hbr
      obtain ⟨⟨r, b1⟩, hrb, hbr⟩ := result_bind_eq_ok hbr
      have hr_eq : r = p.entry.reach := by
        cases hr : p.entry.reach <;> rw [hr] at hrb <;> (simp only [ok.injEq, Prod.mk.injEq] at hrb; exact hrb.1.symm)
      obtain ⟨⟨n1, i5⟩, hn1, hbr⟩ := result_bind_eq_ok hbr
      have hn1_eq : n1 = s.nd := by
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hn1
          obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
          obtain ⟨_, -, hn1⟩ := result_bind_eq_ok hn1
          rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hn1_eq, by cases pe : p.entry; simp only [pe] at hr_eq; rw [hr_eq], Or.inr ⟨rfl, rfl⟩⟩
    · simp only [ok.injEq, Prod.mk.injEq] at hbr
      rcases hbr with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, Or.inl ⟨hsw_eq, rfl, rfl, rfl⟩⟩
  rcases hbr_prop with ⟨rfl, rfl, hfields⟩
  simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
  obtain ⟨sl3, hsl3, h⟩ := result_bind_eq_ok h
  have hat8 : at'.val < 8 := by
    by_contra hge
    have hfail : s.nd.cache.to_slice.update at'
        { address := p.address, entry := p.entry, since := i1, deadline := i2, sent := i3, failed := p.failed, want_ns := s1, ns_spaced_from := p.ns_spaced_from } = fail .arrayOutOfBounds := by
      unfold Slice.update; simp [Slice.length, Array.val_to_slice, cache_len_8, hge]
    rw [hfail] at hsl3; simp at hsl3
  obtain ⟨sl3', hsl3', hsl3'v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at'
      { address := p.address, entry := p.entry, since := i1, deadline := i2, sent := i3, failed := p.failed, want_ns := s1, ns_spaced_from := p.ns_spaced_from }
      (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat8))
  rw [hsl3', ok.injEq] at hsl3; subst hsl3
  let p_new : nd.Neighbour6 := { address := p.address, entry := p.entry, since := i1, deadline := i2, sent := i3, failed := p.failed, want_ns := s1, ns_spaced_from := p.ns_spaced_from }
  have hc_val : (arrayMutBack s.nd.cache sl3').val = s.nd.cache.val.set at'.val p_new := by
    have hb : sl3'.val = s.nd.cache.val.set at'.val p_new := by rw [hsl3'v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache sl3' (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  obtain ⟨s_sch, hsch, h⟩ := result_bind_eq_ok h
  rw [schedule_spec, ok.injEq] at hsch; subst hsch
  obtain ⟨b1, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := result_bind_eq_ok h
  have hs2_eq : s2.nd = { s.nd with cache := arrayMutBack s.nd.cache sl3' } ∧ s2.now = s.now := by
    cases b1 with
    | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
      rw [schedule_spec, ok.injEq] at hs2; subst hs2; exact ⟨rfl, rfl⟩
  have hres := resolve_owed_na_preserves_nd_now h
  refine ⟨hres.2.1.trans hs2_eq.2, by rw [hres.1, hs2_eq.1], hat8, ?_, p_new, ?_, rfl, rfl, rfl, hfields⟩
  · intro j hj8 hne
    rw [hres.1, hs2_eq.1]; change (arrayMutBack s.nd.cache sl3').val[j]? = _
    rw [hc_val, List.getElem?_set_ne (Ne.symm hne)]
  · rw [hres.1, hs2_eq.1]; change (arrayMutBack s.nd.cache sl3').val[at'.val]? = some p_new
    rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hat8)]

private theorem apply6_pre_nd {s s1 : ArrayLink} {address : U128} {b : Bool}
    (hs1 : (if b = true then discovery.Link.remove_router Mem s address else ok s) = ok s1) :
    s1.nd.cache = s.nd.cache ∧ s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.now = s.now ∧ s1.due = s.due := by
  cases b with
  | true =>
    simp only [↓reduceIte] at hs1
    obtain ⟨sr, hsr, hsr_eq, _, _⟩ := remove_router_spec s address
    rw [hsr, ok.injEq] at hs1; subst hs1; rw [hsr_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fail_resolution6_not_expired {s s' : ArrayLink} {now : U64} {address : U128}
    (hnz : address ≠ 0#u128)
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    (s'.nd.cache = s.nd.cache ∨
      ∃ p < 8, (∀ j < 8, j ≠ p → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∃ nb0, s.nd.cache.val[p]? = some nb0 ∧ nb0.address ≠ 0#u128) ∧
        ∃ nb', s'.nd.cache.val[p]? = some nb' ∧ nb'.failed = true) := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨b, s1⟩, howe, h⟩ := result_bind_eq_ok h
  have ho := queue_up_preserves_nd_now howe
  cases b with
  | false =>
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
    exact ⟨ho.2.1, by rw [ho.1], Or.inl (by rw [ho.1])⟩
  | true =>
    simp only [uncurry_apply_pair, ↓reduceIte] at h
    obtain ⟨s2, hdrop, h⟩ := result_bind_eq_ok h
    have hd := drop_owed_na_to_preserves_nd_now hdrop
    obtain ⟨pl, hpl, hpl_le, _, hpl_lt, _⟩ := place_spec s2.nd address
    rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at h
    by_cases hlt : pl < 8#usize
    · rw [ite_eq_left hlt] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨dl, -, h⟩ := result_bind_eq_ok h
      simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s2.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hlt))
      rw [hidx_mut, Std.bind_ok, uncurry_apply_pair, schedule_spec, ok.injEq] at h; subst h
      let nb1 : nd.Neighbour6 := { entry with deadline := dl, failed := true }
      have hc_val : (arrayMutBack s2.nd.cache (back_mut nb1)).val = s2.nd.cache.val.set pl.val nb1 := by
        have hb : (back_mut nb1).val = s2.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val s2.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
      obtain ⟨_, nb0, hnb0_get, hnb0_a⟩ := hpl_lt hlt
      refine ⟨hd.2.1.trans ho.2.1, by change s2.nd.retrans_ms = _; rw [hd.1, ho.1], Or.inr ⟨pl.val, hlt, ?_, ?_, nb1, ?_, rfl⟩⟩
      · intro j hj8 hne
        change (arrayMutBack s2.nd.cache (back_mut nb1)).val[j]? = _
        rw [hc_val, List.getElem?_set_ne (Ne.symm hne), hd.1, ho.1]
      · exact ⟨nb0, by rw [hd.1, ho.1] at hnb0_get; exact hnb0_get, hnb0_a ▸ hnz⟩
      · change (arrayMutBack s2.nd.cache (back_mut nb1)).val[pl.val]? = some nb1
        rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hlt)]
    · rw [ite_eq_right hlt, ok.injEq] at h; subst h
      exact ⟨hd.2.1.trans ho.2.1, by rw [hd.1, ho.1], Or.inl (by rw [hd.1, ho.1])⟩

private theorem apply6_none_makes_hole {s s' : ArrayLink} {now : U64} {address : U128}
    {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hnu : actions.queued ≠ .Unreachable)
    (hin : ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = address)
    (h : discovery.Link.apply6 Mem s now address none actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ HasHole s'.nd.cache := by
  unfold discovery.Link.apply6 at h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hpre := apply6_pre_nd hs1
  obtain ⟨bq, hbq, h⟩ := result_bind_eq_ok h
  have hbq_f : bq = false := by
    cases hq : actions.queued with
    | Keep | Send => simp only [hq, ok.injEq] at hbq; exact hbq.symm
    | Unreachable => exact absurd hq hnu
  subst hbq_f
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, hpl, hpl_le, _, _, hpl_ge⟩ := place_spec s1.nd address
  have hpl_lt : pl < 8#usize := by
    by_contra hge
    have hpl8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hge; omega
    obtain ⟨k, hk8, nb, hnb, hnba⟩ := hin
    exact hpl_ge hnz k (by omega) nb (hpre.1.symm ▸ hnb) hnba
  rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left hpl_lt] at h
  simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at h
  obtain ⟨ev, -, h⟩ := result_bind_eq_ok h
  simp only [note_ns_evicted_spec, Std.bind_ok, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair] at h
  obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s1.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
      (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl_lt))
  rw [hsl2, Std.bind_ok, ok.injEq] at h; subst h
  have hc_val : (arrayMutBack s1.nd.cache sl2).val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
    have hb' : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s1.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
  refine ⟨hpre.2.2.1, hpre.2.1, pl.val, hpl_lt, nd.NO_NEIGHBOUR6, ?_, by simp [nd.NO_NEIGHBOUR6]⟩
  change (arrayMutBack s1.nd.cache sl2).val[pl.val]? = some nd.NO_NEIGHBOUR6
  rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl_lt)]

private theorem apply6_some_inc_makes_inc {s s' : ArrayLink} {now : U64} {address : U128}
    {en : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hinc : en.reach = .Incomplete)
    (hrr : actions.routers = .Keep) (hq : actions.queued = .Keep)
    (h : discovery.Link.apply6 Mem s now address (some en) actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.owed_len = s.owed_len ∧
    ((s'.nd.cache = s.nd.cache ∧ s'.due = s.due ∧ ∀ v, nd.Nd.victim Mem s.nd = ok v → v = 8#usize) ∨ HasInc s'.nd.cache) := by
  unfold discovery.Link.apply6 at h
  simp only [hrr, hq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, hpl, hpl_le, _, _, _⟩ := place_spec s.nd address
  rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at h
  have finish_inc : ∀ (s4 : ArrayLink) (at1 : Usize) (p : nd.Neighbour6),
      s4.now = s.now → s4.nd.retrans_ms = s.nd.retrans_ms → s4.owed_len = s.owed_len →
      p.address = address → p.entry = en → p.failed = false →
      discovery.Link.finish_apply6 Mem s4 now at1 p = ok s' →
      s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.owed_len = s.owed_len ∧
      ((s'.nd.cache = s.nd.cache ∧ s'.due = s.due ∧ ∀ v, nd.Nd.victim Mem s.nd = ok v → v = 8#usize) ∨ HasInc s'.nd.cache) := by
    intro s4 at1 p hs4_now hs4_ret hs4_ol hp_a hp_e hp_f hf
    obtain ⟨hf_now, hf_ret, hat8, _, p', hp'_get, hp'_addr, hp'_en, hp'_f, _⟩ := finish_apply6_cache_slot hf
    have hf_ol : s'.owed_len = s4.owed_len := by
      unfold discovery.Link.finish_apply6 at hf
      obtain ⟨⟨_, _⟩, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨_, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨⟨_, e, _, _, _, _⟩, hbr, hf⟩ := result_bind_eq_ok hf
      have he_inc : e.reach = .Incomplete := by
        split_ifs at hbr
        · obtain ⟨_, -, hbr⟩ := result_bind_eq_ok hbr
          obtain ⟨⟨r, _⟩, hrb, hbr⟩ := result_bind_eq_ok hbr
          obtain ⟨⟨_, _⟩, -, hbr⟩ := result_bind_eq_ok hbr
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hbr
          have hr_eq : r = p.entry.reach := by
            cases hr : p.entry.reach <;> rw [hr] at hrb <;> (simp only [ok.injEq, Prod.mk.injEq] at hrb; exact hrb.1.symm)
          rw [← hbr.2.1, hr_eq, hp_e, hinc]
        · simp only [ok.injEq, Prod.mk.injEq] at hbr; rw [← hbr.2.1, hp_e, hinc]
      obtain ⟨⟨_, _⟩, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨_, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨s_sch, hsch, hf⟩ := result_bind_eq_ok hf
      rw [schedule_spec, ok.injEq] at hsch; subst hsch
      obtain ⟨b1, -, hf⟩ := result_bind_eq_ok hf
      obtain ⟨s2, hs2, hf⟩ := result_bind_eq_ok hf
      have hs2_ol : s2.owed_len = s4.owed_len := by
        cases b1 with
        | true => simp only [↓reduceIte, ok.injEq] at hs2; subst hs2; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs2
          obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
          obtain ⟨_, -, hs2⟩ := result_bind_eq_ok hs2
          rw [schedule_spec, ok.injEq] at hs2; subst hs2; rfl
      unfold discovery.Link.resolve_owed_na at hf
      simp only [he_inc, Std.bind_ok, Bool.true_or, ↓reduceIte, ok.injEq] at hf; subst hf; exact hs2_ol
    exact ⟨hf_now.trans hs4_now, hf_ret.trans hs4_ret, hf_ol.trans hs4_ol,
      Or.inr ⟨at1.val, hat8, p', hp'_get, hp'_addr ▸ hp_a ▸ hnz, hp'_f.trans hp_f, hp'_en ▸ hp_e ▸ hinc⟩⟩
  by_cases hpl8 : pl = 8#usize
  · rw [ite_eq_left hpl8] at h
    obtain ⟨v, hv, -, -, -⟩ := victim_spec s.nd
    rw [hv, Std.bind_ok] at h
    by_cases hv8 : v = 8#usize
    · rw [ite_eq_left hv8, ok.injEq] at h; subst h
      exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, fun v' hv' => by rw [hv, ok.injEq] at hv'; exact hv'.symm.trans hv8⟩⟩
    · rw [ite_eq_right hv8] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
      have hs3_p : s3.now = s.now ∧ s3.nd.retrans_ms = s.nd.retrans_ms ∧ s3.owed_len = s.owed_len := by
        split_ifs at hs3
        · rw [note_ns_evicted_spec, ok.injEq] at hs3; subst hs3; exact ⟨rfl, rfl, rfl⟩
        · rw [ok.injEq] at hs3; subst hs3; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h
      exact finish_inc s3 v _ hs3_p.1 hs3_p.2.1 hs3_p.2.2 rfl rfl rfl h
  · rw [ite_eq_right hpl8] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
    have hs3_p : s3.now = s.now ∧ s3.nd.retrans_ms = s.nd.retrans_ms ∧ s3.owed_len = s.owed_len := by
      split_ifs at hs3
      · rw [note_ns_evicted_spec, ok.injEq] at hs3; subst hs3; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hs3; subst hs3; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h
    exact finish_inc s3 pl _ hs3_p.1 hs3_p.2.1 hs3_p.2.2 rfl rfl rfl h

private theorem apply6_existing_not_expired_gen {s s' : ArrayLink} {now : U64} {address : U128}
    {en : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hnz : address ≠ 0#u128) (hnu : actions.queued ≠ .Unreachable)
    (hin : ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = address)
    (hgood : en.reach ≠ .Probe ∨ actions.solicit = .Unicast)
    (h : discovery.Link.apply6 Mem s now address (some en) actions confirmed = ok s') :
    s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    ∃ p < 8,
      (∀ j < 8, j ≠ p → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (∃ nb0, s.nd.cache.val[p]? = some nb0 ∧ nb0.address ≠ 0#u128) ∧
      ∃ nb', s'.nd.cache.val[p]? = some nb' ∧ (0 < s.nd.retrans_ms.val → NotExpiredProbe now s.nd.retrans_ms nb') := by
  unfold discovery.Link.apply6 at h
  obtain ⟨b, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
  have hpre := apply6_pre_nd hs1
  obtain ⟨bq, hbq, h⟩ := result_bind_eq_ok h
  have hbq_f : bq = false := by
    cases hq : actions.queued with
    | Keep | Send => simp only [hq, ok.injEq] at hbq; exact hbq.symm
    | Unreachable => exact absurd hq hnu
  subst hbq_f
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨pl, hpl, hpl_le, _, hpl_lt_spec, hpl_ge⟩ := place_spec s1.nd address
  have hpl_ne8 : pl ≠ 8#usize := by
    intro heq
    obtain ⟨k, hk8, nb, hnb, hnba⟩ := hin
    exact hpl_ge hnz k (by rw [heq]; exact hk8) nb (hpre.1.symm ▸ hnb) hnba
  have hpl_lt8 : pl.val < 8 := by have : pl.val ≠ 8 := fun heq => hpl_ne8 (UScalar.eq_of_val_eq heq); omega
  obtain ⟨_, nb0, hnb0_get, hnb0_addr⟩ := hpl_lt_spec hpl_lt8
  rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right hpl_ne8] at h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨s3, hs3, h⟩ := result_bind_eq_ok h
  have hs3_p : s3.nd.cache = s1.nd.cache ∧ s3.now = s1.now ∧ s3.nd.retrans_ms = s1.nd.retrans_ms := by
    split_ifs at hs3
    · rw [note_ns_evicted_spec, ok.injEq] at hs3; subst hs3; exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at hs3; subst hs3; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨want_ns, b3⟩, hwn_m, h⟩ := result_bind_eq_ok h
  obtain ⟨want_ns1, hwn1, h⟩ := result_bind_eq_ok h
  have hwn1_uni : actions.solicit = .Unicast → want_ns1 = .Unicast := by
    intro hu; rw [hu] at hwn_m; rw [ok.injEq, Prod.mk.injEq] at hwn_m
    rcases hwn_m with ⟨rfl, rfl⟩; simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hwn1; exact hwn1.symm
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨r_en, _⟩, -, h⟩ := result_bind_eq_ok h
  obtain ⟨_, -, h⟩ := result_bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, -, h⟩ := result_bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hf_now, hf_ret, _, hf_oth, p', hp'_get, _, hp'_en, _, hp'_f⟩ := finish_apply6_cache_slot h
  refine ⟨hf_now.trans (hs3_p.2.1.trans hpre.2.2.1),
    hf_ret.trans (hs3_p.2.2.trans hpre.2.1),
    pl.val, hpl_lt8,
    fun j hj8 hne => (hf_oth j hj8 hne).trans (by rw [hs3_p.1, hpre.1]),
    ⟨nb0, hpre.1 ▸ hnb0_get, hnb0_addr ▸ hnz⟩,
    p', hp'_get, ?_⟩
  intro hret _ _ hpr hwn0 _
  rcases hgood with hne_p | huni
  · rw [hp'_en] at hpr; exact absurd hpr hne_p
  · rcases hp'_f with ⟨hwn_eq, _, _, _⟩ | ⟨hsince_eq, _⟩
    · rw [hwn1_uni huni] at hwn_eq; rw [hwn0] at hwn_eq; cases hwn_eq
    · right; rw [hsince_eq]; omega

private theorem timers_loop0_preserves_cache_now :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (at' : Usize),
      at'.val ≤ x.nd.own_len.val → x.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem x now at' = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd.own, y.nd.own_len, y.nd.cache, y.nd.routers, y.nd.base_reachable_ms,
         y.nd.reachable_ms, y.nd.retrans_ms, y.nd.cur_hop_limit, y.nd.link_mtu,
         y.nd.dad_transmits, y.nd.loopback, y.nd.solicitations, y.nd.solicit_at,
         y.nd.seed, y.nd.generation, y.nd.dests, y.nd.enabled, y.nd.enabled_at,
         y.nd.rs_delay, y.nd.last_rs, y.nd.ns_unheld, y.nd.dest_next,
         y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.nd.cache = x.nd.cache ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.now = x.now := by
  intro m; induction m with
  | zero =>
    intro x y now at' hle hm hl
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right (show ¬ (at' < x.nd.own_len) by scalar_tac), ok.injEq] at hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨cache, retransmit, clock⟩ :
        x.nd.cache = y.nd.cache ∧ x.nd.retrans_ms = y.nd.retrans_ms ∧ x.now = y.now := by
      tauto
    exact ⟨cache.symm, retransmit.symm, clock.symm⟩
  | succ m ih =>
    intro x y now at' hle hm hl
    have hlt : at' < x.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    have hx1_p : x1.nd.cache = x.nd.cache ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧ x1.now = x.now ∧ x1.nd.own_len = x.nd.own_len := by
      split_ifs at hx1
      · unfold discovery.Link.dad_timer at hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        split_ifs at hx1
        · obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨_, x2⟩, howe, hx1⟩ := result_bind_eq_ok hx1
          simp only [uncurry_apply_pair, ok.injEq] at hx1; subst hx1
          have ho := owe_up_preserves_nd_now howe
          exact ⟨by rw [ho.1], by rw [ho.1], ho.2.1, by rw [ho.1]⟩
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨at1, hat1, hl⟩ := result_bind_eq_ok hl
    have hat1v : at1.val = at'.val + 1 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hr, ok.injEq] at hat1; subst hat1; simpa using hrv
    have hrec := ih x1 y now at1 (by rw [hx1_p.2.2.2]; omega) (by rw [hx1_p.2.2.2]; omega) hl
    exact ⟨hrec.1.trans hx1_p.1, hrec.2.1.trans hx1_p.2.1, hrec.2.2.trans hx1_p.2.2.1⟩

private theorem timers_loop1_no_expired :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (0 < x.nd.retrans_ms.val →
        HasHole x.nd.cache ∨ ∀ j < pl.val, ∀ n, x.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) →
      discovery.Link.timers_loop1 Mem x now pl = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
      (0 < x.nd.retrans_ms.val →
        HasHole y.nd.cache ∨ ∀ j < 8, ∀ n, y.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) := by
  intro m; induction m with
  | zero =>
    intro x y now pl hle hm hinv hl
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hl
    have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hl; rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this
    have hpl8 : pl.val = 8 := by omega
    refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun h j hj => h j (by omega))⟩
  | succ m ih =>
    intro x y now pl hle hm hinv hl
    have hpl8 : pl.val < 8 := by omega
    have hlt_pl : pl < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt_pl,
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    rw [hpl1, Std.bind_ok] at hl
    have hstep : x1.now = x.now ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧
        (0 < x.nd.retrans_ms.val →
          HasHole x1.nd.cache ∨ ∀ j < pl1.val, ∀ nb, x1.nd.cache.val[j]? = some nb → NotExpiredProbe now x.nd.retrans_ms nb) := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
        simp only [hnz_b, ↓reduceIte] at hx1
        obtain ⟨⟨s_w, b_w⟩, hsw, hx1⟩ := result_bind_eq_ok hx1
        obtain ⟨asrc, -, hx1⟩ := result_bind_eq_ok hx1
        by_cases hclear : (decide ¬b_w = true && decide (asrc = 0#u128)) = true
        · simp only [hclear, ↓reduceIte, mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at hx1
          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          rw [hidx_mut, Std.bind_ok, uncurry_apply_pair] at hx1
          obtain ⟨sent1, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨dl, back⟩, hdl, hx1⟩ := result_bind_eq_ok hx1
          have hback : back = id := by
            split_ifs at hdl
            · obtain ⟨_, -, hdl⟩ := result_bind_eq_ok hdl
              obtain ⟨_, -, hdl⟩ := result_bind_eq_ok hdl
              simp only [ok.injEq, Prod.mk.injEq] at hdl; exact hdl.2.symm
            · simp only [ok.injEq, Prod.mk.injEq] at hdl; exact hdl.2.symm
          subst hback
          simp only [uncurry_apply_pair, id_eq, ok.injEq] at hx1; subst hx1
          have hentry_n : entry = n := by rw [hentry_eq]; simp only [Array.val_to_slice] at hnv ⊢; rw [← hnv]
          let nb1 : nd.Neighbour6 := { entry with since := now, deadline := dl, sent := sent1, want_ns := .Nothing }
          have hc_val : (arrayMutBack x.nd.cache (back_mut nb1)).val = x.nd.cache.val.set pl.val nb1 := by
            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          refine ⟨rfl, rfl, fun hret => ?_⟩
          rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
          · left; refine ⟨j, hj8, nj, ?_, hj0⟩
            have hne : j ≠ pl.val := by intro heq; subst heq; rw [hn_get, Option.some.injEq] at hnj; subst hnj; exact hnz hj0
            change (arrayMutBack x.nd.cache (back_mut nb1)).val[j]? = some nj
            rw [hc_val, List.getElem?_set_ne (Ne.symm hne)]; exact hnj
          · right; intro j hj nb hnb
            change (arrayMutBack x.nd.cache (back_mut nb1)).val[j]? = some nb at hnb
            rw [hc_val] at hnb
            by_cases hje : j = pl.val
            · subst hje; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
              intro _ _ _ _ _; right; simp only [nb1]; omega
            · rw [List.getElem?_set_ne (Ne.symm hje)] at hnb
              exact hprev j (by omega) nb hnb
        · simp only [hclear, ↓reduceIte] at hx1
          obtain ⟨b1, hb1, hx1⟩ := result_bind_eq_ok hx1
          have hsw_eq : s_w = n.want_ns ∧ (b_w = true ↔ n.want_ns = .Nothing) := by
            cases hwn : n.want_ns <;> simp [hwn] at hsw <;> exact ⟨hsw.1.symm, by simp [hsw.2.symm]⟩
          have hb1_eq : b1 = true ↔ n.want_ns = .Nothing := by
            cases hwn : n.want_ns <;> rw [hsw_eq.1, hwn] at hb1 <;> simp at hb1 <;> simp [← hb1]
          by_cases hrun : (b1 && decide (n.deadline ≤ now)) = true
          · simp only [hrun, ↓reduceIte] at hx1
            have hwn0 : n.want_ns = .Nothing := hb1_eq.mp (Bool.and_eq_true _ _ |>.mp hrun).1
            have hn_eq : ({
                address := n.address, entry := n.entry, since := n.since, deadline := n.deadline,
                sent := n.sent, failed := n.failed, want_ns := s_w, ns_spaced_from := n.ns_spaced_from } : nd.Neighbour6) = n := by
              cases n; simp only [hsw_eq.1]
            rw [hn_eq] at hx1
            unfold discovery.Link.neighbour_timer at hx1
            cases hfl : n.failed with
            | true =>
              simp only [hfl, ↓reduceIte] at hx1
              obtain ⟨hnow1, hret1, hhole⟩ := apply6_none_makes_hole hnz (by simp [nd.NO_ACTIONS]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ hx1
              exact ⟨hnow1, hret1, fun _ => Or.inl hhole⟩
            | false =>
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hx1
              cases hrc : n.entry.reach with
              | Stale =>
                simp only [hrc, ok.injEq] at hx1; subst hx1
                refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                by_cases hje : j = pl.val
                · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                · exact hprev j (by omega) nb hnb
              | Reachable =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx1
                by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  obtain ⟨⟨after1, acts⟩, hnud, hx1⟩ := result_bind_eq_ok hx1
                  have hnud_eq : after1 = some { n.entry with reach := .Stale } ∧ acts = nd.NO_ACTIONS := by
                    unfold nd.nud_step nd.in_state at hnud
                    rcases hn_e : n.entry with ⟨r0, l0, rt0⟩
                    rw [hn_e] at hrc hnud; subst hrc
                    simp only [uncurry_apply_pair, nd.NO_ACTIONS, Std.bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hnud
                    exact ⟨hnud.1.symm, by simp [nd.NO_ACTIONS, hnud.2]⟩
                  rcases hnud_eq with ⟨rfl, rfl⟩
                  simp only [uncurry_apply_pair, nd.NO_ACTIONS, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx1
                  obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                    apply6_existing_not_expired_gen hnz (by simp [nd.NO_ACTIONS]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ (Or.inl (by simp)) hx1
                  refine ⟨hnow1, hret1, fun hret => ?_⟩
                  rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                  · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                    have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                    rw [hoth j hj8 hne]; exact hnj
                  · right; intro j hj nb hnb
                    by_cases hjp : j = p
                    · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret
                    · rw [hoth j (by omega) hjp] at hnb
                      by_cases hjpl : j = pl.val
                      · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                      · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Delay =>
                have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
                simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hx1
                by_cases hel : n.since.val + 5000 ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  obtain ⟨⟨after1, acts⟩, hnud, hx1⟩ := result_bind_eq_ok hx1
                  have hnud_eq : after1 = some { n.entry with reach := .Probe } ∧ acts = { nd.NO_ACTIONS with solicit := .Unicast } := by
                    unfold nd.nud_step nd.in_state nd.soliciting at hnud
                    rcases hn_e : n.entry with ⟨r0, l0, rt0⟩
                    rw [hn_e] at hrc hnud; subst hrc
                    simp only [uncurry_apply_pair, nd.NO_ACTIONS, Std.bind_ok, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hnud
                    exact ⟨hnud.1.symm, by simp [nd.NO_ACTIONS, hnud.2]⟩
                  rcases hnud_eq with ⟨rfl, rfl⟩
                  simp only [uncurry_apply_pair, nd.NO_ACTIONS, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx1
                  obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                    apply6_existing_not_expired_gen hnz (by simp [nd.NO_ACTIONS]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ (Or.inr rfl) hx1
                  refine ⟨hnow1, hret1, fun hret => ?_⟩
                  rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                  · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                    have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                    rw [hoth j hj8 hne]; exact hnj
                  · right; intro j hj nb hnb
                    by_cases hjp : j = p
                    · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret
                    · rw [hoth j (by omega) hjp] at hnb
                      by_cases hjpl : j = pl.val
                      · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                      · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Incomplete =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx1
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                      unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx1
                    obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                      apply6_existing_not_expired_gen hnz (by simp [nd.NO_ACTIONS]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ (Or.inl (by rw [hrc]; intro h; cases h)) hx1
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                    · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                      have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                      rw [hoth j hj8 hne]; exact hnj
                    · right; intro j hj nb hnb
                      by_cases hjp : j = p
                      · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret
                      · rw [hoth j (by omega) hjp] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                        · exact hprev j (by omega) nb hnb
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                      unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair] at hx1
                    unfold discovery.Link.apply6 at hx1
                    simp only [nd.NO_ACTIONS, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hx1
                    obtain ⟨hnow1, hret1, hfail_c⟩ := fail_resolution6_not_expired hnz hx1
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    rcases hfail_c with hceq | ⟨p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_fl⟩
                    · rcases hinv hret with hhole | hprev
                      · exact Or.inl (hceq ▸ hhole)
                      · right; intro j hj nb hnb
                        rw [hceq] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                        · exact hprev j (by omega) nb hnb
                    · rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                      · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                        have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                        rw [hoth j hj8 hne]; exact hnj
                      · right; intro j hj nb hnb
                        by_cases hjp : j = p
                        · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb
                          intro _ hnf; rw [hnb'_fl] at hnf; cases hnf
                        · rw [hoth j (by omega) hjp] at hnb
                          by_cases hjpl : j = pl.val
                          · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                          · exact hprev j (by omega) nb hnb
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ hpr; rw [hrc] at hpr; cases hpr
                  · exact hprev j (by omega) nb hnb
              | Probe =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hx1
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hx1
                  by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                  · have hsent3 : n.sent.val < 3 := by simpa [nd.MAX_UNICAST_SOLICIT] using hlt3
                    have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                      unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx1
                    obtain ⟨hnow1, hret1, p, hp8, hoth, ⟨nb0, hnb0_get, hnb0_nz⟩, nb', hnb'_get, hnb'_ok⟩ :=
                      apply6_existing_not_expired_gen hnz (by simp [nd.NO_ACTIONS]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ (Or.inr rfl) hx1
                    refine ⟨hnow1, hret1, fun hret => ?_⟩
                    rcases hinv hret with ⟨j, hj8, nj, hnj, hj0⟩ | hprev
                    · left; refine ⟨j, hj8, nj, ?_, hj0⟩
                      have hne : j ≠ p := by intro heq; subst heq; rw [hnb0_get, Option.some.injEq] at hnj; subst hnj; exact hnb0_nz hj0
                      rw [hoth j hj8 hne]; exact hnj
                    · right; intro j hj nb hnb
                      by_cases hjp : j = p
                      · subst hjp; rw [hnb'_get, Option.some.injEq] at hnb; subst hnb; exact hnb'_ok hret
                      · rw [hoth j (by omega) hjp] at hnb
                        by_cases hjpl : j = pl.val
                        · subst hjpl; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ _ _ _; exact Or.inl hsent3
                        · exact hprev j (by omega) nb hnb
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                      unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx1
                    obtain ⟨hnow1, hret1, hhole⟩ := apply6_none_makes_hole hnz (by simp [nd.NO_ACTIONS]) ⟨pl.val, hpl8, n, hn_get, rfl⟩ hx1
                    exact ⟨hnow1, hret1, fun _ => Or.inl hhole⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
                  refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
                  by_cases hje : j = pl.val
                  · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb; intro _ _ _ _ _; right; omega
                  · exact hprev j (by omega) nb hnb
          · simp only [hrun, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
            refine ⟨rfl, rfl, fun hret => (hinv hret).imp id (fun hprev j hj nb hnb => ?_)⟩
            by_cases hje : j = pl.val
            · subst hje; rw [hn_get, Option.some.injEq] at hnb; subst hnb
              intro _ _ _ hwn0 hdl
              exfalso; exact hrun (by rw [hb1_eq.mpr hwn0, decide_eq_true hdl]; rfl)
            · exact hprev j (by omega) nb hnb
      · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
        have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
        simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hx1; subst hx1
        exact ⟨rfl, rfl, fun _ => Or.inl ⟨pl.val, hpl8, n, hn_get, hnz_eq⟩⟩
    obtain ⟨hnow1, hret1, hinv1⟩ := hstep
    obtain ⟨hnow2, hret2, hfin⟩ := ih x1 y now pl1 (by omega) (by omega) (fun hret => hret1 ▸ hinv1 (hret1 ▸ hret)) hl
    exact ⟨hnow2.trans hnow1, hret2.trans hret1, fun hret => hret1 ▸ hfin (hret1 ▸ hret)⟩

private theorem timers_no_expired {x y : ArrayLink} {now : U64}
    (htim : discovery.Link.timers Mem x now = ok y) :
    y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
    (0 < x.nd.retrans_ms.val →
      HasHole y.nd.cache ∨ ∀ j < 8, ∀ n, y.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) := by
  unfold discovery.Link.timers at htim
  obtain ⟨r0, hr0, htim⟩ := result_bind_eq_ok htim
  rcases r0 with ⟨m, a, t, i, ab, t1, i1, t2, i2, t3, t4, i3, i4, i5, i6, i7, i8, l, i9, i10,
    i11, i12, a1, e, i13, i14, w, w1, i15, t5, i16, i17, a2, i18, i19, i20, i21, w2, i22⟩
  let s0 : ArrayLink := {
    medium := m, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := ab,
    neighbours := t1, keep_ms := i1,
    nd := {
      own := t2, own_len := i2, cache := t3, routers := t4, base_reachable_ms := i3, reachable_ms := i4,
      retrans_ms := i5, cur_hop_limit := i6, link_mtu := i7, dad_transmits := i8, loopback := l,
      solicitations := i9, solicit_at := i10, seed := i11, generation := i12, dests := a1, enabled := e,
      enabled_at := i13, rs_delay := i14, last_rs := w, ns_unheld := w1, dest_next := i15 },
    owed := t5, owed_start := i16, owed_len := i17, owed_up := a2, owed_up_start := i18, owed_up_len := i19,
    now := i20, due := i21, unheld_since := w2, arp_due := i22 }
  have hs0_p := timers_loop0_preserves_cache_now x.nd.own_len.val x s0 now 0#usize (Nat.zero_le _) (by simp) hr0
  obtain ⟨r1, hr1, htim⟩ := result_bind_eq_ok htim
  rcases r1 with ⟨m1, a3, t6, i23, ab1, t7, i24, n1, t8, i25, i26, a4, i27, i28, i29, i30, w3, i31⟩
  let s1 : ArrayLink := {
    medium := m1, address := a3, addresses := t6, addresses_len := i23, ipv4_broadcasts := ab1,
    neighbours := t7, keep_ms := i24,
    nd := n1, owed := t8, owed_start := i25, owed_len := i26, owed_up := a4, owed_up_start := i27, owed_up_len := i28,
    now := i29, due := i30, unheld_since := w3, arp_due := i31 }
  have hs1_p := timers_loop1_no_expired 8 s0 s1 now 0#usize (by decide) rfl
    (fun _ => Or.inr (fun j hj => by simp at hj)) hr1
  obtain ⟨n2, hl2, htim⟩ := result_bind_eq_ok htim
  obtain ⟨n2', hl2', _, _, hn2_cache, hn2_ret, _, _, _, _⟩ := timers_loop2_pure 2 n1 now 0#usize (by decide) rfl
  rw [hl2', ok.injEq] at hl2; subst n2
  obtain ⟨_, -, htim⟩ := result_bind_eq_ok htim
  obtain ⟨_, -, htim⟩ := result_bind_eq_ok htim
  obtain ⟨_, -, htim⟩ := result_bind_eq_ok htim
  obtain ⟨_, -, htim⟩ := result_bind_eq_ok htim
  rw [ok.injEq] at htim; subst htim
  refine ⟨hs1_p.1.trans hs0_p.2.2, by change n2'.retrans_ms = x.nd.retrans_ms; rw [hn2_ret]; exact hs1_p.2.1.trans hs0_p.2.1, fun hret => ?_⟩
  change HasHole n2'.cache ∨ ∀ j < 8, ∀ n, n2'.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n
  rw [hn2_cache, ← hs0_p.2.1]; exact hs1_p.2.2 (hs0_p.2.1 ▸ hret)

private theorem resolve6_now_eq_or_hole_inc {x y : ArrayLink} {now : U64} {addr : U128}
    (h : discovery.Link.resolve6_now Mem x now addr = ok y) :
    y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.owed_len = x.owed_len ∧
    ((y.nd.cache = x.nd.cache ∧ y.due = x.due) ∨ HasHole y.nd.cache ∨ HasInc y.nd.cache) := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨b, hb, h⟩ := result_bind_eq_ok h
  by_cases hskip : ((decide (addr = 0#u128) || decide (addr = 1#u128)) || b) = true
  · simp only [hskip, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have hnz : addr ≠ 0#u128 := by intro hz; exact hskip (by simp [hz])
    simp only [hskip, ↓reduceIte] at h
    obtain ⟨pl, hpl, h⟩ := result_bind_eq_ok h
    rw [cache_len_eq, Std.bind_ok] at h
    by_cases hpl8 : pl < 8#usize
    · rw [ite_eq_left hpl8] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨bcr, -, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
          rw [note_ns_evicted_spec, ok.injEq] at hs1; subst hs1
          simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec x.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
              (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          rw [hsl2, Std.bind_ok] at h
          have hhole_t : HasHole (arrayMutBack x.nd.cache sl2) := by
            have hc_val : (arrayMutBack x.nd.cache sl2).val = x.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
              have hb' : sl2.val = x.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val x.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
            exact ⟨pl.val, hpl8, nd.NO_NEIGHBOUR6, by rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)], by simp [nd.NO_NEIGHBOUR6]⟩
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [cache_len_eq, Std.bind_ok] at h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inr (Or.inl hhole_t)⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split_ifs at h
            · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inr (Or.inl hhole_t)⟩
            · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
              rw [hnud, Std.bind_ok] at h
              change discovery.Link.apply6 Mem _ now addr (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok y at h
              obtain ⟨hnow1, hret1, hol1, hres⟩ := apply6_some_inc_makes_inc hnz rfl (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) h
              exact ⟨hnow1, hret1, hol1, hres.elim (fun heq => Or.inr (Or.inl (heq.1 ▸ hhole_t))) (fun hi => Or.inr (Or.inr hi))⟩
      · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hpl8] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨bcr, -, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split_ifs at h
          · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split_ifs at h
            · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
              obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
              rw [hnud, Std.bind_ok] at h
              change discovery.Link.apply6 Mem x now addr (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok y at h
              obtain ⟨hnow1, hret1, hol1, hres⟩ := apply6_some_inc_makes_inc hnz rfl (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) h
              exact ⟨hnow1, hret1, hol1, hres.elim (fun heq => Or.inl ⟨heq.1, heq.2.1⟩) (fun hi => Or.inr (Or.inr hi))⟩

private theorem expire_anycast_preserves_nd_now_due {x y : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem x now = ok y) :
    y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  have hloop : ∀ (m : Nat) (a b : ArrayLink) (sz k : Usize),
      k.val ≤ a.owed_len.val → a.owed_len.val - k.val = m →
      discovery.Link.expire_anycast_owed_loop Mem a now sz k = ok
        (b.medium, b.address, b.addresses, b.addresses_len, b.ipv4_broadcasts, b.neighbours, b.keep_ms,
         b.nd, b.owed, b.owed_start, b.owed_len, b.owed_up, b.owed_up_start, b.owed_up_len,
         b.now, b.due, b.unheld_since, b.arp_due) →
      b.nd = a.nd ∧ b.now = a.now ∧ b.due = a.due := by
    intro m; induction m with
    | zero =>
      intro a b sz k hle hm hl
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_right (show ¬ (k < a.owed_len) by scalar_tac), ok.injEq] at hl
      simp only [Prod.mk.injEq] at hl
      exact ⟨hl.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    | succ m ih =>
      intro a b sz k hle hm hl
      have hlt : k < a.owed_len := by scalar_tac
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨be, -, hl⟩ := result_bind_eq_ok hl
      cases be with
      | true =>
        simp only [↓reduceIte] at hl
        obtain ⟨⟨_, a1⟩, hpop, hl⟩ := result_bind_eq_ok hl
        have hp := pop_owed_preserves_nd_now hlt hpop
        have hrec := ih a1 b sz k (by omega) (by omega) hl
        exact ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.trans hp.2.2.1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        have hk1v : k1.val = k.val + 1 := by
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
        exact ih a b sz k1 (by omega) (by omega) hl
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, a, t, i, ab, t1, i1, n, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop x.owed_len.val x _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem prune_owed_loop0_eq_or_hole_inc :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (sz k : Usize),
      k.val ≤ x.owed_len.val → x.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem x now sz k = ok
        (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
         y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
      ((y.nd.cache = x.nd.cache ∧ y.due = x.due) ∨ HasHole y.nd.cache ∨ HasInc y.nd.cache) := by
  intro m; induction m with
  | zero =>
    intro x y now sz k hle hm hl
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right (show ¬ (k < x.owed_len) by scalar_tac), ok.injEq] at hl
    simp only [Prod.mk.injEq] at hl
    have hnd : y.nd = x.nd := hl.2.2.2.2.2.2.2.1.symm
    have hnow : y.now = x.now := hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    have hdue : y.due = x.due := hl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    exact ⟨hnow, by rw [hnd], Or.inl ⟨by rw [hnd], hdue⟩⟩
  | succ m ih =>
    intro x y now sz k hle hm hl
    have hlt : k < x.owed_len := by scalar_tac
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_left hlt] at hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
    obtain ⟨x1, hx1, hl⟩ := result_bind_eq_ok hl
    obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
    have hk1v : k1.val = k.val + 1 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
    have hx1_p : x1.now = x.now ∧ x1.nd.retrans_ms = x.nd.retrans_ms ∧ x1.owed_len = x.owed_len ∧
        ((x1.nd.cache = x.nd.cache ∧ x1.due = x.due) ∨ HasHole x1.nd.cache ∨ HasInc x1.nd.cache) := by
      cases item with
      | Arp _ => simp only [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      | Nd out =>
        dsimp only at hx1
        obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
        split_ifs at hx1
        · obtain ⟨hnow1, hret1, hol1, hres⟩ := resolve6_now_eq_or_hole_inc hx1
          exact ⟨hnow1, hret1, hol1, hres⟩
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨hnow2, hret2, hres2⟩ := ih x1 y now sz k1 (by rw [hx1_p.2.2.1]; omega) (by rw [hx1_p.2.2.1]; omega) hl
    refine ⟨hnow2.trans hx1_p.1, hret2.trans hx1_p.2.1, ?_⟩
    rcases hres2 with ⟨hc2, hd2⟩ | hh | hi
    · rcases hx1_p.2.2.2 with ⟨hc1, hd1⟩ | hh1 | hi1
      · exact Or.inl ⟨hc2.trans hc1, hd2.trans hd1⟩
      · exact Or.inr (Or.inl (hc2 ▸ hh1))
      · exact Or.inr (Or.inr (hc2 ▸ hi1))
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hi)

private theorem fail_due_arp_loop_preserves_nd_now_due :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (i : Usize),
      i.val ≤ 8 → 8 - i.val = m →
      Link.fail_due_arp_loop Mem x now i = ok y →
      y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  intro m; induction m with
  | zero =>
    intro x y now i hi hm h
    rw [Link.fail_due_arp_loop.eq_1] at h
    obtain ⟨nlen, hnlen, h⟩ := result_bind_eq_ok h
    have hnlen8 : nlen = 8#usize := by
      unfold Link.neighbours_len at hnlen
      simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok, ok.injEq] at hnlen
      subst hnlen; apply UScalar.eq_of_val_eq
      simp [Slice.len, Slice.length, Array.val_to_slice, x.neighbours.property]
    subst hnlen8
    have hnot : ¬ (i < 8#usize) := by scalar_tac
    rw [ite_eq_right hnot, ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro x y now i hi hm h
    rw [Link.fail_due_arp_loop.eq_1] at h
    obtain ⟨nlen, hnlen, h⟩ := result_bind_eq_ok h
    have hnlen8 : nlen = 8#usize := by
      unfold Link.neighbours_len at hnlen
      simp only [mem_nb_ref, array_as_ref_eq, Std.bind_ok, ok.injEq] at hnlen
      subst hnlen; apply UScalar.eq_of_val_eq
      simp [Slice.len, Slice.length, Array.val_to_slice, x.neighbours.property]
    subst hnlen8
    have hlt : i < 8#usize := by scalar_tac
    rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨x1, hx1, h⟩ := result_bind_eq_ok h
    have hx1_eq : x1.nd = x.nd ∧ x1.now = x.now ∧ x1.due = x.due := by
      split_ifs at hx1
      · obtain ⟨b1, -, hx1⟩ := result_bind_eq_ok hx1
        split_ifs at hx1
        · obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨b2, x2⟩, howe, hx1⟩ := result_bind_eq_ok hx1
          have ho := queue_up_preserves_nd_now howe
          simp only [uncurry_apply_pair] at hx1
          split_ifs at hx1
          · obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            rw [ok.injEq] at hx1; subst hx1; exact ho
          · rw [ok.injEq] at hx1; subst hx1; exact ho
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨i1, hi1, h⟩ := result_bind_eq_ok h
    obtain ⟨i1', hi1', hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (usize_add1_bound (by omega)))
    have hi1e : i1'.val = i.val + 1 := by simpa using hi1v
    rw [hi1', ok.injEq] at hi1; subst hi1
    have hrec := ih x1 y now i1' (by omega) (by omega) h
    exact ⟨hrec.1.trans hx1_eq.1, hrec.2.1.trans hx1_eq.2.1, hrec.2.2.trans hx1_eq.2.2⟩

private theorem request_header_none_nd_now_due {x y : ArrayLink}
    (h : Link.request_header Mem x = ok (none, y)) :
    y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  unfold Link.request_header at h
  split_ifs at h
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨x1, hx1, h⟩ := result_bind_eq_ok h
    have hf := fail_due_arp_loop_preserves_nd_now_due 8 x x1 x.now 0#usize (by decide) rfl hx1
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    split_ifs at h
    · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h <;> (rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hf)
    · rw [ok.injEq, Prod.mk.injEq] at h; cases h.1

/-- `prepare s₀ s.now = ok (none, s)` with `s.due ≤ s.now` and `0 < s.nd.retrans_ms` cannot leave
a cache full of non-empty non-`.Incomplete` entries containing an expired `.Probe` with `sent ≥ 3`. -/
private theorem prepare_none_no_all_expired_probes {s₀ s : ArrayLink}
    (hprep : linkLayer.prepare s₀ s.now = ok (none, s))
    (hdue : s.due.val ≤ s.now.val) (hret : 0 < s.nd.retrans_ms.val) :
    HasHole s.nd.cache ∨ HasInc s.nd.cache ∨
    ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → NotExpiredProbe s.now s.nd.retrans_ms n := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ s.now = ok (none, s) at hprep
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  set s1 : ArrayLink := { s₀ with now := if s.now > s₀.now then s.now else s₀.now }
  obtain ⟨s2, hs2, hprep⟩ := result_bind_eq_ok hprep
  obtain ⟨s3, hs3, hprep⟩ := result_bind_eq_ok hprep
  obtain ⟨ready, -, hprep⟩ := result_bind_eq_ok hprep
  have hs3_end : s.nd = s3.nd ∧ s.now = s3.now ∧ (s1.now < s3.due → s.due = s3.due) := by
    by_cases hreq : ready = s3.owed_len
    · rw [ite_eq_left hreq] at hprep
      by_cases hge : s1.now ≥ s3.due
      · rw [ite_eq_left hge] at hprep
        obtain ⟨len, -, hprep⟩ := result_bind_eq_ok hprep
        by_cases hpos : len > 0#usize
        · rw [ite_eq_left hpos, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right hpos] at hprep
          obtain ⟨d4, -, hprep⟩ := result_bind_eq_ok hprep
          have hfin : s.nd = s3.nd ∧ s.now = s3.now := by
            by_cases harp : s1.now < s3.arp_due
            · rw [ite_eq_left harp, ok.injEq, Prod.mk.injEq] at hprep; rw [← hprep.2]; exact ⟨rfl, rfl⟩
            · rw [ite_eq_right harp] at hprep
              have hr := request_header_none_nd_now_due hprep; exact ⟨hr.1, hr.2.1⟩
          exact ⟨hfin.1, hfin.2, fun hlt => absurd hge (by scalar_tac)⟩
      · rw [ite_eq_right hge] at hprep
        by_cases harp : s1.now < s3.arp_due
        · rw [ite_eq_left harp, ok.injEq, Prod.mk.injEq] at hprep; rw [← hprep.2]; exact ⟨rfl, rfl, fun _ => rfl⟩
        · rw [ite_eq_right harp] at hprep
          have hr := request_header_none_nd_now_due hprep; exact ⟨hr.1, hr.2.1, fun _ => hr.2.2⟩
    · rw [ite_eq_right hreq] at hprep
      obtain ⟨_, -, hprep⟩ := result_bind_eq_ok hprep
      obtain ⟨_, -, hprep⟩ := result_bind_eq_ok hprep
      obtain ⟨_, -, hprep⟩ := result_bind_eq_ok hprep
      obtain ⟨_, -, hprep⟩ := result_bind_eq_ok hprep
      rw [ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
  have hprune_p : s3.now = s2.now ∧ s3.nd.retrans_ms = s2.nd.retrans_ms ∧
      ((s3.nd.cache = s2.nd.cache ∧ s3.due = s2.due) ∨
       (s2.due ≤ s1.now ∧ (0 < s2.nd.retrans_ms.val → HasHole s3.nd.cache ∨ ∀ j < 8, ∀ n, s3.nd.cache.val[j]? = some n → NotExpiredProbe s1.now s2.nd.retrans_ms n)) ∨
       HasHole s3.nd.cache ∨ HasInc s3.nd.cache) := by
    by_cases hpos : s2.owed_len > 0#usize
    · rw [ite_eq_left hpos] at hs3
      unfold discovery.Link.prune_owed at hs3
      obtain ⟨t1, ht1, hs3⟩ := result_bind_eq_ok hs3
      obtain ⟨t2, ht2, hs3⟩ := result_bind_eq_ok hs3
      simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hs3
      have hlen8 : t2.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice, t2.owed.property]
      rw [hlen8] at hs3
      obtain ⟨r0, hr0, hs3⟩ := result_bind_eq_ok hs3
      rcases r0 with ⟨m0, a0, t00, i00, ab0, t01, i01, n0, t02, i02, i03, a01, i04, i05, i06, i07, w0, i08⟩
      let t3 : ArrayLink := {
        medium := m0, address := a0, addresses := t00, addresses_len := i00, ipv4_broadcasts := ab0,
        neighbours := t01, keep_ms := i01,
        nd := n0, owed := t02, owed_start := i02, owed_len := i03, owed_up := a01, owed_up_start := i04, owed_up_len := i05,
        now := i06, due := i07, unheld_since := w0, arp_due := i08 }
      obtain ⟨t4_owed, -, hs3⟩ := result_bind_eq_ok hs3
      simp only [uncurry_apply_pair, ok.injEq] at hs3; subst hs3
      have hp0 := prune_owed_loop0_eq_or_hole_inc t2.owed_len.val t2 t3 s1.now 8#usize 0#usize (Nat.zero_le _) (by simp) hr0
      have hexp := expire_anycast_preserves_nd_now_due ht2
      by_cases hge2 : s1.now ≥ s2.due
      · rw [ite_eq_left hge2] at ht1
        obtain ⟨ht1_now, ht1_ret, ht1_ne⟩ := timers_no_expired ht1
        refine ⟨hp0.1.trans (hexp.2.1.trans ht1_now),
          by dsimp only; rw [hp0.2.1, hexp.1, ht1_ret], ?_⟩
        rcases hp0.2.2 with ⟨hc0, _⟩ | hh0 | hi0
        · right; left; refine ⟨hge2, fun hret2 => ?_⟩
          dsimp only; rw [hc0, hexp.1]; exact ht1_ne hret2
        · exact Or.inr (Or.inr (Or.inl hh0))
        · exact Or.inr (Or.inr (Or.inr hi0))
      · rw [ite_eq_right hge2, ok.injEq] at ht1; subst ht1
        refine ⟨hp0.1.trans hexp.2.1,
          by dsimp only; rw [hp0.2.1, hexp.1], ?_⟩
        rcases hp0.2.2 with ⟨hc0, hd0⟩ | hh0 | hi0
        · exact Or.inl ⟨by dsimp only; rw [hc0, hexp.1], hd0.trans hexp.2.2⟩
        · exact Or.inr (Or.inr (Or.inl hh0))
        · exact Or.inr (Or.inr (Or.inr hi0))
    · rw [ite_eq_right hpos, ok.injEq] at hs3; subst hs3
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  by_cases hge1 : s1.now ≥ s1.due
  · rw [ite_eq_left hge1] at hs2
    obtain ⟨hs2_now, hs2_ret, hs2_ne⟩ := timers_no_expired hs2
    have hnow_eq : s.now = s1.now := hs3_end.2.1.trans (hprune_p.1.trans hs2_now)
    have hret_eq : s.nd.retrans_ms = s1.nd.retrans_ms := by rw [hs3_end.1, hprune_p.2.1, hs2_ret]
    have hret1 : 0 < s1.nd.retrans_ms.val := by rw [← hret_eq]; exact hret
    rcases hprune_p.2.2 with ⟨hc3, _⟩ | ⟨_, hne3⟩ | hh3 | hi3
    · rw [hnow_eq, hret_eq, hs3_end.1, hc3]
      exact (hs2_ne hret1).imp id (fun h => Or.inr h)
    · rw [hnow_eq, hret_eq, ← hs2_ret, hs3_end.1]
      exact (hne3 (hs2_ret ▸ hret1)).imp id (fun h => Or.inr h)
    · exact Or.inl (by rw [hs3_end.1]; exact hh3)
    · exact Or.inr (Or.inl (by rw [hs3_end.1]; exact hi3))
  · rw [ite_eq_right hge1, ok.injEq] at hs2; subst hs2
    have hnow_eq : s.now = s1.now := hs3_end.2.1.trans hprune_p.1
    rcases hprune_p.2.2 with ⟨_, hd3⟩ | ⟨hge2, _⟩ | hh3 | hi3
    · exfalso
      have hlt3 : s1.now < s3.due := by rw [hd3]; scalar_tac
      have hdue_eq := hs3_end.2.2 hlt3
      rw [hnow_eq, hdue_eq] at hdue; have : s1.now.val < s3.due.val := hlt3; omega
    · exact absurd hge2 hge1
    · exact Or.inl (by rw [hs3_end.1]; exact hh3)
    · exact Or.inr (Or.inl (by rw [hs3_end.1]; exact hi3))

/-- `timers_loop1` clears any due failed `addr` row, never introduces `addr`, and when
`owed_up_len = 0` leaves no due failed row anywhere. -/
private theorem timers_loop1_abs_nf_pure (addr : U128) (h0 : addr ≠ 0#u128) :
    ∀ (m : Nat) (x : ArrayLink) (hcp : CachePure x) (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (∀ j < pl.val, ∀ nb, x.nd.cache.val[j]? = some nb →
        nb.address ≠ addr ∧ (x.owed_up_len.val = 0 → nb.address ≠ 0#u128 → nb.failed = true → x.now.val < nb.deadline.val)) →
      (∀ j, pl.val ≤ j → j < 8 → ∀ nb, x.nd.cache.val[j]? = some nb →
        nb.address = addr → nb.failed = true ∧ nb.deadline.val ≤ x.now.val) →
      ∀ (y : ArrayLink), discovery.Link.timers_loop1 Mem x x.now pl =
        ok (y.medium, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.neighbours, y.keep_ms,
            y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
            y.now, y.due, y.unheld_since, y.arp_due) →
      (∀ nb ∈ y.nd.cache.val, nb.address ≠ addr) ∧
      (y.owed_up_len.val = 0 → ∀ nb ∈ y.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → y.now.val < nb.deadline.val) := by
  intro m; induction m with
  | zero =>
    intro x _ pl hle hm hpre _ y hy
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hy
    have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hy; rcases hy with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this
    refine ⟨fun nb hnb => ?_, fun hup0 nb hnb => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact (hpre j (by omega) _ (List.getElem?_eq_getElem hj)).1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact (hpre j (by omega) _ (List.getElem?_eq_getElem hj)).2 hup0
  | succ m ih =>
    intro x hcp pl hle hm hpre hpost y hy
    have hpl8 : pl.val < 8 := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.2.2.1
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left (show pl < 8#usize by scalar_tac),
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hy
    by_cases hnz : n.address ≠ 0#u128
    · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
      cases hwn : n.want_ns with
      | Nothing =>
        have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
        simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
          not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq] at hy
        by_cases hdl : n.deadline ≤ x.now
        · simp only [decide_eq_true hdl, ↓reduceIte] at hy
          obtain ⟨x1, hnt, hcp1, hx1_now, _, _, _, _, hup1, hx1_oth, _, _, _, _, _, _⟩ :=
            neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz hwn
          rw [hnt, Std.bind_ok, hpl1, Std.bind_ok] at hy
          have hpl_step : ∀ nb, x1.nd.cache.val[pl.val]? = some nb →
              nb.address ≠ addr ∧ (x1.owed_up_len.val = 0 → nb.address ≠ 0#u128 → nb.failed = true → x1.now.val < nb.deadline.val) := by
            intro nb hnb
            unfold discovery.Link.neighbour_timer at hnt
            cases hfl : n.failed with
            | true =>
              simp only [hfl, ↓reduceIte] at hnt
              obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, hplnone, _⟩ :=
                apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
                  (by simp) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                  (fun _ h => by cases h)
              rw [happa, ok.injEq] at hnt; subst hnt
              rw [(hplnone (by simp [nd.NO_ACTIONS]) rfl).1, Option.some.injEq] at hnb; subst hnb
              exact ⟨by intro h; exact h0 (by simpa [nd.NO_NEIGHBOUR6] using h.symm), fun _ hnz' => by simp [nd.NO_NEIGHBOUR6] at hnz'⟩
            | false =>
              have haddr_ne : n.address ≠ addr := fun heq => by
                have := (hpost pl.val (le_refl _) hpl8 n hn_get heq).1; rw [hfl] at this; cases this
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hnt
              cases hrc : n.entry.reach with
              | Stale =>
                simp only [hrc, ok.injEq] at hnt; subst hnt
                rw [hn_get, Option.some.injEq] at hnb; subst hnb
                exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Reachable =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some { n.entry with reach := .Stale }, nd.NO_ACTIONS) := by
                    unfold nd.nud_step nd.in_state; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [nd.NO_ACTIONS]
                  simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                  obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                    apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some { n.entry with reach := .Stale }) nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
                      (fun _ => hfl) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                      (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp at h2)
                  simp only [nd.NO_ACTIONS] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                  obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [nd.NO_ACTIONS]) _ rfl
                  rw [hnb1, Option.some.injEq] at hnb; subst hnb
                  exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Delay =>
                have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
                simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hnt
                by_cases hel : n.since.val + 5000 ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some { n.entry with reach := .Probe }, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                    unfold nd.nud_step nd.in_state nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [nd.NO_ACTIONS, Std.bind_ok]
                  simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                  obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                    apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some { n.entry with reach := .Probe }) { nd.NO_ACTIONS with solicit := .Unicast } (by simp [nd.NO_ACTIONS])
                      (fun _ => hfl) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun _ => ⟨_, rfl, rfl⟩⟩
                      (fun _ _ _ _ => by simp [nd.NO_ACTIONS])
                  simp only [nd.NO_ACTIONS] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                  obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [nd.NO_ACTIONS]) _ rfl
                  rw [hnb1, Option.some.injEq] at hnb; subst hnb
                  exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Incomplete =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                      unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                    obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some n.entry) { nd.NO_ACTIONS with solicit := .Multicast } (by simp [nd.NO_ACTIONS])
                        (fun _ => hfl) ⟨fun _ => ⟨n.entry, rfl, hrc⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
                        (fun _ _ _ _ => by simp [nd.NO_ACTIONS])
                    simp only [nd.NO_ACTIONS] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                    obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [nd.NO_ACTIONS]) _ rfl
                    rw [hnb1, Option.some.injEq] at hnb; subst hnb
                    exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                      unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair] at hnt
                    obtain ⟨xa, happa, _, _, _, _, _, _, _, hup_unr, _, hplunr, _, _⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none { nd.NO_ACTIONS with queued := .Unreachable } (by simp [nd.NO_ACTIONS])
                        (by simp) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                        (fun _ h => by cases h)
                    rw [happa, ok.injEq] at hnt; subst hnt
                    obtain ⟨hroom_c, hfull_c⟩ := hplunr rfl
                    by_cases hroom : x.owed_up_len.val < 32
                    · obtain ⟨dl, _, hslot⟩ := hroom_c hroom
                      have hup_inc := hup_unr rfl hroom
                      rw [hslot, Option.some.injEq] at hnb; subst hnb
                      exact ⟨haddr_ne, fun hup0 => by omega⟩
                    · have hxa_eq := hfull_c hroom; subst hxa_eq
                      rw [hn_get, Option.some.injEq] at hnb; subst hnb
                      exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Probe =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                      unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                    obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some n.entry) { nd.NO_ACTIONS with solicit := .Unicast } (by simp [nd.NO_ACTIONS])
                        (fun _ => hfl) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun _ => ⟨n.entry, rfl, hrc⟩⟩
                        (fun _ _ _ _ => by simp [nd.NO_ACTIONS])
                    simp only [nd.NO_ACTIONS] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                    obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [nd.NO_ACTIONS]) _ rfl
                    rw [hnb1, Option.some.injEq] at hnb; subst hnb
                    exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                      unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                    obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, hplnone, _⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
                        (by simp) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                        (fun _ h => by cases h)
                    simp only [nd.NO_ACTIONS] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                    rw [(hplnone (by simp [nd.NO_ACTIONS]) rfl).1, Option.some.injEq] at hnb; subst hnb
                    exact ⟨by intro h; exact h0 (by simpa [nd.NO_NEIGHBOUR6] using h.symm), fun _ hnz' => by simp [nd.NO_NEIGHBOUR6] at hnz'⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
          refine ih x1 hcp1 pl1 (by omega) (by omega) ?_ ?_ y (hx1_now ▸ hy)
          · intro j hj nb hnb
            by_cases hjp : j = pl.val
            · subst hjp; exact hpl_step nb hnb
            · rw [hx1_oth j (by omega) hjp] at hnb
              have hp := hpre j (by omega) nb hnb
              exact ⟨hp.1, fun hup0 => hx1_now ▸ hp.2 (by omega)⟩
          · intro j hj1 hj2 nb hnb
            rw [hx1_oth j hj2 (by omega)] at hnb
            rw [hx1_now]; exact hpost j (by omega) hj2 nb hnb
        · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
          have haddr_ne : n.address ≠ addr := fun heq => hdl (hpost pl.val (le_refl _) hpl8 n hn_get heq).2
          refine ih x hcp pl1 (by omega) (by omega) ?_ (fun j hj1 hj2 => hpost j (by omega) hj2) y hy
          intro j hj nb hnb
          by_cases hjp : j = pl.val
          · subst hjp; rw [hn_get, Option.some.injEq] at hnb; subst hnb
            exact ⟨haddr_ne, fun _ _ _ => by have : ¬ (n.deadline.val ≤ x.now.val) := hdl; omega⟩
          · exact hpre j (by omega) nb hnb
      | Multicast | Unicast =>
        obtain ⟨hn_live_n, hrc_ip⟩ := hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz (by rw [hwn]; intro h; cases h)
        have haddr_ne : n.address ≠ addr := fun heq => by
          have := (hpost pl.val (le_refl _) hpl8 n hn_get heq).1; rw [hn_live_n] at this; cases this
        by_cases ha0 : asrc = 0#u128
        · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
          have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
            rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          have hentry_n : entry = n := by
            rw [hentry_eq]; simp only [Array.val_to_slice] at hnv ⊢; rw [← hnv]
          let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
          have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by
              rw [hback_val, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
          simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
            ha0, decide_true, not_false_eq_true, Bool.and_self, mem_cache_mut, array_as_mut_eq,
            hidx_mut, lift, hentry_n] at hy
          rcases hrc_ip with hr | hr <;>
            simp only [hr, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ↓reduceIte, hdl_ns, hpl1,
              not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true] at hy <;>
          ( have hcp1 : CachePure x1 := by
              obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
              refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
              · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                rw [hc_val] at hn1 hn2
                by_cases hip : i = pl.val
                · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                  rw [List.getElem?_set_ne hij] at hn2
                  exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                · by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                    rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                    exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                  · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                    exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
              · intro nb hnb hnbz hnb_live hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline
                  simp only [nb1, hr, hdl_ns_val]; rfl
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnb_live hnbw ⊢
                  exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnb_live hnbw
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                  exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            refine ih x1 hcp1 pl1 (by omega) (by omega) ?_ ?_ y (by simpa [x1, c_arr, nb1] using hy)
            · intro j hj nb hnb
              change c_arr.val[j]? = some nb at hnb; rw [hc_val] at hnb
              by_cases hjp : j = pl.val
              · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
                exact ⟨haddr_ne, fun _ _ hbf => by simp [nb1, hn_live_n] at hbf⟩
              · rw [List.getElem?_set_ne (Ne.symm hjp)] at hnb
                exact hpre j (by omega) nb hnb
            · intro j hj1 hj2 nb hnb
              change c_arr.val[j]? = some nb at hnb; rw [hc_val, List.getElem?_set_ne (by omega)] at hnb
              exact hpost j (by omega) hj2 nb hnb )
        · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
            decide_eq_false ha0, not_false_eq_true, decide_true, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, hpl1] at hy
          refine ih x hcp pl1 (by omega) (by omega) ?_ (fun j hj1 hj2 => hpost j (by omega) hj2) y hy
          intro j hj nb hnb
          by_cases hjp : j = pl.val
          · subst hjp; rw [hn_get, Option.some.injEq] at hnb; subst hnb
            exact ⟨haddr_ne, fun _ _ hbf => by rw [hn_live_n] at hbf; cases hbf⟩
          · exact hpre j (by omega) nb hnb
    · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
      have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
      simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
      refine ih x hcp pl1 (by omega) (by omega) ?_ (fun j hj1 hj2 => hpost j (by omega) hj2) y hy
      intro j hj nb hnb
      by_cases hjp : j = pl.val
      · subst hjp; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨hnz_eq ▸ Ne.symm h0, fun _ hnz' => absurd hnz_eq hnz'⟩
      · exact hpre j (by omega) nb hnb

/-- Bridge for `LinkLayerTop.TopDeps.resolve6_spec`. -/
theorem resolve6_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (addr : U128) :
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧
      ∀ (a : Std.Array U8 16#usize), addr = core.num.U128.from_be_bytes a →
      ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7 ∧
        addr ≠ 1#u128) ∨
       (Link.destination Mem s (.V6 a) = ok none ∧
        addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
        (∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧
          (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s.nd = ok true)))) →
      ((∃ s₀, linkLayer.prepare s₀ s.now = ok (none, s)) ∨
       (Link.stale_would_fill_active Mem s' (.V6 a) = ok true ∧ activeCount s'.nd.cache.val = 7) ∨
       Link.destination Mem s' (.V6 a) = ok none) →
      Machines.Calls.Busy linkTakes s' s'.now ∧
      ∀ s'', linkLayer.prepare s' s'.now = ok (none, s'') →
        ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max := by
  obtain ⟨s', es, q', hres, hruns, hsil, hnow', _, inv'⟩ := LinkLayerNdCore.resolve6_spec inv addr
  refine ⟨s', es, q', hres, hruns, flatMap_silent_below hsil, flatMap_silent_above hsil,
    flatMap_silent_up hsil, flatMap_silent_down hsil, fun e he => (hsil e he).2.2.2.2,
    inv', ?_, hnow', ?_⟩
  · intro hclean
    obtain ⟨hnm', hnod'⟩ := runs_silent_preserves_not_overdue hruns hsil hclean.1 hclean.2.1 (owedNsMatched_of_stateInv inv)
    exact hnow' ▸ cleanAt_of_not_overdue inv' hnm' (hnow'.symm ▸ hnod')
  · intro a haddr_eq hpre hguard
    -- Prove `HasActiveOrTentative s'` unconditionally from `hpre` + `hguard`!
    have hhat' : HasActiveOrTentative s' := by
      have hresolve_pres : HasActiveOrTentative s → HasActiveOrTentative s' := by
        intro hhat
        have hmcast := (is_multicast_spec addr).1
        by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
        · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
            rcases hskip with h | h | h
            · simp [h]
            · simp [h]
            · rw [decide_eq_true h]; simp
          unfold discovery.Link.resolve6 at hres; rw [hmcast, Std.bind_ok, ite_eq_left hcond, ok.injEq] at hres
          subst hres; exact hhat
        · push Not at hskip; obtain ⟨h0, h1, hm⟩ := hskip
          have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
            rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
          unfold discovery.Link.resolve6 at hres
          simp only [hmcast, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hdue : s.due ≤ s.now
          · obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, inv1⟩ := LinkLayerNdCore.timers_spec inv hdue
            rw [ite_eq_left hdue, htim, Std.bind_ok] at hres
            have hhat1 := timers_preserves_hasActiveOrTentative inv hdue htim hhat
            exact resolve6_now_preserves_hasActiveOrTentative inv1 addr (hs1_now ▸ hres) hhat1
          · rw [ite_eq_right hdue, Std.bind_ok] at hres
            exact resolve6_now_preserves_hasActiveOrTentative inv addr hres hhat
      rcases hpre with ⟨hstale, hac7, h1⟩ | ⟨hdest_none, h0, h1, hm, src, hsrc, hsrc_or_tent⟩
      · -- Case 1: `stale_would_fill_active s (.V6 a) = ok true ∧ activeCount s = 7 ∧ addr ≠ 1#u128`
        by_cases hhat0 : HasActiveOrTentative s
        · exact hresolve_pres hhat0
        · -- Unfold `stale_would_fill_active` to extract `a[0] ≠ 255`, `addr ≠ 0`, and a `.Stale` slot `k` for `addr`!
          have ha16 : a.val.length = 16 := a.property
          have hstale_info : a.val[0]'(by omega) ≠ 255#u8 ∧ addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
              ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = addr ∧ nb.failed = false ∧
                (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) := by
            unfold Link.stale_would_fill_active at hstale
            obtain ⟨b0, hb0, hstale⟩ := result_bind_eq_ok hstale
            have hb0_eq : b0 = a.val[0]'(by omega) := by
              obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
              rw [hr, ok.injEq] at hb0; subst hb0; simpa using hrv
            subst hb0_eq
            by_cases h255 : a.val[0]'(by omega) = 255#u8
            · rw [ite_eq_left h255, ok.injEq] at hstale; cases hstale
            · rw [ite_eq_right h255] at hstale
              simp only [lift, Std.bind_ok, ← haddr_eq] at hstale
              obtain ⟨oe, hoe, hoe_spec⟩ := entry_spec s.nd addr
              rw [hoe, Std.bind_ok] at hstale
              cases oe with
              | none => simp only [ok.injEq] at hstale; cases hstale
              | some en =>
                have hreach_st : en.reach = .Stale ∨ en.reach = .Reachable := by
                  cases hr : en.reach <;> simp only [hr, Std.bind_ok] at hstale
                  all_goals
                    obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
                    obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
                    obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
                    try (simp only [Bool.false_and, ok.injEq] at hstale; cases hstale)
                  · exact Or.inr rfl
                  · exact Or.inl rfl
                have hfind := hoe_spec
                cases hfn : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
                | none => rw [hfn] at hfind; simp at hfind
                | some nb =>
                  rw [hfn] at hfind; simp only [Option.bind_some] at hfind
                  have hnb_live : nb.failed = false := by
                    cases hfl : nb.failed
                    · rfl
                    · rw [hfl] at hfind; simp at hfind
                  simp only [hnb_live, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfind
                  have hnb_mem := List.mem_of_find?_eq_some hfn
                  have hnb_p := List.find?_some hfn
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnb_p
                  have hnb_a : nb.address = addr := ip6Of_inj hnb_p.2
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb_mem
                  have hk8 : k < 8 := by rw [cache_len_8] at hk; exact hk
                  have hm : addr.val / 2 ^ 120 ≠ 0xff := by
                    intro hff
                    have hbyte0 : addr.val / 2 ^ 120 = (a.val[0]'(by omega)).val := by
                      rw [haddr_eq]
                      have hget := LinkNdHostRfc.addr_get (core.num.U128.from_be_bytes a).val 0 (by decide)
                      have hfb := LinkLayerNdWire.from_be_bytes_get a 0 (by decide)
                      have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
                      have hlt : (core.num.U128.from_be_bytes a).val / 2 ^ 120 < 256 := by
                        have := (core.num.U128.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; omega
                      have hv1 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (core.num.U128.from_be_bytes a).val / 2 ^ 120 := by
                        have : (ip6Of (core.num.U128.from_be_bytes a))[0] = _root_.Link.ofWire (Wire.byte ((core.num.U128.from_be_bytes a).val / 2 ^ 120)) := by
                          simpa [ip6Of, bytes16, hpow] using hget
                        rw [this]; exact (Wire.byte_val _).trans (Nat.mod_eq_of_lt hlt)
                      have hv2 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (a.val[0]'(by omega)).val := by
                        rw [hfb]; rfl
                      omega
                    exact h255 (UScalar.eq_of_val_eq (by rw [← hbyte0, hff]; rfl))
                  exact ⟨h255, hnb_a ▸ hnb_p.1, hm, k, hk8, _, List.getElem?_eq_getElem hk, hnb_a, hnb_live, hfind ▸ hreach_st⟩
          obtain ⟨ha0_ne255, h0, hm, k_st, hk_st8, nb_st, hnb_st_get, hnb_st_a, hnb_st_live, hnb_st_r⟩ := hstale_info
          -- Since `activeCount s = 7 > 0` and `¬ HasActiveOrTentative s`, we MUST have `s.due ≤ s.now`!
          have hdue : s.due ≤ s.now := by
            by_contra hnot
            have hac_pos : 0 < activeCount s.nd.cache.val := by omega
            unfold activeCount at hac_pos
            obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
            have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
            apply hhat0; right; left
            refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
            cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · right; right; refine ⟨rfl, ?_⟩
              by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
              · right; right
                have hdb := (inv.due_bound.2.2.1 _ hnb_mem hnz).1
                have hdl := (inv.cache_fields _ hnb_mem hnz).2.2.2.2.2.2.2.2.1 hnf
                have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hnot; omega
                rw [hdl] at hdb; unfold cacheDeadline at hdb
                simp only [hwn, hrc] at hdb; unfold activeAt at hdb; omega
              · left; exact hwn
          rcases hguard with ⟨s₀, hprep₀⟩ | hguard_s'
          · -- Branch 1: `prepare s₀ s.now = ok (none, s)` contradicts `activeCount s = 7` + 1 `.Stale` + `¬ HasActiveOrTentative s`!
            exfalso
            have hret_pos : 0 < s.nd.retrans_ms.val := (cachePure_of_stateInv inv).1
            have hp := prepare_none_no_all_expired_probes hprep₀ hdue hret_pos
            have hno_inc : ¬ HasInc s.nd.cache := by
              rintro ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩
              exact hhat0 (Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩))
            have hno_hole : ¬ HasHole s.nd.cache := by
              rintro ⟨j_h, hj_h8, nb_h, hnb_h, hzh⟩
              -- Counting: 7 active slots + 1 `.Stale` slot (`k_st`) + 1 hole (`j_h`) = 9 > 8!
              have hact_le : activeCount s.nd.cache.val ≤ 6 := by
                have hlen8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
                have hne_hk : j_h ≠ k_st := by
                  intro heq; subst heq; rw [hnb_st_get, Option.some.injEq] at hnb_h; subst hnb_h
                  exact h0 (hnb_st_a.symm.trans hzh)
                have hcp1 : ∀ (ys : List nd.Neighbour6) (p : nd.Neighbour6 → Bool) (k : Nat),
                    k < ys.length → (∀ y, ys[k]? = some y → p y = false) → ys.countP p + 1 ≤ ys.length := by
                  intro ys p; induction ys with
                  | nil => intro _ h; simp at h
                  | cons hd tl iha =>
                    intro k hk hpk; cases k with
                    | zero =>
                      have h0 : p hd = false := hpk hd rfl
                      have hle := List.countP_le_length (p := p) (l := tl)
                      rw [List.countP_cons, h0]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
                    | succ k' =>
                      have hih := iha k' (by simp at hk; omega) (fun y hy => hpk y hy)
                      rw [List.countP_cons, List.length_cons]; split_ifs <;> omega
                have hcp_sum : ∀ (l : List nd.Neighbour6) (p : nd.Neighbour6 → Bool) (i1 i2 : Nat),
                    i1 < l.length → i2 < l.length → i1 ≠ i2 →
                    (∀ x, l[i1]? = some x → p x = false) →
                    (∀ x, l[i2]? = some x → p x = false) →
                    l.countP p + 2 ≤ l.length := by
                  intro l p
                  induction l with
                  | nil => intro _ _ h1; simp at h1
                  | cons x xs ih =>
                    intro i1 i2 h1 h2 hne hp1 hp2
                    cases i1 with
                    | zero =>
                      cases i2 with
                      | zero => exact absurd rfl hne
                      | succ i2' =>
                        have hpx : p x = false := hp1 x rfl
                        have h1_xs := hcp1 xs p i2' (by simp at h2; omega) (fun y hy => hp2 y hy)
                        rw [List.countP_cons, hpx, List.length_cons]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                    | succ i1' =>
                      cases i2 with
                      | zero =>
                        have hpx : p x = false := hp2 x rfl
                        have h1_xs := hcp1 xs p i1' (by simp at h1; omega) (fun y hy => hp1 y hy)
                        rw [List.countP_cons, hpx, List.length_cons]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
                      | succ i2' =>
                        have hih := ih i1' i2' (by simp at h1; omega) (by simp at h2; omega) (by omega)
                          (fun y hy => hp1 y hy) (fun y hy => hp2 y hy)
                        rw [List.countP_cons, List.length_cons]; split_ifs <;> omega
                unfold activeCount
                have hle8 : s.nd.cache.val.countP
                    (fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) + 2 ≤
                    s.nd.cache.val.length :=
                  hcp_sum s.nd.cache.val _ j_h k_st (by omega) (by omega) hne_hk
                    (fun x hx => by rw [hnb_h, Option.some.injEq] at hx; subst hx; simp [hzh])
                    (fun x hx => by
                      rw [hnb_st_get, Option.some.injEq] at hx; subst hx
                      rcases hnb_st_r with h | h <;> simp [h])
                have hle6 : s.nd.cache.val.countP
                    (fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) ≤ 6 := by
                  omega
                exact hle6
              omega
            rcases hp with hhole | hinc | hall_ok
            · exact hno_hole hhole
            · exact hno_inc hinc
            · have hac_pos : 0 < activeCount s.nd.cache.val := by omega
              unfold activeCount at hac_pos
              obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
              simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
              have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
              have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
              have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
              apply hhat0; right; left
              refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
              cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · right; right; refine ⟨rfl, ?_⟩
                by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
                · by_cases hdl : (s.nd.cache.val[j]'hj).deadline ≤ s.now
                  · exact Or.inr (hall_ok j hj8 _ (List.getElem?_eq_getElem hj) hnz hnf hrc hwn hdl)
                  · right; right
                    have hdl_eq := (inv.cache_fields _ hnb_mem hnz).2.2.2.2.2.2.2.2.1 hnf
                    have hgt : s.now.val < (s.nd.cache.val[j]'hj).deadline.val := by have : ¬ ((s.nd.cache.val[j]'hj).deadline.val ≤ s.now.val) := hdl; omega
                    rw [hdl_eq] at hgt; unfold cacheDeadline at hgt
                    simp only [hwn, hrc] at hgt; unfold activeAt at hgt; omega
                · left; exact hwn
          · -- Branch 2 or 3: unfold `resolve6` (`timers` -> `s1`, then `resolve6_now` -> `s'`)!
            have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
              rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
            have hres_u := hres
            unfold discovery.Link.resolve6 at hres_u
            simp only [(is_multicast_spec addr).1, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u
            obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, _, _, _, _, _, _, inv1, hq1, _, _⟩ :=
              timers_quiescent_full inv hdue
            rw [ite_eq_left hdue, htim, Std.bind_ok] at hres_u
            have hrn1 : discovery.Link.resolve6_now Mem s1 s1.now addr = ok s' := hs1_now ▸ hres_u
            by_cases hhat1 : HasActiveOrTentative s1
            · exact resolve6_now_preserves_hasActiveOrTentative inv1 addr hrn1 hhat1
            · -- `¬ HasActiveOrTentative s1` + `TimersQuiescentFull s1` -> `activeCount s1 = 0`!
              have hac1_zero : activeCount s1.nd.cache.val = 0 := by
                by_contra hpos
                have hac_pos : 0 < activeCount s1.nd.cache.val := by omega
                unfold activeCount at hac_pos
                obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                have hnz : (s1.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                have hnf : (s1.nd.cache.val[j]'hj).failed = false := hpred.1.2
                have hq := hq1
                apply hhat1; right; left
                refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                cases hrc : (s1.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · right; right; refine ⟨rfl, ?_⟩
                  by_cases hwn : (s1.nd.cache.val[j]'hj).want_ns = .Nothing
                  · right; right; exact (hq.2.1 _ hnb_mem hnz hnf hwn).2.2 (Or.inr hrc)
                  · left; exact hwn
              -- `nb_st` (live `.Stale`/`.Reachable` for `addr`) is STILL at slot `k_st` in `s1`!
              obtain ⟨nb_st1, hs1_st, hnb_st1_a0, hnb_st1_live, hnb_st1_r⟩ :=
                timers_preserves_inactive inv htim hk_st8 hnb_st_get (hnb_st_a ▸ h0) hnb_st_live hnb_st_r
              have hnb_st1_a : nb_st1.address = addr := hnb_st1_a0.trans hnb_st_a
              -- Now analyze `resolve6_now Mem s1 s1.now addr = ok s'`!
              have hrn_p := resolve6_now_eq_or_hole_inc hrn1
              rcases hrn_p.2.2.2 with ⟨hc_eq, _⟩ | hhole_s' | hinc_s'
              · -- `s'.nd.cache = s1.nd.cache`: contradicts BOTH Branch 2 (`activeCount s' = 7`) and Branch 3 (`destination s' = none`)!
                exfalso
                rcases hguard_s' with ⟨_, hac7'⟩ | hdest_none'
                · rw [hc_eq] at hac7'; omega
                · obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s' a
                  rw [hdest_none', ok.injEq] at hom; subst hom
                  have hres_none' : nd.Nd.resolved Mem s'.nd addr = ok none := by
                    have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none'
                  obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s'.nd addr
                  rw [hres_none', ok.injEq] at hr; subst hr
                  have hnb_mem' : nb_st1 ∈ s'.nd.cache.val := List.mem_of_getElem? (hc_eq ▸ hs1_st)
                  have hfind_some : (s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                    rw [List.find?_isSome]; exact ⟨nb_st1, hnb_mem', by rw [bne_iff_ne.mpr (hnb_st1_a ▸ h0), decide_eq_true (congrArg ip6Of hnb_st1_a)]; rfl⟩
                  cases hfn : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                  | none => rw [hfn] at hfind_some; cases hfind_some
                  | some x =>
                    rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                    have hx_mem := List.mem_of_find?_eq_some hfn
                    have hx_p := List.find?_some hfn
                    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
                    have hx_a : x.address = addr := ip6Of_inj hx_p.2
                    obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
                    have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
                    have hjx_eq : jx = k_st := by
                      by_contra hne
                      exact inv1.cache_nodup jx k_st hjx8 hk_st8 hne _ nb_st1
                        (hc_eq ▸ List.getElem?_eq_getElem hjx) hs1_st hx_p.1 (hnb_st1_a ▸ h0) (hx_a.trans hnb_st1_a.symm)
                    subst hjx_eq
                    have hge : s1.nd.cache.val[jx]? = some (s'.nd.cache.val[jx]'hjx) := by
                      rw [← hc_eq]; exact List.getElem?_eq_getElem hjx
                    rw [hs1_st, Option.some.injEq] at hge
                    rw [← hge, hnb_st1_live] at hrf
                    rcases hnb_st1_r with hrc | hrc <;> simp [hrc] at hrf
              · -- `HasHole s'.nd.cache`: in `resolve6_now`, `pl < 8` eviction branch reaches `apply6` inserting `.Incomplete`!
                unfold discovery.Link.resolve6_now at hrn1
                simp only [(is_multicast_spec addr).1, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn1
                obtain ⟨pl, hpl, hpl_le, _, hpl_lt, hpl_ge⟩ := place_spec s1.nd addr
                have hpl8 : pl < 8#usize := by
                  by_contra hge
                  have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hge; omega
                  exact hpl_ge h0 k_st (by omega) nb_st1 hs1_st hnb_st1_a
                rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left hpl8] at hrn1
                obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
                obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s1.nd
                have hac0 : ac.val = 0 := by rw [hacv.1, hac1_zero]
                obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
                have hac1e : ac1.val = ac.val + 1 := by simpa using hac1v
                have hlt8 : ac1 < 8#usize := by show ac1.val < (8#usize).val; have : (8#usize).val = 8 := rfl; omega
                simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok, hen0, hac_eq, hac1, cache_len_eq] at hrn1
                have hnot_eq : s' ≠ s1 := by
                  intro heq; subst s'
                  rcases hguard_s' with ⟨_, hac7'⟩ | hdest_none'
                  · omega
                  · obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s1 a
                    rw [hdest_none', ok.injEq] at hom; subst hom
                    have hres_none' : nd.Nd.resolved Mem s1.nd addr = ok none := by
                      have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none'
                    obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s1.nd addr
                    rw [hres_none', ok.injEq] at hr; subst hr
                    have hnb_mem' : nb_st1 ∈ s1.nd.cache.val := List.mem_of_getElem? hs1_st
                    have hfind_some : (s1.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                      rw [List.find?_isSome]; exact ⟨nb_st1, hnb_mem', by rw [bne_iff_ne.mpr (hnb_st1_a ▸ h0), decide_eq_true (congrArg ip6Of hnb_st1_a)]; rfl⟩
                    cases hfn : s1.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                    | none => rw [hfn] at hfind_some; cases hfind_some
                    | some x =>
                      rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                      have hx_mem := List.mem_of_find?_eq_some hfn
                      have hx_p := List.find?_some hfn
                      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
                      have hx_a : x.address = addr := ip6Of_inj hx_p.2
                      obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
                      have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
                      have hjx_eq : jx = k_st := by
                        by_contra hne
                        exact inv1.cache_nodup jx k_st hjx8 hk_st8 hne _ nb_st1
                          (List.getElem?_eq_getElem hjx) hs1_st hx_p.1 (hnb_st1_a ▸ h0) (hx_a.trans hnb_st1_a.symm)
                      subst hjx_eq
                      have hge := List.getElem?_eq_getElem hjx
                      rw [hs1_st, Option.some.injEq] at hge
                      rw [← hge, hnb_st1_live] at hrf
                      rcases hnb_st1_r with hrc | hrc <;> simp [hrc] at hrf
                obtain ⟨b1, -, hrn1⟩ := result_bind_eq_ok hrn1
                by_cases htrig : (((b1 && decide (s1.due = core.num.U64.MAX)) && decide (s1.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = true
                · rw [ite_eq_left htrig] at hrn1
                  obtain ⟨bcr, -, hrn1⟩ := result_bind_eq_ok hrn1
                  cases bcr with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn1
                    exact absurd hrn1.symm hnot_eq
                  | true =>
                  simp only [↓reduceIte, note_ns_evicted_spec, Std.bind_ok, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair] at hrn1
                  obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
                    (Slice.update_spec s1.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
                      (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
                  rw [hsl2, Std.bind_ok] at hrn1
                  let t_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s1.nd.cache sl2
                  have ht_val : t_arr.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
                    have hb' : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
                    exact (arrayMutBack_val s1.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
                  let nd_ev : ArrayNd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld en0.ns_spaced_from }
                  let nd_t : ArrayNd := { nd_ev with cache := t_arr }
                  have ht_ac0 : activeCount t_arr.val = 0 := by
                    by_contra hpos
                    have hp : 0 < activeCount t_arr.val := by omega
                    unfold activeCount at hp
                    obtain ⟨x, hx_mem, hxp⟩ := List.countP_pos_iff.mp hp
                    rw [ht_val] at hx_mem
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_mem
                    by_cases hjp : j = pl.val
                    · subst hjp; rw [List.getElem_set_self] at hxp; simp [nd.NO_NEIGHBOUR6] at hxp
                    · rw [List.getElem_set_ne (Ne.symm hjp)] at hxp
                      have hpos1 : 0 < activeCount s1.nd.cache.val :=
                        List.countP_pos_iff.mpr ⟨_, List.getElem_mem (by simpa using hj), hxp⟩
                      omega
                  obtain ⟨ac', hac'_eq, hac'v⟩ := active_count_spec nd_t
                  have hac'0 : ac'.val = 0 := by rw [hac'v.1]; exact ht_ac0
                  obtain ⟨ac1', hac1', hac1'v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac') (y := 1#usize) (usize_add1_bound (by omega)))
                  have hac1'e : ac1'.val = ac'.val + 1 := by simpa using hac1'v
                  have hnot_ge : ¬ (ac1' ≥ 8#usize) := by intro h; have h8 : (8#usize).val = 8 := rfl; have : 8 ≤ ac1'.val := h; omega
                  obtain ⟨v', hv', -, -, hv'_ne⟩ := victim_spec nd_t
                  have hv'_ne8 : v' ≠ 8#usize := by
                    intro hv8
                    have hpl_mem : nd.NO_NEIGHBOUR6 ∈ nd_t.cache.val := by
                      change nd.NO_NEIGHBOUR6 ∈ t_arr.val; rw [ht_val]
                      exact List.mem_of_getElem? (List.getElem?_set_self (by rw [cache_len_8]; exact hpl8))
                    exact (hv'_ne (by rw [hv8]; rfl) nd.NO_NEIGHBOUR6 hpl_mem).1 (by simp [nd.NO_NEIGHBOUR6])
                  obtain ⟨ac_r, hac_r, hrn1⟩ := result_bind_eq_ok hrn1
                  have hac_eq_r : ac_r = ac' := by
                    have hnd_eq : ({ ({ s1 with nd := nd_ev } : ArrayLink).nd with cache := t_arr } : ArrayNd) = nd_t := rfl
                    rw [← ok.injEq, ← hac_r, ← hac'_eq]
                  subst hac_eq_r
                  obtain ⟨ac1_r, hac1_r, hrn1⟩ := result_bind_eq_ok hrn1
                  rw [hac1', ok.injEq] at hac1_r; subst hac1_r
                  rw [ite_eq_right hnot_ge] at hrn1
                  obtain ⟨v_r, hv_r, hrn1⟩ := result_bind_eq_ok hrn1
                  have hv_eq_r : v_r = v' := by rw [← ok.injEq, ← hv_r, ← hv']
                  subst hv_eq_r
                  rw [ite_eq_right hv'_ne8] at hrn1
                  rw [is_router_spec, Std.bind_ok] at hrn1
                  let b2 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ nd_t.routers.val, r.address = addr)
                  let rtr : nd.IsRouter := if b2 then .Yes else .No
                  have hrtr_eq : (if b2 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                    dsimp only [rtr]; cases b2 <;> rfl
                  rw [hrtr_eq, Std.bind_ok] at hrn1
                  have hnud : nd.nud_step none (nd.Event.Send rtr) =
                      ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                    unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
                  rw [hnud, Std.bind_ok] at hrn1
                  change discovery.Link.apply6 Mem { s1 with nd := nd_t } s1.now addr
                    (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                    { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s' at hrn1
                  obtain ⟨-, -, -, hres_a⟩ := apply6_some_inc_makes_inc h0 rfl (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS]) hrn1
                  rcases hres_a with ⟨_, _, hvac⟩ | ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩
                  · exact absurd (hvac v_r hv') hv'_ne8
                  · exact Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩)
                · exfalso; rw [ite_eq_right htrig, ok.injEq] at hrn1; exact hnot_eq hrn1.symm
              · obtain ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩ := hinc_s'
                exact Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩)
      · rcases hsrc_or_tent with hsrc_nz | htent
        · -- `assigned_source s.nd = ok src`, `src ≠ 0#u128`, `destination s (.V6 a) = ok none`!
          by_cases hhat0 : HasActiveOrTentative s
          · exact hresolve_pres hhat0
          · have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
              rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
            have hres_u := hres
            unfold discovery.Link.resolve6 at hres_u
            simp only [(is_multicast_spec addr).1, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u
            have hphase1 : ∃ s1 q1,
                (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
                s1.now = s.now ∧ StateInv c s1 q1 ∧
                (∃ o ∈ s1.nd.own.val.take s1.nd.own_len.val, o.state = .Assigned) ∧
                (∀ nb ∈ s1.nd.cache.val, nb.address ≠ addr) ∧
                (¬ HasActiveOrTentative s1 → activeCount s1.nd.cache.val = 0) ∧
                (¬ HasActiveOrTentative s1 → ∀ nb ∈ s1.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = false) := by
              have ha16 : a.val.length = 16 := a.property
              have ha0_ne255 : a.val[0]'(by omega) ≠ 255#u8 := by
                intro h255
                have hbyte0 : addr.val / 2 ^ 120 = (a.val[0]'(by omega)).val := by
                  rw [haddr_eq]
                  have hget := LinkNdHostRfc.addr_get (core.num.U128.from_be_bytes a).val 0 (by decide)
                  have hfb := LinkLayerNdWire.from_be_bytes_get a 0 (by decide)
                  have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
                  have hlt : (core.num.U128.from_be_bytes a).val / 2 ^ 120 < 256 := by
                    have := (core.num.U128.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; omega
                  have hv1 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (core.num.U128.from_be_bytes a).val / 2 ^ 120 := by
                    have : (ip6Of (core.num.U128.from_be_bytes a))[0] = _root_.Link.ofWire (Wire.byte ((core.num.U128.from_be_bytes a).val / 2 ^ 120)) := by
                      simpa [ip6Of, bytes16, hpow] using hget
                    rw [this]; exact (Wire.byte_val _).trans (Nat.mod_eq_of_lt hlt)
                  have hv2 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (a.val[0]'(by omega)).val := by
                    rw [hfb]; rfl
                  omega
                rw [h255] at hbyte0; exact hm hbyte0
              have hres_s_none : nd.Nd.resolved Mem s.nd addr = ok none := by
                obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s a
                rw [hdest_none, ok.injEq] at hom; subst hom
                have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none
              have habs_or_failed_s : ∀ nb ∈ s.nd.cache.val, nb.address = addr → nb.failed = true ∧ nb.deadline.val ≤ s.now.val := by
                intro nb hnb heq
                obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s.nd addr
                rw [hres_s_none, ok.injEq] at hr; subst hr
                have hnz : nb.address ≠ 0#u128 := heq ▸ h0
                have hfind_some : (s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                  rw [List.find?_isSome]; exact ⟨nb, hnb, by rw [bne_iff_ne.mpr hnz, decide_eq_true (congrArg ip6Of heq)]; rfl⟩
                cases hfn : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                | none => rw [hfn] at hfind_some; cases hfind_some
                | some x =>
                  rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                  have hx_mem := List.mem_of_find?_eq_some hfn
                  have hx_p := List.find?_some hfn
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
                  have hx_a : x.address = addr := ip6Of_inj hx_p.2
                  obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
                  obtain ⟨jn, hjn, rfl⟩ := List.getElem_of_mem hnb
                  have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
                  have hjn8 : jn < 8 := by rw [cache_len_8] at hjn; exact hjn
                  have hjeq : jx = jn := by
                    by_contra hne
                    exact inv.cache_nodup jx jn hjx8 hjn8 hne _ _
                      (List.getElem?_eq_getElem hjx) (List.getElem?_eq_getElem hjn) hx_p.1 hnz (hx_a.trans heq.symm)
                  subst hjeq
                  cases hfl : (s.nd.cache.val[jx]'hjx).failed with
                  | true =>
                    refine ⟨rfl, ?_⟩
                    by_contra hlt
                    exact hhat0 (Or.inr (Or.inl ⟨jx, hjx8, _, List.getElem?_eq_getElem hjx, hnz, Or.inl ⟨hfl, by omega⟩⟩))
                  | false =>
                    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hrf
                    have hx_inc : (s.nd.cache.val[jx]'hjx).entry.reach = .Incomplete := by
                      cases hrc : (s.nd.cache.val[jx]'hjx).entry.reach <;> simp [hrc] at hrf; rfl
                    exact absurd (Or.inr (Or.inl ⟨jx, hjx8, _, List.getElem?_eq_getElem hjx, hnz, Or.inr ⟨hfl, Or.inl hx_inc⟩⟩)) hhat0
              have hass_s : ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned := by
                obtain ⟨r, hr, hnz_imp, _⟩ := assigned_source_spec s.nd inv.own_len_le
                  (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
                rw [hsrc, ok.injEq] at hr; subst hr
                obtain ⟨o, ho, hst, _⟩ := hnz_imp hsrc_nz; exact ⟨o, ho, hst⟩
              by_cases hdue : s.due ≤ s.now
              · obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, _, _, _, _, _, _, inv1, hq1, _, _⟩ :=
                  timers_quiescent_full inv hdue
                obtain ⟨s0, -, q0, hl0, hs0_eq, _, _, _, _, inv0⟩ :=
                  timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
                have hs0_id : s0 = s := by
                  obtain ⟨s0', -, -, hl0', _, _, _, _, hnoop0, _⟩ :=
                    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
                  rw [hl0, ok.injEq] at hl0'
                  have : s0 = s0' := by
                    cases s0 with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
                    cases s0' with | mk _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
                    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hl0'
                    rcases hl0' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
                  rw [this]; exact hnoop0 (fun j _ hj o ho ht => absurd (Or.inr (Or.inr ⟨j, hj, o, ho, ht⟩)) hhat0)
                subst s0
                obtain ⟨s2, hl1, _, hs2_now, hs2_own, hs2_ownl, _, _, _, _, _, _, _, _, _⟩ :=
                  timers_loop1_quiescent_pure 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl
                obtain ⟨habs2, hnf2⟩ := timers_loop1_abs_nf_pure addr h0 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl
                  (fun j hj => by have h0v : (0#usize).val = 0 := rfl; omega) (fun j _ _ nb hnb => habs_or_failed_s nb (List.mem_of_getElem? hnb)) s2 hl1
                -- Match `s1` with `s2` on `own`, `own_len`, `cache`!
                have htim_u := htim
                unfold discovery.Link.timers at htim_u
                have hs_repack : ({
                    medium := s.medium, address := s.address, addresses := s.addresses,
                    addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts,
                    neighbours := s.neighbours, keep_ms := s.keep_ms,
                    nd := {
                      own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache, routers := s.nd.routers,
                      base_reachable_ms := s.nd.base_reachable_ms, reachable_ms := s.nd.reachable_ms,
                      retrans_ms := s.nd.retrans_ms, cur_hop_limit := s.nd.cur_hop_limit,
                      link_mtu := s.nd.link_mtu, dad_transmits := s.nd.dad_transmits,
                      loopback := s.nd.loopback, solicitations := s.nd.solicitations,
                      solicit_at := s.nd.solicit_at, seed := s.nd.seed, generation := s.nd.generation,
                      dests := s.nd.dests, enabled := s.nd.enabled, enabled_at := s.nd.enabled_at,
                      rs_delay := s.nd.rs_delay, last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld,
                      dest_next := s.nd.dest_next }
                    owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
                    owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
                    now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due } : ArrayLink) = s := by
                  cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
                rw [hl0, Std.bind_ok] at htim_u
                simp only [uncurry_apply_pair, hs_repack, hl1, Std.bind_ok] at htim_u
                obtain ⟨n3, hl2, hn3_own, hn3_ownl, hn3_cache, -, -, -, -, -⟩ :=
                  timers_loop2_pure 2 s2.nd s.now 0#usize (by decide) rfl
                rw [hl2, Std.bind_ok] at htim_u
                have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
                  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
                    (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
                      (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
                  have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
                  rwa [this] at hr
                let sol3 : U64 :=
                  if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
                  then core.num.U64.MAX else n3.solicit_at
                have hsol_step : (if (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
                    then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
                  dsimp only [sol3]; split_ifs <;> rfl
                rw [h1001, Std.bind_ok, elapsed_spec, Std.bind_ok] at htim_u
                have h1001v : (1001#u64).val = 1001 := rfl
                rw [h1001v, hsol_step, Std.bind_ok] at htim_u
                have hs2_repack : ({
                    medium := s2.medium, address := s2.address, addresses := s2.addresses,
                    addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
                    neighbours := s2.neighbours, keep_ms := s2.keep_ms,
                    nd := {
                      own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
                      base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
                      retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
                      link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
                      loopback := n3.loopback, solicitations := n3.solicitations,
                      solicit_at := sol3, seed := n3.seed, generation := n3.generation,
                      dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
                      rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
                      dest_next := n3.dest_next },
                    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
                    owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
                    now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
                    { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; cases n3; rfl
                obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
                  (by change n3.own_len.val ≤ 4; rw [hn3_ownl, hs2_ownl]; exact inv.own_len_le)
                rw [hs2_repack, hd', Std.bind_ok] at htim_u
                have hs1_eq_d' : ({
                    medium := s2.medium, address := s2.address, addresses := s2.addresses,
                    addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts,
                    neighbours := s2.neighbours, keep_ms := s2.keep_ms,
                    nd := {
                      own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
                      base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
                      retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
                      link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
                      loopback := n3.loopback, solicitations := n3.solicitations,
                      solicit_at := sol3, seed := n3.seed, generation := n3.generation,
                      dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
                      rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
                      dest_next := n3.dest_next },
                    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
                    owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
                    now := s2.now, due := d', unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
                    { s2 with nd := { n3 with solicit_at := sol3 }, due := d' } := by cases s2; cases n3; rfl
                rw [hs1_eq_d', ok.injEq] at htim_u; subst htim_u
                refine ⟨_, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
                  by change ∃ o ∈ n3.own.val.take n3.own_len.val, o.state = .Assigned; rw [hn3_own, hn3_ownl, hs2_own, hs2_ownl]; exact hass_s,
                  by change ∀ nb ∈ n3.cache.val, nb.address ≠ addr; rw [hn3_cache]; exact habs2, ?_, ?_⟩
                · intro hnh
                  by_contra hpos
                  dsimp only at hpos
                  have hac_pos : 0 < activeCount n3.cache.val := by omega
                  unfold activeCount at hac_pos
                  obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  have hnz : (n3.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                  have hnf : (n3.cache.val[j]'hj).failed = false := hpred.1.2
                  have hq := hq1
                  apply hnh; right; left
                  refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                  cases hrc : (n3.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · right; right; refine ⟨rfl, ?_⟩
                    by_cases hwn : (n3.cache.val[j]'hj).want_ns = .Nothing
                    · right; right; exact (hq.2.1 _ hnb_mem hnz hnf hwn).2.2 (Or.inr hrc)
                    · left; exact hwn
                · intro hnh nb hnb hnz
                  cases hfl : nb.failed with
                  | false => rfl
                  | true =>
                    exfalso
                    have hup0 : s2.owed_up_len.val = 0 := by
                      by_contra hne; exact hnh (Or.inl (by change 0 < s2.owed_up_len.val; omega))
                    have hnb2 : nb ∈ s2.nd.cache.val := by change nb ∈ n3.cache.val at hnb; rwa [hn3_cache] at hnb
                    have hlt := hnf2 hup0 nb hnb2 hnz hfl
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                    exact hnh (Or.inr (Or.inl ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inl ⟨hfl, hlt⟩⟩))
              · have hno_failed_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = false := by
                  intro nb hnb hnz
                  cases hfl : nb.failed with
                  | false => rfl
                  | true =>
                    exfalso
                    have hdb := (inv.due_bound.2.2.1 nb hnb hnz).1
                    have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hdue; omega
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                    exact hhat0 (Or.inr (Or.inl ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inl ⟨hfl, by omega⟩⟩))
                have habs_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := fun nb hnb heq => by
                  have h1 := (habs_or_failed_s nb hnb heq).1
                  have h2 := hno_failed_s nb hnb (heq ▸ h0)
                  rw [h2] at h1; cases h1
                refine ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hass_s, habs_s, ?_, fun _ => hno_failed_s⟩
                intro hnh
                by_contra hpos
                have hac_pos : 0 < activeCount s.nd.cache.val := by omega
                unfold activeCount at hac_pos
                obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
                simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
                have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
                apply hnh; right; left
                refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
                cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · right; right; refine ⟨rfl, ?_⟩
                  by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
                  · right; right
                    have hdb := (inv.due_bound.2.2.1 _ hnb_mem hnz).1
                    have hdl := (inv.cache_fields _ hnb_mem hnz).2.2.2.2.2.2.2.2.1 hnf
                    have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hdue; omega
                    rw [hdl] at hdb; unfold cacheDeadline at hdb
                    simp only [hwn, hrc] at hdb; unfold activeAt at hdb; omega
                  · left; exact hwn
            obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hass1, habs1, hac1_zero, hno_failed1⟩ := hphase1
            rw [hs1_exec, Std.bind_ok] at hres_u
            by_cases hhat1 : HasActiveOrTentative s1
            · exact resolve6_now_preserves_hasActiveOrTentative inv1 addr (hs1_now ▸ hres_u) hhat1
            · right; left
              have hres_u' : discovery.Link.resolve6_now Mem s1 s1.now addr = ok s' := hs1_now ▸ hres_u
              unfold discovery.Link.resolve6_now at hres_u'
              simp only [(is_multicast_spec addr).1, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u'
              obtain ⟨pl, hpl, hpl_le, _, hpl_lt, _⟩ := place_spec s1.nd addr
              have hpl8 : ¬ (pl < 8#usize) := by
                intro hlt
                obtain ⟨_, nb, hnb_get, hnb_a⟩ := hpl_lt hlt
                exact habs1 nb (List.mem_of_getElem? hnb_get) hnb_a
              rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right hpl8] at hres_u'
              obtain ⟨asrc1, hasrc1, _, hzero_imp⟩ := assigned_source_spec s1.nd inv1.own_len_le
                (fun i hi o ho => (inv1.own_nonzero i hi o ho).1)
              have hasrc1_nz : asrc1 ≠ 0#u128 := by
                intro heq; obtain ⟨o, ho, hst⟩ := hass1; exact hzero_imp heq o ho hst
              rw [hasrc1, Std.bind_ok, ite_eq_right hasrc1_nz] at hres_u'
              have hup0_s1 : s1.owed_up_len.val = 0 := by
                by_contra hne; exact hhat1 (Or.inl (by omega))
              have hnd0_s1 : pendingNdCount s1 = 0 := by
                by_contra hpos
                have hp : 0 < pendingNdCount s1 := by omega
                unfold pendingNdCount at hp
                obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hp
                have hact : 0 < activeCount s1.nd.cache.val := by
                  unfold activeCount
                  refine List.countP_pos_iff.mpr ⟨nb, hnb_mem, ?_⟩
                  unfold isPendingNd at hpred
                  cases hrc : nb.entry.reach <;> simp [hrc] at hpred ⊢
                  exact hpred
                have := hac1_zero hhat1; omega
              have hcr1 : Link.has_resolution_credit Mem s1 true = ok true := by
                rw [has_resolution_credit_spec s1 true (by omega)]
                have harp := pending_arp_count_le s1
                have hcond : ((true = true ∨ pendingArpCount s1 < 15) ∧
                    pendingArpCount s1 + pendingNdCount s1 < 16 ∧
                    s1.owed_up_len.val + pendingArpCount s1 + pendingNdCount s1 < 32) := by omega
                simp [hcond]
              rw [hcr1, Std.bind_ok] at hres_u'
              simp only [↓reduceIte] at hres_u'
              obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s1.nd
              have hac0 : ac.val = 0 := by rw [hacv.1, hac1_zero hhat1]
              obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
              have hac1e : ac1.val = ac.val + 1 := by simpa using hac1v
              have hlt8 : ¬ (ac1 ≥ 8#usize) := by
                intro h; have h8 : (8#usize).val = 8 := rfl; have : 8 ≤ ac1.val := h; omega
              rw [hac_eq, Std.bind_ok, hac1, Std.bind_ok, ite_eq_right hlt8] at hres_u'
              obtain ⟨v, hv, hv_le, hv_lt, hv_ne⟩ := victim_spec s1.nd
              have hv_ne8 : v ≠ 8#usize := by
                intro hv8
                have h0_lt : 0 < s1.nd.cache.val.length := by rw [cache_len_8]; decide
                have hmem0 := List.getElem_mem h0_lt
                have hslot0 := hv_ne (by rw [hv8]; rfl) _ hmem0
                have hnf0 : (s1.nd.cache.val[0]'h0_lt).failed = false := hno_failed1 hhat1 _ hmem0 hslot0.1
                have hpos : 0 < activeCount s1.nd.cache.val := by
                  unfold activeCount
                  refine List.countP_pos_iff.mpr ⟨_, hmem0, ?_⟩
                  have hcf0 := inv1.cache_fields _ hmem0 hslot0.1
                  by_cases hwn0 : (s1.nd.cache.val[0]'h0_lt).want_ns = .Nothing
                  · cases hrc0 : (s1.nd.cache.val[0]'h0_lt).entry.reach
                    · simp [hslot0.1, hnf0]
                    · exact absurd ⟨Or.inr hrc0, hwn0⟩ hslot0.2
                    · exact absurd ⟨Or.inl hrc0, hwn0⟩ hslot0.2
                    · simp [hslot0.1, hnf0]
                    · simp [hslot0.1, hnf0]
                  · rcases (hcf0.2.2.2.2.2.2.1 hwn0).2 with h | h <;> simp [hslot0.1, hnf0, h]
                have := hac1_zero hhat1; omega
              have hv_lt8 : v.val < 8 := by have : v.val ≠ 8 := fun h => hv_ne8 (UScalar.eq_of_val_eq h); omega
              rw [hv, Std.bind_ok, ite_eq_right hv_ne8] at hres_u'
              rw [is_router_spec, Std.bind_ok] at hres_u'
              let b1 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s1.nd.routers.val, r.address = addr)
              let rtr : nd.IsRouter := if b1 then .Yes else .No
              have hrtr_eq : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                dsimp only [rtr]; cases b1 <;> rfl
              rw [hrtr_eq, Std.bind_ok] at hres_u'
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
              rw [hnud, Std.bind_ok] at hres_u'
              change discovery.Link.apply6 Mem s1 s1.now addr
                (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s' at hres_u'
              obtain ⟨m_a, hm_a⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s1.now.val
              obtain ⟨sa, es_a, qa, happa, _, hpost_a, _, _, inv_a⟩ := LinkLayerNdCore.apply6_spec inv1 addr
                (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No m_a hm_a
                h0 hm (fun _ _ _ => h1)
                ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
                (fun _ _ _ _ => by simp [nd.NO_ACTIONS])
                (by simp [nd.NO_ACTIONS])
                (fun _ _ _ _ => by rw [hac1_zero hhat1]; omega)
                (fun _ nb hnb heq => absurd heq (habs1 nb hnb))
                (fun _ _ _ => let ⟨nbv, hnbv, hcond⟩ := hv_lt hv_lt8; ⟨nbv, List.mem_of_getElem? hnbv, hcond⟩)
                false (fun _ row hmem heq _ => absurd heq (habs1 row hmem))
              rw [happa, ok.injEq] at hres_u'; subst hres_u'
              have hass1_ex : ∃ i < s1.nd.own_len.val, ∃ o, s1.nd.own.val[i]? = some o ∧ o.state = .Assigned := by
                obtain ⟨o, ho_mem, ho_st⟩ := hass1
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho_mem
                have h4v : (4#usize).val = 4 := rfl
                have hi_lt : i < s1.nd.own_len.val := by
                  have := inv1.own_len_le; rw [List.length_take, s1.nd.own.property] at hi; omega
                exact ⟨i, hi_lt, _, by rw [List.getElem_take, List.getElem?_eq_getElem (by rw [s1.nd.own.property]; have := inv1.own_len_le; omega)], ho_st⟩
              obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost_a.2.2.2.2.2.1 _ rfl
              obtain ⟨en', hen'_eq, hnb'_entry, _, hnb'_want⟩ := hpost_a.2.2.2.1 nb' hnb'_mem hnb'_addr
              have hwn_mc : nb'.want_ns = .Multicast := hnb'_want hass1_ex (by simp [nd.NO_ACTIONS])
              have hnb'_live : nb'.failed = false := by
                cases hfl : nb'.failed
                · rfl
                · have := (inv_a.cache_failed nb' hnb'_mem (hnb'_addr ▸ h0) hfl).2.1
                  rw [hwn_mc] at this; cases this
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'_mem
              have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
              refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnb'_addr ▸ h0, Or.inr ⟨hnb'_live, Or.inl ?_⟩⟩
              rw [hnb'_entry]; cases hen'_eq; rfl
        · exact hresolve_pres (Or.inr (Or.inr ((has_tentative_true_iff s.nd inv.own_len_le).mp htent)))
    exact ⟨Or.inl (wake_ne_max_of_hasActiveOrTentative inv' hhat'),
      fun s'' hprep => prepare_none_wake_ne_max_of_hasActiveOrTentative inv' hhat' hprep⟩

end LinkLayerNdBridge
