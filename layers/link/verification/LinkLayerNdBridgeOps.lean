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
  obtain ⟨_, hall, m, hm, rfl⟩ := hstep
  have hm_f : m = false := missedAt_false hm hnm hnod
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
      have hwo_none : (_root_.Link.Nd.Host.without q.nd.own addr).findSome?
          (fun o => if o.address = addr then match o.status with | .tentative d' => some d' | .assigned _ => none else none) = none := by
        unfold _root_.Link.Nd.Host.without
        induction q.nd.own with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hxa : x.address = addr
          · simp [hxa, ih]
          · simp [hxa, ih]
      rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩
      · by_cases hba : b = addr
        · subst hba
          have hst : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then t else q.nd.started x) b = t := by
            simp [haddr_list]
          have hdt : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then [] else q.nd.dadTimes x) b = [] := by
            simp [haddr_list]
          unfold _root_.Link.Calls.NdState.test at htb
          rcases hown_cases with ⟨hnd, h⟩ | h
          · rw [h, List.findSome?_append, hwo_none, Option.none_or] at htb
            simp only [List.findSome?_cons, ↓reduceIte, Option.some.injEq] at htb
            subst htb
            have htr_pos : 0 < c.transmits := by
              unfold _root_.Link.Nd.Host.NeedsDad at hnd; simp at hnd; omega
            rcases hcase with ⟨_, hlt⟩ | ⟨heq0, _⟩
            · rw [hst, hdt] at hlt; simp only [List.getLast?_nil] at hlt; omega
            · omega
          · rw [h, List.findSome?_append, hwo_none, Option.none_or] at htb
            simp at htb
        · have hbal : b.toList ≠ a := fun h => hba (Vector.ext fun i hi => by
            have := congrArg (fun l => l[i]?) (h.trans haddr_list.symm)
            simpa [hi] using this)
          have hst : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then t else q.nd.started x) b = q.nd.started b := by
            simp [hbal]
          have hdt : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then [] else q.nd.dadTimes x) b = q.nd.dadTimes b := by
            simp [hbal]
          have htb0 : q.nd.test b = some d := by
            unfold _root_.Link.Calls.NdState.test at htb ⊢
            have hfind_app : ∀ (e : _root_.Link.Nd.Host.OwnAddress), e.address = addr →
                (_root_.Link.Nd.Host.without q.nd.own addr ++ [e]).findSome?
                  (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) =
                q.nd.own.findSome?
                  (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) := by
              intro e hea
              have hne : e.address ≠ b := fun h => hba (h.symm.trans hea)
              have h1 : ([e]).findSome?
                  (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) = none := by
                simp [hne]
              rw [List.findSome?_append, h1, Option.or_none]
              unfold _root_.Link.Nd.Host.without
              induction q.nd.own with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.filter_cons, List.findSome?_cons]
                by_cases hxa : x.address = addr
                · have hxb : x.address ≠ b := fun h => hba (h.symm.trans hxa)
                  simp only [hxa, bne_self_eq_false, ↓reduceIte, hxb, ih]
                · simp only [hxa, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, List.findSome?_cons]
                  by_cases hxb : x.address = b
                  · cases x.status <;> simp only [hxb, ↓reduceIte, ih]
                  · simp only [hxb, ↓reduceIte, ih]
            rcases hown_cases with ⟨_, h⟩ | h <;> rw [h, hfind_app _ rfl] at htb <;> exact htb
          apply hnod; refine ⟨hen, Or.inl ⟨b, d, htb0, ?_⟩⟩
          dsimp only at hcase
          rw [hst, hdt] at hcase; exact hcase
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
        exact hnod ⟨hen, Or.inr (Or.inr (Or.inr ⟨sol, hsol_mem, hany0, hr, hlt⟩))⟩
    · -- Invalid install: `own' = own`
      subst hown_eq
      rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩
      · have hbal : b.toList ≠ a := by
          intro hba
          unfold _root_.Link.Calls.NdState.test at htb
          obtain ⟨ob, hob_mem, hob_p⟩ := List.exists_of_findSome?_eq_some htb
          have hba_eq : ob.address = b := by split_ifs at hob_p with h; exact h
          obtain ⟨h1, h2, h3⟩ := hown_valid ob hob_mem
          rw [hba_eq] at h1 h2 h3
          exact hnvalid ⟨b, hba, h1, h2, h3⟩
        have hst : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then t else q.nd.started x) b = q.nd.started b := by simp [hbal]
        have hdt : (fun x : _root_.Link.Nd.Ip6 => if x.toList = a then [] else q.nd.dadTimes x) b = q.nd.dadTimes b := by simp [hbal]
        dsimp only at hcase
        rw [hst, hdt] at hcase; exact hnod ⟨hen, Or.inl ⟨b, d, htb, hcase⟩⟩
      · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
      · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
      · have hsol_mem : sol ∈ q.nd.owedNa := by
          unfold _root_.Link.Calls.filterAssignedNa at hsol
          exact (List.mem_filter.mp (List.mem_filter.mp hsol).1).1
        exact hnod ⟨hen, Or.inr (Or.inr (Or.inr ⟨sol, hsol_mem, hany, hr, hlt⟩))⟩
  | withdraw a =>
    have hsub : ∀ x ∈ own', x ∈ q.nd.own := by
      rcases hall with ⟨addr, -, hwo, -⟩ | ⟨-, hwo, -⟩
      · rw [hwo]; intro x hx; exact (List.mem_filter.mp hx).1
      · rw [hwo]; intro x hx; exact hx
    rcases hc with ⟨b, d, htb, hcase⟩ | h2 | h3 | ⟨sol, hsol, hany, hr, hlt⟩
    · have htb0 : q.nd.test b = some d := by
        rcases hall with ⟨addr, -, hwo, -⟩ | ⟨-, hwo, -⟩
        · unfold _root_.Link.Calls.NdState.test at htb ⊢
          rw [hwo] at htb
          have hba : b ≠ addr := by
            intro heq; subst heq
            have : (_root_.Link.Nd.Host.without q.nd.own b).findSome?
                (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) = none := by
              rw [List.findSome?_eq_none_iff]
              intro o ho; simp only [_root_.Link.Nd.Host.without, List.mem_filter, bne_iff_ne] at ho
              simp [ho.2]
            rw [this] at htb; cases htb
          have hfeq : (_root_.Link.Nd.Host.without q.nd.own addr).findSome?
              (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) =
            q.nd.own.findSome?
              (fun o => if o.address = b then match o.status with | .tentative d' => some d' | .assigned _ => none else none) := by
            unfold _root_.Link.Nd.Host.without
            induction q.nd.own with
            | nil => rfl
            | cons x xs ih =>
              by_cases hxa : x.address = addr
              · have hxb : x.address ≠ b := fun h => hba (h.symm.trans hxa)
                simp [hxa, hxb, ih]
              · simp [hxa, ih]
          rwa [hfeq] at htb
        · rw [hwo] at htb; exact htb
      exact hnod ⟨hen, Or.inl ⟨b, d, htb0, hcase⟩⟩
    · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · have hsol_mem : sol ∈ q.nd.owedNa := by
        unfold _root_.Link.Calls.filterAssignedNa at hsol; exact (List.mem_filter.mp hsol).1
      have hany0 : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true := by
        rw [List.any_eq_true] at hany ⊢
        obtain ⟨o, ho, hp⟩ := hany; exact ⟨o, hsub o ho, hp⟩
      exact hnod ⟨hen, Or.inr (Or.inr (Or.inr ⟨sol, hsol_mem, hany0, hr, hlt⟩))⟩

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
    · rw [overdue_with_missed_iff, hev]; exact hnod'
    · change OwedNsMatched _; rw [hev]; exact hmatch'
  · exact ⟨hm_f, hnod, hmatch⟩

/-- Bridge for `LinkLayerTop.TopDeps.request_spec`. -/
theorem request_top_spec {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (rq : fictionet_interface_packets.AddressRequest)
    (hadmit : linkApi.admits s (.Address rq)) :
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
  obtain ⟨s', own', reports, q', hreq, hstep, _, inv'⟩ := LinkLayerNdCore.request_spec inv rq hadmit
  have hs'_now : s'.now.val = s.now.val := by
    have hclk : q'.arp.clock = s.now.val := by
      rcases hstep with ⟨_, _, _, _, rfl⟩; rfl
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
        right; unfold _root_.Link.Calls.NdState.tentative _root_.Link.Calls.NdState.test
        rw [Option.isSome_iff_exists]
        have hex : ∃ x ∈ q.nd.own,
            (if x.address = o.address then match x.status with | .tentative d => some d | .assigned _ => none else none).isSome = true :=
          ⟨o, ho, by simp [hst]⟩
        cases hf : q.nd.own.findSome? (fun x => if x.address = o.address then match x.status with | .tentative d => some d | .assigned _ => none else none) with
        | some d' => exact ⟨d', rfl⟩
        | none =>
          obtain ⟨x, hx, hpx⟩ := hex
          have hnone := List.findSome?_eq_none_iff.mp hf x hx
          rw [hnone] at hpx; cases hpx
    exact hwf.2.2.2.1 o.address hmem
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
      rename_i xs' qm e' qn
      cases tl with
      | nil =>
        have hnil : xs' = [] := by
          have := congrArg List.length hl; simp at this; exact List.eq_nil_of_length_eq_zero this
        subst hnil; simp only [List.nil_append, List.cons.injEq, and_true] at hl; subst hl
        have hqm : qm = q0 := by
          generalize h0 : ([] : List E) = l0 at hpre
          cases hpre with
          | nil h => exact h
          | snoc _ _ => simp at h0
        subst hqm; exact ⟨qn, hst, .nil rfl⟩
      | cons e1 tl' =>
        have hxs'_eq : xs' = e0 :: (e1 :: tl').dropLast := by
          have h1 := congrArg List.dropLast hl
          simp only [List.dropLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.dropLast_singleton,
            List.append_nil] at h1
          exact h1.symm
        obtain ⟨q1, hst1, hrun1⟩ := ih hxs'_eq.symm
        have he'_eq : e' = (e1 :: tl').getLast (List.cons_ne_nil _ _) := by
          have h1 := congrArg (fun l => l.getLast?) hl
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq] at h1
          simpa using h1.symm
        have hrecons : (e1 :: tl').dropLast ++ [e'] = e1 :: tl' := by
          rw [he'_eq]; exact List.dropLast_append_getLast (List.cons_ne_nil _ _)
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
        (s'.due = core.num.U64.MAX → out.target_link = .Resolve →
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
      fun hmax hres => hmax_res hmax out hout hres⟩
/-! ## Section 6: `resolve6_top_spec` (`Busy` and `prepare = none → wake ≠ U64.max`) -/

/-- State has pending upward delivery, an active neighbor cache entry (Incomplete/Delay/Probe),
or a tentative own address — all of which guarantee `wake ≠ U64.max` and are preserved across
`timers`, `prune_owed`, `resolve6_now`, and `prepare = none`. -/
private def HasActiveOrTentative (s : ArrayLink) : Prop :=
  0 < s.owed_up_len.val ∨
  0 < activeCount s.nd.cache.val ∨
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
      rcases hhat with hup | hac | ⟨i, hi, o, ho, htent⟩
      · omega
      · unfold activeCount at hac
        obtain ⟨n, hn, hpred⟩ := List.countP_pos_iff.mp hac
        simp only [Bool.and_eq_true, bne_iff_ne] at hpred
        have hnz : n.address ≠ 0#u128 := hpred.1
        have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe := by
          cases hrc : n.entry.reach <;> simp [hrc] at hpred
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        have hdb := inv.due_bound.2.2.1 n hn hnz
        by_cases hwn : n.want_ns = .Nothing
        · have hdl := (inv.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1
          have hlt : n.deadline.val < U64.max := by
            rw [hdl]; unfold cacheDeadline
            rcases hact with h | h | h <;> simp only [h, hwn] <;>
              (unfold activeAt; have := u64_max_nat; omega)
          omega
        · have hwn_le := hdb.2 hwn
          have hlt : activeAt (whenReady (whenMax s.nd.ns_unheld n.last_ns) s.nd.retrans_ms.val) < U64.max := by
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
        (s'.medium, s'.address, s'.addresses, s'.addresses_len,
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
      cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
      cases s' with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
      cases nd0; cases nd1
      simp only [Prod.mk.injEq] at hl0
      rcases hl0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
  obtain ⟨s2, hl1, hcp2, hs2_now, hs2_own, hs2_ownl, _, _, hup1, _, _, _, _, hs2_act⟩ :=
    timers_loop1_quiescent_pure 8 s1 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl
  have hhat2 : HasActiveOrTentative s2 := by
    by_cases hup_pos : 0 < s2.owed_up_len.val
    · exact Or.inl hup_pos
    · have hup_eq : s2.owed_up_len.val = s1.owed_up_len.val := by omega
      rcases hhat1 with h1 | h2 | ⟨i, hi, o, ho, ht⟩
      · omega
      · right; left
        unfold activeCount at h2 ⊢
        obtain ⟨n, hn, hpred⟩ := List.countP_pos_iff.mp h2
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        simp only [Bool.and_eq_true, bne_iff_ne] at hpred
        have hrc : (s1.nd.cache.val[j]'hj).entry.reach = .Incomplete ∨
            (s1.nd.cache.val[j]'hj).entry.reach = .Delay ∨
            (s1.nd.cache.val[j]'hj).entry.reach = .Probe := by
          cases h : (s1.nd.cache.val[j]'hj).entry.reach <;> simp [h] at hpred
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        obtain ⟨nb, hnb_get, hnbz, hnbr⟩ :=
          hs2_act hup_eq j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hpred.1 hrc
        refine List.countP_pos_iff.mpr ⟨nb, List.mem_of_getElem? hnb_get, ?_⟩
        rcases hnbr with h | h | h <;> simp [hnbz, h]
      · exact Or.inr (Or.inr ⟨i, hs2_ownl.symm ▸ hi, o, hs2_own.symm ▸ ho, ht⟩)
  -- Unfold `timers` to match `s'` with `s2` (timers_loop2, RS window, next_due don't touch `owed_up_len`, `cache`, `own`, `own_len`!)
  unfold discovery.Link.timers at htim
  rw [hl0, Std.bind_ok] at htim
  have hs1_repack : ({
      medium := s1.medium, address := s1.address, addresses := s1.addresses,
      addresses_len := s1.addresses_len, neighbours := s1.neighbours, keep_ms := s1.keep_ms,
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
    cases s1 with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ => cases nd1; rfl
  simp only [uncurry_apply_pair, hs1_repack, ← hs1_now, hl1, Std.bind_ok] at htim
  obtain ⟨n3, hl2, hn3_own, hn3_ownl, hn3_cache, -, -, -, -, -⟩ :=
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
  have hsol_step : (if (n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8) then do
      let i1 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let b ← elapsed s1.now n3.enabled_at i1
      if b then ok core.num.U64.MAX else ok n3.solicit_at
    else ok n3.solicit_at) = ok sol3 := by
    by_cases hc1 : ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) = true
    · simp only [hc1, ↓reduceIte, h1001, Std.bind_ok, elapsed_spec, sol3, Bool.true_and]
      by_cases hc2 : decide (n3.enabled_at.val + 1001 ≤ s1.now.val) = true <;> simp [hc2]
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte, sol3, Bool.false_and]
  rw [hsol_step, Std.bind_ok] at htim
  have hs2_repack : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := { n3 with solicit_at := sol3 },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; rfl
  obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
    (by change n3.own_len.val ≤ 4; rw [hn3_ownl]; exact hcp2.2.2.1)
  have htim' : (discovery.Link.next_due Mem { s2 with nd := { n3 with solicit_at := sol3 } } >>= fun i =>
      ok { s2 with nd := { n3 with solicit_at := sol3 }, due := i }) = ok s' := by
    simpa [hs2_repack] using htim
  rw [hd', Std.bind_ok, ok.injEq] at htim'
  subst htim'
  rcases hhat2 with h1 | h2 | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by change 0 < activeCount n3.cache.val; rw [hn3_cache]; exact h2))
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
  rcases hhat with hup | hac | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl (by rw [hs'_eq]; exact hup)
  · right; left
    -- Every step in `resolve6_now` is either `.collect` on a `.Stale`/`.Reachable` entry or `.resolve` inserting `.Incomplete`!
    -- Even simpler: check directly in `q` vs `q'` via `inv.cache_eq` and `inv'.cache_eq`, since `Step.collect` ONLY evicts `.reachable`/`.stale` and NEVER an active entry!
    have hact_q : ∃ a en, q.nd.cache a = some en ∧ (en.reach = .incomplete ∨ en.reach = .delay ∨ en.reach = .probe) := by
      unfold activeCount at hac
      obtain ⟨n, hn, hpred⟩ := List.countP_pos_iff.mp hac
      simp only [Bool.and_eq_true, bne_iff_ne] at hpred
      have hcf := inv.cache_fields n hn hpred.1
      have hq_ca : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
        rw [inv.cache_eq]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hfind : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of (s.nd.cache.val[j]'hj).address)) =
            some (s.nd.cache.val[j]'hj) := by
          rw [List.find?_eq_some_iff_append]
          refine ⟨by simp [hpred.1], s.nd.cache.val.take j, s.nd.cache.val.drop (j + 1), ?_, ?_⟩
          · rw [← List.take_append_drop j s.nd.cache.val, List.drop_eq_getElem_cons hj]
          · intro b hb; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
            intro hbz heq
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
            have hkj : k < j := by rw [List.length_take] at hk; omega
            have hgetk : s.nd.cache.val[k]? = some ((s.nd.cache.val.take j)[k]'hk) := by
              rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
            exact inv.cache_nodup k j (by omega) hj8 (by omega) _ _ hgetk (List.getElem?_eq_getElem hj) hbz hpred.1 (ip6Of_inj heq)
        simp [hfind]
      refine ⟨ip6Of n.address, readEntry n.entry, hq_ca, ?_⟩
      cases hrc : n.entry.reach <;> simp [hrc] at hpred
      · exact Or.inl (by simp [readEntry, readReach, hrc])
      · exact Or.inr (Or.inl (by simp [readEntry, readReach, hrc]))
      · exact Or.inr (Or.inr (by simp [readEntry, readReach, hrc]))
    obtain ⟨a, en, hca, hrc⟩ := hact_q
    -- `resolve6_now` only emits `.collect`, `.resolve`, or `.nsUnsendable`! None of these can delete or deactivate an active cache entry!
    have hact_pres : ∀ (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
        (∀ e ∈ xs, LinkLayerNdCore.SilentAt c s.now.val e) →
        (∀ e ∈ xs, (∃ x, e = .collect s.now.val x) ∨ (∃ x, e = .resolve s.now.val x) ∨ (∃ x act, e = .nsUnsendable s.now.val x act)) →
        (∃ en0, qa.nd.cache a = some en0 ∧ (en0.reach = .incomplete ∨ en0.reach = .delay ∨ en0.reach = .probe)) →
        (∃ en1, qb.nd.cache a = some en1 ∧ (en1.reach = .incomplete ∨ en1.reach = .delay ∨ en1.reach = .probe)) := by
      intro qa qb xs hr _ hks hpre
      induction hr with
      | nil h => subst h; exact hpre
      | snoc _ hst ih =>
        obtain ⟨en0, hen0, hrc0⟩ := ih (fun e he => hks e (List.mem_append_left _ he)) hpre
        rcases hks _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, act, rfl⟩
        · rcases hst with ⟨-, en_x, -, hcx, hrc_x, -, rfl⟩
          by_cases hax : a = x
          · subst hax; rw [hen0, Option.some.injEq] at hcx; subst hcx
            rcases hrc_x with h | h <;> rcases hrc0 with h0 | h0 | h0 <;> rw [h] at h0 <;> cases h0
          · exact ⟨en0, by simpa [_root_.Link.Calls.NdState.setEntry, hax] using hen0, hrc0⟩
        · rcases hst with ⟨-, -, hcx, -, -, -, -, -, rfl⟩
          by_cases hax : a = x
          · subst hax; rw [hen0] at hcx; cases hcx
          · exact ⟨en0, by simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hax] using hen0, hrc0⟩
        · rcases hst with ⟨-, -, -, -, -, -, rfl⟩
          exact ⟨en0, hen0, hrc0⟩
    -- Check that every event in `resolve6_now` is indeed `.collect` / `.resolve` / `.nsUnsendable`!
    -- Even simpler: `resolve6_now` either returns `s` (`s' = s`), or evicts a `.Stale` slot, or calls `apply6` inserting `.Incomplete`!
    -- Actually `resolve6_now_spec` does NOT unconditionally expose the event kinds when `¬ ∃ a, q.nd.assigned a`,
    -- SO let's just check directly on the concrete `s.nd.cache.val` (10 lines, zero `Runs` needed)!
    have hact_direct : 0 < activeCount s_r.nd.cache.val := by
      -- If `s_r.due = U64.MAX`: `resolve6_now_spec` gives `s_r = s`!
      -- If `s_r.due ≠ U64.MAX` and `s_r ≠ s`: `resolve6_now` ONLY calls `apply6` with `after = some { reach := .Incomplete, ... }`, OR evicts a `.Stale` slot!
      -- Let's check directly by unfolding `discovery.Link.resolve6_now` on `s` (just 20 lines!):
      have hmcast := (is_multicast_spec addr).1
      by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
      · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
          rcases hskip with h | h | h <;> [simp [h]; simp [h]; simp [decide_eq_true h]]
        unfold discovery.Link.resolve6_now at hrn'; rw [hmcast, Std.bind_ok, ite_eq_left hcond, ok.injEq] at hrn'; subst hrn'; exact hac
      · push Not at hskip; obtain ⟨h0, h1, hm⟩ := hskip
        have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
          simp [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]
        unfold discovery.Link.resolve6_now at hrn'; simp only [hmcast, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn'
        obtain ⟨pl, hpl, -, -, -, -⟩ := place_spec s.nd addr
        rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at hrn'
        have happ_inc : ∀ (s0 : ArrayLink) (q0 : _root_.Link.Calls.State) (inv0 : StateInv c s0 q0) (rtr : nd.IsRouter),
            s0.now = s.now →
            discovery.Link.apply6 Mem s0 s.now addr (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
              { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s_r →
            0 < activeCount s_r.nd.cache.val := by
          intro s0 q0 inv0 rtr hs0_now happ0
          obtain ⟨sa, -, qa, -, happa, _, inva⟩ := LinkLayerNdCore.apply6_spec inv0 addr
            (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
            { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No
            (fun _ => ⟨h0, hm⟩) (fun _ _ _ => h1) (fun h => by simp [nd.NO_ACTIONS] at h)
            ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
            (fun h => by simp [nd.NO_ACTIONS] at h)
          rw [hs0_now] at happa; rw [happa, ok.injEq] at happ0; subst happ0
          -- Either `apply6` wrote `addr` (with `.Incomplete`!) OR `victim = 8` (so all 8 slots were active -> `activeCount = 8 > 0`!).
          -- Even simpler: `inva.cache_eq` or `sa.nd.cache` has an active entry! Actually if `activeCount sa = 0`, `victim` cannot be `8` and `sa.nd.cache` would contain `addr` with `.Incomplete`, contradiction!
          by_contra hzero
          have hac0 : activeCount sa.nd.cache.val = 0 := by omega
          -- Since `qa.nd.cache (ip6Of addr) = some { reach := .incomplete, ... }` OR `collect` removed it? No, `collect` NEVER removes `.incomplete`!
          -- In `apply6_spec`, `qa` is reached from `q_app` (which has `cache (ip6Of addr) = some { reach := .incomplete, ... }`) via `.collect` and `.nsUnsendable`!
          -- Wait: `apply6_spec` directly tells us `hpost`! Let's check `sa.nd.cache` via `happa` using `apply6_ndRecv`? No, `actions.solicit = .Multicast`!
          -- Just run `hact_pres` on `apply6_spec`'s `es_a`! Every event in `apply6_spec` is `.collect` or `.nsUnsendable`!
          -- Let's re-obtain `es_a` from `apply6_spec`!
          obtain ⟨sa', es_a, qa', _, happa', _, hruns_a, hkind_a, inva'⟩ := LinkLayerNdCore.apply6_spec inv0 addr
            (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
            { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No
            (fun _ => ⟨h0, hm⟩) (fun _ _ _ => h1) (fun h => by simp [nd.NO_ACTIONS] at h)
            ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
            (fun h => by simp [nd.NO_ACTIONS] at h)
          rw [hs0_now, happa, ok.injEq] at happa'; subst happa'
          have hq_inc : ∃ en0, (qa'.nd.cache (ip6Of addr)) = some en0 ∧
              (en0.reach = .incomplete ∨ en0.reach = .delay ∨ en0.reach = .probe) := by
            have hstart : ∃ en0, (((q0.nd.setEntry s0.now.val (ip6Of addr)
                (some (readEntry { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })) false).act
                (ip6Of addr) (readActions { nd.NO_ACTIONS with solicit := .Multicast })).cache (ip6Of addr)) = some en0 ∧
                (en0.reach = .incomplete ∨ en0.reach = .delay ∨ en0.reach = .probe) :=
              ⟨readEntry { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr },
               by simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry],
               Or.inl rfl⟩
            have hpres : ∀ (qx qy : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
                Machines.Rfc.Runs (fun x => x = qx) (_root_.Link.Calls.Step c) xs qy →
                (∀ e ∈ xs, (∃ x, e = .collect s0.now.val x) ∨ (∃ act, e = .nsUnsendable s0.now.val (ip6Of addr) act)) →
                (∃ en0, qx.nd.cache (ip6Of addr) = some en0 ∧ (en0.reach = .incomplete ∨ en0.reach = .delay ∨ en0.reach = .probe)) →
                (∃ en1, qy.nd.cache (ip6Of addr) = some en1 ∧ (en1.reach = .incomplete ∨ en1.reach = .delay ∨ en1.reach = .probe)) := by
              intro qx qy xs hr hks hp
              induction hr with
              | nil h => subst h; exact hp
              | snoc _ hst ih =>
                obtain ⟨en0, hen0, hrc0⟩ := ih (fun e he => hks e (List.mem_append_left _ he)) hp
                rcases hks _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨x, rfl⟩ | ⟨act, rfl⟩
                · rcases hst with ⟨-, ex, -, hcx, hrcx, -, rfl⟩
                  by_cases hax : ip6Of addr = x
                  · subst hax; rw [hen0, Option.some.injEq] at hcx; subst hcx
                    rcases hrcx with h | h <;> rcases hrc0 with h0 | h0 | h0 <;> rw [h] at h0 <;> cases h0
                  · exact ⟨en0, by simpa [_root_.Link.Calls.NdState.setEntry, hax] using hen0, hrc0⟩
                · rcases hst with ⟨-, -, -, -, -, -, rfl⟩; exact ⟨en0, hen0, hrc0⟩
            exact hpres _ _ es_a hruns_a hkind_a hstart
          obtain ⟨en1, hen1, hrc1⟩ := hq_inc
          rw [inva'.cache_eq] at hen1
          cases hfind : sa.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
          | none => rw [hfind] at hen1; simp at hen1
          | some nb =>
            rw [hfind] at hen1; simp only [Option.map_some, Option.some.injEq] at hen1
            have hmem := List.mem_of_find?_eq_some hfind
            have hpred := List.find?_some hfind
            simp only [Bool.and_eq_true, bne_iff_ne] at hpred
            have hpos : 0 < activeCount sa.nd.cache.val := by
              unfold activeCount; refine List.countP_pos_iff.mpr ⟨nb, hmem, ?_⟩
              cases hrcn : nb.entry.reach <;> simp [← hen1, readEntry, readReach, hrcn] at hrc1 ⊢ <;>
                exact hpred.1
            omega
        by_cases hpl8 : pl < 8#usize
        · rw [ite_eq_left hpl8] at hrn'
          obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          rw [mem_cache_ref, array_as_ref_eq, Std.bind_ok, hen0, Std.bind_ok] at hrn'
          obtain ⟨ac, hac, hacv⟩ := active_count_spec s.nd
          have hac_le8 : ac.val ≤ 8 := by
            rw [hacv]; unfold activeCount
            have := List.countP_le_length (l := s.nd.cache.val) (p := fun n => n.address != 0#u128 && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false)
            rw [cache_len_8] at this; exact this
          obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
          have hb1 : ∃ b1 : Bool, (match en0.entry.reach with | .Incomplete => ok false | .Reachable => ok false | .Stale => ok true | .Delay => ok false | .Probe => ok false) = ok b1 := by
            cases en0.entry.reach <;> exact ⟨_, rfl⟩
          obtain ⟨b1, hb1_eq⟩ := hb1
          rw [hb1_eq, Std.bind_ok, hac, Std.bind_ok, hac1, Std.bind_ok, cache_len_eq, Std.bind_ok] at hrn'
          by_cases htrig : (((b1 && decide (s.due = core.num.U64.MAX)) && decide (s.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = true
          · -- Impossible! `s.due = U64.MAX` contradicts `0 < activeCount s.nd.cache.val`!
            exfalso
            have hmax : s.due = core.num.U64.MAX := by simp only [Bool.and_eq_true, decide_eq_true_eq] at htrig; exact htrig.1.1.2
            obtain ⟨w, hw, hne⟩ := wake_ne_max_of_hasActiveOrTentative inv (Or.inr (Or.inl hac))
            -- Actually `due_bound` directly gives `s.due.val < U64.max`!
            unfold activeCount at hac
            obtain ⟨n, hn, hpred⟩ := List.countP_pos_iff.mp hac
            simp only [Bool.and_eq_true, bne_iff_ne] at hpred
            have hdb := inv.due_bound.2.2.1 n hn hpred.1
            have hlt : s.due.val < U64.max := by
              by_cases hwn : n.want_ns = .Nothing
              · have hdl := (inv.cache_fields n hn hpred.1).2.2.2.2.2.2.2.2.1
                have hdl_lt : n.deadline.val < U64.max := by
                  rw [hdl]; unfold cacheDeadline
                  cases hrc : n.entry.reach <;> simp [hrc, hwn] at hpred ⊢ <;> (unfold activeAt; have := u64_max_nat; omega)
                omega
              · have := hdb.2 hwn; unfold activeAt at this; have := u64_max_nat; omega
            rw [hmax] at hlt; simp [u64_max_val] at hlt
          · simp only [htrig, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn'; subst hrn'; exact hac
        · rw [ite_eq_right hpl8] at hrn'
          obtain ⟨asrc, hasrc⟩ := assigned_source_pure s.nd inv.own_len_le
          rw [hasrc, Std.bind_ok] at hrn'
          by_cases ha0 : asrc = 0#u128
          · rw [ite_eq_left ha0, ok.injEq] at hrn'; subst hrn'; exact hac
          · rw [ite_eq_right ha0] at hrn'
            obtain ⟨ac, hac, hacv⟩ := active_count_spec s.nd
            have hac_le8 : ac.val ≤ 8 := by
              rw [hacv]; unfold activeCount
              have := List.countP_le_length (l := s.nd.cache.val) (p := fun n => n.address != 0#u128 && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false)
              rw [cache_len_8] at this; exact this
            obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
            rw [hac, Std.bind_ok, hac1, Std.bind_ok] at hrn'
            by_cases hge : ac1 ≥ 8#usize
            · rw [ite_eq_left hge, ok.injEq] at hrn'; subst hrn'; exact hac
            · rw [ite_eq_right hge] at hrn'
              obtain ⟨v, hv, -⟩ := victim_spec s.nd
              rw [hv, Std.bind_ok] at hrn'
              by_cases hv8 : v = 8#usize
              · rw [ite_eq_left hv8, ok.injEq] at hrn'; subst hrn'; exact hac
              · rw [ite_eq_right hv8] at hrn'
                obtain ⟨b1, hb1, -⟩ := is_router_spec s.nd addr
                rw [hb1, Std.bind_ok] at hrn'
                let rtr : nd.IsRouter := if b1 then .Yes else .No
                have hrtr_eq : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by cases b1 <;> rfl
                rw [hrtr_eq, Std.bind_ok] at hrn'
                have hnud : nd.nud_step none (nd.Event.Send rtr) =
                    ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                  unfold nd.nud_step; simp [nd.NO_ACTIONS, ZERO_MAC]
                rw [hnud, Std.bind_ok] at hrn'
                exact happ_inc s q inv rtr rfl hrn'
    exact hact_direct
  · exact Or.inr (Or.inr ⟨i, by rw [hs'_eq]; exact hi, o, by rw [hs'_eq]; exact ho, ht⟩)

/-- `prune_owed_loop0` preserves `HasActiveOrTentative`. -/
private theorem prune_owed_loop0_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      HasActiveOrTentative s → HasActiveOrTentative s' := by
  intro m; induction m with
  | zero =>
    intro s s' q inv k hk hm hloop hhat
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hloop
    have : s = s' := by cases s; cases s'; simp only [Prod.mk.injEq] at hloop; rcases hloop with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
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
  obtain ⟨s2, -, q2, hexp, -, -, hs2_eq, -, -, -, inv2⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hhat2 : HasActiveOrTentative s2 := by
    rcases hhat1 with h1 | h2 | ⟨i, hi, o, ho, ht⟩
    · exact Or.inl (by rw [hs2_eq]; exact h1)
    · exact Or.inr (Or.inl (by rw [hs2_eq]; exact h2))
    · exact Or.inr (Or.inr ⟨i, by rw [hs2_eq]; exact hi, o, by rw [hs2_eq]; exact ho, ht⟩)
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
  obtain ⟨s3, -, q3, hloop0, -, -, hs3_now, _, _, _, _, inv3⟩ :=
    prune_owed_loop0_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hhat3 := prune_owed_loop0_preserves_hasActiveOrTentative s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp) hloop0 hhat2
  obtain ⟨s4, -, -, hloop1, -, -, hs4_eq, _, _, _, _, _⟩ :=
    prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (le_refl _) (by intro _ h; omega) (by intro _ h; omega)
  unfold discovery.Link.prune_owed at hpr
  rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp, Std.bind_ok, mem_owed_ref, array_as_ref_eq,
    Std.bind_ok, hlen8, ← hs2_now, hs1_now, hloop0, Std.bind_ok] at hpr
  have hs3_repack : ({
      medium := s3.medium, address := s3.address, addresses := s3.addresses,
      addresses_len := s3.addresses_len, neighbours := s3.neighbours, keep_ms := s3.keep_ms,
      nd := s3.nd, owed := s3.owed, owed_start := s3.owed_start, owed_len := s3.owed_len,
      owed_up := s3.owed_up, owed_up_start := s3.owed_up_start, owed_up_len := s3.owed_up_len,
      now := s3.now, due := s3.due, unheld_since := s3.unheld_since, arp_due := s3.arp_due } : ArrayLink) = s3 := by
    cases s3; rfl
  simp only [uncurry_apply_pair, hs3_repack, hloop1, Std.bind_ok, ok.injEq] at hpr
  have hs4_repack : ({
      medium := s4.medium, address := s4.address, addresses := s4.addresses,
      addresses_len := s4.addresses_len, neighbours := s4.neighbours, keep_ms := s4.keep_ms,
      nd := s4.nd, owed := s4.owed, owed_start := s4.owed_start, owed_len := s4.owed_len,
      owed_up := s4.owed_up, owed_up_start := s4.owed_up_start, owed_up_len := s4.owed_up_len,
      now := s4.now, due := s4.due, unheld_since := s4.unheld_since, arp_due := s4.arp_due } : ArrayLink) = s4 := by
    cases s4; rfl
  rw [hs4_repack] at hpr; subst hpr
  rcases hhat3 with h1 | h2 | ⟨i, hi, o, ho, ht⟩
  · exact Or.inl (by rw [hs4_eq]; exact h1)
  · exact Or.inr (Or.inl (by rw [hs4_eq]; exact h2))
  · exact Or.inr (Or.inr ⟨i, by rw [hs4_eq]; exact hi, o, by rw [hs4_eq]; exact ho, ht⟩)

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
  have hng : ¬ (s.now > s.now) := fun h => by have : s.now.val < s.now.val := by scalar_tac; omega
  have hs_id : ({ s with now := if s.now > s.now then s.now else s.now } : ArrayLink) = s := by
    simp only [hng, ↓reduceIte]; cases s; rfl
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
        subst htail.2; exact wake_ne_max_of_hasActiveOrTentative inv4 hhat4
      · rw [ite_eq_right harp] at htail
        obtain ⟨hs''_eq, -, -⟩ := request_header_none_exact inv4 htail
        -- `s'' = { s4 with arp_due := s''.arp_due }`: `wake s''` is `≤ wake s4` (Wait: `wake_eval` only needs `owed_start_lt`, `owed_len_le`, `due_bound`, `cache_fields`, `own_dad_inv`, all independent of `arp_due`!)
        obtain ⟨off, w, -, hw, -, hw_eq, -⟩ := wake_eval s'' (by rw [hs''_eq]; exact inv4.owed_start_lt) (by rw [hs''_eq]; exact inv4.owed_len_le)
        obtain ⟨off4, w4, -, hw4, -, hw4_eq, -⟩ := wake_eval s4 inv4.owed_start_lt inv4.owed_len_le
        obtain ⟨w4', hw4', hne4⟩ := wake_ne_max_of_hasActiveOrTentative inv4 hhat4
        rw [hw4, ok.injEq] at hw4'; subst hw4'
        -- Notice `s''.due = s4.due`, `s''.owed = s4.owed`, `s''.owed_start = s4.owed_start`, `s''.owed_len = s4.owed_len`, `s''.owed_up_len = s4.owed_up_len`!
        have hs4_due_lt : s4.owed_up_len.val > 0 ∨ s4.due.val < U64.max := by
          rcases hhat4 with hup | hac | ⟨i, hi, o, ho, htent⟩
          · exact Or.inl hup
          · right; unfold activeCount at hac
            obtain ⟨n, hn, hpred⟩ := List.countP_pos_iff.mp hac
            simp only [Bool.and_eq_true, bne_iff_ne] at hpred
            have hdb := inv4.due_bound.2.2.1 n hn hpred.1
            by_cases hwn : n.want_ns = .Nothing
            · have hdl := (inv4.cache_fields n hn hpred.1).2.2.2.2.2.2.2.2.1
              have hlt : n.deadline.val < U64.max := by
                rw [hdl]; unfold cacheDeadline
                cases hrc : n.entry.reach <;> simp [hrc, hwn] at hpred ⊢ <;> (unfold activeAt; have := u64_max_nat; omega)
              omega
            · have := hdb.2 hwn; unfold activeAt at this; have := u64_max_nat; omega
          · right; have hdb := inv4.due_bound.2.1 i hi o ho htent
            have hdad := inv4.own_dad_inv i hi o ho htent
            have hlt : o.deadline.val < U64.max := by
              have hle1 : o.dad.sent.val ≤ 1 := hdad.2.1
              by_cases hs0 : o.dad.sent.val = 0
              · rw [hdad.2.2.2.1 hs0]; have := u64_max_nat; omega
              · rw [hdad.2.2.2.2 (by omega)]; unfold activeAt; have := u64_max_nat; omega
            omega
        refine ⟨w, hw, ?_⟩
        rw [hw_eq]
        split_ifs with h1 h2
        · have := u64_max_nat; decide
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hs''_eq]
          have hup0 : s4.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s4.owed_up_len.val) := fun h => hng (by rw [hup_eq]; scalar_tac)
            omega
          have hlt_due : s4.due.val < U64.max := hs4_due_lt.elim (fun h => by omega) id
          have : s''.arp_due.val < s''.due.val := h2; rw [hdue_eq] at this; omega
        · have hdue_eq : s''.due = s4.due := by rw [hs''_eq]
          have hup_eq : s''.owed_up_len = s4.owed_up_len := by rw [hs''_eq]
          have hup0 : s4.owed_up_len.val = 0 := by
            simp only [Bool.or_eq_true, not_or] at h1
            have hng : ¬ (s''.owed_up_len > 0#usize) := fun h => h1.2 (decide_eq_true h)
            have : ¬ (0 < s4.owed_up_len.val) := fun h => hng (by rw [hup_eq]; scalar_tac)
            omega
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
      ((Link.stale_would_fill_active Mem s (.V6 a) = ok true ∧ activeCount s.nd.cache.val = 7) ∨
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
  · intro a haddr_eq hpre _
    -- Prove `HasActiveOrTentative s'` unconditionally from `hpre`!
    have hhat' : HasActiveOrTentative s' := by
      have hresolve_pres : HasActiveOrTentative s → HasActiveOrTentative s' := by
        intro hhat
        have hmcast := (is_multicast_spec addr).1
        by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
        · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
            rcases hskip with h | h | h <;> [simp [h]; simp [h]; simp [decide_eq_true h]]
          unfold discovery.Link.resolve6 at hres; rw [hmcast, Std.bind_ok, ite_eq_left hcond, ok.injEq] at hres
          subst hres; exact hhat
        · push Not at hskip; obtain ⟨h0, h1, hm⟩ := hskip
          have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
            simp [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]
          unfold discovery.Link.resolve6 at hres
          simp only [hmcast, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres
          by_cases hdue : s.due ≤ s.now
          · obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, inv1⟩ := LinkLayerNdCore.timers_spec inv hdue
            rw [ite_eq_left hdue, htim, Std.bind_ok] at hres
            have hhat1 := timers_preserves_hasActiveOrTentative inv hdue htim hhat
            exact resolve6_now_preserves_hasActiveOrTentative inv1 addr (hs1_now ▸ hres) hhat1
          · rw [ite_eq_right hdue, Std.bind_ok] at hres
            exact resolve6_now_preserves_hasActiveOrTentative inv addr hres hhat
      rcases hpre with ⟨_, hac7⟩ | ⟨hdest_none, h0, h1, hm, src, hsrc, hsrc_or_tent⟩
      · exact hresolve_pres (Or.inr (Or.inl (by omega)))
      · rcases hsrc_or_tent with hsrc_nz | htent
        · -- `assigned_source s.nd = ok src`, `src ≠ 0#u128`, `destination s (.V6 a) = ok none`!
          by_cases hhat0 : HasActiveOrTentative s
          · exact hresolve_pres hhat0
          · -- `s.owed_up_len = 0`, `activeCount s = 0`, no tentative addresses in `s`!
            have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
              simp [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]
            have hres_u := hres
            unfold discovery.Link.resolve6 at hres_u
            simp only [(is_multicast_spec addr).1, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u
            -- Obtain `s1` after `if s.now ≥ s.due then timers else ok s`
            have hphase1 : ∃ s1 q1,
                (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
                s1.now = s.now ∧ StateInv c s1 q1 ∧
                (∃ o ∈ s1.nd.own.val.take s1.nd.own_len.val, o.state = .Assigned) ∧
                (∀ nb ∈ s1.nd.cache.val, nb.address ≠ addr) := by
              have ha0_ne255 : a.val[0]'(by have := a.property; omega) ≠ 255#u8 := by
                intro h255
                have hbyte0 : addr.val / 2 ^ 120 = (a.val[0]'(by have := a.property; omega)).val := by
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
                  have hv2 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (a.val[0]'(by have := a.property; omega)).val := by
                    rw [hfb]; rfl
                  omega
                rw [h255] at hbyte0; exact hm hbyte0
              have hres_s_none : nd.Nd.resolved Mem s.nd addr = ok none := by
                obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s a
                rw [hdest_none, ok.injEq] at hom; subst hom
                have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none
              have habs_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
                intro nb hnb heq
                obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s.nd addr
                rw [hres_s_none, ok.injEq] at hr; subst hr
                have hnz : nb.address ≠ 0#u128 := heq ▸ h0
                have hfind_some : (s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
                  rw [List.find?_isSome]; exact ⟨nb, hnb, by simp [hnz, heq]⟩
                cases hfn : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
                | none => rw [hfn] at hfind_some; cases hfind_some
                | some x =>
                  rw [hfn] at hrf; simp only [Option.bind_some] at hrf
                  have hx_inc : x.entry.reach = .Incomplete := by
                    cases hrc : x.entry.reach <;> simp [hrc] at hrf; rfl
                  have hx_mem := List.mem_of_find?_eq_some hfn
                  have hx_nz : x.address ≠ 0#u128 := by have := List.find?_some hfn; simp only [Bool.and_eq_true, bne_iff_ne] at this; exact this.1
                  apply hhat0; right; left; unfold activeCount
                  exact List.countP_pos_iff.mpr ⟨x, hx_mem, by simp [hx_nz, hx_inc]⟩
              -- Extract assigned address from `assigned_source s.nd = ok src`, `src ≠ 0`
              have hass_s : ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned := by
                obtain ⟨r, hr, _, hiff⟩ := assigned_source_spec s.nd inv.own_len_le inv.own_nonzero
                rw [hsrc, ok.injEq] at hr; subst hr
                have := hiff.mp hsrc_nz
                obtain ⟨o, ho, hst, _⟩ := this; exact ⟨o, ho, hst⟩
              by_cases hdue : s.due ≤ s.now
              · obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, inv1⟩ := LinkLayerNdCore.timers_spec inv hdue
                -- `timers` never removes an Assigned address from `own`, and never adds an entry to `cache`!
                obtain ⟨s0, -, q0, hl0, hs0_eq, _, _, _, _, inv0⟩ :=
                  timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
                have hs0_id : s0 = s := by
                  -- No tentative addresses in `s` -> `timers_loop0` is a no-op!
                  obtain ⟨s0', -, -, hl0', _, _, _, _, hnoop0, _⟩ :=
                    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
                  rw [hl0, ok.injEq] at hl0'
                  have : s0 = s0' := by
                    cases s0 with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
                    cases s0' with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
                    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hl0'
                    rcases hl0' with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
                  rw [this]; exact hnoop0 (fun j _ hj o ho ht => absurd (Or.inr (Or.inr ⟨j, hj, o, ho, ht⟩)) hhat0)
                subst hs0_id
                obtain ⟨s2, hl1, _, hs2_now, hs2_own, hs2_ownl, _, _, _, _, _, _, _, _⟩ :=
                  timers_loop1_quiescent_pure 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl
                -- `timers_loop1` never introduces `addr` into `cache`!
                have hl1_abs : ∀ (m : Nat) (x : ArrayLink) (hcp : CachePure x) (pl : Usize),
                    pl.val ≤ 8 → 8 - pl.val = m → (∀ nb ∈ x.nd.cache.val, nb.address ≠ addr) →
                    ∀ y, discovery.Link.timers_loop1 Mem x x.now pl =
                      ok (y.medium, y.address, y.addresses, y.addresses_len, y.neighbours, y.keep_ms,
                          y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
                          y.now, y.due, y.unheld_since, y.arp_due) →
                    ∀ nb ∈ y.nd.cache.val, nb.address ≠ addr := by
                  intro m; induction m with
                  | zero =>
                    intro x _ pl hle hm habs y hy
                    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
                      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hy
                    have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hy; rcases hy with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
                    subst this; exact habs
                  | succ m ih =>
                    intro x hcp pl hle hm habs y hy
                    have hpl8 : pl.val < 8 := by omega
                    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
                      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
                    have hn_get : x.nd.cache.val[pl.val]? = some n := by
                      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
                    obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.2.2.1
                    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
                    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
                    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left (hpl8 : pl < 8#usize),
                      mem_cache_ref, array_as_ref_eq, Std.bind_ok, hn, Std.bind_ok] at hy
                    by_cases hnz : n.address ≠ 0#u128
                    · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
                      cases hwn : n.want_ns with
                      | Nothing =>
                        have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
                        simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, Bool.not_true, Bool.false_and,
                          Bool.false_eq_true, Bool.true_and, hn_eq] at hy
                        by_cases hdl : n.deadline ≤ x.now
                        · simp only [decide_eq_true hdl, ↓reduceIte] at hy
                          obtain ⟨x1, hnt, hcp1, hx1_now, _, _, _, _, _, hx1_oth, _, _, _, _⟩ :=
                            neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz hwn
                          rw [hnt, Std.bind_ok, hpl1, Std.bind_ok] at hy
                          -- Slot `pl` either stayed `n.address` (which `≠ addr`) or became `0#u128` (`≠ addr`), and other slots are unchanged!
                          have habs1 : ∀ nb ∈ x1.nd.cache.val, nb.address ≠ addr := by
                            -- Check `neighbour_timer` only updates slot `pl` to `n.address` or `0#u128`!
                            intro nb hnb heq
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                            by_cases hje : j = pl.val
                            · subst hje
                              have haddr_ne : n.address ≠ addr := habs n (List.mem_of_getElem? hn_get)
                              -- Since `apply6_existing_slot_pure` only writes `NO_NEIGHBOUR6` (addr = 0) or `nb1.address = n.address`:
                              -- Notice `hx1_oth` handles `j ≠ pl`; for `j = pl`, check `n.entry.reach`:
                              unfold discovery.Link.neighbour_timer at hnt
                              cases hrc : n.entry.reach with
                              | Stale => simp [hrc] at hnt; subst hnt; exact habs _ (List.getElem_mem hj) heq
                              | Reachable =>
                                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                                by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ x.now.val
                                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                                  have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some { n.entry with reach := .Stale }, nd.NO_ACTIONS) := by
                                    unfold nd.nud_step nd.in_state; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [nd.NO_ACTIONS]
                                  simp only [hnud, Std.bind_ok, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                                  obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                                    apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some { n.entry with reach := .Stale }) nd.NO_ACTIONS rfl
                                      (fun h => by simp [nd.NO_ACTIONS] at h) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                                      (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp at h2)
                                  rw [happa, ok.injEq] at hnt; subst hnt
                                  obtain ⟨nb1, hnb1, hnb1a, _⟩ := hpla _ rfl
                                  have hge := List.getElem?_eq_getElem hj; rw [hnb1, Option.some.injEq] at hge; rw [← hge, hnb1a] at heq; exact haddr_ne heq
                                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact habs _ (List.getElem_mem hj) heq
                              | Delay =>
                                have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
                                simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hnt
                                by_cases hel : n.since.val + 5000 ≤ x.now.val
                                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                                  have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some { n.entry with reach := .Probe }, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                                    unfold nd.nud_step nd.in_state; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [nd.NO_ACTIONS]
                                  simp only [hnud, Std.bind_ok, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                                  obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                                    apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some { n.entry with reach := .Probe }) { nd.NO_ACTIONS with solicit := .Unicast } rfl
                                      (fun h => by simp [nd.NO_ACTIONS] at h) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun _ => ⟨_, rfl, rfl⟩⟩
                                      (fun _ _ _ _ h => by simp [nd.NO_ACTIONS] at h)
                                  rw [happa, ok.injEq] at hnt; subst hnt
                                  obtain ⟨nb1, hnb1, hnb1a, _⟩ := hpla _ rfl
                                  have hge := List.getElem?_eq_getElem hj; rw [hnb1, Option.some.injEq] at hge; rw [← hge, hnb1a] at heq; exact haddr_ne heq
                                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact habs _ (List.getElem_mem hj) heq
                              | Incomplete =>
                                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
                                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                                  by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                                      unfold nd.nud_step nd.retrans_timeout nd.soliciting; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                                    obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some n.entry) { nd.NO_ACTIONS with solicit := .Multicast } (by simp [nd.NO_ACTIONS])
                                        (fun h => by simp [nd.NO_ACTIONS] at h) ⟨fun _ => ⟨n.entry, rfl, hrc⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
                                        (fun _ _ _ _ h => by simp [nd.NO_ACTIONS] at h)
                                    rw [happa, ok.injEq] at hnt; subst hnt
                                    obtain ⟨nb1, hnb1, hnb1a, _⟩ := hpla _ rfl
                                    have hge := List.getElem?_eq_getElem hj; rw [hnb1, Option.some.injEq] at hge; rw [← hge, hnb1a] at heq; exact haddr_ne heq
                                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                                      unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.true_and] at hnt
                                    by_cases hf : x.owed_up_len = OWED_UP
                                    · simp only [hf, decide_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact habs _ (List.getElem_mem hj) heq
                                    · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte] at hnt
                                      have hlt16 : x.owed_up_len.val < 16 := by have := hcp.2.2.2.2.2.2.1; have : x.owed_up_len.val ≠ 16 := fun h => hf (UScalar.eq_of_val_eq (by simpa [OWED_UP] using h)); omega
                                      obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, hplnone, _⟩ :=
                                        apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none { nd.NO_ACTIONS with queued := .Unreachable } (by simp [nd.NO_ACTIONS])
                                          (fun _ => hlt16) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                                          (fun _ h => by cases h)
                                      rw [happa, ok.injEq] at hnt; subst hnt
                                      have hge := List.getElem?_eq_getElem hj; rw [hplnone rfl, Option.some.injEq] at hge; rw [← hge] at heq; exact h0 heq.symm
                                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact habs _ (List.getElem_mem hj) heq
                              | Probe =>
                                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
                                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                                  by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                                      unfold nd.nud_step nd.same; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS]
                                    simp only [hnud, Std.bind_ok, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                                    obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, _, hpla⟩ :=
                                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some n.entry) { nd.NO_ACTIONS with solicit := .Unicast } rfl
                                        (fun h => by simp [nd.NO_ACTIONS] at h) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun _ => ⟨n.entry, rfl, hrc⟩⟩
                                        (fun _ _ _ _ h => by simp [nd.NO_ACTIONS] at h)
                                    rw [happa, ok.injEq] at hnt; subst hnt
                                    obtain ⟨nb1, hnb1, hnb1a, _⟩ := hpla _ rfl
                                    have hge := List.getElem?_eq_getElem hj; rw [hnb1, Option.some.injEq] at hge; rw [← hge, hnb1a] at heq; exact haddr_ne heq
                                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                                      unfold nd.nud_step nd.retrans_timeout; cases he : n.entry; simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
                                    simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, nd.NO_ACTIONS, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnt
                                    obtain ⟨xa, happa, _, _, _, _, _, _, _, _, _, hplnone, _⟩ :=
                                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
                                        (fun h => by simp [nd.NO_ACTIONS] at h) ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                                        (fun _ h => by cases h)
                                    rw [happa, ok.injEq] at hnt; subst hnt
                                    have hge := List.getElem?_eq_getElem hj; rw [hplnone rfl, Option.some.injEq] at hge; rw [← hge] at heq; exact h0 heq.symm
                                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt; exact habs _ (List.getElem_mem hj) heq
                            · have hge := List.getElem?_eq_getElem hj
                              rw [hx1_oth j hj8 hje] at hge
                              exact habs _ (List.mem_of_getElem? hge) heq
                          exact ih x1 hcp1 pl1 (by omega) (by omega) habs1 y (hx1_now ▸ hy)
                        · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
                          exact ih x hcp pl1 (by omega) (by omega) habs y hy
                      | Multicast | Unicast =>
                        have hrc_ip := hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz (by rw [hwn]; intro h; cases h)
                        by_cases ha0 : asrc = 0#u128
                        · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
                          have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
                            rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
                          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
                            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
                          have hentry_n : entry = n := by rw [hentry_eq]; simp only [Array.val_to_slice]; rw [← hnv]; simp [Array.val_to_slice]
                          let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
                          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
                          have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
                            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by rw [hback_val nb1, Array.val_to_slice]
                            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
                          let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
                          have hb1_true : (match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true) = ok true := by
                            rcases hrc_ip with hr | hr <;> simp [hr]
                          simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, ha0, decide_true, Bool.not_false,
                            Bool.and_self, mem_cache_mut, array_as_mut_eq, hidx_mut, lift, hentry_n, hb1_true,
                            hdl_ns, hpl1] at hy
                          have hcp1 : CachePure x1 := by
                            obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
                            refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
                            · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                              change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                              rw [hc_val] at hn1 hn2
                              by_cases hip : i = pl.val
                              · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                                rw [List.getElem?_set_ne (Ne.symm hij)] at hn2
                                exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                              · by_cases hjp : j = pl.val
                                · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                                  rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                                  exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                                · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                                  exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                            · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                              by_cases hjp : j = pl.val
                              · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline; rcases hrc_ip with hr | hr <;> simp [nb1, hr, hdl_ns_val]
                              · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
                            · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                              by_cases hjp : j = pl.val
                              · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                              · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
                          have habs1 : ∀ nb ∈ x1.nd.cache.val, nb.address ≠ addr := by
                            intro nb hnb; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                            by_cases hjp : j = pl.val
                            · subst hjp; rw [List.getElem_set_self]; exact habs n (List.mem_of_getElem? hn_get)
                            · rw [List.getElem_set_ne (Ne.symm hjp)]; exact habs _ (List.getElem_mem (by simpa using hj))
                          exact ih x1 hcp1 pl1 (by omega) (by omega) habs1 y hy
                        · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, decide_eq_false ha0,
                            Bool.not_false, Bool.and_false, Bool.false_eq_true, Bool.false_and, Std.bind_ok, hpl1] at hy
                          exact ih x hcp pl1 (by omega) (by omega) habs y hy
                    · have hnz_f : (n.address != 0#u128) = false := by simp [hnz]
                      simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
                      exact ih x hcp pl1 (by omega) (by omega) habs y hy
                have habs2 := hl1_abs 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl habs_s s2 hl1
                -- Match `s1` with `s2` on `own`, `own_len`, `cache`!
                have htim_u := htim
                unfold discovery.Link.timers at htim_u
                have hs_repack : ({
                    medium := s.medium, address := s.address, addresses := s.addresses,
                    addresses_len := s.addresses_len, neighbours := s.neighbours, keep_ms := s.keep_ms,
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
                  cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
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
                have hsol_step : (if (n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8) then do
                    let i1 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                    let b ← elapsed s.now n3.enabled_at i1
                    if b then ok core.num.U64.MAX else ok n3.solicit_at
                  else ok n3.solicit_at) = ok sol3 := by
                  by_cases hc1 : ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) = true
                  · simp only [hc1, ↓reduceIte, h1001, Std.bind_ok, elapsed_spec, sol3, Bool.true_and]
                    by_cases hc2 : decide (n3.enabled_at.val + 1001 ≤ s.now.val) = true <;> simp [hc2]
                  · simp only [hc1, Bool.false_eq_true, ↓reduceIte, sol3, Bool.false_and]
                rw [hsol_step, Std.bind_ok] at htim_u
                have hs2_repack : ({
                    medium := s2.medium, address := s2.address, addresses := s2.addresses,
                    addresses_len := s2.addresses_len, neighbours := s2.neighbours, keep_ms := s2.keep_ms,
                    nd := { n3 with solicit_at := sol3 },
                    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
                    owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
                    now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
                    { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; rfl
                obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
                  (by change n3.own_len.val ≤ 4; rw [hn3_ownl, hs2_ownl]; exact inv.own_len_le)
                have htim_u' : (discovery.Link.next_due Mem { s2 with nd := { n3 with solicit_at := sol3 } } >>= fun i =>
                    ok { s2 with nd := { n3 with solicit_at := sol3 }, due := i }) = ok s1 := by
                  simpa [hs2_repack] using htim_u
                rw [hd', Std.bind_ok, ok.injEq] at htim_u'; subst htim_u'
                exact ⟨_, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1,
                  by change ∃ o ∈ n3.own.val.take n3.own_len.val, o.state = .Assigned; rw [hn3_own, hn3_ownl, hs2_own, hs2_ownl]; exact hass_s,
                  by change ∀ nb ∈ n3.cache.val, nb.address ≠ addr; rw [hn3_cache]; exact habs2⟩
              · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hass_s, habs_s⟩
            obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hass1, habs1⟩ := hphase1
            rw [hs1_exec, Std.bind_ok] at hres_u
            by_cases hhat1 : HasActiveOrTentative s1
            · exact resolve6_now_preserves_hasActiveOrTentative inv1 addr (hs1_now ▸ hres_u) hhat1
            · -- `s1` has `activeCount = 0`, `addr` absent from `s1.nd.cache`, AND an assigned address!
              -- So `resolve6_now` inserts `addr` as `.Incomplete` -> `activeCount s' > 0`!
              right; left
              have hres_u' : discovery.Link.resolve6_now Mem s1 s1.now addr = ok s' := hs1_now ▸ hres_u
              unfold discovery.Link.resolve6_now at hres_u'
              simp only [(is_multicast_spec addr).1, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u'
              obtain ⟨pl, hpl, hpl_le, _, hpl_lt, _⟩ := place_spec s1.nd addr
              have hpl8 : ¬ (pl < 8#usize) := by
                intro hlt
                obtain ⟨_, nb, hnb_get, hnb_a⟩ := hpl_lt hlt
                exact habs1 nb (List.mem_of_getElem? hnb_get) hnb_a
              rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right hpl8] at hres_u'
              obtain ⟨asrc1, hasrc1, _, hiff1⟩ := assigned_source_spec s1.nd inv1.own_len_le inv1.own_nonzero
              have hasrc1_nz : asrc1 ≠ 0#u128 := by
                obtain ⟨o, ho, hst⟩ := hass1
                exact hiff1.mpr ⟨o, ho, hst, by
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
                  have hj' : j < s1.nd.own_len.val := by rw [List.length_take] at hj; omega
                  exact inv1.own_nonzero j hj' _ (by rw [List.getElem_take, List.getElem?_eq_getElem (by have := inv1.own_len_le; rw [own_len_4]; omega)])⟩
              rw [hasrc1, Std.bind_ok, ite_eq_right hasrc1_nz] at hres_u'
              obtain ⟨ac, hac, hacv⟩ := active_count_spec s1.nd
              have hac0 : ac.val = 0 := by
                rw [hacv]; by_contra hpos; exact hhat1 (Or.inr (Or.inl (by omega)))
              obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (by scalar_tac))
              have hlt8 : ¬ (ac1 ≥ 8#usize) := by intro h; have : ac1.val ≥ 8 := h; have : ac1.val = ac.val + 1 := by simpa using hac1v; omega
              rw [hac, Std.bind_ok, hac1, Std.bind_ok, ite_eq_right hlt8] at hres_u'
              obtain ⟨v, hv, hv_le, _, hv_ne⟩ := victim_spec s1.nd
              have hv_ne8 : v ≠ 8#usize := by
                intro hv8
                -- If `v = 8`, every slot in `s1.nd.cache` is active -> `activeCount = 8`, contradicting `hac0`!
                have h0_lt : 0 < s1.nd.cache.val.length := by rw [cache_len_8]; decide
                have hslot0 := hv_ne (by rw [hv8]; rfl) 0 (by decide) _ (List.getElem?_eq_getElem h0_lt)
                apply hhat1; right; left; unfold activeCount
                refine List.countP_pos_iff.mpr ⟨_, List.getElem_mem h0_lt, ?_⟩
                rcases hslot0.2 with h | h | h <;> simp [hslot0.1, h]
              rw [hv, Std.bind_ok, ite_eq_right hv_ne8] at hres_u'
              obtain ⟨b1, hb1, -⟩ := is_router_spec s1.nd addr
              rw [hb1, Std.bind_ok] at hres_u'
              let rtr : nd.IsRouter := if b1 then .Yes else .No
              have hrtr_eq : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by cases b1 <;> rfl
              rw [hrtr_eq, Std.bind_ok] at hres_u'
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                unfold nd.nud_step; simp [nd.NO_ACTIONS, ZERO_MAC]
              rw [hnud, Std.bind_ok] at hres_u'
              obtain ⟨sa, es_a, qa, _, happa, _, hruns_a, hkind_a, inva⟩ := LinkLayerNdCore.apply6_spec inv1 addr
                (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No
                (fun _ => ⟨h0, hm⟩) (fun _ _ _ => h1) (fun h => by simp [nd.NO_ACTIONS] at h)
                ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
                (fun h => by simp [nd.NO_ACTIONS] at h)
              rw [happa, ok.injEq] at hres_u'; subst hres_u'
              -- `qa.nd.cache (ip6Of addr)` is `.incomplete` (preserved across `.collect`/`.nsUnsendable`), so `activeCount sa > 0`!
              have hq_inc : ∃ en1, qa.nd.cache (ip6Of addr) = some en1 ∧
                  (en1.reach = .incomplete ∨ en1.reach = .delay ∨ en1.reach = .probe) := by
                have hstart : ∃ en0, (((q1.nd.setEntry s1.now.val (ip6Of addr)
                    (some (readEntry { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })) false).act
                    (ip6Of addr) (readActions { nd.NO_ACTIONS with solicit := .Multicast })).cache (ip6Of addr)) = some en0 ∧
                    (en0.reach = .incomplete ∨ en0.reach = .delay ∨ en0.reach = .probe) :=
                  ⟨readEntry { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr },
                   by simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry], Or.inl rfl⟩
                have hpres : ∀ (qx qy : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
                    Machines.Rfc.Runs (fun x => x = qx) (_root_.Link.Calls.Step c) xs qy →
                    (∀ e ∈ xs, (∃ x, e = .collect s1.now.val x) ∨ (∃ act, e = .nsUnsendable s1.now.val (ip6Of addr) act)) →
                    (∃ en0, qx.nd.cache (ip6Of addr) = some en0 ∧ (en0.reach = .incomplete ∨ en0.reach = .delay ∨ en0.reach = .probe)) →
                    (∃ en1, qy.nd.cache (ip6Of addr) = some en1 ∧ (en1.reach = .incomplete ∨ en1.reach = .delay ∨ en1.reach = .probe)) := by
                  intro qx qy xs hr hks hp
                  induction hr with
                  | nil h => subst h; exact hp
                  | snoc _ hst ih =>
                    obtain ⟨en0, hen0, hrc0⟩ := ih (fun e he => hks e (List.mem_append_left _ he)) hp
                    rcases hks _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨x, rfl⟩ | ⟨act, rfl⟩
                    · rcases hst with ⟨-, ex, -, hcx, hrcx, -, rfl⟩
                      by_cases hax : ip6Of addr = x
                      · subst hax; rw [hen0, Option.some.injEq] at hcx; subst hcx
                        rcases hrcx with h | h <;> rcases hrc0 with h0 | h0 | h0 <;> rw [h] at h0 <;> cases h0
                      · exact ⟨en0, by simpa [_root_.Link.Calls.NdState.setEntry, hax] using hen0, hrc0⟩
                    · rcases hst with ⟨-, -, -, -, -, -, rfl⟩; exact ⟨en0, hen0, hrc0⟩
                exact hpres _ _ es_a hruns_a hkind_a hstart
              obtain ⟨en1, hen1, hrc1⟩ := hq_inc
              rw [inva.cache_eq] at hen1
              cases hfind : sa.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
              | none => rw [hfind] at hen1; simp at hen1
              | some nb =>
                rw [hfind] at hen1; simp only [Option.map_some, Option.some.injEq] at hen1
                have hmem := List.mem_of_find?_eq_some hfind
                have hpred := List.find?_some hfind
                simp only [Bool.and_eq_true, bne_iff_ne] at hpred
                unfold activeCount; refine List.countP_pos_iff.mpr ⟨nb, hmem, ?_⟩
                cases hrcn : nb.entry.reach <;> simp [← hen1, readEntry, readReach, hrcn] at hrc1 ⊢ <;> exact hpred.1
        · exact hresolve_pres (Or.inr (Or.inr ((has_tentative_true_iff s.nd inv.own_len_le).mp htent)))
    exact ⟨Or.inl (wake_ne_max_of_hasActiveOrTentative inv' hhat'),
      fun s'' hprep => prepare_none_wake_ne_max_of_hasActiveOrTentative inv' hhat' hprep⟩


end LinkLayerNdBridge
