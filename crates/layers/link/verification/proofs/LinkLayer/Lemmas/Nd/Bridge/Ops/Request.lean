import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.CachePass
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Constants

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
7. `arrive_dispatch_top_spec`: `lm.takes.arrive` with `CleanAt` and `Owes` on full queues. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 4: `request_top_spec` and `confirm6_top_spec` -/

/-- Single-step `Overdue` preservation for `Step.request`. -/
theorem step_request_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {t : Nat}
    {rq : StackBoundary.AddressRequest}
    {own' : List _root_.Link.Nd.Host.OwnAddress}
    {reports : List StackBoundary.AddressReport}
    (hstep : _root_.Link.Calls.Step c q (.request t rq own' reports) q')
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hown_valid : ∀ o ∈ q.nd.own,
      _root_.Link.Nd.isUnspecified o.address = false ∧
      _root_.Link.Nd.isLoopback o.address = false ∧
      _root_.Link.Nd.isMulticast o.address = false) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t := by
  obtain ⟨_, m, hm, hdisj⟩ := hstep
  have hm_f : m = false := missedAt_false hm hnm hnod
  rcases hdisj with ⟨_, _, _, rfl⟩ | ⟨hall, _, _, _, _, rfl⟩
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
        exact hnod ⟨hen, Or.inl ⟨b, d, htb, by simpa only [_root_.Link.Calls.NdState.dadRetryAt, moved_iff] using hcase⟩⟩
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
theorem step_confirm_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {t : Nat}
    {cf : StackBoundary.Confirm}
    (hstep : _root_.Link.Calls.Step c q (.confirm t cf) q')
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hmatch : OwedNsMatched q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧ OwedNsMatched q'.nd := by
  obtain ⟨_, m, hm, hcases⟩ := hstep
  have hm_f : m = false := missedAt_false hm hnm hnod
  rcases hcases with ⟨a, -, rfl⟩ | ⟨-, rfl⟩
  · have hev : _root_.Link.Nd.Host.Confirm.event cf = .upperConfirm := rfl
    obtain ⟨hnod', hmatch'⟩ := nudStep_preserves_not_overdue hnod hmatch (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      ((_root_.Link.Nd.Host.nudStep (q.nd.cache a) .upperConfirm).1.any (·.reach == .reachable))
      id false (by simp)
    refine ⟨hm_f, ?_, ?_⟩
    · rw [overdue_with_missed_iff, hev]
      change ¬ Late c ({ (q.nd.setEntry t a _ _).act a _ with
        failedUntil := fun x => if x = a then none else q.nd.failedUntil x } : _root_.Link.Calls.NdState) t
      rw [overdue_with_failedUntil_iff]; exact hnod'
    · rw [hev]; exact hmatch'.of_same
  · exact ⟨hm_f, hnod, hmatch.of_same⟩

/-! ## Section 6: `resolve6_top_spec` (`Busy` and `prepare = none → wake ≠ U64.max`) -/

/-- `HasActiveOrTentative` implies `lm.layer.wake s = ok w` with `w.val ≠ U64.max`. -/
theorem wake_ne_max_of_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hhat : HasActiveOrTentative s) :
    ∃ w : U64, lm.layer.wake s = ok w ∧ w.val ≠ U64.max := by
  have hplain : (LinkEffect.plainWake s).val ≠ U64.max := by
    unfold LinkEffect.plainWake
    by_cases hnow : ((s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)) = true
    · simp only [hnow, ↓reduceIte]; have h0 : (0#u64).val = 0 := rfl; have := u64_max_nat; omega
    · simp only [hnow, Bool.false_eq_true, ↓reduceIte]
      have hup0 : s.owed_up_len.val = 0 := by
        simp only [Bool.or_eq_true, not_or] at hnow
        have hng : ¬ (s.owed_up_len > 0#usize) := by intro h; exact hnow.2 (decide_eq_true h)
        have : ¬ (0 < s.owed_up_len.val) := fun h => hng (by scalar_tac)
        omega
      have tested {i : Nat} (hi : i < s.nd.own_len.val) {o : nd.Own} (ho : s.nd.own.val[i]? = some o)
          (htent : o.state = .Tentative) : s.due.val < U64.max := by
        have hdb := inv.due_bound.2.1 i hi o ho htent
        have hdad := inv.own_dad_inv i hi o ho htent
        have hlt : o.deadline.val < U64.max := by
          have hle1 : o.dad.sent.val ≤ 1 := hdad.sent_le
          by_cases hs0 : o.dad.sent.val = 0
          · have hd0 := (hdad.unsent hs0).2; rw [hd0]; unfold activeAt; have := u64_max_nat; omega
          · have hs1 : o.dad.sent.val = 1 := by omega
            have hd1 := (hdad.sent_once hs1).2.2; rw [hd1]; unfold activeAt; have := u64_max_nat; omega
        omega
      have hdue_lt : s.due.val < U64.max := by
        rcases hhat with hup | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent, -⟩
        · omega
        · have hn : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
          have hdb := inv.due_bound.2.2.1 n hn hnz
          rcases hlive with ⟨hfl, _⟩ | ⟨hnf, hlive⟩
          · have hlt := (inv.cache_failed n hn hnz hfl).2.2
            omega
          · have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe :=
              hlive.imp_right (.imp And.left And.left)
            by_cases hwn : n.want_ns = .Nothing
            · have hdl := (inv.cache_fields n hn hnz).deadline_eq hnf
              have hlt : n.deadline.val < U64.max := by
                rw [hdl]; unfold cacheDeadline
                rcases hact with h | h | h <;> simp only [h, hwn] <;>
                  (unfold activeAt; have := u64_max_nat; omega)
              omega
            · have hwn_le := hdb.2 hwn
              by_cases waits : awaitsTest s.nd
              · obtain ⟨-, o, member, tests⟩ := waits
                obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
                have inside' : i < s.nd.own_len.val := by simp at inside; omega
                exact tested inside' (by rw [← List.getElem?_take_of_lt inside', List.getElem?_eq_getElem inside]) tests
              · have := u64_max_nat
                rw [nsDueAt_sends waits, activeAt] at hwn_le
                omega
        · exact tested hi ho htent
      split_ifs with hlt
      · have : s.arp_due.val < s.due.val := hlt; omega
      · omega
  obtain ⟨w, hw, run⟩ := LinkEffect.wake_effect lm.mem s
  refine ⟨w, hw, ?_⟩
  have big := u64_max_nat
  cases run with
  | plain _ => exact hplain
  | held _ d =>
    cases d with
    | up _ => have h0 : (0#u64).val = 0 := rfl; omega
    | next _ _ hv => omega
    | timer hup hnow =>
      simp only [LinkEffect.owedNow, not_or] at hnow
      have h1 : ¬ s.owed_len > 0#usize := hnow.1
      have e : (if s.arp_due < s.due then s.arp_due else s.due) = LinkEffect.plainWake s := by
        simp [LinkEffect.plainWake, h1, hup]
      rw [e]; exact hplain

/-- An assigned unicast address is one to solicit from. -/
theorem _root_.LinkLayerState.StateInv.canSolicit {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {i : Nat} {o : nd.Own} (inside : i < s.nd.own_len.val)
    (read : s.nd.own.val[i]? = some o) (assigned : o.state = .Assigned) (unicast : o.anycast = false) :
    CanSolicit s := by
  intro source
  rw [assigned_source_eq s.nd inv.own_len_le, ok.injEq, sourceIn_eq_zero inv.own_used] at source
  have := source o (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt inside]; exact read))
  simp [isAssigned, assigned, unicast] at this

/-- `timers_loop0` preserves `HasActiveOrTentative` (any tentative address that ceases to be
tentative is promoted via `owe_up`, making `owed_up_len > 0`). -/
private theorem timers_loop0_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : lm.State} {q : _root_.Link.Calls.State}, StateInv c s q →
      ∀ (at' : Usize), at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 lm.mem s s.now at' = ok
        (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
         s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
         s'.nd.generation, s'.nd.router_told, s'.nd.router_next, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
         s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
         s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
         s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) →
      HasActiveOrTentative s → HasActiveOrTentative s' := by
  intro m; induction m with
  | zero =>
    intro s s' q inv at' hle hm hl0 hhat
    have hnot : ¬ (at' < s.nd.own_len) := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hl0
    have : s = s' := by
      cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
      cases s' with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ _ =>
      cases nd0; cases nd1
      simp only [Prod.mk.injEq] at hl0
      rcases hl0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    subst this; exact hhat
  | succ m ih =>
    intro s s' q inv at' hle hm hl0 hhat
    have hlt : at' < s.nd.own_len := by scalar_tac
    have hlt_nat : at'.val < s.nd.own_len.val := hlt
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [own_len_4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0.eq_1] at hl0
    simp only [ite_eq_left hlt, link_places, Std.bind_ok, ho] at hl0
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, Bool.true_and] at hl0
      by_cases hdl : o.deadline ≤ s.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hl0
        obtain ⟨s1, _, q1, dad_timer_quiescent_post⟩ :=
          dad_timer_quiescent inv at' hlt_nat o ho_get hst
        have hdt := dad_timer_quiescent_post.run
        have hs1_eq := dad_timer_quiescent_post.frame
        have hup1 := dad_timer_quiescent_post.owed_up_len_ge
        have hoth1 := dad_timer_quiescent_post.other_own_eq
        have inv1 := dad_timer_quiescent_post.inv
        rw [hdt, Std.bind_ok, hat1, Std.bind_ok] at hl0
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_ownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        have hs1_cache : s1.nd.cache = s.nd.cache := by rw [hs1_eq]
        have hhat1 : HasActiveOrTentative s1 := by
          by_cases hup_pos : 0 < s1.owed_up_len.val
          · exact Or.inl hup_pos
          · -- `s1.owed_up_len = 0` -> `dad_timer` did NOT promote `o`!
            have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by rw [inv.dad_one]; decide
            obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o.last s.now o.dad
            cases (LinkEffect.dad_timer_effect ho_get).mp hdt with
            | waits => exact hhat
            | ends test owe =>
              rw [htr, hv_exec] at test
              have hv := Library.ok_inj test
              by_cases hup_nz : 0 < s.upward_notices.val
              · have hup_le16 := inv.notice_places.room.notices
                obtain ⟨after, post⟩ := owe_up_spec (LinkEffect.assignOwn s at' o) (.Address (.Assigned o.address))
                  inv.owed_up_start_lt (by change s.upward_notices.val ≤ s.owed_up.val.length; omega)
                  (by change s.owed_up_len.val < s.upward_notices.val; omega)
                obtain ⟨-, same⟩ := Prod.mk.inj (Library.ok_inj (owe.symm.trans post.run))
                subst same
                have := post.len_eq
                omega
              · have hnow1 : s1.now = s.now := by rw [hs1_eq]
                have hret1 : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
                have hup_eq1 : s1.upward_notices = s.upward_notices := by rw [hs1_eq]
                rcases hhat with h_up | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o', ho', htent', hlive'⟩
                · omega
                · have assigned : s1.nd.own.val[at'.val]? = some (LinkEffect.assignedRow o) := by
                    have same := LinkEffect.queue_up_keeps_parts lm.mem ((LinkEffect.owe_up_run lm.mem).mp owe)
                    rw [same.nd]
                    simp [LinkEffect.assignOwn, hat4]
                  exact Or.inr (Or.inl ⟨j, by rw [hs1_cache]; exact hj8, n, by rw [hs1_cache]; exact hn_get, IsLiveActive.of_can ⟨hnz, hlive⟩
                    hnow1 hret1 (inv1.canSolicit (by rw [hs1_ownl]; exact hlt_nat) assigned rfl
                      (inv.own_dad_inv at'.val hlt_nat o ho_get hst).unicast)⟩)
                · by_cases hie : i = at'.val
                  · subst hie; rw [ho_get, Option.some.injEq] at ho'; subst ho'
                    obtain ⟨sent, elapsed⟩ := ready.mp hv
                    rcases hlive' with h1 | h2 | h3 <;> omega
                  · exact Or.inr (Or.inr ⟨i, by rw [hs1_ownl]; exact hi, o',
                      by rw [hoth1 i (by have := inv.own_len_le; omega) hie]; exact ho',
                      htent', by simpa [hnow1, hret1, hup_eq1] using hlive'⟩)
        exact ih inv1 at1 (by rw [hs1_ownl]; omega) (by rw [hs1_ownl]; omega) (hs1_now ▸ hl0) hhat1
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hl0
        exact ih inv at1 (by omega) (by omega) hl0 hhat
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hl0
      exact ih inv at1 (by omega) (by omega) hl0 hhat

/-- `timers` preserves `HasActiveOrTentative`. -/
theorem timers_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers lm.mem s s.now = ok s')
    (hhat : HasActiveOrTentative s)
    (hup_eq : s'.upward_notices = s.upward_notices) :
    HasActiveOrTentative s' := by
  obtain ⟨s1, _, q1, timers_loop0_quiescent_post⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_quiescent_post.run
  have hs1_eq := timers_loop0_quiescent_post.frame
  have inv1 := timers_loop0_quiescent_post.inv
  have hhat1 := timers_loop0_preserves_hasActiveOrTentative s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0 hhat
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_up : s1.upward_notices = s.upward_notices := by rw [hs1_eq]
  obtain ⟨s2, hl1, pass⟩ := timers_loop1_pass _ (cachePure_of_stateInv inv1) 0#usize rfl
  have hcp2 := pass.cache_pure
  have hs2_now := pass.now_eq
  have hs2_own := pass.own_eq
  have hs2_ownl := pass.own_len_eq
  have hs2_ret := pass.retrans_ms_eq
  have hup1 := pass.owed_up_len_le
  have notice_limit : s2.upward_notices.val ≤ s2.owed_up.val.length := by
    rw [pass.notices_eq, (tablePlaces_eq.mp pass.places).2.2]
    exact inv1.notice_places.room.notices
  obtain ⟨n3, loop2⟩ := timers_loop2_pure 2 s2 s1.now 0#usize (by decide) rfl
    hcp2.owed_up_start_lt hcp2.owed_up_len_le notice_limit hcp2.router_next_lt
  have hl2 := loop2.run
  obtain ⟨due, due_run, -, -⟩ := LinkLayerNdCore.next_due_spec n3
    (by rw [loop2.own_len_eq]; exact hcp2.own_len_le)
  rw [LinkEffect.timers_of_steps lm.mem hl0 (hs1_now ▸ hl1) (hs1_now ▸ hl2) due_run, ok.injEq] at htim
  subst s'
  have hnow3 := loop2.now_eq.trans hs2_now
  have hret3 := loop2.retrans_ms_eq.trans hs2_ret
  have hup3 := loop2.len_ge
  by_cases hup_pos : 0 < n3.owed_up_len.val
  · exact Or.inl hup_pos
  · have hup_eq2 : s2.owed_up_len.val = s1.owed_up_len.val := by omega
    rcases hhat1 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent, hlive⟩
    · omega
    · obtain ⟨nb, hnb_get, live⟩ := pass.active (by have := hcp2.owed_up_start_lt; omega) hup_eq2 j n (Nat.zero_le _) hj8 hn_get ⟨hnz, hlive⟩
      exact Or.inr (Or.inl ⟨j, by change j < n3.nd.cache.val.length; rwa [loop2.cache_eq, (tablePlaces_eq.mp pass.places).2.1], nb,
        by change n3.nd.cache.val[j]? = some nb; rwa [loop2.cache_eq],
        live.of_same loop2.now_eq loop2.own_eq loop2.own_len_eq loop2.retrans_ms_eq⟩)
    · exact Or.inr (Or.inr ⟨i,
        by change i < n3.nd.own_len.val; rwa [loop2.own_len_eq, hs2_ownl], o,
        by change n3.nd.own.val[i]? = some o; rwa [loop2.own_eq, hs2_own],
        htent, by simpa [hnow3, hret3, loop2.notices_eq, pass.notices_eq, hs1_up] using hlive⟩)

/-- `resolve6_now` keeps the link, or leaves the live INCOMPLETE row of a lookup it started. -/
theorem resolve6_now_stays_or_active {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (h : discovery.Link.resolve6_now lm.mem s s.now addr = ok s') :
    s' = s ∧ LinkEffect.Resolve6NowStays lm.mem s addr ∨ HasActiveOrTentative s' := by
  cases (LinkEffect.resolve6_now_effect lm.mem s s.now addr s').mp h with
  | stays why => exact Or.inl ⟨rfl, why⟩
  | asks allowed claimOf victim row _ run =>
    obtain ⟨h0, h1, unicast, size, ⟨at_, place, absent⟩, _⟩ := allowed.wanted
    rw [cache_len_eq, ok.injEq] at size; subst size
    have hm : addr.val / 2 ^ 120 ≠ 0xff := by
      rw [(is_multicast_spec addr).1, ok.injEq] at unicast
      exact of_decide_eq_false unicast
    obtain ⟨_, place_post⟩ := place_spec s.nd addr
    obtain rfl := Library.ok_inj (place.symm.trans place_post.run)
    have habs : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
      intro nb hnb heq
      have hge : ¬ at_.val < s.nd.cache.val.length := by simpa [UScalar.lt_equiv] using absent
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb
      exact place_post.no_dup h0 k (by omega) _
        (List.getElem?_eq_getElem hk) heq
    have hup : s.owed_up_len.val < s.owed_up.val.length := by
      have credit := allowed.credit
      rw [has_resolution_credit_spec s true inv.owed_up_len_le inv.notice_places.room, ok.injEq, decide_eq_true_eq] at credit
      omega
    rw [claim_of_spec s addr .Multicast, ok.injEq] at claimOf; subst claimOf
    obtain ⟨_, victim_post⟩ := victim_spec s.nd (apply6ClaimVal s addr .Multicast)
    obtain rfl := Library.ok_inj (victim.symm.trans victim_post.run)
    have hv := victim_post.idx_le
    have hv_lt := Nat.lt_of_le_of_ne hv (fun e => row (UScalar.eq_of_val_eq (by rw [cache_slice_len]; exact e)))
    obtain ⟨m, hm_a⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
    obtain ⟨_, _, _, happ, _, post, _, _, _, _⟩ := LinkLayerNdCore.apply6_spec inv addr
      (some (LinkEffect.lookupEntry _)) LinkEffect.lookupActions discovery.Confirmed.No m hm_a
      h0 hm (fun _ _ _ => h1)
      ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [LinkEffect.lookupActions] at h⟩
      (fun _ _ _ _ => by simp [LinkEffect.lookupActions])
      (by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq])
      (fun _ nb hnb heq => absurd heq (habs nb hnb))
      (fun _ _ _ => by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq])
      (fun _ _ _ => Or.inr ⟨⟨_, victim, hv_lt⟩, hup⟩)
      false (fun _ row hmem heq _ => absurd heq (habs row hmem))
      (hkeep := by simp [LinkEffect.lookupActions, LinkEffect.no_actions_eq])
    obtain rfl := Library.ok_inj (run.symm.trans happ)
    obtain ⟨nb, hnb, hnb_addr⟩ := post.target_cache_exists _ rfl (Or.inr ⟨⟨_, victim, hv_lt⟩, hup⟩)
    have live : nb.failed = false := post.target_cache_live _ rfl nb hnb hnb_addr
    obtain ⟨en, hen, hnb_entry, _, _⟩ := post.target_cache_entry nb hnb hnb_addr live
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    refine Or.inr (Or.inr (Or.inl ⟨j, hj, _, List.getElem?_eq_getElem hj,
      hnb_addr ▸ h0, Or.inr ⟨live, Or.inl ?_⟩⟩))
    rw [hnb_entry]; cases hen; rfl

/-- `resolve6_now` preserves `HasActiveOrTentative`. -/
theorem resolve6_now_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (hrn : discovery.Link.resolve6_now lm.mem s s.now addr = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' :=
  (resolve6_now_stays_or_active inv addr hrn).elim (fun same => same.1 ▸ hhat) id

end LinkLayerNdBridge
