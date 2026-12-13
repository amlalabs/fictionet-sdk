import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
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
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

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
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

/-! ## Section 4: `request_top_spec` and `confirm6_top_spec` -/

/-- Single-step `Overdue` preservation for `Step.request`. -/
theorem step_request_preserves_not_overdue {c : _root_.Link.Calls.Config}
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
    · rw [hev]; exact hmatch'
  · exact ⟨hm_f, hnod, hmatch⟩

/-! ## Section 6: `resolve6_top_spec` (`Busy` and `prepare = none → wake ≠ U64.max`) -/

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

/-- `HasActiveOrTentative` implies `linkLayer.wake s = ok w` with `w.val ≠ U64.max`. -/
theorem wake_ne_max_of_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hhat : HasActiveOrTentative s) :
    ∃ w : U64, linkLayer.wake s = ok w ∧ w.val ≠ U64.max := by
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
      have hdue_lt : s.due.val < U64.max := by
        rcases hhat with hup | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent, -⟩
        · omega
        · have hn : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
          have hdb := inv.due_bound.2.2.1 n hn hnz
          rcases hlive with ⟨hfl, _⟩ | ⟨hnf, hlive⟩
          · have hlt := (inv.cache_failed n hn hnz hfl).2.2
            omega
          · have hact : n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe :=
              hlive.imp_right (fun h => h.imp_right (fun h2 => h2.1))
            by_cases hwn : n.want_ns = .Nothing
            · have hdl := (inv.cache_fields n hn hnz).deadline_eq hnf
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
            have hle1 : o.dad.sent.val ≤ 1 := hdad.sent_le
            by_cases hs0 : o.dad.sent.val = 0
            · have hd0 := (hdad.unsent hs0).2; rw [hd0]; unfold activeAt; have := u64_max_nat; omega
            · have hs1 : o.dad.sent.val = 1 := by omega
              have hd1 := (hdad.sent_once hs1).2.2; rw [hd1]; unfold activeAt; have := u64_max_nat; omega
          omega
      split_ifs with hlt
      · have : s.arp_due.val < s.due.val := hlt; omega
      · omega
  obtain ⟨w, hw, run⟩ := LinkEffect.wake_effect Mem s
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

/-- `timers_loop0` preserves `HasActiveOrTentative` (any tentative address that ceases to be
tentative is promoted via `owe_up`, making `owed_up_len > 0`). -/
private theorem timers_loop0_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State}, StateInv c s q →
      ∀ (at' : Usize), at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = m →
      discovery.Link.timers_loop0 Mem s s.now at' = ok
        (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
         s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
         s'.nd.generation, s'.nd.router_told, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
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
      rcases hl0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    simp only [ite_eq_left hlt, array_as_ref_eq, Std.bind_ok, ho] at hl0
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
            unfold discovery.Link.dad_timer at hdt
            simp only [array_as_ref_eq, Std.bind_ok, ho, lift] at hdt
            have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by rw [inv.dad_one]; decide
            obtain ⟨v, hv_exec, ready⟩ := LinkNdHostRfc.dad_done_once s.nd.retrans_ms o.last s.now o.dad
            simp only [htr, hv_exec, Std.bind_ok] at hdt
            cases hv : v with
            | Pending | Duplicate =>
              rw [hv] at hdt; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdt
              subst s1; exact hhat
            | Unique =>
              rw [hv] at hdt
              by_cases hup_nz : 0 < s.upward_notices.val
              · have hlt_up : s.owed_up_len.val < s.upward_notices.val := by omega
                have hup_le16 : s.upward_notices.val ≤ 16 := inv.upward_notices_le
                simp only [Std.bind_ok, ↓reduceIte, array_as_mut_eq] at hdt
                obtain ⟨⟨om, hbm⟩, him, -, hbmv⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hat4))
                let own_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hbm { om with state := nd.OwnState.Assigned })
                obtain ⟨⟨om2, hbm2⟩, him2, -, -⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_mut_usize_spec own_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice]; exact hat4))
                let own1 : Std.Array nd.Own 4#usize := arrayMutBack own_mid (hbm2 { om2 with deadline := core.num.U64.MAX })
                let s_pre : ArrayLink := { s with nd := { s.nd with own := own1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
                obtain ⟨s_up', owe_up_post⟩ :=
                  owe_up_spec s_pre (OwedUp.Address (.Assigned o.address)) inv.owed_up_start_lt
                    (by change s.upward_notices.val ≤ 32; omega)
                    (by change s.owed_up_len.val < s.upward_notices.val; exact hlt_up)
                have hsup' := owe_up_post.run
                have hlen' := owe_up_post.len_eq
                dsimp only [own_mid, own1, s_pre] at him2 hsup'
                simp only [him, Std.bind_ok, uncurry_apply_pair, him2, hsup', ok.injEq] at hdt
                subst hdt; omega
              · have hnow1 : s1.now = s.now := by rw [hs1_eq]
                have hret1 : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
                have hup_eq1 : s1.upward_notices = s.upward_notices := by rw [hs1_eq]
                rcases hhat with h_up | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o', ho', htent', hlive'⟩
                · omega
                · exact Or.inr (Or.inl ⟨j, hj8, n, by rw [hs1_cache]; exact hn_get, hnz,
                    by simpa [IsLiveActive, hnow1, hret1] using hlive⟩)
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
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (htim : discovery.Link.timers Mem s s.now = ok s')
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
  obtain ⟨s2, timers_loop1_quiescent_pure_post⟩ :=
    timers_loop1_quiescent_pure 8 s1 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl
  have hl1 := timers_loop1_quiescent_pure_post.run
  have hcp2 := timers_loop1_quiescent_pure_post.cache_pure
  have hs2_now := timers_loop1_quiescent_pure_post.now_eq
  have hs2_own := timers_loop1_quiescent_pure_post.nd_own_eq
  have hs2_ownl := timers_loop1_quiescent_pure_post.own_len_eq
  have hs2_ret := timers_loop1_quiescent_pure_post.retrans_ms_eq
  have hup1 := timers_loop1_quiescent_pure_post.owed_up_len_le
  have hs2_act := timers_loop1_quiescent_pure_post.up_len_eq
  -- Unfold `timers` to match `s'` with `s2` (timers_loop2, RS window, next_due don't touch `owed_up_len`, `cache`, `own`, `own_len`, `now`, `retrans_ms`!)
  unfold discovery.Link.timers at htim
  rw [hl0, Std.bind_ok] at htim
  simp only [uncurry_apply_pair, ← hs1_now, hl1, Std.bind_ok] at htim
  obtain ⟨n3, timers_loop2_pure_post⟩ :=
    timers_loop2_pure 2 s2.nd s1.now 0#usize (by decide) rfl
  have hl2 := timers_loop2_pure_post.run
  have hn3_own := timers_loop2_pure_post.own_eq
  have hn3_ownl := timers_loop2_pure_post.own_len_eq
  have hn3_cache := timers_loop2_pure_post.cache_eq
  have hn3_ret := timers_loop2_pure_post.retrans_ms_eq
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
      medium := s2.medium, receive_limit := s2.receive_limit, device_mtu := s2.device_mtu, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts, broadcasts_capacity := s2.broadcasts_capacity, broadcasts_len := s2.broadcasts_len,
      neighbours := s2.neighbours, neighbours_used := s2.neighbours_used, neighbour_hint := s2.neighbour_hint, keep_ms := s2.keep_ms, unreachable_ms := s2.unreachable_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        solicitations := n3.solicitations,
        solicit_at := sol3, random := n3.random, nonces := n3.nonces, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      upward_notices := s2.upward_notices,
      now := s2.now, due := s2.due, arp_due := s2.arp_due, deferred := s2.deferred, last_deferral := s2.last_deferral, prior_deferral := s2.prior_deferral } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; cases n3; rfl
  obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } }
    (by change n3.own_len.val ≤ 4; rw [hn3_ownl]; exact hcp2.own_len_le)
  rw [hs2_repack, hd', Std.bind_ok] at htim
  have hs'_eq_d' : ({
      medium := s2.medium, receive_limit := s2.receive_limit, device_mtu := s2.device_mtu, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts, broadcasts_capacity := s2.broadcasts_capacity, broadcasts_len := s2.broadcasts_len,
      neighbours := s2.neighbours, neighbours_used := s2.neighbours_used, neighbour_hint := s2.neighbour_hint, keep_ms := s2.keep_ms, unreachable_ms := s2.unreachable_ms,
      nd := {
        own := n3.own, own_len := n3.own_len, cache := n3.cache, routers := n3.routers,
        base_reachable_ms := n3.base_reachable_ms, reachable_ms := n3.reachable_ms,
        retrans_ms := n3.retrans_ms, cur_hop_limit := n3.cur_hop_limit,
        link_mtu := n3.link_mtu, dad_transmits := n3.dad_transmits,
        solicitations := n3.solicitations,
        solicit_at := sol3, random := n3.random, nonces := n3.nonces, generation := n3.generation,
        dests := n3.dests, enabled := n3.enabled, enabled_at := n3.enabled_at,
        rs_delay := n3.rs_delay, last_rs := n3.last_rs, ns_unheld := n3.ns_unheld,
        dest_next := n3.dest_next },
      owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
      owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
      upward_notices := s2.upward_notices,
      now := s2.now, due := d', arp_due := s2.arp_due, deferred := s2.deferred, last_deferral := s2.last_deferral, prior_deferral := s2.prior_deferral } : ArrayLink) =
      { s2 with nd := { n3 with solicit_at := sol3 }, due := d' } := by cases s2; cases n3; rfl
  rw [hs'_eq_d', ok.injEq] at htim
  subst htim
  have hs2_up : s2.upward_notices = s.upward_notices := hup_eq
  by_cases hup_pos : 0 < s2.owed_up_len.val
  · exact Or.inl hup_pos
  · have hup_eq2 : s2.owed_up_len.val = s1.owed_up_len.val := by omega
    rcases hhat1 with h1 | ⟨j, hj8, n, hn_get, hnz, hlive⟩ | ⟨i, hi, o, ho, htent, hlive⟩
    · omega
    · obtain ⟨nb, hnb_get, hnbz, hnbr⟩ := hs2_act (by omega) hup_eq2 j (Nat.zero_le _) hj8 n hn_get hnz hlive
      exact Or.inr (Or.inl ⟨j, hj8, nb, by change n3.cache.val[j]? = some nb; rw [hn3_cache]; exact hnb_get,
        hnbz, by simpa [IsLiveActive, hs2_now, hs2_ret, hn3_ret] using hnbr⟩)
    · exact Or.inr (Or.inr ⟨i, by change i < n3.own_len.val; rw [hn3_ownl, hs2_ownl]; exact hi, o,
        by change n3.own.val[i]? = some o; rw [hn3_own, hs2_own]; exact ho,
        htent, by simpa [hs2_now, hs2_ret, hn3_ret, hs1_up, hs2_up] using hlive⟩)

/-- `resolve6_now` preserves `HasActiveOrTentative` (it only ever evicts a `.Stale` slot or
writes an `.Incomplete` slot, and never touches `own`/`owed_up_len`). -/
theorem resolve6_now_preserves_hasActiveOrTentative {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (hrn : discovery.Link.resolve6_now Mem s s.now addr = ok s')
    (hhat : HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  obtain ⟨s_r, es, q', resolve6_now_post⟩ := LinkLayerNdCore.resolve6_now_spec inv addr
  have hrn' := resolve6_now_post.run
  have hruns := resolve6_now_post.runs
  obtain ⟨-, -, -, -, -, -, -, -, -, keptShape, -⟩ := resolve6_now_post.fields_kept
  have inv' := resolve6_now_post.inv
  rw [hrn', ok.injEq] at hrn; subst hrn
  have hs'_eq := keptShape
  rcases hhat with hup | ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩ | ⟨i, hi, o, ho, ht⟩
  · -- Either `s_r = s` (preserving `hup`) or `resolve6_now` inserts a live `.Incomplete` entry
    -- (giving `IsLiveActive`).
    have hnot_stale : ¬ (s.due = core.num.U64.MAX ∧ s.owed_up_len = 0#usize) := by
      intro ⟨_, h0⟩; rw [h0] at hup; simp at hup
    have hact_or_same : s_r = s ∨ ∃ j < 8, ∃ nb, s_r.nd.cache.val[j]? = some nb ∧ IsLiveActive s_r nb := by
      have hmcast := (is_multicast_spec addr).1
      by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
      · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
          rcases hskip with h | h | h
          · simp [h]
          · simp [h]
          · rw [decide_eq_true h]; simp
        unfold discovery.Link.resolve6_now at hrn'
        rw [hmcast, Std.bind_ok, ite_eq_left hcond, ok.injEq] at hrn'
        exact Or.inl hrn'.symm
      · push Not at hskip; obtain ⟨h0, h1, hm⟩ := hskip
        have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
          rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
        unfold discovery.Link.resolve6_now at hrn'
        simp only [hmcast, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn'
        obtain ⟨pl, place_post⟩ := place_spec s.nd addr
        have hpl := place_post.run
        have hpl_ge := place_post.no_dup
        rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at hrn'
        by_cases hpl8 : pl < 8#usize
        · rw [ite_eq_left hpl8] at hrn'
          obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
          obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s.nd
          obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by have := hacv.2; omega)))
          have hup_ne0 : s.owed_up_len ≠ 0#usize := fun h => by rw [h] at hup; simp at hup
          cases hr : en0.entry.reach <;>
            simp only [array_as_ref_eq, Std.bind_ok, hen0, hr, hac_eq, hac1,
              decide_eq_false hup_ne0, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn' <;>
            exact Or.inl hrn'.symm
        · rw [ite_eq_right hpl8] at hrn'
          have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; have := place_post.idx_le; omega
          have habs_addr : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
            intro nb hnb heq
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb
            have hk8 : k < 8 := by rw [cache_len_8] at hk; exact hk
            exact hpl_ge h0 k (by omega) _ (List.getElem?_eq_getElem hk) heq
          obtain ⟨asrc, hasrc, hasrc_nz, -⟩ := assigned_source_spec s.nd inv.own_len_le
            (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
          rw [hasrc, Std.bind_ok] at hrn'
          by_cases ha0 : asrc = 0#u128
          · rw [ite_eq_left ha0, ok.injEq] at hrn'; exact Or.inl hrn'.symm
          · rw [ite_eq_right ha0] at hrn'
            obtain ⟨bcr, hcr, hrn'⟩ := result_bind_eq_ok hrn'
            cases bcr with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn'; exact Or.inl hrn'.symm
            | true =>
              simp only [↓reduceIte] at hrn'
              have hup_lt32 : s.owed_up_len.val < 32 := by
                rw [has_resolution_credit_spec s true inv.owed_up_len_le, ok.injEq, decide_eq_true_eq] at hcr
                have := hcr.2; omega
              rw [is_router_spec, Std.bind_ok] at hrn'
              set b1 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = addr)
              obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s.nd
              obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec
                (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by have := hacv.2; omega)))
              rw [hac_eq, Std.bind_ok, hac1, Std.bind_ok] at hrn'
              by_cases hguard : ((decide (¬ b1 = true)) && (decide (ac1 ≥ 8#usize))) = true
              · rw [ite_eq_left hguard, ok.injEq] at hrn'; exact Or.inl hrn'.symm
              · rw [ite_eq_right hguard] at hrn'
                rw [claim_of_spec s addr .Multicast, Std.bind_ok] at hrn'
                obtain ⟨v, victim_post⟩ := victim_spec s.nd (apply6ClaimVal s addr .Multicast)
                have hv := victim_post.run
                rw [hv, Std.bind_ok] at hrn'
                by_cases hv8 : v = 8#usize
                · rw [ite_eq_left hv8, ok.injEq] at hrn'; exact Or.inl hrn'.symm
                · rw [ite_eq_right hv8] at hrn'
                  have hv_lt8 : v.val < 8 := by have : v.val ≠ 8 := fun h => hv8 (UScalar.eq_of_val_eq h); have := victim_post.idx_le; omega
                  let rtr : nd.IsRouter := if b1 then .Yes else .No
                  have hrtr_eq : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                    dsimp only [rtr]; cases b1 <;> rfl
                  rw [hrtr_eq, Std.bind_ok] at hrn'
                  have hnud : nd.nud_step none (nd.Event.Send rtr) =
                      ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) :=
                    LinkEffect.nud_step_none_send rtr
                  rw [hnud, Std.bind_ok] at hrn'
                  change discovery.Link.apply6 Mem s s.now addr
                    (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                    { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s_r at hrn'
                  obtain ⟨m_a, hm_a⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
                  obtain ⟨sa, _, _, happa, _, hpost_a, _, _, _, inv_a⟩ := LinkLayerNdCore.apply6_spec inv addr
                    (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                    { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No m_a hm_a
                    h0 hm (fun _ _ _ => h1)
                    ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp at h⟩
                    (fun _ _ _ _ => by simp)
                    (by simp [LinkEffect.no_actions_eq])
                    (fun _ nb hnb heq => absurd heq (habs_addr nb hnb))
                    (fun _ _ _ => by simp [LinkEffect.no_actions_eq])
                    (fun _ _ _ => Or.inr ⟨⟨v, hv, hv_lt8⟩, hup_lt32⟩)
                    false (fun _ row hmem heq _ => absurd heq (habs_addr row hmem))
                  rw [happa, ok.injEq] at hrn'; subst hrn'
                  obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost_a.target_cache_exists _ rfl (Or.inr ⟨⟨v, hv, hv_lt8⟩, hup_lt32⟩)
                  obtain ⟨en', hen'_eq, hnb'_entry, _, _⟩ := hpost_a.target_cache_entry nb' hnb'_mem hnb'_addr
                  have hnb'_live : nb'.failed = false := hpost_a.target_cache_live nb' hnb'_mem hnb'_addr
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'_mem
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  right
                  refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnb'_addr ▸ h0, Or.inr ⟨hnb'_live, Or.inl ?_⟩⟩
                  rw [hnb'_entry]; cases hen'_eq; rfl
    rcases hact_or_same with rfl | hact
    · exact Or.inl hup
    · exact Or.inr (Or.inl hact)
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
        simp only [hmcast, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn'
        obtain ⟨pl, place_post⟩ := place_spec s.nd addr
        have hpl := place_post.run
        have hpl_ge := place_post.no_dup
        rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at hrn'
        by_cases hpl8 : pl < 8#usize
        · rw [ite_eq_left hpl8] at hrn'
          obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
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
                · have hdl := (inv.cache_fields n0 hn0_mem hnz0).deadline_eq hnf0
                  have hact0 : n0.entry.reach = .Incomplete ∨ n0.entry.reach = .Delay ∨ n0.entry.reach = .Probe :=
                    hlive0.imp_right (fun h => h.imp_right (fun h2 => h2.1))
                  have hdl_lt : n0.deadline.val < U64.max := by
                    rw [hdl]; unfold cacheDeadline
                    rcases hact0 with h | h | h <;> simp only [h, hwn] <;> (unfold activeAt; have := u64_max_nat; omega)
                  omega
                · have := hdb.2 hwn; unfold activeAt at this; have := u64_max_nat; omega
            rw [hmax, u64_max_val] at hlt; omega
          cases hr : en0.entry.reach <;>
            simp only [array_as_ref_eq, Std.bind_ok, hen0, hr, hac_eq, hac1,
              decide_eq_false hnot_max, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn' <;>
            (subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩)
        · rw [ite_eq_right hpl8] at hrn'
          have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; have := place_post.idx_le; omega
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
            obtain ⟨bcr, hcr, hrn'⟩ := result_bind_eq_ok hrn'
            cases bcr with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn'; subst hrn'
              exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
            | true =>
              simp only [↓reduceIte] at hrn'
              have hup_lt32 : s.owed_up_len.val < 32 := by
                rw [has_resolution_credit_spec s true inv.owed_up_len_le, ok.injEq, decide_eq_true_eq] at hcr
                have := hcr.2; omega
              rw [is_router_spec, Std.bind_ok] at hrn'
              set b1 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = addr)
              obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s.nd
              obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec
                (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by have := hacv.2; omega)))
              rw [hac_eq, Std.bind_ok, hac1, Std.bind_ok] at hrn'
              by_cases hguard : ((decide (¬ b1 = true)) && (decide (ac1 ≥ 8#usize))) = true
              · rw [ite_eq_left hguard, ok.injEq] at hrn'; subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
              · rw [ite_eq_right hguard] at hrn'
                rw [claim_of_spec s addr .Multicast, Std.bind_ok] at hrn'
                obtain ⟨v, victim_post⟩ := victim_spec s.nd (apply6ClaimVal s addr .Multicast)
                have hv := victim_post.run
                rw [hv, Std.bind_ok] at hrn'
                by_cases hv8 : v = 8#usize
                · rw [ite_eq_left hv8, ok.injEq] at hrn'; subst hrn'; exact ⟨j0, hj08, n0, hn0_get, hnz0, hlive0⟩
                · rw [ite_eq_right hv8] at hrn'
                  have hv_lt8 : v.val < 8 := by have : v.val ≠ 8 := fun h => hv8 (UScalar.eq_of_val_eq h); have := victim_post.idx_le; omega
                  let rtr : nd.IsRouter := if b1 then .Yes else .No
                  have hrtr_eq : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                    dsimp only [rtr]; cases b1 <;> rfl
                  rw [hrtr_eq, Std.bind_ok] at hrn'
                  have hnud : nd.nud_step none (nd.Event.Send rtr) =
                      ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) :=
                    LinkEffect.nud_step_none_send rtr
                  rw [hnud, Std.bind_ok] at hrn'
                  change discovery.Link.apply6 Mem s s.now addr
                    (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                    { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s_r at hrn'
                  obtain ⟨m_a, hm_a⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
                  obtain ⟨sa, _, _, happa, _, hpost_a, _, _, _, inv_a⟩ := LinkLayerNdCore.apply6_spec inv addr
                    (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                    { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No m_a hm_a
                    h0 hm (fun _ _ _ => h1)
                    ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp at h⟩
                    (fun _ _ _ _ => by simp)
                    (by simp [LinkEffect.no_actions_eq])
                    (fun _ nb hnb heq => absurd heq (habs_addr nb hnb))
                    (fun _ _ _ => by simp [LinkEffect.no_actions_eq])
                    (fun _ _ _ => Or.inr ⟨⟨v, hv, hv_lt8⟩, hup_lt32⟩)
                    false (fun _ row hmem heq _ => absurd heq (habs_addr row hmem))
                  rw [happa, ok.injEq] at hrn'; subst hrn'
                  obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost_a.target_cache_exists _ rfl (Or.inr ⟨⟨v, hv, hv_lt8⟩, hup_lt32⟩)
                  obtain ⟨en', hen'_eq, hnb'_entry, _, _⟩ := hpost_a.target_cache_entry nb' hnb'_mem hnb'_addr
                  have hnb'_live : nb'.failed = false := hpost_a.target_cache_live nb' hnb'_mem hnb'_addr
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'_mem
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnb'_addr ▸ h0, Or.inr ⟨hnb'_live, Or.inl ?_⟩⟩
                  rw [hnb'_entry]; cases hen'_eq; rfl
    exact hact_direct
  · have notices_eq : s_r.upward_notices = s.upward_notices := by rw [hs'_eq]
    have time_eq : s_r.now = s.now := by rw [hs'_eq]
    have retrans_eq : s_r.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq]
    exact Or.inr (Or.inr ⟨i, by rw [hs'_eq]; exact hi, o, by rw [hs'_eq]; exact ho,
      by simpa only [IsLiveTentative, notices_eq, time_eq, retrans_eq] using ht⟩)

end LinkLayerNdBridge
