import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: `overdue_dest_irrel`, `overdue_of_act_quiet`, `overdue_append_fresh_sol`, `lift_runs_dest`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

/-! ### Step-lifting helpers for `collect` / `resolve` / `dropUnresolvedNa` -/

theorem overdue_dest_irrel (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (d : _root_.Link.Nd.Host.DestinationCache) :
    ({ n with dest := d } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t := by
  rfl

/-- Actions that owe no solicitation and report no unreachable neighbour
(at most removing the router `a`) create no overdue timer. -/
theorem overdue_of_act_quiet {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {a : _root_.Link.Nd.Ip6} {acts : List _root_.Link.Nd.Host.Action} {cap : Option Nat} {t : Nat}
    (hf : acts.filter (fun x => x == .multicastNs || x == .unicastNs) = [])
    (hu : _root_.Link.Nd.Host.Action.addressUnreachable ∉ acts)
    (h : Late c (n.act a acts cap) t) : Late c n t := by
  have hcu : acts.contains .addressUnreachable = false := by simpa using hu
  obtain ⟨hen, hb⟩ := h
  refine ⟨hen, ?_⟩
  rcases _root_.Link.Calls.or5_last hb with ⟨b, d, hb', hlt⟩ | h1 | ⟨x, en, hc, hcase⟩ | ⟨x, act, hm, hlt⟩ |
      ⟨s, hs, hany, hr, hlt⟩
  · right; right; right; right
    refine ⟨b, d, ?_, hlt⟩
    simp only [_root_.Link.Calls.NdState.act] at hb'
    split at hb'
    · by_cases hba : b = a
      · subst hba; simp at hb'
      · simpa [hba] using hb'
    · exact hb'
  · exact Or.inl h1
  · right; left
    refine ⟨x, en, hc, ?_⟩
    simpa [_root_.Link.Calls.NdState.act, hf] using hcase
  · right; right; left
    exact ⟨x, act, by simpa [_root_.Link.Calls.NdState.act, hf] using hm, hlt⟩
  · right; right; right; left
    exact ⟨s, by simpa [_root_.Link.Calls.NdState.act, hu] using hs, hany, hr, hlt⟩

theorem overdue_append_fresh_sol (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t) :
    ({ n with owedNa := n.owedNa ++ [sol] } : _root_.Link.Calls.NdState).Overdue c t ↔
      n.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue
  constructor
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · rcases List.mem_append.mp hx with hm | hm
      · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hm, hanyc, hres, hexp⟩)))⟩
      · simp only [List.mem_singleton] at hm; subst hm
        rw [hrec] at hexp; unfold _root_.Link.Nd.Host.maxAnycastDelayTime at hexp; omega
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · rintro ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
    · exact ⟨hen, Or.inl h1⟩
    · exact ⟨hen, Or.inr (Or.inl h2)⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, List.mem_append_left _ hx, hanyc, hres, hexp⟩)))⟩
    · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- Lift a run of `evict` / `retargetNa` steps across a `dest` replacement. -/
theorem lift_runs_dest {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (d : _root_.Link.Nd.Host.DestinationCache)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ cl a, e = .evict t cl a) ∨
      (∃ sol mac, e = .retargetNa sol mac)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with dest := d } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with dest := d } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨cl, a, rfl⟩ | ⟨sol, mac, rfl⟩
    · replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep
      refine LinkStep.evict_iff.mpr ⟨m, { clock_le := hstep.clock_le, enabled := hstep.enabled, vacant := hstep.vacant, claim_allowed := hstep.claim_allowed, missed := by simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hstep.missed, body := ?_ }⟩
      have hb := hstep.body
      cases cl with
      | peer | send =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr ⟨h1, h2, by subst hq'; rfl⟩
      | router =>
        rcases hb with ⟨en, h1, h2, h3, hq'⟩ | ⟨en, h1, h2, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      refine LinkStep.retargetNa_iff.mpr ⟨pre, post, { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := hstep.owed_split, specified := hstep.specified, resolved := hstep.resolved, next := by have hq' := hstep.next; subst hq'; rfl }⟩

/-- Lift a run of `evict` / `retargetNa`
steps at time `t` across appending a freshly received `sol` (`sol.received = t`)
to `owedNa`. -/
theorem lift_runs_append_sol {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es,
      (∃ cl a, e = .evict t cl a) ∨
      (∃ s0 mac, e = .retargetNa s0 mac)) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with owedNa := q₁.nd.owedNa ++ [sol] } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with owedNa := q₂.nd.owedNa ++ [sol] } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    refine .snoc (ih hk_pre) ?_
    rcases hk_e with ⟨cl, a, rfl⟩ | ⟨s0, mac, rfl⟩
    · replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep
      refine LinkStep.evict_iff.mpr ⟨m, { clock_le := hstep.clock_le, enabled := hstep.enabled, vacant := hstep.vacant, claim_allowed := hstep.claim_allowed, missed := by simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hstep.missed, body := ?_ }⟩
      have hb := hstep.body
      cases cl with
      | peer | send =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr ⟨h1, h2, by subst hq'; rfl⟩
      | router =>
        rcases hb with ⟨en, h1, h2, h3, hq'⟩ | ⟨en, h1, h2, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      rename_i qm qn
      refine LinkStep.retargetNa_iff.mpr ⟨pre, post ++ [sol], { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := by simp [hstep.owed_split, List.append_assoc], specified := hstep.specified, resolved := hstep.resolved, next := ?_ }⟩
      have hq' := hstep.next; subst hq'; simp [List.append_assoc]

/-- `Overdue` reads neither `failedUntil` nor `missedDeadline`. -/
theorem overdue_after_failed_cleared {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {f : _root_.Link.Nd.Ip6 → Option Nat} {m : Bool}
    (h : Late c ({ n with failedUntil := f, missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t := h

theorem owedNs_reach_compat {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {x : _root_.Link.Nd.Ip6} {ex : _root_.Link.Nd.Host.Entry}
    (hcx : q.nd.cache x = some ex) :
    ((x, _root_.Link.Nd.Host.Action.multicastNs) ∈ q.nd.owedNs → ex.reach = .incomplete) ∧
    ((x, _root_.Link.Nd.Host.Action.unicastNs) ∈ q.nd.owedNs → ex.reach = .probe) := by
  have hfind : ∀ act, (x, act) ∈ q.nd.owedNs →
      ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧ ip6Of nb.address = x ∧
        readSolicit nb.want_ns = some act := by
    intro act hmem
    have hm' := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hm'
    obtain ⟨nb, hnb, hfm⟩ := hm'
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfm
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
      obtain ⟨a', ha', hx, rfl⟩ := hfm
      exact ⟨nb, hnb, hnz, hx, ha'⟩
  have hnb_eq : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → ip6Of nb.address = x →
      readEntry nb.entry = ex := by
    intro nb hnb hnz hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
    have hlen8 : s.nd.cache.val.length = 8 := s.nd.cache.property
    have hi8 : i < 8 := by omega
    rw [inv.cache_eq x] at hcx
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = x)) with
    | none => rw [hf] at hcx; cases hcx
    | some nb0 =>
      rw [hf] at hcx; simp only [Option.bind_some] at hcx
      split at hcx
      · cases hcx
      simp only [Option.some.injEq] at hcx
      obtain ⟨hpred, j, hj, hj_eq, _⟩ := List.find?_eq_some_iff_getElem.mp hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
      have hj8 : j < 8 := by omega
      have hij : i = j := by
        by_contra hne
        have h1 := inv.cache_nodup i j hi8 hj8 hne _ _
          (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hnz (hj_eq ▸ hpred.1)
        exact h1 (ip6Of_inj (hx.trans (hj_eq ▸ hpred.2).symm))
      subst hij; rw [← hj_eq] at hcx; exact hcx
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .multicastNs hm
    have hw : nb.want_ns = .Multicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hinc := hcf.multicast_incomplete hw
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hinc, readReach]
  · intro hu
    obtain ⟨nb, hnb, hnz, hx, hws⟩ := hfind .unicastNs hu
    have hw : nb.want_ns = .Unicast := by cases h : nb.want_ns <;> simp [readSolicit, h] at hws; rfl
    have hcf := inv.cache_fields nb hnb hnz
    have hne_inc := hcf.unicast_resolved hw
    have hip := (hcf.want_ns_sent (by rw [hw]; intro h; cases h)).2
    have hpr : nb.entry.reach = .Probe := by rcases hip with h | h; exact absurd h hne_inc; exact h
    have he := hnb_eq nb hnb hnz hx
    rw [← he]; simp [readEntry, hpr, readReach]

theorem overdue_after_retargetNa {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {pre post : List _root_.Link.Calls.Solicited} {s0 : _root_.Link.Calls.Solicited}
    {mac : _root_.Link.Eth.Mac}
    (hsplit : n.owedNa = pre ++ s0 :: post)
    (h : Late c ({ n with
        owedNa := pre ++ { s0 with replyMac := some mac } :: post } : _root_.Link.Calls.NdState) t) :
    Late c n t := by
  rcases h with ⟨hen, h1 | h2 | h3 | ⟨x, hx, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · exact ⟨hen, Or.inr (Or.inl h2)⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rcases List.mem_append.mp hx with hpre | hcons
    · exact ⟨x, by rw [hsplit]; exact List.mem_append_left _ hpre, hanyc, hres, hexp⟩
    · rcases List.mem_cons.mp hcons with rfl | hpost
      · exact ⟨s0, by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self, hanyc, hres, hexp⟩
      · exact ⟨x, by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost), hanyc, hres, hexp⟩
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

/-- A run of `retargetNa` steps keeps what the link reports, its entries and its mark. -/
theorem retarget_run_keeps {c : _root_.Link.Calls.Config} {q₁ q₂ : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, ∃ sol mac, e = .retargetNa sol mac) :
    q₂.nd.owedUp = q₁.nd.owedUp ∧ q₂.nd.cache = q₁.nd.cache ∧ q₂.nd.routerTold = q₁.nd.routerTold ∧
      q₂.nd.missedDeadline = q₁.nd.missedDeadline := by
  induction hrun with
  | nil h => subst h; exact ⟨rfl, rfl, rfl, rfl⟩
  | snoc _ hstep ih =>
    obtain ⟨sol, mac, rfl⟩ := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨_, _, hstep⟩ := LinkStep.retargetNa_iff.mp hstep
    obtain rfl := hstep.next
    exact ih fun e he => hkind e (List.mem_append_left _ he)

/-- A run of `retargetNa` steps changes only the queued advertisements, so it
runs the same over the fields a Router Advertisement sets. -/
theorem lift_runs_ra_fields {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
    (dest' : _root_.Link.Nd.Host.DestinationCache)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (routerTold' : Option _root_.Link.Nd.Ip6) (m0 : Bool)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, ∃ sol mac, e = .retargetNa sol mac) :
    Machines.Rfc.Runs
      (fun x => x = { q₁ with nd := { q₁.nd with
        vars := vars', routers := routers', routerPlaces := places', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m0 } })
      (_root_.Link.Calls.Step c) es
      { q₂ with nd := { q₂.nd with
        vars := vars', routers := routers', routerPlaces := places', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m0 } } := by
  induction hrun with
  | nil h => subst h; exact .nil rfl
  | snoc _ hstep ih =>
    obtain ⟨sol, mac, rfl⟩ := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨pre, post, hstep⟩ := LinkStep.retargetNa_iff.mp hstep
    obtain rfl := hstep.next
    exact .snoc (ih fun e he => hkind e (List.mem_append_left _ he)) (LinkStep.retargetNa_iff.mpr ⟨pre, post,
      { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := hstep.owed_split,
        specified := hstep.specified, resolved := hstep.resolved, next := rfl }⟩)

end LinkLayerNdRecv
