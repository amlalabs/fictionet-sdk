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

/-! ### Step-lifting helpers for `collect` / `nsUnsendable` / `resolve` / `dropUnresolvedNa` -/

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

/-- Lift a run of `evict` / `nsUnsendable` / `retargetNa` steps across a `dest` replacement. -/
theorem lift_runs_dest {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (d : _root_.Link.Nd.Host.DestinationCache)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ cl a, e = .evict t cl a) ∨
      (∃ a act, e = .nsUnsendable t a act) ∨ (∃ sol mac, e = .retargetNa sol mac)) :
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
    rcases hk_e with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨sol, mac, rfl⟩
    · replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep
      refine LinkStep.evict_iff.mpr ⟨m, { clock_le := hstep.clock_le, enabled := hstep.enabled, not_router := hstep.not_router, claim_allowed := hstep.claim_allowed, missed := by simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hstep.missed, body := ?_ }⟩
      have hb := hstep.body
      cases cl with
      | peer =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr ⟨h1, h2, by subst hq'; rfl⟩
      | send =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨en, h1, h2, h3, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
      | router =>
        rcases hb with ⟨en, h1, h2, h3, hq'⟩ | ⟨en, h1, h2, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have awaits := hstep.awaits; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := hclk, ipv6_on := hen, owed := hmem, awaits := awaits, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_dest_irrel] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      refine LinkStep.retargetNa_iff.mpr ⟨pre, post, { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := hstep.owed_split, specified := hstep.specified, resolved := hstep.resolved, next := by have hq' := hstep.next; subst hq'; rfl }⟩

/-- Lift a run of `evict` / `nsUnsendable` / `retargetNa`
steps at time `t` across appending a freshly received `sol` (`sol.received = t`)
to `owedNa`. -/
theorem lift_runs_append_sol {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (sol : _root_.Link.Calls.Solicited) (hrec : sol.received = t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es,
      (∃ cl a, e = .evict t cl a) ∨
      (∃ a act, e = .nsUnsendable t a act) ∨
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
    rcases hk_e with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨s0, mac, rfl⟩
    · replace hstep := LinkStep.evict_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep
      refine LinkStep.evict_iff.mpr ⟨m, { clock_le := hstep.clock_le, enabled := hstep.enabled, not_router := hstep.not_router, claim_allowed := hstep.claim_allowed, missed := by simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hstep.missed, body := ?_ }⟩
      have hb := hstep.body
      cases cl with
      | peer =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr ⟨h1, h2, by subst hq'; rfl⟩
      | send =>
        rcases hb with ⟨en, h1, h2, h3, h4, hq'⟩ | ⟨en, h1, h2, h3, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, h4, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
      | router =>
        rcases hb with ⟨en, h1, h2, h3, hq'⟩ | ⟨en, h1, h2, hq'⟩ | ⟨h1, h2, hq'⟩
        · exact Or.inl ⟨en, h1, h2, h3, by subst hq'; rfl⟩
        · exact Or.inr (Or.inl ⟨en, h1, h2, by subst hq'; rfl⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by subst hq'; rfl⟩)
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have awaits := hstep.awaits; have hmiss := hstep.missed; have hq' := hstep.next
      refine LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := hclk, ipv6_on := hen, owed := hmem, awaits := awaits, missed := ?_, next := ?_ }⟩
      · simpa [_root_.Link.Calls.missedAt, overdue_append_fresh_sol c _ t sol hrec] using hmiss
      · subst hq'; rfl
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      rename_i qm qn
      refine LinkStep.retargetNa_iff.mpr ⟨pre, post ++ [sol], { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := by simp [hstep.owed_split, List.append_assoc], specified := hstep.specified, resolved := hstep.resolved, next := ?_ }⟩
      have hq' := hstep.next; subst hq'; simp [List.append_assoc]

/-- `Overdue` reads neither `failedUntil` nor `missedDeadline`. -/
theorem overdue_after_failed_cleared {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {f : _root_.Link.Nd.Ip6 → Option Nat} {m : Bool}
    (h : Late c ({ n with failedUntil := f, missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t := h

theorem overdue_after_collect {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {m : Bool}
    (h : Late c ({ n.setEntry t a none false with missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t := by
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | ⟨s0, hs0, hanyc, hres, hexp⟩ | h5⟩
  · exact ⟨hen, Or.inl h1⟩
  · by_cases hxa : x = a
    · subst hxa; simp [_root_.Link.Calls.NdState.setEntry] at hcx
    · simp only [_root_.Link.Calls.NdState.setEntry, hxa, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm
          rw [List.mem_filter]; exact ⟨hm, by simp [hxa]⟩
        · intro hu; apply hnu
          rw [List.mem_filter]; exact ⟨hu, by simp [hxa]⟩
  · simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    have hne : x ≠ a := by
      intro hxa; subst hxa
      simp at hmem
    simp only [hne, false_and, ↓reduceIte] at hto
    exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · refine ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, hs0, hanyc, ?_, hexp⟩)))⟩
    rcases hres with hunsp | hca
    · exact Or.inl hunsp
    · right
      by_cases hxa : s0.ip.src = a
      · simp [_root_.Link.Calls.NdState.setEntry, hxa] at hca
      · simpa [_root_.Link.Calls.NdState.setEntry, hxa] using hca
  · exact ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩

private theorem late_after_refresh_since {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : Ip6} {owed : List (Ip6 × Action)} {m : Bool}
    (kept : ∀ x act, x ≠ a → (x, act) ∈ n.owedNs → (x, act) ∈ owed)
    (old : ∀ u ∈ owed, u ∈ n.owedNs)
    (h : Late c ({ n with
        owedNs := owed
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t := by
  rcases h with ⟨enabled, dad | ⟨x, entry, cached, due⟩ | ⟨x, act, member, due⟩ | anycast | router⟩
  · exact ⟨enabled, .inl dad⟩
  · by_cases same : x = a
    · subst x
      rcases due with ⟨_, late⟩ | ⟨_, _, _, late⟩ <;> simp at late <;> omega
    · simp only [same, ↓reduceIte] at due
      refine ⟨enabled, .inr (.inl ⟨x, entry, cached, ?_⟩)⟩
      exact due.imp id fun ⟨reach, multi, uni, late⟩ =>
        ⟨reach, fun member => multi (kept _ _ same member), fun member => uni (kept _ _ same member), late⟩
  · by_cases same : x = a
    · subst x; simp at due; omega
    · simp only [same, ↓reduceIte] at due
      exact ⟨enabled, .inr (.inr (.inl ⟨x, act, old _ member, due⟩))⟩
  · exact ⟨enabled, .inr (.inr (.inr (.inl anycast)))⟩
  · exact ⟨enabled, .inr (.inr (.inr (.inr router)))⟩

theorem overdue_after_nsUnsendable {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action} {m : Bool}
    (h : Late c ({ n with
        owedNs := n.owedNs.erase (a, act)
        sent := fun x => if x = a then n.sent x + 1 else n.sent x
        since := fun x => if x = a then t else n.since x
        missedDeadline := m } : _root_.Link.Calls.NdState) t) :
    Late c n t :=
  late_after_refresh_since (m := m)
    (fun _ _ other member => (List.mem_erase_of_ne fun same => other (congrArg Prod.fst same)).mpr member)
    (fun _ => List.mem_of_mem_erase) h

/-- The 4th (anycast NA) disjunct of `Overdue`, which is independent of `vars`,
`routers`, `dest`, `ras`, `retransChangedAt`, and `owedUp`. -/
def OverdueAnycastNa (n : _root_.Link.Calls.NdState) (t : Nat) : Prop :=
  n.ipv6Disabled = false ∧
  ∃ s0 ∈ n.owedNa, (n.own.any fun o => o.address == s0.target && o.anycast) = true ∧
    (_root_.Link.Nd.isUnspecified s0.ip.src = true ∨
      (n.cache s0.ip.src).any (·.reach != .incomplete) = true) ∧
    s0.received + _root_.Link.Nd.Host.maxAnycastDelayTime < t ∧
    ¬ n.Moved t (s0.received + _root_.Link.Nd.Host.maxAnycastDelayTime) (fun _ => True)

theorem overdue_of_anycastNa {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState} {t : Nat}
    (h : OverdueAnycastNa n t) : Late c n t :=
  ⟨h.1, Or.inr (Or.inr (Or.inr (Or.inl h.2)))⟩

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

theorem overdue_after_raLearn_or_na {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {t : Nat} {src : _root_.Link.Nd.Ip6} {slla : Option _root_.Link.Eth.Mac}
    (h : Late c (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false) t) :
    Late c q.nd t ∨
    OverdueAnycastNa (q.nd.setObservedEntry t src (_root_.Link.Nd.Host.raLearn slla (q.nd.cache src)) false) t := by
  let e' := _root_.Link.Nd.Host.raLearn slla (q.nd.cache src)
  have he'_reach : ∀ ex, e' = some ex →
      ex.reach = .stale ∨ (∃ ex0, q.nd.cache src = some ex0 ∧ ex0.reach = ex.reach) := by
    intro ex hex
    simp only [e', _root_.Link.Nd.Host.raLearn] at hex
    cases hc : q.nd.cache src with
    | none =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex
      | some m => simp at hex; subst hex; exact Or.inl rfl
    | some en =>
      rw [hc] at hex
      cases slla with
      | none => simp at hex; subst hex; exact Or.inr ⟨en, rfl, rfl⟩
      | some m =>
        simp only at hex
        split at hex
        · cases hex; exact Or.inr ⟨en, rfl, rfl⟩
        · cases hex; exact Or.inl rfl
  rcases h with ⟨hen, h1 | ⟨x, ex, hcx, hbody⟩ | ⟨x, act, hmem, hto⟩ | hna⟩
  · exact Or.inl ⟨hen, Or.inl h1⟩
  · left
    by_cases hxs : x = src
    · subst hxs
      simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, ↓reduceIte, Bool.or_false, true_and] at hcx hbody
      rcases he'_reach ex hcx with hst | ⟨ex0, hcx0, hreq⟩
      · rcases hbody with ⟨hd, _⟩ | ⟨hinc | hpr, _⟩
        · rw [hst] at hd; cases hd
        · rw [hst] at hinc; cases hinc
        · rw [hst] at hpr; cases hpr
      · have hnotmoved : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = false := by
          have hcx'' : _root_.Link.Nd.Host.raLearn slla (some ex0) = some ex := hcx0 ▸ hcx
          simp [hcx0, hcx'', hreq]
        simp only [hnotmoved] at hbody
        refine ⟨hen, Or.inr (Or.inl ⟨x, ex0, hcx0, ?_⟩)⟩
        rcases hbody with ⟨hd, hto⟩ | ⟨hreach, hnm, hnu, hto⟩
        · exact Or.inl ⟨hreq.trans hd, hto⟩
        · right
          have hcompat := owedNs_reach_compat inv hcx0
          refine ⟨by rw [hreq]; exact hreach, ?_, ?_, hto⟩
          · intro hm
            have hinc0 := hcompat.1 hm
            apply hnm; rw [List.mem_filter]; refine ⟨hm, ?_⟩
            simp [hcx, ← hreq, hinc0]
          · intro hu
            have hpr0 := hcompat.2 hu
            apply hnu; rw [List.mem_filter]; refine ⟨hu, ?_⟩
            simp [hcx, ← hreq, hpr0]
    · simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hxs, ↓reduceIte, false_and] at hcx hbody
      refine ⟨hen, Or.inr (Or.inl ⟨x, ex, hcx, ?_⟩)⟩
      rcases hbody with hdel | ⟨hreach, hnm, hnu, hto⟩
      · exact Or.inl hdel
      · right
        refine ⟨hreach, ?_, ?_, hto⟩
        · intro hm; apply hnm; rw [List.mem_filter]; exact ⟨hm, by simp [hxs]⟩
        · intro hu; apply hnu; rw [List.mem_filter]; exact ⟨hu, by simp [hxs]⟩
  · left
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, List.mem_filter] at hmem hto
    by_cases hxs : x = src
    · subst hxs
      by_cases hmv : decide ((q.nd.cache x).map (·.reach) ≠ (_root_.Link.Nd.Host.raLearn slla (q.nd.cache x)).map (·.reach)) = true
      · simp only [hmv, Bool.true_or, true_and, ↓reduceIte] at hto
        omega
      · simp only [Bool.not_eq_true] at hmv
        simp only [hmv, Bool.false_or] at hto
        exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
    · simp only [hxs, false_and, ↓reduceIte] at hto
      exact ⟨hen, Or.inr (Or.inr (Or.inl ⟨x, act, hmem.1, hto⟩))⟩
  · rcases hna with hna | hro
    · exact Or.inr ⟨hen, hna⟩
    · exact Or.inl ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr hro)))⟩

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

/-- Commute an `.evict` step at `v ≠ src` before `setObservedEntry t src after false`
so that eviction's upward notice precedes an RA's parameter notice in `owedUp`. -/
theorem commute_evict_before_setObserved {c : _root_.Link.Calls.Config}
    {q q_mid : _root_.Link.Calls.State} {t : Nat} {cl : _root_.Link.Calls.EvictClaim}
    {src v : _root_.Link.Nd.Ip6} {after : Option _root_.Link.Nd.Host.Entry}
    {m0 : Bool} (hclk : q.arp.clock = t) (hm0 : _root_.Link.Calls.missedAt c q.nd t m0)
    (hne : v ≠ src)
    (hstep : _root_.Link.Calls.Step c
      { q with nd := ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) }
      (.evict t cl v) q_mid) :
    ∃ q_ev : _root_.Link.Calls.State,
      _root_.Link.Calls.Step c q (.evict t cl v) q_ev ∧
      q_ev.arp = q.arp ∧ q_ev.addrs4 = q.addrs4 ∧ q_ev.dups = q.dups ∧ q_ev.failed4 = q.failed4 ∧
      q_ev.nd.own = q.nd.own ∧ q_ev.nd.routers = q.nd.routers ∧ q_ev.nd.dest = q.nd.dest ∧
      q_ev.nd.vars = q.nd.vars ∧ q_ev.nd.owedNa = q.nd.owedNa ∧ q_ev.nd.ras = q.nd.ras ∧
      q_ev.nd.retransChangedAt = q.nd.retransChangedAt ∧ q_ev.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
      q_ev.nd.cache src = q.nd.cache src ∧ q_ev.nd.owedUp = q_mid.nd.owedUp ∧
      q_ev.nd.missedDeadline = m0 ∧ q_ev.nd.routerNext = q.nd.routerNext ∧
      q_ev.nd.routerPlaces = q.nd.routerPlaces ∧
      (∀ (vars' : _root_.Link.Nd.Host.Variables) (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
        (dest' : _root_.Link.Nd.Host.DestinationCache) (ras' : List Nat) (rca' : Nat)
        (owedUp' : List _root_.Link.Calls.Up) (m_nd : Bool),
        ({ q_ev with nd := { q_ev.nd.setObservedEntry t src after false with
            vars := vars', routers := routers', routerPlaces := places', dest := dest',
            ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } :
          _root_.Link.Calls.State) =
        { q_mid with nd := { q_mid.nd with
            vars := vars', routers := routers', routerPlaces := places', dest := dest',
            ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } }) := by
  replace hstep := LinkStep.evict_iff.mp hstep
  obtain ⟨m_ev, hstep⟩ := hstep
  have hqat : q.at t = q := state_at_eq hclk
  have hqapp_at : ({ q with nd := ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) } : _root_.Link.Calls.State).at t =
      { q with nd := ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) } := state_at_eq hclk
  have hne_s : src ≠ v := hne.symm
  have hcache_v : ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).cache v = q.nd.cache v := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne]
  have hfu_v : ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).failedUntil v = q.nd.failedUntil v := by
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hne]
  have hns_v : ∀ act, (v, act) ∉ ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).owedNs →
      (v, act) ∉ q.nd.owedNs := by
    intro act hnm hm
    apply hnm
    simp [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, List.mem_filter, hm, hne]
  -- Helper proving the two `setEntry` operations commute up to overwritten RA fields.
  have hcomm_setEntry : ∀ (up_ev : List _root_.Link.Calls.Up)
      (vars' : _root_.Link.Nd.Host.Variables) (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
      (dest' : _root_.Link.Nd.Host.DestinationCache) (ras' : List Nat) (rca' : Nat)
      (owedUp' : List _root_.Link.Calls.Up) (m_nd : Bool),
      ({ q with nd := { ({ q.nd.setEntry t v none false with owedUp := up_ev, missedDeadline := m0 }.setObservedEntry t src after false) with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } :
        _root_.Link.Calls.State) =
      { q with nd := { (({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).setEntry t v none false) with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } := by
    intro up_ev vars' routers' places' dest' ras' rca' owedUp' m_nd
    congr 1
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    congr 1
    · funext x
      by_cases hx1 : x = src <;> by_cases hx2 : x = v <;> simp [hx1, hx2, hne, hne_s]
    · funext x
      by_cases hx1 : x = src
      · subst hx1; simp [hne_s, hne]
      · by_cases hx2 : x = v
        · subst hx2; simp [hne, hne_s]
        · simp [hx1, hx2]
    · funext x
      by_cases hx1 : x = src
      · subst hx1; simp [hne_s, hne]
      · by_cases hx2 : x = v
        · subst hx2; simp [hne, hne_s]
        · simp [hx1, hx2]
    · simp [hne_s]
    · rw [List.filter_filter, List.filter_filter]
      exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have hcomm_fu : ∀ (vars' : _root_.Link.Nd.Host.Variables) (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
      (dest' : _root_.Link.Nd.Host.DestinationCache) (ras' : List Nat) (rca' : Nat)
      (owedUp' : List _root_.Link.Calls.Up) (m_nd : Bool),
      ({ q with nd := { ({ q.nd with failedUntil := fun x => if x = v then none else q.nd.failedUntil x, missedDeadline := m0 }.setObservedEntry t src after false) with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } :
        _root_.Link.Calls.State) =
      { q with nd := { ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false) with
          failedUntil := fun x => if x = v then none else ({ q.nd with missedDeadline := m0 }.setObservedEntry t src after false).failedUntil x
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', missedDeadline := m_nd } } := by
    intro vars' routers' places' dest' ras' rca' owedUp' m_nd
    congr 1
    simp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    congr 1
    funext x
    by_cases hx1 : x = src <;> by_cases hx2 : x = v <;> simp [hx1, hx2, hne, hne_s]
  have claimAllowed : cl.Allowed q.nd v := by
    have allowed := hstep.claim_allowed
    cases cl with
    | peer _ | router _ => exact allowed
    | send _ =>
      exact ⟨allowed.1, allowed.2.1,
        allowed.2.2.imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)⟩
  have hb := hstep.body
  cases cl with
  | peer =>
    rcases hb with ⟨en, hc, hst, hnm, hnu, hqmid⟩ | ⟨hc, hfu, hqmid⟩
    · rw [hcache_v] at hc
      rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inl ⟨en, hc, hst, hns_v _ hnm, hns_v _ hnu, by rw [hqat]⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry q.nd.owedUp vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hfu_v] at hfu; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd with
            failedUntil := fun x => if x = v then none else q.nd.failedUntil x
            missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr ⟨hc, hfu, by rw [hqat]⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_fu vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
  | send =>
    rcases hb with ⟨en, hc, hst, hnm, hnu, hqmid⟩ | ⟨en, hc, hinc, hroom, hqmid⟩ | ⟨hc, hfu, hqmid⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inl ⟨en, hc, hst, hns_v _ hnm, hns_v _ hnu, by rw [hqat]⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry q.nd.owedUp vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with
            owedUp := q.nd.owedUp ++ [.unreachable v.toList], missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr (Or.inl ⟨en, hc, hinc, hroom, by rw [hqat]; rfl⟩)⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry (q.nd.owedUp ++ [.unreachable v.toList]) vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hfu_v] at hfu; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd with
            failedUntil := fun x => if x = v then none else q.nd.failedUntil x
            missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr (Or.inr ⟨hc, hfu, by rw [hqat]⟩)⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_fu vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
  | router =>
    rcases hb with ⟨en, hc, hinc, hroom, hqmid⟩ | ⟨en, hc, hne_inc, hqmid⟩ | ⟨hc, hfu, hqmid⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with
            owedUp := q.nd.owedUp ++ [.unreachable v.toList], missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inl ⟨en, hc, hinc, hroom, by rw [hqat]; rfl⟩⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry (q.nd.owedUp ++ [.unreachable v.toList]) vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd.setEntry t v none false with missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr (Or.inl ⟨en, hc, hne_inc, by rw [hqat]⟩)⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        by simp [q_ev, _root_.Link.Calls.NdState.setEntry, hne_s],
        by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_setEntry q.nd.owedUp vars' routers' places' dest' ras' rca' owedUp' m_nd⟩
    · rw [hcache_v] at hc; rw [hfu_v] at hfu; rw [hqapp_at] at hqmid
      let q_ev : _root_.Link.Calls.State :=
        { q with nd := { q.nd with
            failedUntil := fun x => if x = v then none else q.nd.failedUntil x
            missedDeadline := m0 } }
      refine ⟨q_ev, LinkStep.evict_iff.mpr ⟨m0, ⟨by rw [hclk], hstep.enabled, hstep.not_router, claimAllowed, hm0,
        Or.inr (Or.inr ⟨hc, hfu, by rw [hqat]⟩)⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, by rw [hqmid]; rfl, rfl, rfl, rfl, fun vars' routers' places' dest' ras' rca' owedUp' m_nd => by
          rw [hqmid]; exact hcomm_fu vars' routers' places' dest' ras' rca' owedUp' m_nd⟩

/-- Lift a run of `nsUnsendable` / `retargetNa` steps at time `t` across RA field
updates (`vars`, `routers`, `dest`, `ras`, `retransChangedAt`, `owedUp`,
`missedDeadline`), preserving `q₂.nd.missedDeadline = true → m2 = true` whenever
every `Overdue` condition in `q₁` is already accounted for by `q₁.nd.missedDeadline`
or `OverdueAnycastNa q₁.nd t`. -/
theorem lift_runs_ra_fields {c : _root_.Link.Calls.Config} {t : Nat}
    {q₁ q₂ : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (vars' : _root_.Link.Nd.Host.Variables)
    (routers' : _root_.Link.Nd.Ip6 → Option Nat) (places' : List (Option _root_.Link.Nd.Ip6))
    (dest' : _root_.Link.Nd.Host.DestinationCache)
    (ras' : List Nat) (rca' : Nat) (owedUp' : List _root_.Link.Calls.Up)
    (routerTold' : Option _root_.Link.Nd.Ip6)
    (m0 : Bool) (hm0 : q₁.nd.missedDeadline = true → m0 = true)
    (hov1 : Late c q₁.nd t → q₁.nd.missedDeadline = true ∨ OverdueAnycastNa q₁.nd t)
    (hrun : Machines.Rfc.Runs (fun x => x = q₁) (_root_.Link.Calls.Step c) es q₂)
    (hkind : ∀ e ∈ es, (∃ a act, e = .nsUnsendable t a act) ∨
      (∃ sol mac, e = .retargetNa sol mac)) :
    ∃ m2 : Bool, (q₂.nd.missedDeadline = true → m2 = true) ∧
      (Late c q₂.nd t → q₂.nd.missedDeadline = true ∨ OverdueAnycastNa q₂.nd t) ∧
      Machines.Rfc.Runs
        (fun x => x = { q₁ with nd := { q₁.nd with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m0 } })
        (_root_.Link.Calls.Step c) es
        { q₂ with nd := { q₂.nd with
          vars := vars', routers := routers', routerPlaces := places', dest := dest',
          ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m2 } } := by
  induction hrun with
  | nil h => subst h; exact ⟨m0, hm0, hov1, .nil rfl⟩
  | snoc hpre hstep ih =>
    have hk_pre := fun e he => hkind e (List.mem_append_left _ he)
    have hk_e := hkind _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨m1, hm1, hovm, hrun1⟩ := ih hk_pre
    rcases hk_e with ⟨a, act, rfl⟩ | ⟨sol, mac, rfl⟩
    · replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨m, hstep⟩ := hstep; have hclk := hstep.clock_le; have hen := hstep.ipv6_on; have hmem := hstep.owed; have awaits := hstep.awaits; have hmiss := hstep.missed; have hq' := hstep.next
      rename_i qm qn
      let qm_ra : _root_.Link.Calls.State := { qm with nd := { qm.nd with
        vars := vars', routers := routers', routerPlaces := places', dest := dest',
        ras := ras', retransChangedAt := rca', owedUp := owedUp', routerTold := routerTold', missedDeadline := m1 } }
      obtain ⟨m2, hm2⟩ := _root_.Link.Calls.exists_missedAt c qm_ra.nd t
      refine ⟨m2, ?_, ?_, .snoc hrun1 (LinkStep.nsUnsendable_iff.mpr ⟨m2, { clock_le := hclk, ipv6_on := hen, owed := hmem, awaits := awaits, missed := hm2, next := ?_ }⟩)⟩
      · intro hqn
        subst hq'
        have hm_t : m = true := hqn
        rcases hmiss.mp hm_t with hmd | hov
        · exact hm2.mpr (Or.inl (hm1 hmd))
        · rcases hovm (Late.of_overdue hov) with hmd | hna
          · exact hm2.mpr (Or.inl (hm1 hmd))
          · exact hm2.mpr (.inr ⟨hna.1, .inr (.inr (.inr (.inl hna.2)))⟩)
      · intro hovn
        subst hq'
        have prior := late_after_refresh_since (fun _ _ _ member => member) (fun _ member => member) hovn
        exact (hovm prior).imp (fun hmd => hmiss.mpr (.inl hmd)) id
      · subst hq'; rfl
    · replace hstep := LinkStep.retargetNa_iff.mp hstep; obtain ⟨pre, post, hstep⟩ := hstep
      rename_i qm qn
      have hq' := hstep.next; subst hq'
      refine ⟨m1, hm1, ?_, .snoc hrun1 (LinkStep.retargetNa_iff.mpr ⟨pre, post,
        { known_only := hstep.known_only, ipv6_on := hstep.ipv6_on, owed_split := hstep.owed_split,
          specified := hstep.specified, resolved := hstep.resolved, next := rfl }⟩)⟩
      intro hovn
      rcases hovm (overdue_after_retargetNa hstep.owed_split hovn) with hmd | hna
      · exact Or.inl hmd
      · right
        obtain ⟨hen, s1, hs1, ha, hr, hlt, hmv⟩ := hna
        refine ⟨hen, ?_⟩
        rw [hstep.owed_split] at hs1
        rcases List.mem_append.mp hs1 with hpre | hcons
        · exact ⟨s1, List.mem_append_left _ hpre, ha, hr, hlt, hmv⟩
        · rcases List.mem_cons.mp hcons with rfl | hpost
          · exact ⟨{ s1 with replyMac := some mac }, List.mem_append_right _ List.mem_cons_self, ha, hr, hlt, hmv⟩
          · exact ⟨s1, List.mem_append_right _ (List.mem_cons_of_mem _ hpost), ha, hr, hlt, hmv⟩

end LinkLayerNdRecv
