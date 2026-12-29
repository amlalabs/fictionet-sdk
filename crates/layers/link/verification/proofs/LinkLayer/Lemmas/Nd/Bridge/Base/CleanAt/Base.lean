import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Record.Clause.Calls
import Library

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
7. `arrive_dispatch_top_spec`: `lm.takes.arrive` with `CleanAt` and `Owes` on full queues.

This file: `result_bind_eq_ok`, `CleanAt`, `cleanAt_of_not_overdue`, `missedAt_false`, `overdue_with_missed_iff`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
open LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

local instance : DecidableEq nd.Solicit := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

local instance : DecidableEq nd.Routers := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

local instance : DecidableEq nd.Queued := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

local instance : DecidableEq nd.Reach := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- Invert a `Result` bind equal to `ok y`. -/
theorem result_bind_eq_ok {α β : Type} {r : Result α} {f : α → Result β} {y : β}
    (h : (r >>= f) = ok y) : ∃ x, r = ok x ∧ f x = ok y :=
  Library.bind_ok_inv h

/-! ## Section 1: `CleanAt` and universal `Overdue`-preservation for non-`.nd` steps -/

/-- Clean non-overdue state at time `t` (defeq to `LinkLayerTop.CleanAt`). -/
def CleanAt (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State)
    (t : Nat) : Prop :=
  q.nd.missedDeadline = false ∧
  ¬ Late c q.nd t ∧
  ∃ live, q.nd.owedNa.Perm live ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live

theorem cleanAt_of_not_overdue {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd s.now.val) :
    CleanAt c s q s.now.val :=
  ⟨hnm, hnod, clean_owedNa_of_not_overdue inv hnm fun over => hnod (.of_overdue over)⟩

/-- Helper: `missedAt` yields `m = false` when `missedDeadline = false` and `¬ Overdue c t`. -/
theorem missedAt_false {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {m : Bool} (hm : _root_.Link.Calls.missedAt c n t m)
    (hnm : n.missedDeadline = false) (hnod : ¬ Late c n t) : m = false := by
  cases hm_b : m with
  | false => rfl
  | true =>
    rcases hm.mp hm_b with h1 | h2
    · rw [hnm] at h1; cases h1
    · exact absurd (.of_overdue h2) hnod

/-- Helper: `Overdue` is unchanged when only `missedDeadline` is updated to `false`. -/
theorem overdue_with_missed_iff (c : _root_.Link.Calls.Config)
    (n : _root_.Link.Calls.NdState) (m : Bool) (t : Nat) :
    Late c ({ n with missedDeadline := m } : _root_.Link.Calls.NdState) t ↔ Late c n t :=
  Iff.rfl

/-- Where selection in turn starts, what is owed to IP and the router IP was
told of are not read by `Overdue`. -/
theorem overdue_with_nud_iff (c : _root_.Link.Calls.Config)
    (n : _root_.Link.Calls.NdState) (k : Nat) (o : List _root_.Link.Calls.Up)
    (r : Option _root_.Link.Nd.Ip6) (m : Bool) (t : Nat) :
    Late c ({ n with routerNext := k, owedUp := o, routerTold := r, missedDeadline := m } :
      _root_.Link.Calls.NdState) t ↔ Late c n t :=
  Iff.rfl

/-- Helper: `Overdue` is unchanged when only `failedUntil` is updated. -/
theorem overdue_with_failedUntil_iff (c : _root_.Link.Calls.Config)
    (n : _root_.Link.Calls.NdState) (f : _root_.Link.Nd.Ip6 → Option Nat) (t : Nat) :
    Late c ({ n with failedUntil := f } : _root_.Link.Calls.NdState) t ↔ Late c n t :=
  Iff.rfl

/-- Helper: `Overdue` is unchanged when only `owedUp` is updated. -/
theorem overdue_with_owedUp_iff (c : _root_.Link.Calls.Config)
    (n : _root_.Link.Calls.NdState) (up : List _root_.Link.Calls.Up) (t : Nat) :
    Late c ({ n with owedUp := up } : _root_.Link.Calls.NdState) t ↔ Late c n t :=
  Iff.rfl

/-- Helper: `age` preserves `anycast` and never creates a new `tentative` entry or new address. -/
theorem age_mem_props {now : Nat} {o o' : _root_.Link.Nd.Host.OwnAddress}
    (h : (_root_.Link.Nd.Host.age now o).1 = some o') :
    o'.address = o.address ∧ o'.anycast = o.anycast ∧
    (∀ d, o'.status = .tentative d → o.status = .tentative d) := by
  unfold _root_.Link.Nd.Host.age at h
  cases hst : _root_.Link.Nd.Host.addressState now o.validUntil o.preferredUntil <;>
    cases hs : o.status with
    | tentative d0 =>
      simp [hst, hs] at h
      try (subst h; exact ⟨rfl, rfl, fun d he => by simp_all⟩)
    | assigned dep =>
      cases dep <;> simp [hst, hs] at h <;> try (subst h; exact ⟨rfl, rfl, fun d he => by simp_all⟩)

/-- Every pending NS solicitation in `n.owedNs` matches the current reachability state
(`.multicastNs` ↔ `.incomplete`, `.unicastNs` ↔ `.probe`), and `n.own` has unique addresses. -/
def OwedNsMatched (n : _root_.Link.Calls.NdState) : Prop :=
  (∀ a act, (a, act) ∈ n.owedNs →
    (act = .multicastNs ∧ (n.cache a).any (·.reach == .incomplete) = true) ∨
    (act = .unicastNs ∧ (n.cache a).any (·.reach == .probe) = true)) ∧
  n.own.Pairwise (fun x y => x.address ≠ y.address)

/-- What is owed still matches once an entry goes with its own. -/
theorem OwedNsMatched.forgotten {n : _root_.Link.Calls.NdState} (matched : OwedNsMatched n) (t : Nat)
    (a : _root_.Link.Nd.Ip6) : OwedNsMatched (n.setEntry t a none false) := by
  refine ⟨fun b act owed => ?_, matched.2⟩
  have owed : (b, act) ∈ n.owedNs ∧ b ≠ a := by simpa [_root_.Link.Calls.NdState.setEntry] using owed
  simpa [_root_.Link.Calls.NdState.setEntry, owed.2] using matched.1 b act owed.1

theorem owedNsMatched_of_stateInv {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : OwedNsMatched q.nd := by
  refine ⟨?_, ?_⟩
  · intro a act hmem
    have hm := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hm
    obtain ⟨nb, hnb, hfp⟩ := hm
    by_cases hnz : nb.address = 0#u128
    · simp [hnz] at hfp
    · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfp
      obtain ⟨act', hact', ha_eq, rfl⟩ := hfp
      have hwn_nz : nb.want_ns ≠ .Nothing := by
        cases hw : nb.want_ns <;> simp [hw, readSolicit] at hact' ⊢
      have hcf_all := inv.cache_fields nb hnb hnz
      have hcf_u := hcf_all.unicast_resolved
      have hcf_m := hcf_all.multicast_incomplete
      have hcf_nz := hcf_all.want_ns_sent hwn_nz
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hnb
      have hidx8 : idx < s.nd.cache.val.length := hidx
      have hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) = some nb := by
        have hex : ∃ x ∈ s.nd.cache.val, (x.address != 0#u128 && decide (ip6Of x.address = a)) = true :=
          ⟨nb, hnb, by simp [hnz, ha_eq]⟩
        cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
        | none =>
          obtain ⟨x, hx, hpx⟩ := hex
          exact absurd hpx (by simpa using List.find?_eq_none.mp hf x hx)
        | some nb' =>
          have hmem' := List.mem_of_find?_eq_some hf
          have hp' := List.find?_some hf
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp'
          obtain ⟨j, hj, hget'⟩ := List.getElem_of_mem hmem'
          have hj8 : j < s.nd.cache.val.length := hj
          have haddr_eq : nb'.address = nb.address := ip6Of_inj (hp'.2.trans ha_eq.symm)
          have hji : j = idx := by
            by_contra hne
            exact inv.cache_nodup j idx hj8 hidx8 hne nb' nb
              (by rw [List.getElem?_eq_getElem hj, hget'])
              (by rw [List.getElem?_eq_getElem hidx, hget]) hp'.1 hnz haddr_eq
          subst hji; rw [← hget', hget]
      have hca : q.nd.cache a = some (readEntry nb.entry) := by
        rw [inv.cache_eq, hfind]; simp [LinkLayerNdCore.live_of_want inv hnb hnz hwn_nz]
      cases hw : nb.want_ns with
      | Nothing => exact absurd hw hwn_nz
      | Multicast =>
        simp only [hw, readSolicit, Option.some.injEq] at hact'; subst hact'
        left; refine ⟨rfl, ?_⟩
        rw [hca]; simp [readEntry, readReach, hcf_m hw]
      | Unicast =>
        simp only [hw, readSolicit, Option.some.injEq] at hact'; subst hact'
        right; refine ⟨rfl, ?_⟩
        have hprb : nb.entry.reach = .Probe := hcf_nz.2.elim (fun h => absurd h (hcf_u hw)) id
        rw [hca]; simp [readEntry, readReach, hprb]
  · rw [inv.own_eq]
    have hpw_take : (s.nd.own.val.take s.nd.own_len.val).Pairwise (fun x y => x.address ≠ y.address) :=
      List.pairwise_map.mp inv.own_nodup
    have hfm_pw : ∀ (f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress)
        (hf : ∀ x y a b, f x = some a → f y = some b → x.address ≠ y.address → a.address ≠ b.address)
        (xs : List nd.Own), xs.Pairwise (fun x y => x.address ≠ y.address) →
        (xs.filterMap f).Pairwise (fun x y => x.address ≠ y.address) := by
      intro f hf xs hpw
      induction hpw with
      | nil => exact .nil
      | @cons x rest hrel _ ih =>
        rw [List.filterMap_cons]
        cases hfx : f x with
        | none => exact ih
        | some a =>
          refine .cons (fun b hb => ?_) ih
          obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp hb
          exact hf x z a b hfx hfz (hrel z hz)
    refine hfm_pw _ (fun x y a b hfx hfy hne => ?_) _ hpw_take
    cases hx : x.state with
    | Duplicate => rw [hx] at hfx; cases hfx
    | Tentative | Assigned =>
      rw [hx] at hfx; simp only [Option.some.injEq] at hfx; subst hfx
      cases hy : y.state with
      | Duplicate => rw [hy] at hfy; cases hfy
      | Tentative | Assigned =>
        rw [hy] at hfy; simp only [Option.some.injEq] at hfy; subst hfy
        exact fun h => hne (ip6Of_inj h)

/-- Helper: `setEntry` + `act` for `nudStep` at `t` on `reachableTimeout`, `delayTimeout`,
`retransTimeout`, `send`, or `upperConfirm` preserves `¬ Overdue c t` and `OwedNsMatched`. -/
theorem nudStep_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {n : _root_.Link.Calls.NdState} {t : Nat} {a : _root_.Link.Nd.Ip6}
    {ev : _root_.Link.Nd.Host.Event} (hnod : ¬ Late c n t) (hmatch : OwedNsMatched n)
    (hev : ev = .reachableTimeout ∨ ev = .delayTimeout ∨ (∃ k, ev = .retransTimeout k) ∨
      (∃ r, ev = .send r) ∨ ev = .upperConfirm)
    (hconf : Bool)
    (hconf_ok : hconf = true → ev = .upperConfirm)
    (hsince_retrans : Bool)
    (hsince_ok : hsince_retrans = true ↔ ∃ k, ev = .retransTimeout k) :
    let r := _root_.Link.Nd.Host.nudStep (n.cache a) ev
    let n1 := (n.setEntry t a r.1 hconf).act a r.2
    let n2 := if hsince_retrans then { n1 with since := fun x => if x = a then t else n1.since x } else n1
    ¬ Late c n2 t ∧ OwedNsMatched n2 := by
  intro r n1 n2
  have hcache_other : ∀ b, b ≠ a → n2.cache b = n.cache b := fun b hba => by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> simp [hba]
  have hcache_a : n2.cache a = r.1 := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> simp
  have hr_acts_match : ∀ act ∈ r.2,
      (act = .multicastNs → r.1.any (·.reach == .incomplete) = true) ∧
      (act = .unicastNs → r.1.any (·.reach == .probe) = true) := by
    intro act hact
    cases hc : n.cache a with
    | none =>
      rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl <;>
        simp [r, hc, _root_.Link.Nd.Host.nudStep] at hact
      · subst hact; simp [r, hc, _root_.Link.Nd.Host.nudStep]
    | some en0 =>
      cases en0 with | mk rc lk rt =>
      rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt', rfl⟩ | rfl
      · cases rc <;> simp [r, hc, _root_.Link.Nd.Host.nudStep] at hact
      · cases rc <;> simp [r, hc, _root_.Link.Nd.Host.nudStep] at hact
        · subst hact; simp [r, hc, _root_.Link.Nd.Host.nudStep]
      · cases rc <;> simp [r, hc, _root_.Link.Nd.Host.nudStep] at hact
        · split_ifs at hact with hlt
          · simp at hact; subst hact; simp [r, hc, _root_.Link.Nd.Host.nudStep, hlt]
          · simp at hact; subst hact; simp
        · split_ifs at hact with hlt
          · simp at hact; subst hact; simp [r, hc, _root_.Link.Nd.Host.nudStep, hlt]
          · simp at hact
      · cases rc <;> simp [r, hc, _root_.Link.Nd.Host.nudStep] at hact
      · cases rc <;> simp [r, hc, _root_.Link.Nd.Host.nudStep] at hact
  have hown2 : n2.own = n.own := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hmatch2 : OwedNsMatched n2 := by
    refine ⟨?_, by rw [hown2]; exact hmatch.2⟩
    intro b act hmem
    have hmem1 : (b, act) ∈ n1.owedNs := by dsimp only [n2] at hmem; split_ifs at hmem <;> exact hmem
    dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hmem1
    rw [List.mem_append] at hmem1
    rcases hmem1 with hflt | hmap
    · rw [List.mem_filter] at hflt
      obtain ⟨hmem0, hp⟩ := hflt
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
        rw [hcache_a]
        exact hp
      · rw [hcache_other b hba]; exact hmatch.1 b act hmem0
    · rw [List.mem_map] at hmap
      obtain ⟨act0, hact0, hp⟩ := hmap
      have hba : a = b := (Prod.mk.inj hp).1
      have hae : act0 = act := (Prod.mk.inj hp).2
      subst hba; subst hae
      rw [List.mem_filter] at hact0
      have hmo := hr_acts_match act0 hact0.1
      simp only [Bool.or_eq_true, beq_iff_eq] at hact0
      rw [hcache_a]
      rcases hact0.2 with rfl | rfl
      · exact Or.inl ⟨rfl, hmo.1 rfl⟩
      · exact Or.inr ⟨rfl, hmo.2 rfl⟩
  refine ⟨?_, hmatch2⟩
  intro hov
  obtain ⟨hen, hcases⟩ := hov
  have hen0 : n.ipv6Disabled = false := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hen
    split_ifs at hen <;> exact hen
  have htest2 : n2.test = n.test := by
    funext x; simp [_root_.Link.Calls.NdState.test, hown2]
  have hstarted2 : n2.started = n.started := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hdad2 : n2.dadTimes = n.dadTimes := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hvars2 : n2.vars = n.vars := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hrca2 : n2.retransChangedAt = n.retransChangedAt := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hdr2 : n2.dadRetryAt = n.dadRetryAt := by
    funext x
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      _root_.Link.Calls.NdState.dadRetryAt]
    split_ifs <;> rfl
  have hdef2 : n2.deferrals = n.deferrals := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hmv2 : ∀ t' d' (src : Bool → Prop), n.Moved t' d' src = n2.Moved t' d' src :=
    fun t' d' src => (moved_congr hdef2 t' d' src).symm
  have hrouters_sub : ∀ b d, n2.routers b = some d → n.routers b = some d := fun b d h => by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at h
    split_ifs at h <;> (try dsimp only at h) <;> first | exact h | (split at h <;> first | exact h | cases h)
  have hlast2 : n2.nsTimes = n.nsTimes := by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> rfl
  have hsince_other : ∀ b, b ≠ a → n2.since b = n.since b := fun b hba => by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> simp [hba]
  have howedNs_other : ∀ b act, b ≠ a → ((b, act) ∈ n2.owedNs ↔ (b, act) ∈ n.owedNs) := fun b act hba => by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    split_ifs <;> simp [hba, List.mem_append, List.mem_map, List.mem_filter, Ne.symm hba]
  have howedNa_sub : ∀ sol, sol ∈ n2.owedNa → sol ∈ n.owedNa := fun sol hsol => by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hsol
    split_ifs at hsol
    all_goals first | exact hsol | exact List.mem_of_mem_filter hsol
  have hnoninc_a : (n2.cache a).any (·.reach != .incomplete) = true →
      (n.cache a).any (·.reach != .incomplete) = true := by
    rw [hcache_a]; intro h; dsimp only [r] at h
    cases hc : n.cache a with
    | none =>
      rw [hc] at h
      rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl <;>
        simp [_root_.Link.Nd.Host.nudStep] at h
    | some en0 =>
      rw [hc] at h
      cases hr0 : en0.reach with
      | incomplete =>
        rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl
        · simp [_root_.Link.Nd.Host.nudStep, hr0] at h
        · simp [_root_.Link.Nd.Host.nudStep, hr0] at h
        · simp [_root_.Link.Nd.Host.nudStep, hr0] at h; split_ifs at h <;> simp [hr0] at h
        · simp [_root_.Link.Nd.Host.nudStep, hr0] at h
        · simp [_root_.Link.Nd.Host.nudStep, hr0] at h
      | reachable | stale | delay | probe => simp [hr0]
  have hsince_a_new :
      n2.since a = t ∨
      (n2.since a = n.since a ∧ n2.cache a = n.cache a ∧
        (∀ act, (a, act) ∈ n2.owedNs ↔ (a, act) ∈ n.owedNs)) := by
    by_cases hrt : hsince_retrans = true
    · left; dsimp only [n2]; simp [hrt]
    · have hrt_f : hsince_retrans = false := Bool.eq_false_iff.mpr hrt
      have hne_rt : ¬ ∃ k, ev = .retransTimeout k := fun h => hrt (hsince_ok.mpr h)
      have hn2_eq : n2 = n1 := by dsimp only [n2]; simp [hrt_f]
      rw [hn2_eq]
      by_cases hch : (n.cache a).map (·.reach) = r.1.map (·.reach)
      · have hno_sol : r.2.filter (fun x => x == .multicastNs || x == .unicastNs) = [] := by
          cases hc : n.cache a with
          | none =>
            rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl
            · simp [r, hc, _root_.Link.Nd.Host.nudStep]
            · simp [r, hc, _root_.Link.Nd.Host.nudStep]
            · exact absurd ⟨k, rfl⟩ hne_rt
            · simp [r, hc, _root_.Link.Nd.Host.nudStep] at hch
            · simp [r, hc, _root_.Link.Nd.Host.nudStep]
          | some en0 =>
            rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
            · exact absurd ⟨k, rfl⟩ hne_rt
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
        have hr_eq : r.1 = n.cache a := by
          cases hc : n.cache a with
          | none =>
            rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl
            · simp [r, hc, _root_.Link.Nd.Host.nudStep]
            · simp [r, hc, _root_.Link.Nd.Host.nudStep]
            · exact absurd ⟨k, rfl⟩ hne_rt
            · simp [r, hc, _root_.Link.Nd.Host.nudStep] at hch
            · simp [r, hc, _root_.Link.Nd.Host.nudStep]
          | some en0 =>
            rcases hev with rfl | rfl | ⟨k, rfl⟩ | ⟨rt, rfl⟩ | rfl
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
            · exact absurd ⟨k, rfl⟩ hne_rt
            · cases hr0 : en0.reach <;> simp [r, hc, hr0, _root_.Link.Nd.Host.nudStep] at hch ⊢
            · cases en0 with | mk rc lk rt => cases rc <;> simp [r, hc, _root_.Link.Nd.Host.nudStep] at hch ⊢
        by_cases hcf : hconf = true
        · left
          dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          simp [hcf]
        · right
          have hcf_f : hconf = false := Bool.eq_false_iff.mpr hcf
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            simp [hch, hcf_f]
          · dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            simp [hr_eq]
          · intro act
            dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            simp only [hno_sol, List.map_nil, List.append_nil, List.mem_filter, ↓reduceIte, hr_eq]
            refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
            rcases hmatch.1 a act h with ⟨rfl, hinc⟩ | ⟨rfl, hprb⟩
            · simp [hinc]
            · simp [hprb]
      · left
        dsimp only [n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        simp [hch]
  rcases hcases with ⟨b, d, htb, hcase⟩ | ⟨b, en, hcb, hcase⟩ | ⟨b, act, hmb, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | ⟨b, d, hrb, hlt⟩
  · apply hnod; refine ⟨hen0, Or.inl ⟨b, d, ?_, ?_⟩⟩
    · rw [← htest2]; exact htb
    · rwa [hmv2, ← hdad2, ← hstarted2, ← hdr2, ← hvars2, ← hrca2]
  · by_cases hba : b = a
    · subst hba
      rcases hsince_a_new with hs_t | ⟨hs_eq, hc_eq, hns_iff⟩
      · rw [hs_t] at hcase
        rcases hcase with ⟨_, hlt⟩ | ⟨_, _, _, hlt⟩ <;> omega
      · apply hnod
        refine ⟨hen0, Or.inr (Or.inl ⟨b, en, by rw [← hc_eq]; exact hcb, ?_⟩)⟩
        rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnM, hnU, hlt⟩
        · exact Or.inl ⟨hr, by rw [← hs_eq]; exact hlt⟩
        · exact Or.inr ⟨hr, fun h => hnM ((hns_iff _).mpr h), fun h => hnU ((hns_iff _).mpr h),
            by rw [← hs_eq, ← hvars2, ← hrca2]; exact hlt⟩
    · apply hnod
      refine ⟨hen0, Or.inr (Or.inl ⟨b, en, by rw [← hcache_other b hba]; exact hcb, ?_⟩)⟩
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnM, hnU, hlt⟩
      · exact Or.inl ⟨hr, by rw [← hsince_other b hba]; exact hlt⟩
      · exact Or.inr ⟨hr, fun h => hnM ((howedNs_other b _ hba).mpr h),
          fun h => hnU ((howedNs_other b _ hba).mpr h),
          by rw [← hsince_other b hba, ← hvars2, ← hrca2]; exact hlt⟩
  · by_cases hba : b = a
    · subst hba
      rcases hsince_a_new with hs_t | ⟨hs_eq, _, hns_iff⟩
      · rw [hs_t] at hlt; omega
      · apply hnod
        exact ⟨hen0, Or.inr (Or.inr (Or.inl ⟨b, act, (hns_iff act).mp hmb,
          by rw [hmv2, ← hlast2, ← hs_eq, ← hvars2, ← hrca2]; exact hlt⟩))⟩
    · apply hnod
      exact ⟨hen0, Or.inr (Or.inr (Or.inl ⟨b, act, (howedNs_other b act hba).mp hmb,
        by rw [hmv2, ← hlast2, ← hsince_other b hba, ← hvars2, ← hrca2]; exact hlt⟩))⟩
  · apply hnod
    refine ⟨hen0, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, howedNa_sub sol hsol, by rwa [← hown2], ?_,
      by rw [hmv2]; exact hlt⟩)))⟩
    rcases hready with hu | hcr
    · exact Or.inl hu
    · right
      by_cases hsa : sol.ip.src = a
      · rw [hsa] at hcr ⊢; exact hnoninc_a hcr
      · rwa [← hcache_other sol.ip.src hsa]
  · exact hnod ⟨hen0, Or.inr (Or.inr (Or.inr (Or.inr ⟨b, d, hrouters_sub b d hrb, hlt⟩)))⟩

end LinkLayerNdBridge
