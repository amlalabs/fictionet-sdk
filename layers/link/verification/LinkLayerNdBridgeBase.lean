import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdWire
import LinkLayerNdCore
import LinkLayerNdRecv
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

private local instance : DecidableEq nd.Solicit := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

private local instance : DecidableEq nd.Routers := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

private local instance : DecidableEq nd.Queued := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

private local instance : DecidableEq nd.Reach := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-- Invert a `Result` bind equal to `ok y`. -/
theorem result_bind_eq_ok {α β : Type} {r : Result α} {f : α → Result β} {y : β}
    (h : (r >>= f) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k => simp only [bind_tc_vis, vis_not_ok] at h
  | div => simp only [bind_tc_div, div_not_ok] at h

/-! ## Section 1: `CleanAt` and universal `Overdue`-preservation for non-`.nd` steps -/

/-- Clean non-overdue state at time `t` (defeq to `LinkLayerTop.CleanAt`). -/
def CleanAt (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State)
    (t : Nat) : Prop :=
  q.nd.missedDeadline = false ∧
  ¬ q.nd.Overdue c t ∧
  ∃ live, q.nd.owedNa.Perm live ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live

theorem cleanAt_of_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c s.now.val) :
    CleanAt c s q s.now.val :=
  ⟨hnm, hnod, clean_owedNa_of_not_overdue inv hnm hnod⟩

theorem cleanAt_tick {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now' : U64}
    (inv : StateInv c s q) (hle : s.now.val ≤ now'.val)
    (hclean : CleanAt c s q now'.val) :
    CleanAt c { s with now := now' } (q.at now'.val) now'.val := by
  obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hclean
  refine ⟨hnm, hnod, live, hperm, hlive.imp fun {out sol} h => ?_⟩
  refine ⟨Nat.le_trans h.1 ?_, h.2⟩
  change q.arp.clock ≤ now'.val
  rw [inv.clock_eq]; exact hle

/-- Helper: `missedAt` yields `m = false` when `missedDeadline = false` and `¬ Overdue c t`. -/
theorem missedAt_false {c : _root_.Link.Calls.Config} {n : _root_.Link.Calls.NdState}
    {t : Nat} {m : Bool} (hm : _root_.Link.Calls.missedAt c n t m)
    (hnm : n.missedDeadline = false) (hnod : ¬ n.Overdue c t) : m = false := by
  cases hm_b : m with
  | false => rfl
  | true =>
    rcases hm.mp hm_b with h1 | h2
    · rw [hnm] at h1; cases h1
    · exact absurd h2 hnod

theorem exists_missedAt (c : _root_.Link.Calls.Config) (n : _root_.Link.Calls.NdState)
    (t : Nat) : ∃ m : Bool, _root_.Link.Calls.missedAt c n t m := by
  by_cases h : n.missedDeadline = true ∨ n.Overdue c t
  · exact ⟨true, ⟨fun _ => h, fun _ => rfl⟩⟩
  · exact ⟨false, ⟨(fun hf => by cases hf), fun h' => absurd h' h⟩⟩

/-- Helper: `Overdue` is unchanged when only `missedDeadline` is updated to `false`. -/
theorem overdue_with_missed_iff (c : _root_.Link.Calls.Config)
    (n : _root_.Link.Calls.NdState) (m : Bool) (t : Nat) :
    ({ n with missedDeadline := m } : _root_.Link.Calls.NdState).Overdue c t ↔ n.Overdue c t :=
  Iff.rfl

/-- Helper: `age` preserves `anycast` and never creates a new `tentative` entry or new address. -/
private theorem age_mem_props {now : Nat} {o o' : _root_.Link.Nd.Host.OwnAddress}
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

theorem owedNsMatched_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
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
      have hcf_u := hcf_all.2.2.2.2.1
      have hcf_m := hcf_all.2.2.2.2.2.1
      have hcf_nz := hcf_all.2.2.2.2.2.2.1 hwn_nz
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hnb
      have hidx8 : idx < 8 := by rw [cache_len_8] at hidx; exact hidx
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
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          have haddr_eq : nb'.address = nb.address := ip6Of_inj (hp'.2.trans ha_eq.symm)
          have hji : j = idx := by
            by_contra hne
            exact inv.cache_nodup j idx hj8 hidx8 hne nb' nb
              (by rw [List.getElem?_eq_getElem hj, hget'])
              (by rw [List.getElem?_eq_getElem hidx, hget]) hp'.1 hnz haddr_eq
          subst hji; rw [← hget', hget]
      have hca : q.nd.cache a = some (readEntry nb.entry) := by rw [inv.cache_eq, hfind]; rfl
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
    {ev : _root_.Link.Nd.Host.Event} (hnod : ¬ n.Overdue c t) (hmatch : OwedNsMatched n)
    (hev : ev = .reachableTimeout ∨ ev = .delayTimeout ∨ (∃ k, ev = .retransTimeout k) ∨
      (∃ r, ev = .send r) ∨ ev = .upperConfirm)
    (hconf : Bool)
    (hconf_ok : hconf = true → ev = .upperConfirm)
    (hsince_retrans : Bool)
    (hsince_ok : hsince_retrans = true ↔ ∃ k, ev = .retransTimeout k) :
    let r := _root_.Link.Nd.Host.nudStep (n.cache a) ev
    let n1 := (n.setEntry t a r.1 hconf).act a r.2
    let n2 := if hsince_retrans then { n1 with since := fun x => if x = a then t else n1.since x } else n1
    ¬ n2.Overdue c t ∧ OwedNsMatched n2 := by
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
  have hrouters_sub : ∀ b d, n2.routers b = some d → n.routers b = some d := fun b d h => by
    dsimp only [n2, n1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at h
    split_ifs at h <;> (try dsimp only at h) <;> first | exact h | (split at h <;> first | exact h | cases h)
  have hlast2 : n2.lastAnyNs = n.lastAnyNs := by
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
    · rwa [← hdad2, ← hstarted2, ← hdr2, ← hvars2, ← hrca2]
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
          by rw [← hlast2, ← hs_eq, ← hvars2, ← hrca2]; exact hlt⟩))⟩
    · apply hnod
      exact ⟨hen0, Or.inr (Or.inr (Or.inl ⟨b, act, (howedNs_other b act hba).mp hmb,
        by rw [← hlast2, ← hsince_other b hba, ← hvars2, ← hrca2]; exact hlt⟩))⟩
  · apply hnod
    refine ⟨hen0, Or.inr (Or.inr (Or.inr (Or.inl ⟨sol, howedNa_sub sol hsol, by rwa [← hown2], ?_, hlt⟩)))⟩
    rcases hready with hu | hcr
    · exact Or.inl hu
    · right
      by_cases hsa : sol.ip.src = a
      · rw [hsa] at hcr ⊢; exact hnoninc_a hcr
      · rwa [← hcache_other sol.ip.src hsa]
  · exact hnod ⟨hen0, Or.inr (Or.inr (Or.inr (Or.inr ⟨b, d, hrouters_sub b d hrb, hlt⟩)))⟩

/-- Any single `Link.Calls.Step` with empty `above`, `up`, `down`, timestamp `none` or `some t`,
and not `.nd` preserves `missedDeadline = false ∧ ¬ Overdue c t ∧ OwedNsMatched`. -/
theorem step_no_nd_preserves_not_overdue {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hab : (_root_.Link.Calls.rfc c).above e = [])
    (hup : (_root_.Link.Calls.rfc c).up e = [])
    (hdn : (_root_.Link.Calls.rfc c).down e = [])
    (htm : (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hnot_nd : ∀ b f t' ip icmp out d, e ≠ .nd b f t' ip icmp out d)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hmatch : OwedNsMatched q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧ OwedNsMatched q'.nd := by
  have htime_eq : ∀ t', (_root_.Link.Calls.rfc c).time e = some t' → t' = t := fun t' ht' => by
    rcases htm with h | h <;> rw [h] at ht'
    · cases ht'
    · exact Option.some.inj ht'.symm
  cases e with
  | station se =>
    obtain ⟨arp', m, -, hmiss, rfl, -⟩ := hstep
    cases se with
    | arp _ _ t' _ _ | flush t' _ _ =>
      have ht' : t' = t := htime_eq t' rfl; subst t'
      have hm_f := missedAt_false hmiss hnm hnod
      exact ⟨hm_f, hnod, hmatch⟩
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ =>
      subst hmiss; exact ⟨hnm, hnod, hmatch⟩
    | request _ _ _ _ _ | reply _ _ | send _ _ => simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at hdn
    | taken => simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at hab
  | ipv6DisabledDrop _ _ =>
    obtain ⟨-, -, -, -, rfl⟩ := hstep; exact ⟨hnm, hnod, hmatch⟩
  | tick t' =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, m, hm, rfl⟩ := hstep
    exact ⟨missedAt_false hm hnm hnod, hnod, hmatch⟩
  | nd b f t' ip icmp out d => exact absurd rfl (hnot_nd b f t' ip icmp out d)
  | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ _ _ _ _ _ | rs _ _ _ _ _ _ | send6 _ _ _ _ _
  | deviceRefusedSend _ _ _ | deviceRefusedOwn _ _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hdn
  | address4 _ | request _ _ _ _ | confirm _ _ | queryReport _ _ | queryParameters _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hab
  | sendRefused _ _ _ | up _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hup
  | bareIpIn _ _ =>
    obtain ⟨-, rfl, -⟩ := hstep; exact ⟨hnm, hnod, hmatch⟩
  | dropUnresolvedNa t' sol =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, -, pre, post, m, hsplit, hm, -, -, -, rfl⟩ := hstep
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
    obtain ⟨-, -, pre, post, m, hsplit, hm, -, -, -, -, rfl⟩ := hstep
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
    obtain ⟨-, -, -, -, m, hm, rfl⟩ := hstep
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
    obtain ⟨-, d, -, -, n', m, ⟨own', reports, ⟨_, _, _, hown'⟩, rfl⟩, hm, rfl⟩ := hstep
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
  | nud t' a ev =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, hev_cases, -, m, hm, rfl⟩ := hstep
    have hm_f := missedAt_false hm hnm hnod
    rcases hev_cases with rfl | rfl | ⟨rfl, -, -⟩
    · obtain ⟨hnod', hmatch'⟩ := nudStep_preserves_not_overdue hnod hmatch (Or.inl rfl) false (fun h => by cases h) false (by simp)
      refine ⟨hm_f, ?_, ?_⟩
      · rw [overdue_with_missed_iff]; exact hnod'
      · exact hmatch'
    · obtain ⟨hnod', hmatch'⟩ := nudStep_preserves_not_overdue hnod hmatch (Or.inr (Or.inl rfl)) false (fun h => by cases h) false (by simp)
      refine ⟨hm_f, ?_, ?_⟩
      · rw [overdue_with_missed_iff]; exact hnod'
      · exact hmatch'
    · obtain ⟨hnod', hmatch'⟩ := nudStep_preserves_not_overdue hnod hmatch (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) false (fun h => by cases h) true (by simp)
      refine ⟨hm_f, ?_, ?_⟩
      · rw [overdue_with_missed_iff]; exact hnod'
      · exact hmatch'
  | resolve t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, -, -, hca_none, -, -, -, m, hm, rfl⟩ := hstep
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
    obtain ⟨-, en, m, hca, hrc, hm, rfl⟩ := hstep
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
  | collectDest _ =>
    subst hstep; exact ⟨hnm, hnod, hmatch⟩
  | collectRouter t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, -, m, hm, rfl⟩ := hstep
    exact ⟨missedAt_false hm hnm hnod, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hmatch⟩
  | routerExpires t' a =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, -, -, -, m, hm, rfl⟩ := hstep
    exact ⟨missedAt_false hm hnm hnod, fun h => hnod (_root_.Link.Calls.overdue_of_routers_sub c q.nd t (fun x => if x = a then none else q.nd.routers x) (q.nd.dest.dropRouter a) (fun x dd h => by split at h <;> first | exact h | cases h) h), hmatch⟩
  | age t' own' reports =>
    have ht' : t' = t := htime_eq t' rfl; subst t'
    obtain ⟨-, ⟨hown', -⟩, m, hm, rfl⟩ := hstep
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
            simp [List.findSome?_cons, hxb, hrest]
          | some x' =>
            rw [ha, List.findSome?_cons] at h
            obtain ⟨hx'a, _, hx't⟩ := age_mem_props ha
            by_cases hxb : x.address = b
            · have hx'b : x'.address = b := hx'a.trans hxb
              simp only [hx'b, ↓reduceIte] at h
              cases hsx' : x'.status with
              | tentative d0 =>
                rw [hsx'] at h; cases h
                simp [List.findSome?_cons, hxb, hx't d hsx']
              | assigned _ =>
                rw [hsx'] at h
                have hrest := ih h
                obtain ⟨y, hy, hfy⟩ := List.exists_of_findSome?_eq_some hrest
                by_cases hyb : y.address = b
                · exact absurd (hxb.trans hyb.symm) (hrel y hy)
                · simp [hyb] at hfy
            · have hx'b : x'.address ≠ b := by rw [hx'a]; exact hxb
              simp only [hx'b, ↓reduceIte] at h
              simp [List.findSome?_cons, hxb, ih h]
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
    (hnot_nd : ∀ e ∈ es, ∀ b f t' ip icmp out d, e ≠ .nd b f t' ip icmp out d)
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
    (List.flatMap_eq_nil_iff.mpr fun e he => (hsil e he).2.1)
    (List.flatMap_eq_nil_iff.mpr fun e he => (hsil e he).2.2.1)
    (List.flatMap_eq_nil_iff.mpr fun e he => (hsil e he).2.2.2.1)
    (fun e he => (hsil e he).2.2.2.2) ?_ hnm hnod hmatch
  intro e he b f t' ip icmp out d hnd
  have hb := (hsil e he).1
  rw [hnd] at hb
  simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb

/-- Any single `Link.Calls.Step` whose RFC timestamp is `none` or `some t` preserves `q.arp.clock = t`. -/
private theorem step_clock_const {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {t : Nat}
    (hstep : _root_.Link.Calls.Step c q e q')
    (ht : (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hclk : q.arp.clock = t) : q'.arp.clock = t := by
  have hte : ∀ t', (_root_.Link.Calls.rfc c).time e = some t' → t' = t := fun t' h => by
    rcases ht with h0 | h0 <;> rw [h0] at h
    · cases h
    · exact Option.some.inj h.symm
  cases e with
  | station se =>
    obtain ⟨arp', _, hse, _, rfl, -⟩ := hstep
    cases se with
    | arp _ _ t' _ _ =>
      have ht' : t' = t := hte t' rfl
      obtain ⟨-, -, -, -, -, -, rfl⟩ := hse; exact ht'
    | request t' _ _ _ _ =>
      have ht' : t' = t := hte t' rfl
      obtain ⟨-, -, -, -, -, rfl⟩ := hse; exact ht'
    | flush t' _ _ =>
      have ht' : t' = t := hte t' rfl
      obtain ⟨-, -, -, rfl⟩ := hse; exact ht'
    | bad _ _ => obtain ⟨-, rfl⟩ := hse; exact hclk
    | ip _ _ _ => obtain ⟨-, -, -, rfl⟩ := hse; exact hclk
    | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hse; exact hclk
    | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hse; exact hclk
    | reply _ _ => obtain ⟨_, _, -, -, rfl⟩ := hse; exact hclk
    | send _ _ => obtain ⟨-, rfl⟩ := hse; exact hclk
    | taken => subst hse; exact hclk
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := hstep; exact hclk
  | tick t' => have ht' := hte t' rfl; obtain ⟨-, _, _, rfl⟩ := hstep; exact ht'
  | nd _ _ t' _ _ out _ =>
    have ht' := hte t' rfl
    cases out with
    | discard => obtain ⟨-, -, -, -, -, _, -, -, rfl⟩ := hstep; exact ht'
    | accept _ _ => obtain ⟨-, -, -, -, -, _, -, _, -, -, rfl⟩ := hstep; exact ht'
    | routerRedirect => obtain ⟨-, -, -, -, -, _, -, hfalse⟩ := hstep; exact hfalse.elim
  | na t' _ _ _ _ _ _ _ => have ht' := hte t' rfl; obtain ⟨-, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := hstep; exact ht'
  | dropUnresolvedNa t' _ => have ht' := hte t' rfl; obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := hstep; exact ht'
  | expireUnresolvedAnycastNa t' _ => have ht' := hte t' rfl; obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hstep; exact ht'
  | ns t' _ _ _ _ _ _ _ => have ht' := hte t' rfl; obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := hstep; exact ht'
  | nsUnsendable t' _ _ => have ht' := hte t' rfl; obtain ⟨-, -, -, -, _, -, rfl⟩ := hstep; exact ht'
  | dadNs t' _ _ _ _ _ _ => have ht' := hte t' rfl; obtain ⟨-, -, -, _, -, -, -, -, -, -, _, -, rfl⟩ := hstep; exact ht'
  | dadEnd t' _ => have ht' := hte t' rfl; obtain ⟨-, _, -, -, _, _, -, -, rfl⟩ := hstep; exact ht'
  | rs t' _ _ _ _ _ => have ht' := hte t' rfl; obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := hstep; exact ht'
  | nud t' _ _ => have ht' := hte t' rfl; obtain ⟨-, -, -, _, -, rfl⟩ := hstep; exact ht'
  | resolve t' _ => have ht' := hte t' rfl; obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := hstep; exact ht'
  | send6 t' _ _ _ _ =>
    have ht' := hte t' rfl
    obtain ⟨-, -, -, -, -, -, -, -, _, -, hbr⟩ := hstep
    split_ifs at hbr
    · subst hbr; split_ifs <;> exact ht'
    · obtain ⟨_, _, -, -, -, -, rfl⟩ := hbr; split_ifs <;> exact ht'
  | collect t' _ => have ht' := hte t' rfl; obtain ⟨-, _, _, -, -, -, rfl⟩ := hstep; exact ht'
  | collectDest _ => subst hstep; exact hclk
  | collectRouter t' _ => have ht' := hte t' rfl; obtain ⟨-, -, _, -, rfl⟩ := hstep; exact ht'
  | routerExpires t' _ => have ht' := hte t' rfl; obtain ⟨-, _, -, -, _, -, rfl⟩ := hstep; exact ht'
  | age t' _ _ => have ht' := hte t' rfl; obtain ⟨-, -, _, -, rfl⟩ := hstep; exact ht'
  | address4 rq =>
    cases rq with
    | install _ => subst hstep; split_ifs <;> exact hclk
    | withdraw _ => subst hstep; exact hclk
  | request t' _ _ _ =>
    have ht' := hte t' rfl
    obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := hstep <;> exact ht'
  | confirm t' _ =>
    have ht' := hte t' rfl
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := hstep <;> exact ht'
  | queryReport _ _ => obtain ⟨-, rfl⟩ := hstep; exact hclk
  | queryParameters _ => obtain ⟨-, rfl⟩ := hstep; exact hclk
  | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := hstep; exact hclk
  | deviceRefusedSend _ _ _ => subst hstep; exact hclk
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    by_cases hdn : ∃ t' a, dropped = .dadNs t' a
    · obtain ⟨t', a, rfl⟩ := hdn
      obtain ⟨-, -, -, d, -, -, -, m, -, rfl⟩ := hstep
      exact hte t' rfl
    have hnd : ∀ t' a, dropped ≠ .dadNs t' a := fun t' a h => hdn ⟨t', a, h⟩
    rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ hnd] at hstep
    cases hto : dropped.toEv with
    | none => rw [hto] at hstep; subst hstep; exact hclk
    | some ev =>
      rw [hto] at hstep
      have hce := LinkLayerProgress.step_clock_eq hstep
      have htm : (_root_.Link.Calls.rfc c).time ev = dropped.time := by
        rw [_root_.Link.Calls.ownRefused_time_eq c _ hnd, hto]
      rw [hce, htm]
      cases hdt : dropped.time with
      | none => exact hclk
      | some t' => exact hte t' (by simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using hdt)
  | up _ => obtain ⟨_, _, -, rfl⟩ := hstep; exact hclk
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := hstep; exact hclk

/-- Any run whose events all have timestamp `none` or `some t` preserves `q.arp.clock = t`. -/
theorem runs_clock_const {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hclk : q.arp.clock = t) : q'.arp.clock = t := by
  induction hrun with
  | nil h => subst h; exact hclk
  | snoc _ hstep ih =>
    have hprev := ih (fun e he => ht e (List.mem_append_left _ he))
    exact step_clock_const hstep (ht _ (List.mem_append_right _ (List.mem_singleton_self _))) hprev

/-! ## Section 2: `owe_nd_na_writable` and `apply6_ndRecv` -/

private theorem isUnspecified_eq_true_iff (a : _root_.Link.Nd.Ip6) :
    _root_.Link.Nd.isUnspecified a = true ↔ a = _root_.Link.Nd.unspecified := by
  refine ⟨fun h => ?_, fun h => by subst h; decide⟩
  simp only [_root_.Link.Nd.isUnspecified] at h
  have hall := List.all_eq_true.mp h
  apply Vector.ext
  intro i hi
  have hmem : a[i] ∈ a.toList := by simp [Vector.mem_toList_iff]
  have h0 : a[i] = 0 := beq_iff_eq.mp (hall (a[i]) hmem)
  simp [_root_.Link.Nd.unspecified, h0]

/-- Any `NdNaRel`-related queued Neighbor Advertisement passes `ndwire.writable`. -/
theorem owe_nd_na_writable_bridge {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited)
    (hrel : NdNaRel c q s.address out sol) :
    ndwire.writable out s.address = ok true := by
  obtain ⟨_, ⟨target, htgt_eq, hhdr, hsrc⟩, hdst_eq, hopt, _, _, hass, hnm_t, hnu_t,
    hnlb_src, hnm_src, htype, hcb, htgt_icmp⟩ := hrel
  have hwf := LinkLayerNdWire.sender_wellFormed inv
  have hmac : s.address.val.map _root_.Link.ofWire = (q.nd.sender c).mac.toList := by
    change s.address.val.map _root_.Link.ofWire = c.station.recog.station.toList
    rw [inv.station_mac]
    apply List.ext_getElem
    · simp [LinkLayerState.macOf, s.address.property]
    · intro i hi1 hi2
      have hi6 : i < 6 := by simpa [s.address.property] using hi1
      simp [LinkLayerState.macOf, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [s.address.property]; exact hi6)]
  have hnot_dad : ¬ (q.nd.sender c).dadInProgress (ip6Of target) := by
    rw [htgt_eq]
    intro hdad
    exact (hwf.2.2.2.2 sol.target hdad) (by simpa [_root_.Link.Calls.NdState.sender] using hass)
  have hmtu_ge : 1280 ≤ (q.nd.sender c).linkMtu := by
    have := inv.mtu_bounds.1
    simpa [_root_.Link.Calls.NdState.sender, inv.vars_eq] using this
  have hopt_len : LinkLayerNdWire.optLen out ≤ 8 := by
    cases ho : out.option <;> simp [LinkLayerNdWire.optLen, ho]
  have hallNodes_nu : _root_.Link.Nd.isUnspecified _root_.Link.Nd.allNodes = false := by decide
  have hallNodes_nlb : _root_.Link.Nd.isLoopback _root_.Link.Nd.allNodes = false := by decide
  have hunsp_u : _root_.Link.Nd.isUnspecified _root_.Link.Nd.unspecified = true := by decide
  have hdst_nu : _root_.Link.Nd.isUnspecified (ip6Of out.destination) = false := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hallNodes_nu]
    · simp only [hu, ↓reduceIte]
      cases h : _root_.Link.Nd.isUnspecified sol.ip.src with
      | false => rfl
      | true => exact absurd ((isUnspecified_eq_true_iff _).mp h) hu
  have hdst_nlb : _root_.Link.Nd.isLoopback (ip6Of out.destination) = false := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hallNodes_nlb]
    · simp [hu, hnlb_src]
  have hsrc_nlb : _root_.Link.Nd.isLoopback (ip6Of out.source) = false := by
    rw [hsrc, htgt_eq]
    exact (hwf.2.2.2.1 sol.target (Or.inl (by simp [_root_.Link.Calls.NdState.sender, hass]))).2.1
  have hdst_mc_sol :
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = true →
      (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).solicited = false := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu]
    · simp only [hu, ↓reduceIte]; intro hm; rw [hnm_src] at hm; cases hm
  have hdst_if :
      ip6Of out.destination =
        if _root_.Link.Nd.isUnspecified sol.ip.src then _root_.Link.Nd.allNodes else sol.ip.src := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hunsp_u]
    · have huf : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
        cases h : _root_.Link.Nd.isUnspecified sol.ip.src with
        | false => rfl
        | true => exact absurd ((isUnspecified_eq_true_iff _).mp h) hu
      simp [hu, huf]
  have hsol_flag :
      (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).solicited =
      !_root_.Link.Nd.isUnspecified sol.ip.src := by
    unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hunsp_u]
    · have huf : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
        cases h : _root_.Link.Nd.isUnspecified sol.ip.src with
        | false => rfl
        | true => exact absurd ((isUnspecified_eq_true_iff _).mp h) hu
      simp [hu, huf]
  have htlla_mc :
      _root_.Link.Nd.isMulticast sol.ip.dst = true →
      _root_.Link.Nd.hasOption (LinkLayerNdWire.optRawList out s.address) _root_.Link.Nd.optTargetLinkAddr = true := by
    intro hmc
    have ht_some : (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).tlla.isSome = true := by
      simp [_root_.Link.Nd.Host.naReply, hmc]
    rw [ht_some] at hopt
    simp only [↓reduceIte] at hopt
    simp [LinkLayerNdWire.optRawList, hopt, _root_.Link.Nd.hasOption, _root_.Link.Nd.optTargetLinkAddr]
  refine LinkLayerNdWire.ndwire_writable_spec out s.address (q.nd.sender c) (.answers sol.ip sol.icmp)
    hwf hmac (fun _ => by rw [hhdr]; rfl) ?_
  dsimp only
  rw [hhdr]
  simp only [LinkNdEmitRfc.kindOf, LinkNdEmitRfc.bodyOf, _root_.Link.Nd.Kind.fixedLen]
  refine ⟨hdst_nu, hdst_nlb, hsrc_nlb, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [_root_.Link.Calls.NdState.sender, hsrc, htgt_eq] using hass
  · simp [_root_.Link.Calls.NdState.sender, _root_.Link.Nd.Host.naReply]
  · rw [← htgt_eq] at hnm_t; exact hnm_t
  · exact hdst_mc_sol
  · exact htype
  · exact hcb
  · exact hdst_if
  · exact hsol_flag
  · rw [htgt_icmp]; exact htgt_eq
  · left; simpa [_root_.Link.Calls.NdState.sender, htgt_icmp] using hass
  · rw [htgt_icmp, ← htgt_eq]; exact hnot_dad
  · exact htlla_mc
  · intro hp; simp [_root_.Link.Calls.NdState.sender] at hp

/-- Helper: `apply6` preserves `TimersQuiescent` when `actions = nd.NO_ACTIONS` and every
new reachability state is `.Stale` or matches the previous reachability state. -/
private theorem apply6_preserves_quiescent {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (addr : U128) (after : Option nd.Entry)
    (hs'_eq : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due })
    (hpost : Apply6Post s addr after nd.NO_ACTIONS s')
    (hq : TimersQuiescent s)
    (hafter : ∀ en, after = some en → en.reach = .Stale ∨
      ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).map nd.Neighbour6.entry = some en0 ∧
        en0.reach = en.reach) :
    TimersQuiescent s' := by
  have hnow : s'.now = s.now := by rw [hs'_eq]
  have hret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq]
  have hreach : s'.nd.reachable_ms = s.nd.reachable_ms := by rw [hs'_eq]
  have hown : s'.nd.own = s.nd.own := by rw [hs'_eq]
  have hown_len : s'.nd.own_len = s.nd.own_len := by rw [hs'_eq]
  have hno_mut := hpost.2.2.2.2.2.2.2.1 (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS])
  have hret_pos : 0 < s.nd.retrans_ms.val := by have := inv.retrans_bounds.1; omega
  have hreach_pos : 0 < s.nd.reachable_ms.val := by have := inv.reachable_bounds.1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hown_len, hown, hnow, hret]; exact hq.1
  · intro n hn hnz hwn
    by_cases hna : n.address = addr
    · obtain ⟨en, ha_eq, hen_eq, hcases, -⟩ := hpost.2.2.2.1 n hn hna
      rcases hcases with ⟨nb, hnb_mem, hnb_addr, hnb_rc, hsn, -, hwn_eq⟩ | hsn
      · have hnb_nz : nb.address ≠ 0#u128 := hnb_addr.trans hna.symm ▸ hnz
        have hnb_wn : nb.want_ns = .Nothing := hwn_eq.symm.trans hwn
        have hq2 := hq.2.1 nb hnb_mem hnb_nz hnb_wn
        rw [hnow, hreach, hret, hsn, hen_eq, ← hnb_rc]
        exact hq2
      · rw [hnow, hreach, hret, hsn]
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hn_s := hpost.2.2.1 n hn hnz hna
      rw [hnow, hreach, hret]
      exact hq.2.1 n hn_s hnz hwn
  · rw [hno_mut.1, hnow]; exact hq.2.2

/-- Bridge theorem instantiating `NdRecvDeps.apply6_spec`. Handles both non-zero unicast
addresses (via `LinkLayerNdCore.apply6_spec`) and `after = none` with zero/multicast address
(direct cache-miss execution). -/
theorem apply6_ndRecv {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hmiss : q.nd.Overdue c s.now.val → q.nd.missedDeadline = true)
    (addr : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) :
    (after.isSome → addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff) →
    (∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → addr ≠ 1#u128) →
    (actions.queued = .Unreachable → s.owed_up_len.val < 16) →
    actions.solicit = .Nothing →
    (∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.entry.reach = en.reach) →
    let confBool : Bool := (match confirmed with | .Yes => true | .No => false) &&
      after.any (fun e => match e.reach with | .Reachable => true | _ => false)
    let q_app : _root_.Link.Calls.State :=
      { q with nd :=
          ((q.nd.setEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
            (ip6Of addr) (LinkLayerNdRecv.readActions actions)) }
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
      (actions = nd.NO_ACTIONS →
        s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
        s'.nd.generation = s.nd.generation ∧
        s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (TimersQuiescent s →
          (∀ en, after = some en → en.reach = .Stale ∨
            ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).map nd.Neighbour6.entry = some en0 ∧
              en0.reach = en.reach) →
          TimersQuiescent s')) ∧
      Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act)) ∧
      StateInv c s' q' := by
  intro hafter_nz hafter_lb hup_space hsol_none hact_ex confBool q_app
  have hm : _root_.Link.Calls.missedAt c q.nd s.now.val q.nd.missedDeadline :=
    ⟨fun h => Or.inl h, fun h => h.elim id hmiss⟩
  have hread_act_eq : LinkLayerNdCore.readActions actions = LinkLayerNdRecv.readActions actions := by
    unfold LinkLayerNdCore.readActions LinkLayerNdRecv.readActions; rfl
  have hconf_eq :
      (LinkLayerNdCore.readConfirmed confirmed && (after.map readEntry).any (·.reach == .reachable)) =
      confBool := by
    dsimp only [confBool, LinkLayerNdCore.readConfirmed]
    cases after with
    | none => simp
    | some en => rcases en with ⟨erc, elk, ertr⟩; cases confirmed <;> cases erc <;> rfl
  have hq_base_eq :
      (let n1 := (q.nd.setEntry s.now.val (ip6Of addr) (after.map readEntry)
          (LinkLayerNdCore.readConfirmed confirmed && (after.map readEntry).any (·.reach == .reachable))).act
          (ip6Of addr) (LinkLayerNdCore.readActions actions)
          (if actions.queued = .Unreachable then some 16 else none)
       ({ q with nd := { n1 with
            since := fun x => if x = ip6Of addr ∧ actions.solicit ≠ .Nothing then s.now.val else n1.since x
            missedDeadline := q.nd.missedDeadline } } : _root_.Link.Calls.State)) = q_app := by
    dsimp only [q_app]
    rw [hconf_eq, hread_act_eq]
    simp only [hsol_none, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    cases q with
    | mk arp a4 dups nd0 =>
      cases hq_a : actions.queued
      · simp only [hq_a, reduceCtorEq, ↓reduceIte]
        rfl
      · simp only [hq_a, reduceCtorEq, ↓reduceIte]
        rfl
      · simp only [hq_a, ↓reduceIte]
        congr 1
        dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        congr 1
        have hlt : nd0.owedUp.length < 16 := by
          have := inv.owed_up_eq; dsimp only at this
          rw [this, List.length_map]; simp [ringElems]; exact hup_space hq_a
        simp only [_root_.Link.Calls.pushOwedUp, Option.any_some, Option.any_none,
          decide_eq_false (show ¬ (16 ≤ nd0.owedUp.length) by omega), Bool.false_eq_true, ↓reduceIte]
  by_cases hgood : addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff
  · obtain ⟨haddr_nz, haddr_nm⟩ := hgood
    have hinc_sol : ∀ en, after = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
        (∀ nb ∈ s.nd.cache.val, nb.address = addr → nb.entry.reach ≠ en.reach) →
        actions.solicit ≠ .Nothing := by
      intro en ha hrc hall
      obtain ⟨nb, hnb, hna, hnr⟩ := hact_ex en ha (hrc.elim Or.inl (fun h => Or.inr (Or.inr h)))
      exact absurd hnr (hall nb hnb hna)
    have hact_b : ∀ en, after = some en →
        (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
        (∀ nb ∈ s.nd.cache.val, nb.address = addr → nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
        activeCount s.nd.cache.val + 1 < 8 := by
      intro en ha hrc hall
      obtain ⟨nb, hnb, hna, hnr⟩ := hact_ex en ha hrc
      rcases hall nb hnb hna with hr | hr <;> rw [hr] at hnr <;> rcases hrc with h | h | h <;> rw [h] at hnr <;> cases hnr
    obtain ⟨s', es, q', happ, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
      LinkLayerNdCore.apply6_spec inv addr after actions confirmed q.nd.missedDeadline hm
        haddr_nz haddr_nm hafter_lb
        ⟨(fun h => by rw [hsol_none] at h; cases h), (fun h => by rw [hsol_none] at h; cases h)⟩
        hinc_sol (fun h => Nat.le_of_lt (hup_space h)) hact_b (fun h => absurd hsol_none h)
    rw [hq_base_eq] at hruns
    refine ⟨s', es, q', happ, hs'_eq, ?_, hruns,
      fun e he => (hsil e he).2.elim Or.inl (fun ⟨h, _⟩ => Or.inr h), hinv'⟩
    intro hno
    subst hno
    have hnm := hpost.2.2.2.2.2.2.2.1 (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS])
    exact ⟨hnm.1, hnm.2.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2, hpost.2.2.2.2.2.2.1,
      fun hq_s ha_r => apply6_preserves_quiescent inv addr after hs'_eq hpost hq_s ha_r⟩
  · -- `addr = 0#u128 ∨ addr.val / 2 ^ 120 = 0xff`: then `after = none`!
    have hafter_none : after = none := by
      cases ha : after with
      | none => rfl
      | some en => exact absurd (hafter_nz (by simp [ha])) hgood
    subst hafter_none
    -- Check `q.nd.cache (ip6Of addr) = none` and `nd.Nd.place s.nd addr = ok 8#usize`
    have hno_cache : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.address ≠ addr := by
      intro nb hnb hnbz hna
      rcases not_and_or.mp hgood with h0 | hm_a
      · exact hnbz (hna.trans (Classical.not_not.mp h0))
      · exact (inv.cache_nonmcast nb hnb hnbz) (hna ▸ Classical.not_not.mp hm_a)
    have hq_cache_none : q.nd.cache (ip6Of addr) = none := by
      rw [inv.cache_eq, Option.map_eq_none_iff, List.find?_eq_none]
      intro nb hnb
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
      intro hnbz heq; exact hno_cache nb hnb hnbz (ip6Of_inj heq)
    have hplace8 : ∀ n : ArrayNd, n.cache = s.nd.cache → nd.Nd.place Mem n addr = ok 8#usize := by
      intro n hnc
      obtain ⟨p, hp, hple, hpz, hplt, -⟩ := place_spec n addr
      by_cases h0 : addr = 0#u128
      · have hp8 : p = 8#usize := UScalar.eq_of_val_eq (hpz h0)
        rwa [hp8] at hp
      · by_cases hlt : p.val < 8
        · obtain ⟨hnz, nb, hnb_get, hnb_a⟩ := hplt hlt
          rw [hnc] at hnb_get
          exact absurd hnb_a (hno_cache nb (List.mem_of_getElem? hnb_get) (hnb_a ▸ hnz))
        · have h8v : (8#usize).val = 8 := rfl
          have hp8 : p = 8#usize := UScalar.eq_of_val_eq (by have : p.val ≤ 8 := hple; omega)
          rwa [hp8] at hp
    have hnot_in_owedNs : ∀ act, (ip6Of addr, act) ∉ q.nd.owedNs := by
      intro act hm_ns
      have hm' := inv.owedNs_perm.mem_iff.mp hm_ns
      rw [List.mem_filterMap] at hm'
      obtain ⟨nb, hnb, hfp⟩ := hm'
      by_cases hnz : nb.address = 0#u128
      · simp [hnz] at hfp
      · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfp
        obtain ⟨_, _, ha_eq, _⟩ := hfp
        exact hno_cache nb hnb hnz (ip6Of_inj ha_eq)
    -- Step 1: `actions.routers`
    have hstep1 : ∃ s1 : ArrayLink,
        (do let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
            if b then discovery.Link.remove_router Mem s addr else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } } ∧
        (actions.routers = .Keep → s1 = s) ∧
        StateInv c s1 { q with nd :=
          if actions.routers = .Remove then
            { q.nd with
              routers := fun x => if x = ip6Of addr then none else q.nd.routers x
              dest := q.nd.dest.dropRouter (ip6Of addr) }
          else q.nd } := by
      cases hrr : actions.routers with
      | Keep => exact ⟨s, by simp, rfl, fun _ => rfl, by simpa using inv⟩
      | Remove =>
        obtain ⟨s1, hs1, hs1_eq, hrm_r, hrm_d⟩ := remove_router_spec s addr
        by_cases h0 : addr = 0#u128
        · -- `addr = 0`: `remove_router` is a no-op and `q.nd.routers (ip6Of 0) = none`, `dest` has no hop `0`!
          have hs1_r : s1.nd.routers = s.nd.routers := by
            rw [Std.Array.eq_iff]; apply List.ext_getElem?
            intro j
            by_cases hj : j < 2
            · have := hrm_r j hj; simp [h0] at this; exact this
            · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by rw [routers_len_2]; omega)]
          have hs1_d : s1.nd.dests = s.nd.dests := by
            rw [Std.Array.eq_iff]; apply List.ext_getElem?
            intro j
            by_cases hj : j < 8
            · have := hrm_d j hj; simp [h0] at this; exact this
            · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by rw [dests_len_8]; omega)]
          have hqr0 : (fun x => if x = ip6Of addr then none else q.nd.routers x) = q.nd.routers := by
            funext x; split_ifs with hx
            · subst hx; symm; rw [inv.routers_eq, Option.map_eq_none_iff, List.find?_eq_none]
              intro r hr; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
              intro hrz heq; exact hrz ((ip6Of_inj heq).trans h0)
            · rfl
          have hqd0 : q.nd.dest.dropRouter (ip6Of addr) = q.nd.dest := by
            funext x; unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
            cases hd : q.nd.dest x with
            | none => rfl
            | some h =>
              rw [inv.dests_eq] at hd
              cases hf : s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x)) with
              | none => rw [hf] at hd; cases hd
              | some d0 =>
                rw [hf] at hd; simp only [Option.map_some, Option.some.injEq] at hd
                have hp := List.find?_some hf
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
                have hhop_nz := (inv.dests_nonmcast d0 (List.mem_of_find?_eq_some hf) hp.1).2.1
                have hne : h ≠ ip6Of addr := fun e => hhop_nz ((ip6Of_inj (hd.trans e)).trans h0)
                simp [hne]
          refine ⟨s1, by simp [hs1], hs1_eq, (fun h => by cases h), ?_⟩
          simp only [↓reduceIte, hqr0, hqd0]
          have hs1_nd : s1.nd = { s.nd with generation := s1.nd.generation } := by
            have h1 : s1.nd = { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } := by rw [hs1_eq]
            rw [h1, hs1_r, hs1_d]
          exact { inv with
            medium := by rw [hs1_eq]; exact inv.medium
            station_hw := by rw [hs1_eq]; exact inv.station_hw
            station_mac := by rw [hs1_eq]; exact inv.station_mac
            station_timeout := by rw [hs1_eq]; exact inv.station_timeout
            keep_ms_eq := by rw [hs1_eq]; exact inv.keep_ms_eq
            transmits_eq := by rw [hs1_nd]; exact inv.transmits_eq
            dad_one := by rw [hs1_nd]; exact inv.dad_one
            loopback_s := by rw [hs1_nd]; exact inv.loopback_s
            clock_eq := by rw [hs1_eq]; exact inv.clock_eq
            addrs4_len := by rw [hs1_eq]; exact inv.addrs4_len
            addrs4_nodup := by rw [hs1_eq]; exact inv.addrs4_nodup
            addrs4_eq := by rw [hs1_eq]; exact inv.addrs4_eq
            nb_nodup := by rw [hs1_eq]; exact inv.nb_nodup
            nb_resolved_in_table := by rw [hs1_eq]; exact inv.nb_resolved_in_table
            table_in_nb := by rw [hs1_eq]; exact inv.table_in_nb
            table_pro := by rw [hs1_eq]; exact inv.table_pro
            asked_bound := by rw [hs1_eq]; exact inv.asked_bound
            nb_asked_le := by rw [hs1_eq]; exact inv.nb_asked_le
            unheld_le := by rw [hs1_eq]; exact inv.unheld_le
            arp_due_bound := by rw [hs1_eq]; exact inv.arp_due_bound
            nb_want_unicast := by rw [hs1_eq]; exact inv.nb_want_unicast
            owed_start_lt := by rw [hs1_eq]; exact inv.owed_start_lt
            owed_len_le := by rw [hs1_eq]; exact inv.owed_len_le
            unresolved_owed_lt := by rw [hs1_eq]; exact inv.unresolved_owed_lt
            owed_arp_rel := by rw [hs1_eq]; exact inv.owed_arp_rel
            owed_nd_rel := by rw [hs1_eq]; exact inv.owed_nd_rel
            owed_up_start_lt := by rw [hs1_eq]; exact inv.owed_up_start_lt
            owed_up_len_le := by rw [hs1_eq]; exact inv.owed_up_len_le
            owed_up_eq := by rw [hs1_eq]; exact inv.owed_up_eq
            own_len_le := by rw [hs1_nd]; exact inv.own_len_le
            own_nonzero := by rw [hs1_nd]; exact inv.own_nonzero
            own_nodup := by rw [hs1_nd]; exact inv.own_nodup
            own_eq := by rw [hs1_nd]; exact inv.own_eq
            dups_mem := by rw [hs1_nd]; exact inv.dups_mem
            own_dad_inv := by rw [hs1_eq, hs1_nd]; exact inv.own_dad_inv
            own_refused_inv := by (try rw [hs1_eq]); (try rw [hs1_nd]); exact inv.own_refused_inv
            active_count_lt := by rw [hs1_nd]; exact inv.active_count_lt
            cache_nodup := by rw [hs1_nd]; exact inv.cache_nodup
            cache_nonmcast := by rw [hs1_nd]; exact inv.cache_nonmcast
            cache_eq := by rw [hs1_nd]; exact inv.cache_eq
            cache_fields := by rw [hs1_eq, hs1_nd]; exact inv.cache_fields
            owedNs_perm := by rw [hs1_nd]; exact inv.owedNs_perm
            nsTimes_bound := by rw [hs1_nd]; exact inv.nsTimes_bound
            ns_unheld_le := by rw [hs1_eq, hs1_nd]; exact inv.ns_unheld_le
            lastAnyNs_le := by rw [hs1_eq]; exact inv.lastAnyNs_le
            ns_unheld_le_last := by rw [hs1_nd]; exact inv.ns_unheld_le_last
            cache_last_ns_le_last := by rw [hs1_nd]; exact inv.cache_last_ns_le_last
            retransChangedAt_le := by rw [hs1_eq]; exact inv.retransChangedAt_le
            routers_nodup := by rw [hs1_nd]; exact inv.routers_nodup
            routers_eq := by rw [hs1_nd]; exact inv.routers_eq
            routers_fields := by rw [hs1_eq, hs1_nd]; exact inv.routers_fields
            dests_nodup := by rw [hs1_nd]; exact inv.dests_nodup
            dests_nonmcast := by rw [hs1_nd]; exact inv.dests_nonmcast
            dest_next_lt := by rw [hs1_nd]; exact inv.dest_next_lt
            dests_eq := by rw [hs1_nd]; exact inv.dests_eq
            vars_eq := by rw [hs1_nd]; exact inv.vars_eq
            mtu_bounds := by rw [hs1_nd]; exact inv.mtu_bounds
            retrans_bounds := by rw [hs1_nd]; exact inv.retrans_bounds
            reachable_bounds := by rw [hs1_nd]; exact inv.reachable_bounds
            enabled_eq := by rw [hs1_nd]; exact inv.enabled_eq
            enabled_inv := by rw [hs1_eq, hs1_nd]; exact inv.enabled_inv
            rs_len := by rw [hs1_eq, hs1_nd]; exact inv.rs_len
            rs_last := by rw [hs1_eq, hs1_nd]; exact inv.rs_last
            rs_solicit_at := by rw [hs1_nd]; exact inv.rs_solicit_at
            due_bound := by rw [hs1_eq, hs1_nd]; exact inv.due_bound }
        · -- `addr ≠ 0` and multicast: `remove_router` updates routers/dests matching `q.nd`
          have hr_gets : ∀ j < 2, s1.nd.routers.val[j]? =
              (s.nd.routers.val[j]?).map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := fun j hj => by
            simpa [h0] using hrm_r j hj
          have hd_gets : ∀ j < 8, s1.nd.dests.val[j]? =
              (s.nd.dests.val[j]?).map (fun d => if d.hop = addr then nd.NO_DEST6 else d) := fun j hj => by
            simpa [h0] using hrm_d j hj
          have hd_map : s1.nd.dests.val = s.nd.dests.val.map (fun d => if d.hop = addr then nd.NO_DEST6 else d) := by
            apply List.ext_getElem?; intro j
            by_cases hj : j < 8
            · rw [hd_gets j hj, List.getElem?_map]
            · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by simp [dests_len_8]; omega)]
          have hr_map : s1.nd.routers.val = s.nd.routers.val.map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := by
            apply List.ext_getElem?; intro j
            by_cases hj : j < 2
            · rw [hr_gets j hj, List.getElem?_map]
            · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by simp [routers_len_2]; omega)]
          refine ⟨s1, by simp [hs1], hs1_eq, (fun h => by cases h), ?_⟩
          simp only [↓reduceIte]
          have hs1_nd : s1.nd = { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } := by rw [hs1_eq]
          exact { inv with
            medium := by rw [hs1_eq]; exact inv.medium
            station_hw := by rw [hs1_eq]; exact inv.station_hw
            station_mac := by rw [hs1_eq]; exact inv.station_mac
            station_timeout := by rw [hs1_eq]; exact inv.station_timeout
            keep_ms_eq := by rw [hs1_eq]; exact inv.keep_ms_eq
            transmits_eq := by rw [hs1_nd]; exact inv.transmits_eq
            dad_one := by rw [hs1_nd]; exact inv.dad_one
            loopback_s := by rw [hs1_nd]; exact inv.loopback_s
            clock_eq := by rw [hs1_eq]; exact inv.clock_eq
            addrs4_len := by rw [hs1_eq]; exact inv.addrs4_len
            addrs4_nodup := by rw [hs1_eq]; exact inv.addrs4_nodup
            addrs4_eq := by rw [hs1_eq]; exact inv.addrs4_eq
            nb_nodup := by rw [hs1_eq]; exact inv.nb_nodup
            nb_resolved_in_table := by rw [hs1_eq]; exact inv.nb_resolved_in_table
            table_in_nb := by rw [hs1_eq]; exact inv.table_in_nb
            table_pro := by rw [hs1_eq]; exact inv.table_pro
            asked_bound := by rw [hs1_eq]; exact inv.asked_bound
            nb_asked_le := by rw [hs1_eq]; exact inv.nb_asked_le
            unheld_le := by rw [hs1_eq]; exact inv.unheld_le
            arp_due_bound := by rw [hs1_eq]; exact inv.arp_due_bound
            nb_want_unicast := by rw [hs1_eq]; exact inv.nb_want_unicast
            owed_start_lt := by rw [hs1_eq]; exact inv.owed_start_lt
            owed_len_le := by rw [hs1_eq]; exact inv.owed_len_le
            unresolved_owed_lt := by rw [hs1_eq]; exact inv.unresolved_owed_lt
            owed_arp_rel := by rw [hs1_eq]; exact inv.owed_arp_rel
            owed_nd_rel := by
              rw [hs1_eq]; obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
              exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
            owed_up_start_lt := by rw [hs1_eq]; exact inv.owed_up_start_lt
            owed_up_len_le := by rw [hs1_eq]; exact inv.owed_up_len_le
            owed_up_eq := by rw [hs1_eq]; exact inv.owed_up_eq
            own_len_le := by rw [hs1_nd]; exact inv.own_len_le
            own_nonzero := by rw [hs1_nd]; exact inv.own_nonzero
            own_nodup := by rw [hs1_nd]; exact inv.own_nodup
            own_eq := by rw [hs1_nd]; exact inv.own_eq
            dups_mem := by rw [hs1_nd]; exact inv.dups_mem
            own_dad_inv := by rw [hs1_eq, hs1_nd]; exact inv.own_dad_inv
            own_refused_inv := by (try rw [hs1_eq]); (try rw [hs1_nd]); exact inv.own_refused_inv
            active_count_lt := by rw [hs1_nd]; exact inv.active_count_lt
            cache_nodup := by rw [hs1_nd]; exact inv.cache_nodup
            cache_nonmcast := by rw [hs1_nd]; exact inv.cache_nonmcast
            cache_eq := by rw [hs1_nd]; exact inv.cache_eq
            cache_fields := by rw [hs1_eq, hs1_nd]; exact inv.cache_fields
            owedNs_perm := by rw [hs1_nd]; exact inv.owedNs_perm
            nsTimes_bound := by rw [hs1_nd]; exact inv.nsTimes_bound
            ns_unheld_le := by rw [hs1_eq, hs1_nd]; exact inv.ns_unheld_le
            lastAnyNs_le := by rw [hs1_eq]; exact inv.lastAnyNs_le
            ns_unheld_le_last := by rw [hs1_nd]; exact inv.ns_unheld_le_last
            cache_last_ns_le_last := by rw [hs1_nd]; exact inv.cache_last_ns_le_last
            retransChangedAt_le := by rw [hs1_eq]; exact inv.retransChangedAt_le
            routers_nodup := by
              intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
              rw [hr_gets i hi] at hr1; rw [hr_gets j hj] at hr2
              cases h1 : s.nd.routers.val[i]? with
              | none => rw [h1] at hr1; simp at hr1
              | some x1 =>
                rw [h1] at hr1; simp only [Option.map_some, Option.some.injEq] at hr1
                cases h2 : s.nd.routers.val[j]? with
                | none => rw [h2] at hr2; simp at hr2
                | some x2 =>
                  rw [h2] at hr2; simp only [Option.map_some, Option.some.injEq] at hr2
                  split_ifs at hr1 with hx1
                  · subst hr1; simp [nd.NO_ROUTER6] at h1nz
                  · split_ifs at hr2 with hx2
                    · subst hr2; simp [nd.NO_ROUTER6] at h2nz
                    · subst hr1; subst hr2; exact inv.routers_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
            routers_eq := by
              intro a
              change (if a = ip6Of addr then none else q.nd.routers a) = _
              rw [routers_find?_remove s.nd.routers.val addr s1.nd.routers.val (routers_len_2 s.nd) (routers_len_2 s1.nd) hr_gets a, inv.routers_eq a]
            routers_fields := by
              intro r hr hnz; rw [hr_map] at hr; rw [hs1_eq]
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
              split_ifs at hnz ⊢ with hxa
              · simp [nd.NO_ROUTER6] at hnz
              · exact inv.routers_fields x hx hnz
            dests_nodup := by
              intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
              rw [hd_gets i hi] at hd1; rw [hd_gets j hj] at hd2
              cases h1 : s.nd.dests.val[i]? with
              | none => rw [h1] at hd1; simp at hd1
              | some x1 =>
                rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
                cases h2 : s.nd.dests.val[j]? with
                | none => rw [h2] at hd2; simp at hd2
                | some x2 =>
                  rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
                  split_ifs at hd1 with hx1
                  · subst hd1; simp [nd.NO_DEST6] at h1nz
                  · split_ifs at hd2 with hx2
                    · subst hd2; simp [nd.NO_DEST6] at h2nz
                    · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
            dests_nonmcast := by
              intro d hd hnz; rw [hd_map] at hd
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
              split_ifs at hnz ⊢ with hxa
              · simp [nd.NO_DEST6] at hnz
              · exact inv.dests_nonmcast x hx hnz
            dest_next_lt := by rw [hs1_nd]; exact inv.dest_next_lt
            dests_eq := by
              intro a
              change _root_.Link.Nd.Host.DestinationCache.dropRouter q.nd.dest (ip6Of addr) a = _
              rw [hd_map, dests_find?_drop_router s.nd.dests.val addr h0
                (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
              unfold _root_.Link.Nd.Host.DestinationCache.dropRouter; rw [inv.dests_eq a]
            vars_eq := by rw [hs1_nd]; exact inv.vars_eq
            mtu_bounds := by rw [hs1_nd]; exact inv.mtu_bounds
            retrans_bounds := by rw [hs1_nd]; exact inv.retrans_bounds
            reachable_bounds := by rw [hs1_nd]; exact inv.reachable_bounds
            enabled_eq := by rw [hs1_nd]; exact inv.enabled_eq
            enabled_inv := by rw [hs1_eq, hs1_nd]; exact inv.enabled_inv
            rs_len := by rw [hs1_eq, hs1_nd]; exact inv.rs_len
            rs_last := by rw [hs1_eq, hs1_nd]; exact inv.rs_last
            rs_solicit_at := by rw [hs1_nd]; exact inv.rs_solicit_at
            due_bound := by
              obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
              refine ⟨by rw [hs1_eq, hs1_nd]; exact d1, by rw [hs1_eq, hs1_nd]; exact d2,
                by rw [hs1_eq, hs1_nd]; exact d3, ?_⟩
              intro r hr hnz; rw [hr_map] at hr; rw [hs1_eq]
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
              split_ifs at hnz ⊢ with hxa
              · simp [nd.NO_ROUTER6] at hnz
              · exact d4 x hx hnz }
    obtain ⟨s1, hs1_exec, hs1_eq, hs1_keep, hinv1⟩ := hstep1
    -- Step 2: `actions.queued` (note: since `addr = 0 ∨ addr` multicast, `sol.ip.src` can NEVER equal `ip6Of addr` while non-unspecified!)
    let q1 : _root_.Link.Calls.State := { q with nd :=
      if actions.routers = .Remove then
        { q.nd with
          routers := fun x => if x = ip6Of addr then none else q.nd.routers x
          dest := q.nd.dest.dropRouter (ip6Of addr) }
      else q.nd }
    have hset_id : q.nd.setEntry s.now.val (ip6Of addr) none confBool = q.nd := by
      have hconf_f : confBool = false := by simp [confBool]
      unfold _root_.Link.Calls.NdState.setEntry
      simp only [hq_cache_none, Option.map_none, hconf_f, Bool.or_false, ne_eq, not_true_eq_false, decide_false, and_false, ↓reduceIte]
      have hca_eq : (fun a => if a = ip6Of addr then none else q.nd.cache a) = q.nd.cache := by
        funext a; split_ifs with ha
        · subst ha; exact hq_cache_none.symm
        · rfl
      have hns_eq : q.nd.owedNs.filter (fun p => if p.1 = ip6Of addr then false else true) = q.nd.owedNs := by
        rw [List.filter_eq_self]
        intro p hp; cases p with | mk a act =>
          simp only [ite_eq_right_iff, Bool.false_eq_true, imp_false]
          intro ha; subst ha; exact hnot_in_owedNs act hp
      have hsn_eq : (fun a => if a = ip6Of addr ∧ false = true then s.now.val else q.nd.since a) = q.nd.since := by
        funext a; simp
      have hst_eq : (fun a => if a = ip6Of addr ∧ false = true then 0 else q.nd.sent a) = q.nd.sent := by
        funext a; simp
      cases hnd : q.nd
      simp only [hnd] at hca_eq hns_eq hsn_eq hst_eq
      simp only [Option.any, Bool.and_false, Bool.or_self, hca_eq, hns_eq, hsn_eq, hst_eq]
    have hsol_nil : (LinkLayerNdRecv.readActions actions).filter (fun x => x == .multicastNs || x == .unicastNs) = [] := by
      unfold LinkLayerNdRecv.readActions
      cases actions.routers <;> cases actions.queued <;> simp [hsol_none]
    have hrm_iff : (LinkLayerNdRecv.readActions actions).contains .removeRouter = decide (actions.routers = .Remove) := by
      unfold LinkLayerNdRecv.readActions
      cases actions.routers <;> cases actions.queued <;> simp [hsol_none]
    have hunr_iff : (LinkLayerNdRecv.readActions actions).contains .addressUnreachable = decide (actions.queued = .Unreachable) := by
      unfold LinkLayerNdRecv.readActions
      cases actions.routers <;> cases actions.queued <;> simp [hsol_none]
    have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧ s1.owed_up_len = s.owed_up_len ∧
        s1.nd.cache = s.nd.cache ∧ s1.now = s.now ∧ s1.address = s.address := by
      rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- Step 2: `actions.queued`
    have hstep2 : ∃ s2 : ArrayLink,
        (do let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
            if b1 then do let (_, self3) ← Link.owe_up Mem s1 (OwedUp.Unreachable addr); discovery.Link.drop_owed_na_to Mem self3 addr
            else ok s1) = ok s2 ∧
        s2 = { s1 with
          owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
          owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
        s2.owed_len.val ≤ s.owed_len.val ∧
        (actions.queued ≠ .Unreachable → s2 = s1) ∧
        StateInv c s2 q_app := by
      cases hqq : actions.queued with
      | Keep | Send =>
        have hqa_eq : q_app = q1 := by
          dsimp only [q_app, q1, _root_.Link.Calls.NdState.act]
          rw [Option.map_none, hset_id, hsol_nil, hrm_iff, hunr_iff, hqq]
          cases actions.routers <;> simp
        refine ⟨s1, by simp, rfl, by rw [hs1_owed.2.2.1], fun _ => rfl, hqa_eq ▸ hinv1⟩
      | Unreachable =>
        have hup_lt : s1.owed_up_len.val < 16 := by rw [hs1_owed.2.2.2.2.2.1]; exact hup_space hqq
        obtain ⟨s3, hs3, hs3_st, hs3_len, hs3_eq, hs3_ring⟩ :=
          owe_up_spec s1 (OwedUp.Unreachable addr) (by rw [hs1_owed.2.2.2.2.1]; exact inv.owed_up_start_lt) hup_lt
        have hs3_ow : s3.owed = s1.owed ∧ s3.owed_start = s1.owed_start ∧ s3.owed_len = s1.owed_len := by
          rw [hs3_eq]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨s2, hs2, hs2_eq, hs2_st, hs2_len, hs2_ring⟩ :=
          drop_owed_na_to_spec s3 addr (by rw [hs3_ow.2.1, hs1_owed.2.1]; exact inv.owed_start_lt)
            (by rw [hs3_ow.2.2, hs1_owed.2.2.1]; exact inv.owed_len_le)
        let p_sol : _root_.Link.Calls.Solicited → Bool :=
          fun sol => !(sol.ip.src == ip6Of addr && !_root_.Link.Nd.isUnspecified sol.ip.src)
        have hqa_eq : q_app = { q1 with nd := { q1.nd with
            owedNa := q1.nd.owedNa.filter p_sol
            owedUp := q1.nd.owedUp ++ [.unreachable (ip6Of addr).toList] } } := by
          dsimp only [q_app, q1, _root_.Link.Calls.NdState.act, p_sol]
          rw [Option.map_none, hset_id, hsol_nil, hrm_iff, hunr_iff, hqq]
          cases actions.routers <;> simp [_root_.Link.Calls.pushOwedUp]
        obtain ⟨dr1, lv1, hp1, hd1, hl1⟩ := hinv1.owed_nd_rel
        have hnds_same : owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) =
            owedNds (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) := by
          rw [hs2_ring, owedNds_filter_nd_only, hs3_ow.1, hs3_ow.2.1, hs3_ow.2.2]
          rw [List.filter_eq_self]
          intro out hout
          obtain ⟨sol, -, hrel⟩ := list_forall2_mem_left hl1 hout
          by_contra hbad
          have hbad' : out.destination = addr ∧ out.destination ≠ nd.ALL_NODES := by
            have h1 : (out.destination == addr && out.destination != nd.ALL_NODES) = true := by
              cases hb : (out.destination == addr && out.destination != nd.ALL_NODES) <;> simp [hb] at hbad ⊢
            simpa only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using h1
          obtain ⟨hda, hne_all⟩ := hbad'
          obtain ⟨hnu, hsrc_eq⟩ := ndNaRel_non_allNodes_src hrel hne_all
          rcases not_and_or.mp hgood with h0 | hm_a
          · have : _root_.Link.Nd.isUnspecified sol.ip.src = true := by
              rw [← hsrc_eq, hda, Classical.not_not.mp h0, ip6Of_zero]; decide
            rw [this] at hnu; cases hnu
          · have hm_ip : _root_.Link.Nd.isMulticast (ip6Of addr) = true :=
              (isMulticast_ip6Of_iff addr).mpr (Classical.not_not.mp hm_a)
            rw [← hda, hsrc_eq] at hm_ip
            rw [hrel.2.2.2.2.2.2.2.2.2.2.1] at hm_ip; cases hm_ip
        have hlv_same : lv1.filter p_sol = lv1 := by
          rw [List.filter_eq_self]
          intro sol hsol
          obtain ⟨out, -, hrel⟩ := forall₂_mem_right hl1 hsol
          by_contra hbad
          have hbad' : sol.ip.src = ip6Of addr ∧ _root_.Link.Nd.isUnspecified sol.ip.src = false := by
            have h1 : (sol.ip.src == ip6Of addr && !_root_.Link.Nd.isUnspecified sol.ip.src) = true := by
              dsimp only [p_sol] at hbad
              cases hb : (sol.ip.src == ip6Of addr && !_root_.Link.Nd.isUnspecified sol.ip.src) <;> simp [hb] at hbad ⊢
            simpa only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] using h1
          obtain ⟨hsrc_a, hnu⟩ := hbad'
          rcases not_and_or.mp hgood with h0 | hm_a
          · have : _root_.Link.Nd.isUnspecified sol.ip.src = true := by
              rw [hsrc_a, Classical.not_not.mp h0, ip6Of_zero]; decide
            rw [this] at hnu; cases hnu
          · have hm_ip : _root_.Link.Nd.isMulticast (ip6Of addr) = true :=
              (isMulticast_ip6Of_iff addr).mpr (Classical.not_not.mp hm_a)
            rw [← hsrc_a, hrel.2.2.2.2.2.2.2.2.2.2.1] at hm_ip; cases hm_ip
        have hs2_s1 : s2 = { s1 with
            owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
            owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } := by rw [hs2_eq, hs3_eq]
        have hs2_up : s2.owed_up = s3.owed_up ∧ s2.owed_up_start = s3.owed_up_start ∧ s2.owed_up_len = s3.owed_up_len := by
          rw [hs2_eq]; exact ⟨rfl, rfl, rfl⟩
        refine ⟨s2, by simp only [Std.bind_ok, ↓reduceIte, hs3]; exact hs2, hs2_s1,
          by rw [hs3_ow.2.2, hs1_owed.2.2.1] at hs2_len; exact hs2_len, fun h => absurd rfl h, ?_⟩
        rw [hqa_eq]
        exact { hinv1 with
          medium := by rw [hs2_s1]; exact hinv1.medium
          station_hw := by rw [hs2_s1]; exact hinv1.station_hw
          station_mac := by rw [hs2_s1]; exact hinv1.station_mac
          station_timeout := by rw [hs2_s1]; exact hinv1.station_timeout
          keep_ms_eq := by rw [hs2_s1]; exact hinv1.keep_ms_eq
          transmits_eq := by rw [hs2_s1]; exact hinv1.transmits_eq
          dad_one := by rw [hs2_s1]; exact hinv1.dad_one
          loopback_s := by rw [hs2_s1]; exact hinv1.loopback_s
          clock_eq := by rw [hs2_s1]; exact hinv1.clock_eq
          addrs4_len := by rw [hs2_s1]; exact hinv1.addrs4_len
          addrs4_nodup := by rw [hs2_s1]; exact hinv1.addrs4_nodup
          addrs4_eq := by rw [hs2_s1]; exact hinv1.addrs4_eq
          nb_nodup := by rw [hs2_s1]; exact hinv1.nb_nodup
          nb_resolved_in_table := by rw [hs2_s1]; exact hinv1.nb_resolved_in_table
          table_in_nb := by rw [hs2_s1]; exact hinv1.table_in_nb
          table_pro := by rw [hs2_s1]; exact hinv1.table_pro
          asked_bound := by rw [hs2_s1]; exact hinv1.asked_bound
          nb_asked_le := by rw [hs2_s1]; exact hinv1.nb_asked_le
          unheld_le := by rw [hs2_s1]; exact hinv1.unheld_le
          arp_due_bound := by rw [hs2_s1]; exact hinv1.arp_due_bound
          nb_want_unicast := by rw [hs2_s1]; exact hinv1.nb_want_unicast
          owed_start_lt := hs2_st
          owed_len_le := by rw [hs3_ow.2.2, hs1_owed.2.2.1] at hs2_len; have := inv.owed_len_le; omega
          unresolved_owed_lt := by
            rw [hs2_ring, hs3_ow.1, hs3_ow.2.1, hs3_ow.2.2]
            exact Nat.lt_of_le_of_lt (unresolvedCount_filter_le _ _) hinv1.unresolved_owed_lt
          owed_arp_rel := by
            rw [hs2_ring, owedArps_filter_nd_only, hs3_ow.1, hs3_ow.2.1, hs3_ow.2.2]
            have ha : s2.address = s1.address := by rw [hs2_s1]
            rw [ha]; exact hinv1.owed_arp_rel
          owed_nd_rel := by
            refine ⟨dr1.filter p_sol, lv1, ?_, ?_, ?_⟩
            · rw [← hlv_same, ← List.filter_append]; exact List.Perm.filter p_sol hp1
            · intro x hx
              have h1 := hd1 x (List.mem_of_mem_filter hx)
              have hnow21 : s2.now = s1.now := by rw [hs2_s1]
              rcases h1 with hmd | ⟨h1a, h1b, h1c⟩
              · exact Or.inl hmd
              · exact Or.inr ⟨h1a, h1b, by rwa [hnow21]⟩
            · have ha : s2.address = s1.address := by rw [hs2_s1]
              rw [hnds_same, ha]
              exact hl1.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h
          owed_up_start_lt := by rw [hs2_up.2.1, hs3_st]; exact hinv1.owed_up_start_lt
          owed_up_len_le := by rw [hs2_up.2.2, hs3_len]; omega
          owed_up_eq := by
            have h1 := hinv1.owed_up_eq
            dsimp only at h1 ⊢
            rw [hs2_up.1, hs2_up.2.1, hs2_up.2.2, hs3_ring, List.map_append, List.map_singleton, h1]
            simp [readOwedUp, LinkLayerState.ip6Of_toList]
          own_len_le := by rw [hs2_s1]; exact hinv1.own_len_le
          own_nonzero := by rw [hs2_s1]; exact hinv1.own_nonzero
          own_nodup := by rw [hs2_s1]; exact hinv1.own_nodup
          own_eq := by rw [hs2_s1]; exact hinv1.own_eq
          dups_mem := by rw [hs2_s1]; exact hinv1.dups_mem
          own_dad_inv := by rw [hs2_s1]; exact hinv1.own_dad_inv
          own_refused_inv := by (try rw [hs2_s1]); exact hinv1.own_refused_inv
          active_count_lt := by rw [hs2_s1]; exact hinv1.active_count_lt
          cache_nodup := by rw [hs2_s1]; exact hinv1.cache_nodup
          cache_nonmcast := by rw [hs2_s1]; exact hinv1.cache_nonmcast
          cache_eq := by rw [hs2_s1]; exact hinv1.cache_eq
          cache_fields := by rw [hs2_s1]; exact hinv1.cache_fields
          owedNs_perm := by rw [hs2_s1]; exact hinv1.owedNs_perm
          nsTimes_bound := by rw [hs2_s1]; exact hinv1.nsTimes_bound
          ns_unheld_le := by rw [hs2_s1]; exact hinv1.ns_unheld_le
          lastAnyNs_le := by rw [hs2_s1]; exact hinv1.lastAnyNs_le
          ns_unheld_le_last := by rw [hs2_s1]; exact hinv1.ns_unheld_le_last
          cache_last_ns_le_last := by rw [hs2_s1]; exact hinv1.cache_last_ns_le_last
          retransChangedAt_le := by rw [hs2_s1]; exact hinv1.retransChangedAt_le
          routers_nodup := by rw [hs2_s1]; exact hinv1.routers_nodup
          routers_eq := by rw [hs2_s1]; exact hinv1.routers_eq
          routers_fields := by rw [hs2_s1]; exact hinv1.routers_fields
          dests_nodup := by rw [hs2_s1]; exact hinv1.dests_nodup
          dests_nonmcast := by rw [hs2_s1]; exact hinv1.dests_nonmcast
          dest_next_lt := by rw [hs2_s1]; exact hinv1.dest_next_lt
          dests_eq := by rw [hs2_s1]; exact hinv1.dests_eq
          vars_eq := by rw [hs2_s1]; exact hinv1.vars_eq
          mtu_bounds := by rw [hs2_s1]; exact hinv1.mtu_bounds
          retrans_bounds := by rw [hs2_s1]; exact hinv1.retrans_bounds
          reachable_bounds := by rw [hs2_s1]; exact hinv1.reachable_bounds
          enabled_eq := by rw [hs2_s1]; exact hinv1.enabled_eq
          enabled_inv := by rw [hs2_s1]; exact hinv1.enabled_inv
          rs_len := by rw [hs2_s1]; exact hinv1.rs_len
          rs_last := by rw [hs2_s1]; exact hinv1.rs_last
          rs_solicit_at := by rw [hs2_s1]; exact hinv1.rs_solicit_at
          due_bound := by rw [hs2_s1]; exact hinv1.due_bound }
    obtain ⟨s2, hs2_exec, hs2_eq, hs2_len_le, hs2_keep, hinv2⟩ := hstep2
    have hpl8 : nd.Nd.place Mem s2.nd addr = ok 8#usize :=
      hplace8 s2.nd (by rw [hs2_eq]; exact hs1_owed.2.2.2.2.2.2.1)
    have happ_ok : discovery.Link.apply6 Mem s s.now addr none actions confirmed = ok s2 := by
      unfold discovery.Link.apply6
      have h12 : (do
          let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
          let self1 ← if b then discovery.Link.remove_router Mem s addr else ok s
          let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
          if b1 then do let (_, self3) ← Link.owe_up Mem self1 (OwedUp.Unreachable addr); discovery.Link.drop_owed_na_to Mem self3 addr
          else ok self1) = ok s2 := by
        cases hrr : actions.routers <;> simp only [hrr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
        · rw [ok.injEq] at hs1_exec; subst hs1_exec; exact hs2_exec
        · rw [hs1_exec, Std.bind_ok]; exact hs2_exec
      have hlt_f : ¬ (8#usize < 8#usize) := by decide
      cases hrr : actions.routers <;> simp only [hrr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
      · rw [ok.injEq] at hs1_exec; subst hs1_exec
        cases hqq : actions.queued <;> simp only [hqq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hs2_exec ⊢
        · rw [ok.injEq] at hs2_exec; subst hs2_exec; rw [hpl8, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
        · rw [ok.injEq] at hs2_exec; subst hs2_exec; rw [hpl8, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
        · rw [hs2_exec, Std.bind_ok, hpl8, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
      · rw [hs1_exec, Std.bind_ok]
        cases hqq : actions.queued <;> simp only [hqq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hs2_exec ⊢
        · rw [ok.injEq] at hs2_exec; subst hs2_exec; rw [hpl8, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
        · rw [ok.injEq] at hs2_exec; subst hs2_exec; rw [hpl8, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
        · rw [hs2_exec, Std.bind_ok, hpl8, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
    refine ⟨s2, [], q_app, happ_ok, by rw [hs2_eq, hs1_eq], ?_, .nil rfl, by simp, hinv2⟩
    intro hno
    have hs1_id := hs1_keep (by rw [hno]; simp [nd.NO_ACTIONS])
    have hs2_id := hs2_keep (by rw [hno]; simp [nd.NO_ACTIONS])
    have heq : s2 = s := hs2_id.trans hs1_id
    subst heq
    exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, fun hq _ => hq⟩


/-! ## Section 3: `TimersQuiescent` preservation & `ndRecvDeps` -/

/-- Helper: if `StateInv c s q` and `q.nd.assigned a = true`, then `assigned_source ≠ 0`. -/
private theorem assigned_source_ne_zero_of_assigned {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hass : ∃ a, q.nd.assigned a = true) :
    ∃ src, nd.Nd.assigned_source Mem s.nd = ok src ∧ src ≠ 0#u128 := by
  obtain ⟨src, hsrc, -, hsrc_z⟩ :=
    assigned_source_spec s.nd inv.own_len_le (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
  refine ⟨src, hsrc, fun h0 => ?_⟩
  obtain ⟨a, ha⟩ := hass
  unfold _root_.Link.Calls.NdState.assigned at ha
  rw [inv.own_eq, List.any_eq_true] at ha
  obtain ⟨oa, hoa, hst⟩ := ha
  obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoa
  cases hos : o.state with
  | Duplicate => rw [hos] at hfm; cases hfm
  | Tentative => rw [hos] at hfm; cases hfm; simp at hst
  | Assigned => exact hsrc_z h0 o ho hos

/-- Helper: `dad_timer` either advances a due `Tentative` slot (when `owed_up_len < 16`)
or leaves `s` unchanged (and always leaves `s` unchanged when already quiescent). -/
theorem dad_timer_quiescent {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o)
    (htent : o.state = .Tentative) :
    ∃ s1 es1 q1,
      discovery.Link.dad_timer Mem s s.now at' = ok s1 ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
      (∀ e ∈ es1, LinkLayerNdCore.SilentAt c s.now.val e) ∧
      s1 = { s with
        nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
        owed_up := s1.owed_up, owed_up_len := s1.owed_up_len } ∧
      s.owed_up_len.val ≤ s1.owed_up_len.val ∧
      (∀ j < 4, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
      ((o.dad.sent.val = 1 → s.now.val < o.last.val + s.nd.retrans_ms.val) → s1 = s) ∧
      (∀ o1, s1.nd.own.val[at'.val]? = some o1 →
        o1.state = .Tentative → o1.dad.sent.val = 1 →
        s.now.val < o1.last.val + s1.nd.retrans_ms.val) ∧
      StateInv c s1 q1 := by
  obtain ⟨s1, es1, q1, hdt, hrun1, hsil1, hs1_eq, _, hq_core, hinv1⟩ := dad_timer_spec inv at' hat o ho htent
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
  have ho_sl : Slice.index_usize s.nd.own.to_slice at' = ok o := by
    obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have h1 : s.nd.own.val[at'.val]? = some o' := by
      rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at ho'v; rw [ho'v]
    rw [ho, Option.some.injEq] at h1; subst h1; exact ho'
  have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [inv.dad_one]; decide
  obtain ⟨v, hv_exec, hv_rfc⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.dad_done_rfc 1#u32 s.nd.retrans_ms o.last s.now o.dad)
  have hsent_le1 := (inv.own_dad_inv at'.val hat o ho htent).1
  have h1_u32 : (1#u32).val = 1 := rfl
  have hdt_u := hdt
  unfold discovery.Link.dad_timer at hdt_u
  simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho_sl, htent, lift, htr, hv_exec] at hdt_u
  have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
  cases hv : v with
  | Pending | Duplicate =>
    rw [hv] at hdt_u; simp only [Std.bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdt_u
    subst s1
    refine ⟨s, es1, q1, hdt, hrun1, hsil1, rfl, le_refl _, fun _ _ _ => rfl, fun _ => rfl, ?_, hinv1⟩
    intro o1 ho1 ht1 hs1
    rcases hq_core o1 ho1 ht1 with h0 | hlt <;> omega
  | Unique =>
    rw [hv] at hv_rfc hdt_u
    have hdone : o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := by
      dsimp only [_root_.Link.Nd.Host.dadDone] at hv_rfc
      rw [h1_u32] at hv_rfc
      split_ifs at hv_rfc with hcond
      exact hcond
    simp only [Std.bind_ok, bind_tc_ok, ↓reduceIte, mem_own_mut, array_as_mut_eq] at hdt_u
    obtain ⟨⟨om, hbm⟩, him, homv, hbmv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    let o_asg1 : nd.Own := { om with state := nd.OwnState.Assigned }
    let own_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hbm o_asg1)
    have hown_mid_val : own_mid.val = s.nd.own.val.set at'.val o_asg1 := by
      have hb : (hbm o_asg1).val = s.nd.own.val.set at'.val o_asg1 := by
        rw [hbmv, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val s.nd.own (hbm o_asg1) (by rw [hb, List.length_set, hown4]; rfl)).trans hb
    have hown_mid_len : own_mid.val.length = 4 := own_mid.property
    obtain ⟨⟨om2, hbm2⟩, him2, hom2v, hbm2v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec own_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown_mid_len]; exact hat4))
    let o_asg2 : nd.Own := { om2 with deadline := core.num.U64.MAX }
    let own1 : Std.Array nd.Own 4#usize := arrayMutBack own_mid (hbm2 o_asg2)
    have hown1_val : own1.val = own_mid.val.set at'.val o_asg2 := by
      have hb : (hbm2 o_asg2).val = own_mid.val.set at'.val o_asg2 := by
        rw [hbm2v, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val own_mid (hbm2 o_asg2) (by rw [hb, List.length_set, hown_mid_len]; rfl)).trans hb
    let s_pre : ArrayLink := { s with nd := { s.nd with own := own1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
    obtain ⟨_, s_fin, howe, -, -, hsfin_mono, hsfin_eq, -⟩ :=
      owe_up_any_spec s_pre (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned o.address))
        inv.owed_up_start_lt inv.owed_up_len_le
    have hfin_eq : s_fin = s1 := by
      dsimp only [own_mid, o_asg1, o_asg2, own1, s_pre] at him2 howe
      simp only [him, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, him2, lift, howe, ok.injEq] at hdt_u
      exact hdt_u
    subst hfin_eq
    have hsfin_own : s_fin.nd.own = own1 := by rw [hsfin_eq]
    refine ⟨s_fin, es1, q1, hdt, hrun1, hsil1, hs1_eq, hsfin_mono, ?_, ?_, ?_, hinv1⟩
    · intro j hj4 hjne
      rw [hsfin_own, hown1_val, List.getElem?_set_ne (Ne.symm hjne), hown_mid_val, List.getElem?_set_ne (Ne.symm hjne)]
    · intro hq; have := hq hdone.1; omega
    · intro o1 ho1 ht1 hs1
      rw [hs1_ret]; rcases hq_core o1 ho1 ht1 with h0 | hlt <;> omega

/-- Loop invariant for `timers_loop0`: establishes DAD quiescence (when `owed_up_len < 16`)
and proves `timers_loop0` is a complete no-op when DAD timers are already quiescent. -/
theorem timers_loop0_quiescent {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State),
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
           s'.unheld_since, s'.arp_due) ∧
        s' = { s with
          nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        (∀ j < at'.val, s'.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        (∀ j, at'.val ≤ j → j < s'.nd.own_len.val →
          ∀ o, s'.nd.own.val[j]? = some o → o.state = .Tentative → o.dad.sent.val = 1 →
            s.now.val < o.last.val + s'.nd.retrans_ms.val) ∧
        ((∀ j, at'.val ≤ j → j < s.nd.own_len.val →
          ∀ o, s.nd.own.val[j]? = some o → o.state = .Tentative → o.dad.sent.val = 1 →
            s.now.val < o.last.val + s.nd.retrans_ms.val) → s' = s) ∧
        StateInv c s' q' := by
  intro k; induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, rfl, le_refl _, fun _ _ => rfl, fun j hj1 hj2 => by omega, fun _ => rfl, inv⟩
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv at' hle hdiff
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ (s1 : ArrayLink) (es1 : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State),
        (if (match o.state with | .Tentative => true | .Assigned => false | .Duplicate => false) && (o.deadline ≤ s.now)
         then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        (∀ j < 4, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        ((o.state = .Tentative → o.dad.sent.val = 1 → s.now.val < o.last.val + s.nd.retrans_ms.val) → s1 = s) ∧
        (∀ o1, s1.nd.own.val[at'.val]? = some o1 →
          o1.state = .Tentative → o1.dad.sent.val = 1 → s.now.val < o1.last.val + s1.nd.retrans_ms.val) ∧
        StateInv c s1 q1 := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, hdt, -, -, hs1_eq, hup1, hoth1, hnoop1, hq1, hinv1⟩ :=
            dad_timer_quiescent inv at' hlt_nat o ho_get hst
          refine ⟨s1, es1, q1, ?_, hs1_eq, hup1, hoth1, fun h => hnoop1 (h rfl), hq1, hinv1⟩
          have hd : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [hd, Bool.and_self, ↓reduceIte]; exact hdt
        · have hd : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          refine ⟨s, [], q, by simp only [hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte],
            rfl, le_refl _, fun _ _ _ => rfl, fun _ => rfl, ?_, inv⟩
          intro o1 ho1 ht1 hs1
          rw [ho_get, Option.some.injEq] at ho1; subst ho1
          have hdl_eq := (inv.own_dad_inv at'.val hlt_nat o ho_get hst).2.2.2.2 hs1
          have hact_le := activeAt_le (o.last.val + s.nd.retrans_ms.val)
          have hlt_dl : s.now.val < o.deadline.val := by
            by_contra hge; exact hdl (by scalar_tac)
          omega
      | Assigned | Duplicate =>
        refine ⟨s, [], q, by simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte],
          rfl, le_refl _, fun _ _ _ => rfl, fun _ => rfl, ?_, inv⟩
        intro o1 ho1 ht1
        rw [ho_get, Option.some.injEq] at ho1; subst ho1; rw [hst] at ht1; cases ht1
    obtain ⟨s1, es1, q1, hs1_exec, hs1_eq, hup1, hoth1, hnoop1, hq1, hinv1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_own_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hs'_eq, hup2, hprev2, hq2, hnoop2, hinv'⟩ :=
      ih hinv1 at1 (by rw [hs1_own_len]; omega) (by rw [hs1_own_len]; omega)
    have hs'_ret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq, hs1_ret]
    refine ⟨s', es1 ++ es2, q', ?_, by rw [hs'_eq, hs1_eq], Nat.le_trans hup1 hup2, ?_, ?_, ?_, hinv'⟩
    · rw [discovery.Link.timers_loop0, ite_eq_left hlt]
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok, ho]
      cases hst : o.state <;> simp only [hst, Std.bind_ok, bind_tc_ok] at hs1_exec ⊢ <;>
        rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now] <;> exact hloop2
    · intro j hj
      have hj4 : j < 4 := by omega
      rw [hprev2 j (by omega), hoth1 j hj4 (by omega)]
    · intro j hj1 hj2 o' ho' ht' hs'
      by_cases hje : j = at'.val
      · subst hje
        rw [hprev2 at'.val (by omega)] at ho'
        rw [hs'_ret, ← hs1_ret]
        exact hq1 o' ho' ht' hs'
      · exact hs1_now ▸ hq2 j (by omega) hj2 o' ho' ht' hs'
    · intro hall
      have hs1_id : s1 = s := hnoop1 (hall at'.val (le_refl _) hlt_nat o ho_get)
      subst hs1_id
      exact hnoop2 (fun j hj1 hj2 => hall j (by omega) hj2)

/-- Pure invariant preserved by every step of `timers_loop1`, needing no `q : State`. -/
def CachePure (s : ArrayLink) : Prop :=
  0 < s.nd.retrans_ms.val ∧ 0 < s.nd.reachable_ms.val ∧
  s.nd.own_len.val ≤ 4 ∧
  s.owed_start.val < 8 ∧ s.owed_len.val ≤ 8 ∧
  s.owed_up_start.val < 16 ∧ s.owed_up_len.val ≤ 16 ∧
  (∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
    s.nd.cache.val[i]? = some n1 → s.nd.cache.val[j]? = some n2 →
    n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
    n.want_ns = .Nothing → n.deadline.val = cacheDeadline s.nd n) ∧
  (∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)

theorem cachePure_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : CachePure s :=
  ⟨by have := inv.retrans_bounds.1; omega,
   by have := inv.reachable_bounds.1; omega,
   inv.own_len_le,
   inv.owed_start_lt, inv.owed_len_le,
   inv.owed_up_start_lt, inv.owed_up_len_le,
   inv.cache_nodup,
   fun n hn hnz _ => (inv.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1,
   fun n hn hnz hwn => ((inv.cache_fields n hn hnz).2.2.2.2.2.2.1 hwn).2⟩

/-- Pure loop preservation for `resolve_owed_na_loop`: leaves every non-`owed` field unchanged
and preserves `owed_start < 8` and `owed_len ≤ 8`. -/
private theorem resolve_owed_na_loop_pure (dst : U128) (link : Std.Array U8 6#usize) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 → k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val ≤ m →
      ∃ s' : ArrayLink,
        discovery.Link.resolve_owed_na_loop Mem s s.now dst link 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len,
              s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
              s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
              s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val := by
  intro m; induction m with
  | zero =>
    intro s k hs hlen hk hm
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    refine ⟨s, ?_, rfl, hs, le_refl _⟩
    rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ m ih =>
    intro s k hs hlen hk hm
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    by_cases hlt : k < s.owed_len
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      have hkl : k.val < s.owed_len.val := hlt
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize (by omega) (by omega) (by decide)
      have hidx8 : idx.val < 8 := by rw [h8v] at hidxv; omega
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
      rw [hidx, Std.bind_ok]
      simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hitem]
      cases item with
      | Arp _ =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        have hk1e : k1.val = k.val + 1 := by simpa using hk1v
        obtain ⟨s', hs', hs'_eq, hst', hlen'⟩ := ih s k1 hs hlen (by omega) (by omega)
        exact ⟨s', by rw [hk1, Std.bind_ok]; exact hs', hs'_eq, hst', hlen'⟩
      | Nd out =>
        by_cases hdeq : out.destination = dst
        · simp only [hdeq, ↓reduceIte]
          have hexp : ∃ (w : When) (expired : Bool),
              (match out.anycast_at with
               | When.Never => ok (When.Never, false)
               | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; let e ← elapsed s.now t i; ok (out.anycast_at, e)) =
              ok (w, expired) := by
            cases hat : out.anycast_at with
            | Never => exact ⟨When.Never, false, rfl⟩
            | At t =>
              obtain ⟨c1, hc1, -⟩ := LinkStationSend.ok_of_spec
                (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
                  (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; scalar_tac))
              exact ⟨When.At t, decide (t.val + c1.val ≤ s.now.val), by simp [hc1, elapsed_spec]⟩
          obtain ⟨w, expired, hexp_eq⟩ := hexp
          cases hexp_b : expired with
          | true =>
            obtain ⟨_, s1, hpop, hs1_st, hs1_len, hs1_eq, -, -⟩ := pop_owed_spec s k hs hlen hkl
            have hs1_now : s1.now = s.now := by rw [hs1_eq]
            obtain ⟨s', hs', hs'_eq, hst', hlen'⟩ := ih s1 k hs1_st (by omega) (by omega) (by omega)
            refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], hst', by omega⟩
            refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
            simp only [bind_tc_ok, hexp_b, ↓reduceIte, hpop, Std.bind_ok, ← hs1_now]; exact hs'
          | false =>
            obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx
                (Owed.Nd { out with destination := dst, «to» := link, anycast_at := w, target_link := .Known })
                (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
            let s1 : ArrayLink := { s with owed := arrayMutBack s.owed sl2 }
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
            have hk1e : k1.val = k.val + 1 := by simpa using hk1v
            obtain ⟨s', hs', hs'_eq, hst', hlen'⟩ := ih s1 k1 hs hlen (by change k1.val ≤ s.owed_len.val; omega) (by change s.owed_len.val - k1.val ≤ m; omega)
            refine ⟨s', ?_, by rw [hs'_eq], hst', hlen'⟩
            refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
            simp only [bind_tc_ok, uncurry_apply_pair, hexp_b, Bool.false_eq_true, ↓reduceIte, mem_owed_mut, array_as_mut_eq,
              Std.bind_ok, hsl2, hk1]
            exact hs'
        · simp only [hdeq, ↓reduceIte]
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1e : k1.val = k.val + 1 := by simpa using hk1v
          obtain ⟨s', hs', hs'_eq, hst', hlen'⟩ := ih s k1 hs hlen (by omega) (by omega)
          exact ⟨s', by rw [hk1, Std.bind_ok]; exact hs', hs'_eq, hst', hlen'⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      exact ⟨s, rfl, rfl, hs, le_refl _⟩

theorem resolve_owed_na_pure (s : ArrayLink) (dst : U128) (en : nd.Entry)
    (hs : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ s' : ArrayLink,
      discovery.Link.resolve_owed_na Mem s s.now dst en = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val := by
  unfold discovery.Link.resolve_owed_na
  by_cases hinc : en.reach = .Incomplete
  · exact ⟨s, by simp [hinc], rfl, hs, le_refl _⟩
  · have hmatch : (match en.reach with
        | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false
        | .Delay => ok false | .Probe => ok false) = ok false := by
      cases h : en.reach <;> simp [h] at hinc ⊢
    by_cases hskip : s.owed_len = 0#usize ∨ dst = nd.ALL_NODES
    · refine ⟨s, ?_, rfl, hs, le_refl _⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      rcases hskip with h0 | hall
      · simp [h0]
      · simp [hall]
    · have hne1 : s.owed_len ≠ 0#usize := fun h => hskip (Or.inl h)
      have hne2 : dst ≠ nd.ALL_NODES := fun h => hskip (Or.inr h)
      have hlen8 : s.owed.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
      obtain ⟨s', hs', hs'_eq, hst', hlen'⟩ :=
        resolve_owed_na_loop_pure dst en.link s.owed_len.val s 0#usize hs hlen (Nat.zero_le _) (by simp)
      refine ⟨s', ?_, hs'_eq, hst', hlen'⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      simp [hne1, hne2, mem_owed_ref, array_as_ref_eq, hlen8, hs']

/-- Helper: pure `assigned_source` evaluation (only needs `own_len ≤ 4`). -/
theorem assigned_source_pure (n : ArrayNd) (hle : n.own_len.val ≤ 4) :
    ∃ asrc : U128, nd.Nd.assigned_source Mem n = ok asrc := by
  obtain ⟨sl, hsl, -, -⟩ := owned_spec n hle
  have hloop : ∀ (k : Nat) (i : Usize), sl.val.length - i.val = k → i.val ≤ sl.val.length →
      ∃ r, nd.Nd.assigned_source_loop sl i = ok r := by
    intro k; induction k with
    | zero => intro i hk hle; refine ⟨0#u128, ?_⟩; rw [nd.Nd.assigned_source_loop.eq_1]; simp [show ¬ (i < sl.len) by simp [Slice.len, Slice.length]; scalar_tac]
    | succ k ih =>
      intro i hk hle; rw [nd.Nd.assigned_source_loop.eq_1]
      have hlt : i < sl.len := by simp [Slice.len, Slice.length]; scalar_tac
      rw [ite_eq_left hlt]
      obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl i (by simp [Slice.length]; omega))
      rw [ho, Std.bind_ok]
      cases o.state
      · obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        obtain ⟨r, hr⟩ := ih i1 (by scalar_tac) (by scalar_tac); exact ⟨r, by simp [hi1, hr]⟩
      · exact ⟨o.address, by simp⟩
      · obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        obtain ⟨r, hr⟩ := ih i1 (by scalar_tac) (by scalar_tac); exact ⟨r, by simp [hi1, hr]⟩
  unfold nd.Nd.assigned_source; rw [hsl, Std.bind_ok]
  exact hloop sl.val.length 0#usize (by simp) (Nat.zero_le _)

/-- Pure slot-preservation & postcondition lemma for `apply6` when `n` already sits at `place < 8`
and `actions.routers = .Keep`, `confirmed = .No` (the exact shape called by `neighbour_timer`). -/
theorem apply6_existing_slot_pure (s : ArrayLink) (hcp : CachePure s)
    (place : Usize) (hpl8 : place.val < 8)
    (n : nd.Neighbour6) (hn_get : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hn_wn0 : n.want_ns = .Nothing)
    (after : Option nd.Entry) (actions : nd.Actions)
    (hrr : actions.routers = .Keep)
    (hup_sp : actions.queued = .Unreachable → s.owed_up_len.val ≤ 16)
    (hsol_ok : (actions.solicit = .Multicast → ∃ en, after = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en, after = some en ∧ en.reach = .Probe))
    (hinc_sol : ∀ en, after = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
      en.reach ≠ n.entry.reach → actions.solicit ≠ .Nothing) :
    ∃ s1 : ArrayLink,
      discovery.Link.apply6 Mem s s.now n.address after actions discovery.Confirmed.No = ok s1 ∧
      CachePure s1 ∧
      s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s.owed_up_len.val ≤ s1.owed_up_len.val ∧
      (actions.queued = .Unreachable → s.owed_up_len.val < 16 → s1.owed_up_len.val = s.owed_up_len.val + 1) ∧
      (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (after = none → s1.nd.cache.val[place.val]? = some nd.NO_NEIGHBOUR6) ∧
      (∀ en, after = some en →
        ∃ nb1, s1.nd.cache.val[place.val]? = some nb1 ∧
          nb1.address = n.address ∧ nb1.entry = en ∧
          ((en.reach ≠ n.entry.reach ∨ actions.solicit ≠ .Nothing) → nb1.since = s.now) ∧
          (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → nb1.want_ns = .Nothing)) := by
  obtain ⟨hret_pos, hreach_pos, hown_le, host_lt, holen_le, houst_lt, houlen_le, hnodup, hdl_inv, hwn_inv⟩ := hcp
  have hstep2 : ∃ s2 : ArrayLink,
      (do
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then do let (_, self3) ← Link.owe_up Mem s (OwedUp.Unreachable n.address); discovery.Link.drop_owed_na_to Mem self3 n.address
        else ok s) = ok s2 ∧
      s2 = { s with
        owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
        owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
      s2.owed_start.val < 8 ∧ s2.owed_len.val ≤ 8 ∧
      s2.owed_up_start.val < 16 ∧ s2.owed_up_len.val ≤ 16 ∧
      s.owed_up_len.val ≤ s2.owed_up_len.val ∧
      (actions.queued = .Unreachable → s.owed_up_len.val < 16 → s2.owed_up_len.val = s.owed_up_len.val + 1) := by
    cases hqq : actions.queued with
    | Keep | Send => exact ⟨s, by simp, rfl, host_lt, holen_le, houst_lt, houlen_le, le_refl _, fun h => by cases h⟩
    | Unreachable =>
      have hle16 := hup_sp hqq
      obtain ⟨_, s3, hs3, hs3_st, hs3_len, hs3_mono, hs3_eq, -⟩ :=
        owe_up_any_spec s (OwedUp.Unreachable n.address) houst_lt hle16
      have hs3_ow : s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len := by rw [hs3_eq]; exact ⟨rfl, rfl⟩
      obtain ⟨s2, hs2, hs2_eq, hs2_st, hs2_len, -⟩ :=
        drop_owed_na_to_spec s3 n.address (by rw [hs3_ow.1]; exact host_lt) (by rw [hs3_ow.2]; exact holen_le)
      refine ⟨s2, by simp only [Std.bind_ok, ↓reduceIte, hs3]; exact hs2,
        by rw [hs2_eq, hs3_eq], hs2_st, by rw [hs3_ow.2] at hs2_len; omega,
        by rw [hs2_eq, hs3_st]; exact houst_lt, by rw [hs2_eq]; exact hs3_len,
        by rw [hs2_eq]; exact hs3_mono, fun _ hlt16 => by
          obtain ⟨s3', hs3', -, hs3'_len, -, -⟩ := owe_up_spec s (OwedUp.Unreachable n.address) houst_lt hlt16
          rw [hs3', ok.injEq, Prod.mk.injEq] at hs3
          rw [hs2_eq, ← hs3.2, hs3'_len]⟩
  obtain ⟨s2, hs2_exec, hs2_eq, hs2_ost, hs2_olen, hs2_ust, hs2_ulen, hs2_up_mono, hs2_up_unr⟩ := hstep2
  have hs2_nd : s2.nd = s.nd := by rw [hs2_eq]
  have hs2_now : s2.now = s.now := by rw [hs2_eq]
  obtain ⟨at0, hat0, hat0_le, -, hat0_lt, hat0_ne⟩ := place_spec s2.nd n.address
  have hat0_eq : at0 = place := by
    apply UScalar.eq_of_val_eq
    by_contra hne
    by_cases hlt : at0.val < 8
    · obtain ⟨hnbz, nb, hnb_get, hnb_a⟩ := hat0_lt hlt
      rw [hs2_nd] at hnb_get
      exact absurd hnb_a (hnodup at0.val place.val hlt hpl8 hne nb n hnb_get hn_get (hnb_a ▸ hnbz) hnz)
    · have hat0_8 : at0.val = 8 := by omega
      exact hat0_ne hnz place.val (by omega) n (by rw [hs2_nd]; exact hn_get) rfl
  rw [hat0_eq] at hat0
  cases after with
  | none =>
    have hlt_pl : place < 8#usize := hpl8
    obtain ⟨ev, hev, hevv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s2.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld ev.last_ns } }
    have hnote : discovery.Link.note_ns_evicted Mem s2 ev.last_ns = ok s3 := note_ns_evicted_spec s2 ev.last_ns
    obtain ⟨sl5, hsl5, hsl5v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s3.nd.cache.to_slice place nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl5
    have hc_val : c_arr.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
      have hb : sl5.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
        rw [hsl5v, slice_set_val, Array.val_to_slice]; change s2.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 = _; rw [hs2_nd]
      exact (arrayMutBack_val s3.nd.cache sl5 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
    let s1 : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr } }
    have happ_ok : discovery.Link.apply6 Mem s s.now n.address none actions discovery.Confirmed.No = ok s1 := by
      unfold discovery.Link.apply6
      simp only [hrr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      have h2_eq : (do
          let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
          let self2 ← if b1 then do let (_, self3) ← Link.owe_up Mem s (OwedUp.Unreachable n.address); discovery.Link.drop_owed_na_to Mem self3 n.address else ok s
          let at0 ← nd.Nd.place Mem self2.nd n.address
          let i ← nd.Nd.cache_len Mem self2.nd
          if at0 < i then do
            let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref self2.nd.cache
            let evicted ← Slice.index_usize s_ at0
            let self3 ← discovery.Link.note_ns_evicted Mem self2 evicted.last_ns
            let (s4, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut self3.nd.cache
            let s5 ← Slice.update s4 at0 nd.NO_NEIGHBOUR6
            ok { self3 with nd := { self3.nd with cache := as_mut_back s5 } }
          else ok self2) = ok s1 := by
        have htail : (do
            let at0 ← nd.Nd.place Mem s2.nd n.address
            let i ← nd.Nd.cache_len Mem s2.nd
            if at0 < i then do
              let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s2.nd.cache
              let evicted ← Slice.index_usize s_ at0
              let self3 ← discovery.Link.note_ns_evicted Mem s2 evicted.last_ns
              let (s4, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut self3.nd.cache
              let s5 ← Slice.update s4 at0 nd.NO_NEIGHBOUR6
              ok { self3 with nd := { self3.nd with cache := as_mut_back s5 } }
            else ok s2) = ok s1 := by
          simp only [hat0, cache_len_eq, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ite_eq_left hlt_pl,
            mem_cache_ref, array_as_ref_eq, hev, hnote, mem_cache_mut, array_as_mut_eq, hsl5, s1, c_arr]
        cases hqq : actions.queued <;>
          simp only [hqq, Std.bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at hs2_exec ⊢
        · rw [ok.injEq] at hs2_exec; subst hs2_exec; exact htail
        · rw [ok.injEq] at hs2_exec; subst hs2_exec; exact htail
        · rw [hs2_exec, Std.bind_ok]; exact htail
      exact h2_eq
    have hs1_c : s1.nd.cache = c_arr := rfl
    refine ⟨s1, happ_ok, ?_, hs2_now, by simp [s1, s3, hs2_nd], by simp [s1, s3, hs2_nd],
      by simp [s1, s3, hs2_nd], by simp [s1, s3, hs2_nd], hs2_up_mono, hs2_up_unr,
      fun j hj hjne => by rw [hs1_c, hc_val, List.getElem?_set_ne (Ne.symm hjne)],
      fun _ => by rw [hs1_c, hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)],
      fun _ h => by cases h⟩
    refine ⟨by simp [s1, s3, hs2_nd, hret_pos], by simp [s1, s3, hs2_nd, hreach_pos],
      by simp [s1, s3, hs2_nd, hown_le], hs2_ost, hs2_olen, hs2_ust, hs2_ulen, ?_, ?_, ?_⟩
    · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      rw [hs1_c, hc_val] at hn1 hn2
      by_cases hip : i = place.val
      · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1; simp [nd.NO_NEIGHBOUR6] at h1nz
      · by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2; simp [nd.NO_NEIGHBOUR6] at h2nz
        · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
          exact hnodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
    · intro nb hnb hnbz hnbw; rw [hs1_c, hc_val] at hnb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      by_cases hjp : j = place.val
      · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
      · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
        have hcd : cacheDeadline s1.nd (s.nd.cache.val[j]'(by simpa using hj)) = cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by
          unfold cacheDeadline; simp [s1, s3, hs2_nd]
        rw [hcd]; exact hdl_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
    · intro nb hnb hnbz hnbw; rw [hs1_c, hc_val] at hnb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      by_cases hjp : j = place.val
      · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
      · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwn_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
  | some en =>
    have hne8 : place ≠ 8#usize := fun h => by have : place.val = 8 := congrArg UScalar.val h; omega
    obtain ⟨bef, hbef, hbefv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s2.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hbef_eq : bef = n := by
      have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8 : place.val < s.nd.cache.val.length)
      rw [hn_get] at h; simp only [Array.val_to_slice, hs2_nd] at hbefv; rw [hbefv]; exact Option.some.inj h.symm
    rw [hbef_eq] at hbef
    let moved : Bool := !decide (n.entry.reach = en.reach)
    let want_ns1 : nd.Solicit := match actions.solicit with | .Nothing => if moved then .Nothing else n.want_ns | x => x
    let re_solicit : Bool := !moved && (match actions.solicit with | .Nothing => false | _ => true)
    have hdl_comp : ∃ dl_new : U64,
        (match en.reach with
         | .Incomplete => ok (s2, core.num.U64.MAX)
         | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s2.nd.reachable_ms); let i7 ← discovery.active_at i6; ok (s2, i7)
         | .Stale => ok (s2, core.num.U64.MAX)
         | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); let i7 ← discovery.active_at i6; ok (s2, i7)
         | .Probe => ok (s2, core.num.U64.MAX)) = ok (s2, dl_new) ∧
        (en.reach = .Incomplete → dl_new = core.num.U64.MAX) ∧
        (en.reach = .Stale → dl_new = core.num.U64.MAX) ∧
        (en.reach = .Probe → dl_new = core.num.U64.MAX) ∧
        (en.reach = .Reachable → dl_new.val = activeAt (s.now.val + s.nd.reachable_ms.val)) ∧
        (en.reach = .Delay → dl_new.val = activeAt (s.now.val + 5000)) := by
      cases hrc : en.reach with
      | Incomplete | Stale | Probe => exact ⟨core.num.U64.MAX, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, (fun h => by cases h), (fun h => by cases h)⟩
      | Reachable =>
        obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
        refine ⟨dl, by simp [lift, hs2_nd, hdl], (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          fun _ => by rw [hdlv, u64_saturating_add_val]; unfold activeAt; have := u64_max_nat; omega, (fun h => by cases h)⟩
      | Delay =>
        obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
        have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
        refine ⟨dl, by simp [lift, hdl], (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), fun _ => by rw [hdlv, u64_saturating_add_val, h5000]; unfold activeAt; have := u64_max_nat; omega⟩
    obtain ⟨dl_new, hdl_exec, hdl_inc, hdl_st, hdl_prb, hdl_rch, hdl_dly⟩ := hdl_comp
    let p0 : nd.Neighbour6 :=
      if moved || re_solicit then
        { address := n.address, entry := en, since := s.now, deadline := dl_new,
          sent := if moved then 0#u8 else n.sent, want_ns := want_ns1, last_ns := n.last_ns }
      else
        { address := n.address, entry := en, since := n.since, deadline := n.deadline,
          sent := n.sent, want_ns := want_ns1, last_ns := n.last_ns }
    -- Evaluate `finish_apply6 Mem s2 s.now place p0`
    obtain ⟨asrc', hasrc'⟩ := assigned_source_pure s2.nd (by rw [hs2_nd]; exact hown_le)
    obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
    have hdl_ns_val : dl_ns.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
      rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
    let p1 : nd.Neighbour6 :=
      if (match p0.want_ns with | .Nothing => false | _ => true) && decide (asrc' = 0#u128) then
        { p0 with
          since := s.now
          deadline := match en.reach with | .Incomplete | .Probe => dl_ns | _ => p0.deadline
          sent := core.num.U8.saturating_add p0.sent 1#u8
          want_ns := .Nothing }
      else p0
    obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s2.nd.cache.to_slice place p1 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s2.nd.cache sl3
    have hc_val : c_arr.val = s.nd.cache.val.set place.val p1 := by
      have hb : sl3.val = s.nd.cache.val.set place.val p1 := by
        rw [hsl3v, slice_set_val, Array.val_to_slice, hs2_nd]
      exact (arrayMutBack_val s2.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
    let s4_pre : ArrayLink := { s2 with nd := { s2.nd with cache := c_arr } }
    let s4 : ArrayLink := { s4_pre with due := if p1.deadline < s4_pre.due then p1.deadline else s4_pre.due }
    have hsch1 : Link.schedule Mem s4_pre p1.deadline = ok s4 := schedule_spec s4_pre p1.deadline
    have hsch2 : ∃ s5 : ArrayLink,
        (do
          let b1 ← match p1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
          if b1 then ok s4 else do let i4 ← discovery.Link.ns_ready_at Mem s4 p0.last_ns; let i5 ← discovery.active_at i4; Link.schedule Mem s4 i5) = ok s5 ∧
        s5 = { s4 with due := s5.due } := by
      cases p1.want_ns with
      | Nothing => exact ⟨s4, by simp, rfl⟩
      | Multicast | Unicast =>
        obtain ⟨r, hr, -⟩ := LinkLayerNdCore.ns_ready_at_spec s4 p0.last_ns
        obtain ⟨rd, hrd, -, _⟩ := active_at_val r
        exact ⟨{ s4 with due := if rd < s4.due then rd else s4.due },
          by simp [hr, hrd, schedule_spec], rfl⟩
    obtain ⟨s5, hs5_exec, hs5_eq⟩ := hsch2
    obtain ⟨s1, hs1_res, hs1_eq, hs1_ost, hs1_olen⟩ :=
      resolve_owed_na_pure s5 n.address p1.entry (by rw [hs5_eq]; exact hs2_ost) (by rw [hs5_eq]; exact hs2_olen)
    have hp0_addr : p0.address = n.address := by dsimp only [p0]; split_ifs <;> rfl
    have hp0_entry : p0.entry = en := by dsimp only [p0]; split_ifs <;> rfl
    have hp1_addr : p1.address = n.address := by dsimp only [p1]; split_ifs <;> exact hp0_addr
    have hp1_entry : p1.entry = en := by dsimp only [p1]; split_ifs <;> exact hp0_entry
    have hfin_ok : discovery.Link.finish_apply6 Mem s2 s.now place p0 = ok s1 := by
      unfold discovery.Link.finish_apply6
      have hfin_after : (do
          let (s1_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s2.nd.cache
          let s2_ ← Slice.update s1_ place p1
          let self1 ← Link.schedule Mem { s2 with nd := { s2.nd with cache := as_mut_back s2_ } } p1.deadline
          let b1 ← match p1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
          let self2 ← if b1 then ok self1 else do let i4 ← discovery.Link.ns_ready_at Mem self1 p0.last_ns; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
          discovery.Link.resolve_owed_na Mem self2 s.now p0.address p1.entry) = ok s1 := by
        dsimp only [s4_pre, c_arr] at hsch1
        simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hsl3, hsch1]
        have hs5_now : s5.now = s.now := by rw [hs5_eq]; exact hs2_now
        cases hpw1 : p1.want_ns <;>
          simp only [hpw1, Std.bind_ok, bind_tc_ok, ↓reduceIte, Bool.false_eq_true] at hs5_exec ⊢
        · rw [ok.injEq] at hs5_exec; subst hs5_exec; rw [hp0_addr, ← hs5_now]; exact hs1_res
        · rw [hs5_exec, Std.bind_ok, hp0_addr, ← hs5_now]; exact hs1_res
        · rw [hs5_exec, Std.bind_ok, hp0_addr, ← hs5_now]; exact hs1_res
      have hfin_gen : ∀ (q0 : nd.Neighbour6), q0.entry = en → q0 = p0 →
          (do
            let (s_, b) ← match q0.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i ← nd.Nd.assigned_source Mem s2.nd
            let (n1, entry1, since1, dl1, sent1, wn1) ←
              if (¬ b) && (i = 0#u128) then do
                let i4 ← lift (core.num.U8.saturating_add q0.sent 1#u8)
                let (r, b1) ← match q0.entry.reach with
                  | .Incomplete => ok (nd.Reach.Incomplete, true) | .Reachable => ok (nd.Reach.Reachable, false)
                  | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, true)
                let (n1, i5) ← if b1 then do let i6 ← lift (core.num.U64.saturating_add s.now s2.nd.retrans_ms); let i7 ← discovery.active_at i6; ok (s2.nd, i7)
                  else ok (s2.nd, q0.deadline)
                ok (n1, { q0.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
              else ok (s2.nd, q0.entry, q0.since, q0.deadline, q0.sent, s_)
            let (s1_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut n1.cache
            let s2_ ← Slice.update s1_ place { q0 with entry := entry1, since := since1, deadline := dl1, sent := sent1, want_ns := wn1 }
            let self1 ← Link.schedule Mem { s2 with nd := { n1 with cache := as_mut_back s2_ } } dl1
            let b1 ← match wn1 with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
            let self2 ← if b1 then ok self1 else do let i4 ← discovery.Link.ns_ready_at Mem self1 q0.last_ns; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
            discovery.Link.resolve_owed_na Mem self2 s.now q0.address entry1) = ok s1 := by
        intro q0 hqe hqp
        let q1 : nd.Neighbour6 :=
          if (match q0.want_ns with | .Nothing => false | _ => true) && decide (asrc' = 0#u128) then
            { q0 with
              since := s.now
              deadline := (match en.reach with | .Incomplete | .Probe => dl_ns | _ => q0.deadline)
              sent := core.num.U8.saturating_add q0.sent 1#u8
              want_ns := .Nothing }
          else q0
        have hp1_eq : q1 = p1 := by dsimp only [q1]; rw [hqp]
        have hfin_after' : (do
            let (s1_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s2.nd.cache
            let s2_ ← Slice.update s1_ place q1
            let self1 ← Link.schedule Mem { s2 with nd := { s2.nd with cache := as_mut_back s2_ } } q1.deadline
            let b1 ← match q1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
            let self2 ← if b1 then ok self1 else do let i4 ← discovery.Link.ns_ready_at Mem self1 q0.last_ns; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
            discovery.Link.resolve_owed_na Mem self2 s.now q0.address q1.entry) = ok s1 := by
          rw [hp1_eq, hqp]; exact hfin_after
        clear hp1_eq hqp
        dsimp only [q1] at hfin_after'
        rcases q0 with ⟨pa, pe, psn, pdl, pst, pwn, pln⟩
        dsimp only at hqe hfin_after' ⊢; subst hqe
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nf : decide (¬ false = true) = true := by decide
        cases pwn with
        | Nothing =>
          simp only [hasrc', Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hd_nt,
            not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfin_after' ⊢
          exact hfin_after'
        | Multicast | Unicast =>
          by_cases ha0 : asrc' = 0#u128
          · have hd_a0 : decide (asrc' = 0#u128) = true := decide_eq_true ha0
            simp only [hasrc', Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hd_nf,
              not_false_eq_true, decide_true, hd_a0, Bool.true_and, ↓reduceIte, lift] at hfin_after' ⊢
            rcases pe with ⟨prc, plk, prt⟩
            cases prc <;> simp only [Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, hs2_nd, hdl_ns] at hfin_after' ⊢ <;> exact hfin_after'
          · have hd_a0 : decide (asrc' = 0#u128) = false := decide_eq_false ha0
            simp only [hasrc', Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hd_nf,
              not_false_eq_true, decide_true, hd_a0, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hfin_after' ⊢
            exact hfin_after'
      exact hfin_gen p0 hp0_entry rfl
    have happ_ok : discovery.Link.apply6 Mem s s.now n.address (some en) actions discovery.Confirmed.No = ok s1 := by
      unfold discovery.Link.apply6
      simp only [hrr, Std.bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
      have hq_bind : ∀ (K : ArrayLink → Result ArrayLink),
          (do
            let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
            let self2 ← if b1 then do let (_, self3) ← Link.owe_up Mem s (OwedUp.Unreachable n.address); discovery.Link.drop_owed_na_to Mem self3 n.address else ok s
            K self2) = K s2 := by
        intro K
        cases hqq : actions.queued <;> simp only [hqq, Std.bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte] at hs2_exec ⊢
        · rw [ok.injEq] at hs2_exec; rw [hs2_exec]
        · rw [ok.injEq] at hs2_exec; rw [hs2_exec]
        · rw [hs2_exec, Std.bind_ok]
      apply (hq_bind _).trans
      rw [hat0, Std.bind_ok, cache_len_eq, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hne8), array_as_ref_eq, Std.bind_ok, hbef, Std.bind_ok]
      have hcond_f : ¬ ((decide (place = 8#usize) && (n.address != 0#u128)) = true) := by simp [hne8]
      simp only [ite_eq_right_of_eq_false _ _ (eq_false hcond_f), Std.bind_ok, bind_tc_ok,
        same_reach_spec, ite_eq_right_of_eq_false _ _ (eq_false hne8)]
      have hd_fr : decide (place = 8#usize) = false := decide_eq_false hne8
      have hd_nt : decide (¬ true = true) = false := by decide
      have hd_nf : decide (¬ false = true) = true := by decide
      have hd_nT : decide (¬ True) = false := by decide
      have hd_nF : decide (¬ False) = true := by decide
      have hsol_cases : actions.solicit = .Nothing ∨ actions.solicit = .Multicast ∨ actions.solicit = .Unicast := by
        cases actions.solicit <;> simp
      trans (discovery.Link.finish_apply6 Mem s2 s.now place p0)
      · dsimp only [p0, want_ns1, moved, re_solicit]
        rcases en with ⟨erc, elk, ertr⟩
        dsimp only at hdl_exec ⊢
        by_cases hmv : n.entry.reach = erc
        · have hd_mv : decide (n.entry.reach = erc) = true := decide_eq_true hmv
          rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases erc <;>
            (simp only [hd_fr, hd_mv, hd_nt, hd_nf, hd_nT, hd_nF, bind_tc_ok, Std.bind_ok, uncurry_apply_pair,
              ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
              Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_exec ⊢;
             try (rw [hdl_exec, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
             try (rw [ok.injEq, Prod.mk.injEq] at hdl_exec; rw [hdl_exec.2]);
             try rfl)
        · have hd_mv : decide (n.entry.reach = erc) = false := decide_eq_false hmv
          rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases erc <;>
            (simp only [hd_fr, hd_mv, hd_nt, hd_nf, hd_nT, hd_nF, bind_tc_ok, Std.bind_ok, uncurry_apply_pair,
              ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
              Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_exec ⊢;
             try (rw [hdl_exec, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
             try (rw [ok.injEq, Prod.mk.injEq] at hdl_exec; rw [hdl_exec.2]);
             try rfl)
      · exact hfin_ok
    have hs1_nd : s1.nd = { s.nd with cache := c_arr } := by rw [hs1_eq, hs5_eq]; simp [s4, s4_pre, hs2_nd]
    have hs1_c : s1.nd.cache = c_arr := by rw [hs1_nd]
    have hs1_now : s1.now = s.now := by rw [hs1_eq, hs5_eq]; exact hs2_now
    have hs1_up : s1.owed_up_len = s2.owed_up_len := by rw [hs1_eq, hs5_eq]
    have hp1_since : (en.reach ≠ n.entry.reach ∨ actions.solicit ≠ .Nothing) → p1.since = s.now := by
      intro htrig
      have hcond : (moved || re_solicit) = true := by
        dsimp only [moved, re_solicit]
        rcases htrig with hne | hsol
        · have : decide (n.entry.reach = en.reach) = false := decide_eq_false (Ne.symm hne)
          simp [this]
        · by_cases hm : n.entry.reach = en.reach
          · cases hws : actions.solicit <;> simp [hm, hws] at hsol ⊢
          · simp [hm]
      have hp0_s : p0.since = s.now := by dsimp only [p0]; simp [hcond]
      dsimp only [p1]; split_ifs <;> [rfl; exact hp0_s]
    have hp1_dl : p1.want_ns = .Nothing → p1.deadline.val = cacheDeadline s1.nd p1 := by
      intro hp1w
      have hcd : cacheDeadline s1.nd p1 = cacheDeadline s.nd p1 := by unfold cacheDeadline; rw [hs1_nd]
      rw [hcd]
      dsimp only [p1] at hp1w ⊢
      by_cases hns : ((match p0.want_ns with | .Nothing => false | _ => true) && decide (asrc' = 0#u128)) = true
      · simp only [hns, ↓reduceIte] at hp1w ⊢
        -- `p0.want_ns ≠ .Nothing`, so `en.reach = .Incomplete ∨ en.reach = .Probe`
        have hp0w_nz : p0.want_ns ≠ .Nothing := by intro h; simp [h] at hns
        have hrc_ip : en.reach = .Incomplete ∨ en.reach = .Probe := by
          have hwn1_nz : want_ns1 ≠ .Nothing := by dsimp only [p0] at hp0w_nz; split_ifs at hp0w_nz <;> exact hp0w_nz
          cases hws : actions.solicit with
          | Multicast => obtain ⟨_, heq, hrc⟩ := hsol_ok.1 hws; cases heq; exact Or.inl hrc
          | Unicast => obtain ⟨_, heq, hrc⟩ := hsol_ok.2 hws; cases heq; exact Or.inr hrc
          | Nothing =>
            simp only [want_ns1, hws] at hwn1_nz
            by_cases hmv : moved = true
            · simp [hmv] at hwn1_nz
            · simp only [hmv, ↓reduceIte] at hwn1_nz
              have hreq : n.entry.reach = en.reach := by dsimp only [moved] at hmv; simpa using hmv
              rw [← hreq]; exact hwn_inv n (List.mem_of_getElem? hn_get) hnz hwn1_nz
        unfold cacheDeadline; rw [hp0_entry]
        rcases hrc_ip with hrc | hrc <;> simp [hrc, hdl_ns_val]
      · simp only [hns, Bool.false_eq_true, ↓reduceIte] at hp1w ⊢
        dsimp only [p0] at hp1w ⊢
        by_cases hmr : (moved || re_solicit) = true
        · simp only [hmr, ↓reduceIte] at hp1w ⊢
          have hsol_n : actions.solicit = .Nothing := by
            cases hws : actions.solicit <;> simp [want_ns1, hws] at hp1w ⊢
          have hre_f : re_solicit = false := by simp [re_solicit, hsol_n]
          unfold cacheDeadline; simp only [hp1w]
          cases hrc : en.reach with
          | Incomplete =>
            have hmv_t : moved = true := by cases hm : moved <;> simp [hm, hre_f] at hmr ⊢
            have hne_rc : en.reach ≠ n.entry.reach := by
              intro h; dsimp only [moved] at hmv_t; simp [h] at hmv_t
            exact absurd hsol_n (hinc_sol en rfl (Or.inl hrc) hne_rc)
          | Reachable => simp [hdl_rch hrc]
          | Stale => rw [hdl_st hrc]; exact u64_max_val
          | Delay => simp [hdl_dly hrc]
          | Probe =>
            have hmv_t : moved = true := by cases hm : moved <;> simp [hm, hre_f] at hmr ⊢
            have hne_rc : en.reach ≠ n.entry.reach := by
              intro h; dsimp only [moved] at hmv_t; simp [h] at hmv_t
            exact absurd hsol_n (hinc_sol en rfl (Or.inr hrc) hne_rc)
        · simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hp1w ⊢
          have hmv_f : moved = false := by cases hm : moved; rfl; simp [hm] at hmr
          have hreq : n.entry.reach = en.reach := by dsimp only [moved] at hmv_f; simpa using hmv_f
          have hsol_n : actions.solicit = .Nothing := by
            cases hws : actions.solicit <;> simp [want_ns1, hws] at hp1w ⊢
          have hn_wn : n.want_ns = .Nothing := by simpa [want_ns1, hsol_n, hmv_f] using hp1w
          have h1 := hdl_inv n (List.mem_of_getElem? hn_get) hnz hn_wn
          unfold cacheDeadline at h1 ⊢; simp only [hp1w, hn_wn, ← hreq] at h1 ⊢; exact h1
    have hp1_wn : p1.want_ns ≠ .Nothing → p1.entry.reach = .Incomplete ∨ p1.entry.reach = .Probe := by
      intro hne; rw [hp1_entry]
      have hp0w : p0.want_ns ≠ .Nothing := by
        dsimp only [p1] at hne; split_ifs at hne with hns
        · exact absurd rfl hne
        · exact hne
      have hwn1 : want_ns1 ≠ .Nothing := by dsimp only [p0] at hp0w; split_ifs at hp0w <;> exact hp0w
      cases hws : actions.solicit with
      | Multicast => obtain ⟨_, heq, hrc⟩ := hsol_ok.1 hws; cases heq; exact Or.inl hrc
      | Unicast => obtain ⟨_, heq, hrc⟩ := hsol_ok.2 hws; cases heq; exact Or.inr hrc
      | Nothing =>
        simp only [want_ns1, hws] at hwn1
        by_cases hmv : moved = true
        · simp [hmv] at hwn1
        · simp only [hmv, ↓reduceIte] at hwn1
          have hreq : n.entry.reach = en.reach := by dsimp only [moved] at hmv; simpa using hmv
          rw [← hreq]; exact hwn_inv n (List.mem_of_getElem? hn_get) hnz hwn1
    refine ⟨s1, happ_ok, ?_, hs1_now, by rw [hs1_nd], by rw [hs1_nd], by rw [hs1_nd], by rw [hs1_nd],
      by rw [hs1_up]; exact hs2_up_mono, fun hq => by rw [hs1_up]; exact hs2_up_unr hq,
      fun j hj hjne => by rw [hs1_c, hc_val, List.getElem?_set_ne (Ne.symm hjne)],
      (fun h => by cases h),
      fun en' heq => by
        cases heq
        refine ⟨p1, by rw [hs1_c, hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)],
          hp1_addr, hp1_entry, hp1_since, ?_⟩
        intro has0
        rw [← hs2_nd, hasrc', ok.injEq] at has0
        dsimp only [p1]; rw [has0]; simp only [decide_true, Bool.and_true]
        cases hpw : p0.want_ns <;> simp [hpw]⟩
    refine ⟨by rw [hs1_nd]; exact hret_pos, by rw [hs1_nd]; exact hreach_pos,
      by rw [hs1_nd]; exact hown_le, hs1_ost, by rw [hs5_eq] at hs1_olen; exact Nat.le_trans hs1_olen hs2_olen,
      by rw [hs1_eq, hs5_eq]; exact hs2_ust, by rw [hs1_eq, hs5_eq]; exact hs2_ulen, ?_, ?_, ?_⟩
    · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      rw [hs1_c, hc_val] at hn1 hn2
      by_cases hip : i = place.val
      · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
        rw [List.getElem?_set_ne hij] at hn2
        rw [hp1_addr]; exact hnodup place.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
      · by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
          rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
          rw [hp1_addr]; exact hnodup i place.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
        · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
          exact hnodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
    · intro nb hnb hnbz hnbw; rw [hs1_c, hc_val] at hnb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      by_cases hjp : j = place.val
      · subst hjp; rw [List.getElem_set_self] at hnbw ⊢; exact hp1_dl hnbw
      · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
        have hcd : cacheDeadline s1.nd (s.nd.cache.val[j]'(by simpa using hj)) = cacheDeadline s.nd (s.nd.cache.val[j]'(by simpa using hj)) := by
          unfold cacheDeadline; rw [hs1_nd]
        rw [hcd]; exact hdl_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
    · intro nb hnb hnbz hnbw; rw [hs1_c, hc_val] at hnb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      by_cases hjp : j = place.val
      · subst hjp; rw [List.getElem_set_self] at hnbw ⊢; exact hp1_wn hnbw
      · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢; exact hwn_inv _ (List.getElem_mem (by simpa using hj)) hnbz hnbw


/-- Pure quiescent + noop + active-preservation spec for `discovery.Link.neighbour_timer`. -/
theorem neighbour_timer_quiescent_pure (s : ArrayLink) (hcp : CachePure s)
    (place : Usize) (hpl8 : place.val < 8)
    (n : nd.Neighbour6) (hn_get : s.nd.cache.val[place.val]? = some n)
    (hnz : n.address ≠ 0#u128) (hn_wn0 : n.want_ns = .Nothing) :
    ∃ s1 : ArrayLink,
      discovery.Link.neighbour_timer Mem s s.now n = ok s1 ∧
      CachePure s1 ∧
      s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
      s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
      s.owed_up_len.val ≤ s1.owed_up_len.val ∧
      (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (∀ nb, s1.nd.cache.val[place.val]? = some nb →
        nb.address ≠ 0#u128 → nb.want_ns = .Nothing →
        (nb.entry.reach = .Reachable → s.now.val < nb.since.val + s.nd.reachable_ms.val) ∧
        (nb.entry.reach = .Delay → s.now.val < nb.since.val + 5000) ∧
        ((nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe) →
          s.now.val < nb.since.val + s.nd.retrans_ms.val)) ∧
      (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ nb, s1.nd.cache.val[place.val]? = some nb →
        nb.address ≠ 0#u128 → nb.want_ns = .Nothing) ∧
      (((n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
        (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
        ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) →
          s.now.val < n.since.val + s.nd.retrans_ms.val)) → s1 = s) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
        (n.entry.reach = .Probe ∧ (n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))) →
        s.owed_up_len.val < 16 →
        s1.owed_up_len.val = s.owed_up_len.val →
        ∃ nb, s1.nd.cache.val[place.val]? = some nb ∧ nb.address ≠ 0#u128 ∧
          (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
            (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val)))) := by
  have hret_pos : 0 < s.nd.retrans_ms.val := hcp.1
  have hreach_pos : 0 < s.nd.reachable_ms.val := hcp.2.1
  have hou_le : s.owed_up_len.val ≤ 16 := hcp.2.2.2.2.2.2.1
  cases hrc : n.entry.reach with
  | Stale =>
    refine ⟨s, by unfold discovery.Link.neighbour_timer; simp [hrc], hcp, rfl, rfl, rfl, rfl, rfl,
      le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, fun h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> cases h⟩
    · intro nb hnb _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
      exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
        (fun h => by rcases h with h | h <;> rw [hrc] at h <;> cases h)⟩
    · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
  | Reachable =>
    by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · let en' : nd.Entry := { n.entry with reach := .Stale }
      have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some en', nd.NO_ACTIONS) := by
        unfold nd.nud_step nd.in_state
        cases he : n.entry with
        | mk rc lk rt =>
          simp only [he] at hrc; subst hrc; simp [en', he, nd.NO_ACTIONS, Std.bind_ok]
      obtain ⟨s1, happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, _, hoth1, _, hpl1⟩ :=
        apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
          (fun h => by simp [nd.NO_ACTIONS] at h)
          ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
          (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp [en'] at h2)
      obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, _, hnb1_w0⟩ := hpl1 en' rfl
      refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, ?_, ?_, ?_, fun h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> cases h⟩
      · unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
          uncurry_apply_pair]
        exact happ
      · intro nb hnb _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_e]
        exact ⟨fun h => by simp [en'] at h, fun h => by simp [en'] at h, fun h => by rcases h with h | h <;> simp [en'] at h⟩
      · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
      · intro hq; exfalso; have := hq.1 rfl; omega
    · refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, fun h _ _ => by rcases h with h | h | ⟨h, _⟩ <;> cases h⟩
      · unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel, Bool.false_eq_true, ↓reduceIte]
      · intro nb hnb _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨fun _ => by omega, (fun h => by rw [hrc] at h; cases h), (fun h => by rcases h with h | h <;> rw [hrc] at h <;> cases h)⟩
      · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
  | Delay =>
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
    by_cases hel : n.since.val + 5000 ≤ s.now.val
    · let en' : nd.Entry := { n.entry with reach := .Probe }
      let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
      have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some en', acts) := by
        unfold nd.nud_step nd.in_state nd.soliciting
        cases he : n.entry with
        | mk rc lk rt =>
          simp only [he] at hrc; subst hrc; simp [en', he, acts, nd.NO_ACTIONS, Std.bind_ok]
      obtain ⟨s1, happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, _, hoth1, _, hpl1⟩ :=
        apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') acts (by simp [acts, nd.NO_ACTIONS])
          (fun h => by simp [acts, nd.NO_ACTIONS] at h)
          ⟨fun h => by simp [acts] at h, fun _ => ⟨en', rfl, rfl⟩⟩
          (fun _ _ _ _ h => by simp [acts] at h)
      obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_s, hnb1_w0⟩ := hpl1 en' rfl
      have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
      refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, ?_, ?_, ?_, ?_⟩
      · unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, h5000, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
          uncurry_apply_pair]
        exact happ
      · intro nb hnb _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_e, hnb1_since]
        exact ⟨fun h => by simp [en'] at h, fun h => by simp [en'] at h, fun _ => by omega⟩
      · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
      · intro hq; exfalso; have := hq.2.1 rfl; omega
      · intro _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, Or.inr (Or.inr ⟨by rw [hnb1_e], Or.inr (Or.inr (by rw [hnb1_since]; omega))⟩)⟩
    · refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, ?_⟩
      · unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, h5000, Std.bind_ok, decide_eq_false hel, Bool.false_eq_true, ↓reduceIte]
      · intro nb hnb _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨(fun h => by rw [hrc] at h; cases h), fun _ => by omega, (fun h => by rcases h with h | h <;> rw [hrc] at h <;> cases h)⟩
      · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
      · intro _ _ _; exact ⟨n, hn_get, hnz, Or.inr (Or.inl hrc)⟩
  | Incomplete =>
    by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
    · by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
      · have hlt3_nat : n.sent.val < 3 := by simpa [nd.MAX_MULTICAST_SOLICIT] using hlt3
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
          unfold nd.nud_step nd.retrans_timeout nd.soliciting
          cases he : n.entry with
          | mk rc lk rt =>
            simp only [he] at hrc; subst hrc; simp [hlt3, acts, nd.NO_ACTIONS, Std.bind_ok]
        obtain ⟨s1, happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, _, hoth1, _, hpl1⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some n.entry) acts (by simp [acts, nd.NO_ACTIONS])
            (fun h => by simp [acts, nd.NO_ACTIONS] at h)
            ⟨fun _ => ⟨n.entry, rfl, hrc⟩, fun h => by simp [acts] at h⟩
            (fun _ _ _ _ h => by simp [acts] at h)
        obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_s, hnb1_w0⟩ := hpl1 n.entry rfl
        have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
        refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, ?_, ?_, ?_, ?_⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hrc, elapsed_spec, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
            uncurry_apply_pair]
          exact happ
        · intro nb hnb _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_e, hnb1_since]
          exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
        · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
        · intro hq; exfalso; have := hq.2.2 (Or.inl rfl); omega
        · intro _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, Or.inl (by rw [hnb1_e, hrc])⟩
      · let acts : nd.Actions := { nd.NO_ACTIONS with queued := .Unreachable }
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
          unfold nd.nud_step nd.retrans_timeout
          cases he : n.entry with
          | mk rc lk rt =>
            simp only [he] at hrc; subst hrc; simp [hlt3, acts, nd.NO_ACTIONS, Std.bind_ok]
        obtain ⟨s1, happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hup_unr, hoth1, hpl_none, _⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none acts (by simp [acts, nd.NO_ACTIONS])
            (fun _ => hou_le)
            ⟨fun h => by simp [acts, nd.NO_ACTIONS] at h, fun h => by simp [acts, nd.NO_ACTIONS] at h⟩
            (fun _ h => by cases h)
        refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, ?_, ?_, ?_, fun _ hlt16 heq => by have := hup_unr rfl hlt16; omega⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hrc, elapsed_spec, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
            uncurry_apply_pair]
          exact happ
        · intro nb hnb hnbz _; rw [hpl_none rfl, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
        · intro _ nb hnb hnbz; rw [hpl_none rfl, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
        · intro hq; exfalso; have := hq.2.2 (Or.inl rfl); omega
    · refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, ?_⟩
      · unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel, Bool.false_eq_true, ↓reduceIte]
      · intro nb hnb _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
      · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
      · intro _ _ _; exact ⟨n, hn_get, hnz, Or.inl hrc⟩
  | Probe =>
    by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
    · by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
      · have hlt3_nat : n.sent.val < 3 := by simpa [nd.MAX_UNICAST_SOLICIT] using hlt3
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
          unfold nd.nud_step nd.retrans_timeout nd.soliciting
          cases he : n.entry with
          | mk rc lk rt =>
            simp only [he] at hrc; subst hrc; simp [hlt3, acts, nd.NO_ACTIONS, Std.bind_ok]
        obtain ⟨s1, happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, _, hoth1, _, hpl1⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some n.entry) acts (by simp [acts, nd.NO_ACTIONS])
            (fun h => by simp [acts, nd.NO_ACTIONS] at h)
            ⟨fun h => by simp [acts] at h, fun _ => ⟨n.entry, rfl, hrc⟩⟩
            (fun _ _ _ _ h => by simp [acts] at h)
        obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, hnb1_s, hnb1_w0⟩ := hpl1 n.entry rfl
        have hnb1_since : nb1.since = s.now := hnb1_s (Or.inr (by simp [acts]))
        refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, ?_, ?_, ?_, ?_⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hrc, elapsed_spec, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
            uncurry_apply_pair]
          exact happ
        · intro nb hnb _ _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; rw [hnb1_e, hnb1_since]
          exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
        · intro has0 nb hnb _; rw [hnb1_get, Option.some.injEq] at hnb; subst hnb; exact hnb1_w0 has0
        · intro hq; exfalso; have := hq.2.2 (Or.inr rfl); omega
        · intro _ _ _; exact ⟨nb1, hnb1_get, hnb1_a ▸ hnz, Or.inr (Or.inr ⟨by rw [hnb1_e, hrc], Or.inr (Or.inr (by rw [hnb1_since]; omega))⟩)⟩
      · have hge3 : ¬ (n.sent.val < 3) := fun h => hlt3 (by simpa [nd.MAX_UNICAST_SOLICIT] using h)
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
          unfold nd.nud_step nd.retrans_timeout
          cases he : n.entry with
          | mk rc lk rt =>
            simp only [he] at hrc; subst hrc; simp [hlt3, nd.NO_ACTIONS, Std.bind_ok]
        obtain ⟨s1, happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, _, hoth1, hpl_none, _⟩ :=
          apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 none nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
            (fun h => by simp [nd.NO_ACTIONS] at h)
            ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
            (fun _ h => by cases h)
        refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, ?_, ?_, ?_, ?_⟩
        · unfold discovery.Link.neighbour_timer
          simp only [hrc, elapsed_spec, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
            uncurry_apply_pair]
          exact happ
        · intro nb hnb hnbz _; rw [hpl_none rfl, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
        · intro _ nb hnb hnbz; rw [hpl_none rfl, Option.some.injEq] at hnb; subst hnb; simp [nd.NO_NEIGHBOUR6] at hnbz
        · intro hq; exfalso; have := hq.2.2 (Or.inr rfl); omega
        · intro hlive _ _; exfalso
          rcases hlive with h | h | ⟨_, hlt_or⟩
          · cases h
          · cases h
          · rcases hlt_or with h3 | hns <;> omega
    · refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, ?_⟩
      · unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel, Bool.false_eq_true, ↓reduceIte]
      · intro nb hnb _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h), fun _ => by omega⟩
      · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hn_wn0
      · intro _ _ _; exact ⟨n, hn_get, hnz, Or.inr (Or.inr ⟨hrc, Or.inr (Or.inr (by omega))⟩)⟩

/-- The timer of a `Stale` or `Reachable` entry leaves its slot holding an entry of the same
address, still `Stale` or `Reachable`. -/
theorem neighbour_timer_inactive_slot (s : ArrayLink) (hcp : CachePure s)
    (place : Usize) (hpl8 : place.val < 8)
    (n : nd.Neighbour6) (hn_get : s.nd.cache.val[place.val]? = some n)
    (hnz : n.address ≠ 0#u128) (hn_wn0 : n.want_ns = .Nothing)
    (hinact : n.entry.reach = .Stale ∨ n.entry.reach = .Reachable) (s1 : ArrayLink)
    (hnt : discovery.Link.neighbour_timer Mem s s.now n = ok s1) :
    ∃ nb', s1.nd.cache.val[place.val]? = some nb' ∧ nb'.address = n.address ∧
      (nb'.entry.reach = .Stale ∨ nb'.entry.reach = .Reachable) := by
  rcases hinact with hrc | hrc
  · unfold discovery.Link.neighbour_timer at hnt
    simp only [hrc, ok.injEq] at hnt
    subst hnt
    exact ⟨n, hn_get, rfl, Or.inl hrc⟩
  · by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · let en' : nd.Entry := { n.entry with reach := .Stale }
      have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some en', nd.NO_ACTIONS) := by
        unfold nd.nud_step nd.in_state
        cases he : n.entry with
        | mk rc lk rt =>
          simp only [he] at hrc; subst hrc; simp [en', he, nd.NO_ACTIONS, Std.bind_ok]
      obtain ⟨s1', happ, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, _, hoth1, _, hpl1⟩ :=
        apply6_existing_slot_pure s hcp place hpl8 n hn_get hnz hn_wn0 (some en') nd.NO_ACTIONS (by simp [nd.NO_ACTIONS])
          (fun h => by simp [nd.NO_ACTIONS] at h)
          ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
          (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp [en'] at h2)
      obtain ⟨nb1, hnb1_get, hnb1_a, hnb1_e, _, _⟩ := hpl1 en' rfl
      have hexec : discovery.Link.neighbour_timer Mem s s.now n = ok s1' := by
        unfold discovery.Link.neighbour_timer
        simp only [hrc, elapsed_spec, decide_eq_true hel, ↓reduceIte, hnud, Std.bind_ok, bind_tc_ok,
          uncurry_apply_pair]
        exact happ
      rw [hexec, ok.injEq] at hnt
      subst hnt
      exact ⟨nb1, hnb1_get, hnb1_a, Or.inl (by simp [hnb1_e, en'])⟩
    · unfold discovery.Link.neighbour_timer at hnt
      simp only [hrc, elapsed_spec, Std.bind_ok, decide_eq_false hel, Bool.false_eq_true, ↓reduceIte,
        ok.injEq] at hnt
      subst hnt
      exact ⟨n, hn_get, rfl, Or.inr hrc⟩

/-- Pure loop spec for `discovery.Link.timers_loop1`: establishes cache quiescence (when
`s'.owed_up_len < 16`), clears all `want_ns` when `assigned_source = 0`, is a no-op when
already quiescent (with no `want_ns` when `assigned_source = 0`), and preserves active slots
whenever `owed_up_len` does not increase. -/
theorem timers_loop1_quiescent_pure :
    ∀ (m : Nat) (s : ArrayLink) (hcp : CachePure s) (place : Usize),
      place.val ≤ 8 → 8 - place.val = m →
      ∃ s' : ArrayLink,
        discovery.Link.timers_loop1 Mem s s.now place =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len,
              s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
              s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
              s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        CachePure s' ∧
        s'.now = s.now ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
        s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
        s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        (∀ j < place.val, s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ j, place.val ≤ j → j < 8 →
          ∀ nb, s'.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.want_ns = .Nothing →
            (nb.entry.reach = .Reachable → s.now.val < nb.since.val + s.nd.reachable_ms.val) ∧
            (nb.entry.reach = .Delay → s.now.val < nb.since.val + 5000) ∧
            ((nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe) →
              s.now.val < nb.since.val + s.nd.retrans_ms.val)) ∧
        (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ j, place.val ≤ j → j < 8 →
          ∀ nb, s'.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 → nb.want_ns = .Nothing) ∧
        ((∀ j, place.val ≤ j → j < 8 → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ 0#u128 →
          (nb.want_ns = .Nothing →
            (nb.entry.reach = .Reachable → s.now.val < nb.since.val + s.nd.reachable_ms.val) ∧
            (nb.entry.reach = .Delay → s.now.val < nb.since.val + 5000) ∧
            ((nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe) →
              s.now.val < nb.since.val + s.nd.retrans_ms.val)) ∧
          (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → nb.want_ns = .Nothing)) → s' = s) ∧
        (s'.owed_up_len.val < 16 → s'.owed_up_len.val = s.owed_up_len.val → ∀ j, place.val ≤ j → j < 8 →
          ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
          (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
            (n.entry.reach = .Probe ∧ (n.want_ns ≠ .Nothing ∨ n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))) →
          ∃ nb, s'.nd.cache.val[j]? = some nb ∧ nb.address ≠ 0#u128 ∧
            (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
              (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val)))) := by
  intro m; induction m with
  | zero =>
    intro s hcp place hle hm
    have hnot : ¬ (place < 8#usize) := by scalar_tac
    refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ => rfl,
      fun j hj1 hj2 => by omega, fun _ j hj1 hj2 => by omega, fun _ => rfl, fun _ _ j hj1 hj2 => by omega⟩
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro s hcp place hle hm
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have hret_pos : 0 < s.nd.retrans_ms.val := hcp.1
    have hreach_pos : 0 < s.nd.reachable_ms.val := hcp.2.1
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure s.nd hcp.2.2.1
    have hstep1 : ∃ s1 : ArrayLink,
        (if n.address != 0#u128 then do
           let (s1_, b) ← match n.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
           let i1 ← nd.Nd.assigned_source Mem s.nd
           if (¬ b) && (i1 = 0#u128) then do
             let (s2, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
             let (entry, index_mut_back) ← Slice.index_mut_usize s2 place
             let i2 ← lift (core.num.U8.saturating_add entry.sent 1#u8)
             let b1 ← match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true
             let (i3, back) ← if b1 then do let i4 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms); let i5 ← discovery.active_at i4; ok (i5, fun s3 => s3)
               else ok (entry.deadline, fun s3 => s3)
             let s3 := index_mut_back { entry with since := s.now, deadline := i3, sent := i2, want_ns := nd.Solicit.Nothing }
             let s4 := back s3
             let t := as_mut_back s4
             ok { s with nd := { s.nd with cache := t } }
           else do
             let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
             if b1 && (n.deadline ≤ s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ }
             else ok s
         else ok s) = ok s1 ∧
        CachePure s1 ∧
        s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ nb, s1.nd.cache.val[place.val]? = some nb →
          nb.address ≠ 0#u128 → nb.want_ns = .Nothing →
          (nb.entry.reach = .Reachable → s.now.val < nb.since.val + s.nd.reachable_ms.val) ∧
          (nb.entry.reach = .Delay → s.now.val < nb.since.val + 5000) ∧
          ((nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe) →
            s.now.val < nb.since.val + s.nd.retrans_ms.val)) ∧
        (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ nb, s1.nd.cache.val[place.val]? = some nb →
          nb.address ≠ 0#u128 → nb.want_ns = .Nothing) ∧
        ((n.address ≠ 0#u128 →
          (n.want_ns = .Nothing →
            (n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) →
              s.now.val < n.since.val + s.nd.retrans_ms.val)) ∧
          (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → n.want_ns = .Nothing)) → s1 = s) ∧
        (n.address ≠ 0#u128 →
          (n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨
            (n.entry.reach = .Probe ∧ (n.want_ns ≠ .Nothing ∨ n.sent.val < 3 ∨ s.now.val < n.since.val + s.nd.retrans_ms.val))) →
          s.owed_up_len.val < 16 →
          s1.owed_up_len.val = s.owed_up_len.val →
          ∃ nb, s1.nd.cache.val[place.val]? = some nb ∧ nb.address ≠ 0#u128 ∧
            (nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Delay ∨
              (nb.entry.reach = .Probe ∧ (nb.want_ns ≠ .Nothing ∨ nb.sent.val < 3 ∨ s.now.val < nb.since.val + s.nd.retrans_ms.val)))) := by
      by_cases hnz : n.address ≠ 0#u128
      · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nf : decide (¬ false = true) = true := by decide
        cases hwn : n.want_ns with
        | Nothing =>
          have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
          by_cases hdl : n.deadline ≤ s.now
          · obtain ⟨s1, hnt, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, hq1, hw01, hnoop1, hact1⟩ :=
              neighbour_timer_quiescent_pure s hcp place hpl8 n hn_get hnz hwn
            refine ⟨s1, ?_, hcp1, hnow1, hown1, hownl1, hret1, hreach1, hup1, hoth1, hq1, hw01,
              fun h => hnoop1 ((h hnz).1 rfl), fun _ hr hlt16 heq => hact1 ?_ hlt16 heq⟩
            · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc,
                hd_nt, Bool.false_and, Bool.false_eq_true, decide_eq_true hdl, Bool.true_and, hn_eq]
              exact hnt
            · rcases hr with h | h | ⟨h, hlive⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr ⟨h, hlive.elim (fun hw => absurd rfl hw) id⟩)
          · have hlt_dl : s.now.val < n.deadline.val := by by_contra hge; exact hdl (by scalar_tac)
            have hdl_eq := hcp.2.2.2.2.2.2.2.2.1 n (List.mem_of_getElem? hn_get) hnz hwn
            refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl,
              fun _ hr _ _ => ⟨n, hn_get, hnz, by simpa only [hwn] using hr⟩⟩
            · simp [hnz_b, hasrc, hdl, uncurry_apply_pair]
            · intro nb hnb _ _; rw [hn_get, Option.some.injEq] at hnb; subst hnb
              refine ⟨?_, ?_, ?_⟩
              · intro hr; simp only [cacheDeadline, hr] at hdl_eq; have := activeAt_le (n.since.val + s.nd.reachable_ms.val); omega
              · intro hr; simp only [cacheDeadline, hr] at hdl_eq; have := activeAt_le (n.since.val + 5000); omega
              · intro hr; rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl_eq <;>
                  have := activeAt_le (n.since.val + s.nd.retrans_ms.val) <;> omega
            · intro _ nb hnb _; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact hwn
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by rw [hwn]; intro h; cases h
          have hrc_ip : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe :=
            hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz hwn_nz
          by_cases has0 : asrc = 0#u128
          · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
            have hdl_ns_val : dl_ns.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
              rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
            obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
            have hentry_n : entry = n := by
              simp only [Array.val_to_slice] at hentry_eq hnv; rw [hentry_eq, ← hnv]
            let nb1 : nd.Neighbour6 :=
              { n with since := s.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache (back_mut nb1)
            have hc_val : c_arr.val = s.nd.cache.val.set place.val nb1 := by
              have hb : (back_mut nb1).val = s.nd.cache.val.set place.val nb1 := by
                rw [hback_val, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
            let s1 : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
            have hb1_true : (match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true) = ok true := by
              rcases hrc_ip with hr | hr <;> simp [hr]
            have hcp1 : CachePure s1 := by
              obtain ⟨hr1, hr2, ho, hos, hol, hus, hul, hnd, hdl, hwni⟩ := hcp
              refine ⟨hr1, hr2, ho, hos, hol, hus, hul, ?_, ?_, ?_⟩
              · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                rw [hc_val] at hn1 hn2
                by_cases hip : i = place.val
                · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                  rw [List.getElem?_set_ne hij] at hn2
                  exact hnd place.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                · by_cases hjp : j = place.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                    rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                    exact hnd i place.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                  · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                    exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = place.val
                · subst hjp; rw [List.getElem_set_self] at hnbw ⊢
                  unfold cacheDeadline; rcases hrc_ip with hr | hr <;> simp [nb1, s1, hr, hdl_ns_val]
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                  exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = place.val
                · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                  exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            refine ⟨s1, ?_, hcp1, rfl, rfl, rfl, rfl, rfl, le_refl _,
              fun j hj hjne => by change c_arr.val[j]? = _; rw [hc_val, List.getElem?_set_ne (Ne.symm hjne)],
              ?_, ?_, ?_, ?_⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, hasrc, has0,
                decide_true, hd_nf, Bool.and_self, mem_cache_mut, array_as_mut_eq, hidx_mut, lift,
                hentry_n, hb1_true, hdl_ns, s1, c_arr, nb1]
            · intro nb hnb _ _; change c_arr.val[place.val]? = some nb at hnb
              rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
              refine ⟨(fun hr => by rcases hrc_ip with h | h <;> rw [h] at hr <;> cases hr),
                (fun hr => by rcases hrc_ip with h | h <;> rw [h] at hr <;> cases hr),
                fun _ => by simp only [nb1]; omega⟩
            · intro _ nb hnb _; change c_arr.val[place.val]? = some nb at hnb
              rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb; rfl
            · intro hq; exfalso; exact absurd ((hq hnz).2 (has0 ▸ hasrc)) (by simp)
            · intro _ hr _ _; refine ⟨nb1, ?_, hnz, ?_⟩
              · change c_arr.val[place.val]? = some nb1; rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)]
              · rcases hr with h | h | ⟨h, _⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inr (by simp only [nb1]; omega))⟩)
          · refine ⟨s, ?_, hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl,
              fun _ hr _ _ => ⟨n, hn_get, hnz, by simpa only [hwn] using hr⟩⟩
            · simp [hnz_b, hasrc, has0, uncurry_apply_pair]
            · intro nb hnb _ hnbw; rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbw hwn_nz
            · intro has0'; rw [hasrc, ok.injEq] at has0'; exact absurd has0' has0
      · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
        have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
        refine ⟨s, by simp [hnz_f], hcp, rfl, rfl, rfl, rfl, rfl, le_refl _, fun _ _ _ => rfl,
          fun nb hnb hnbz _ => by rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbz hnz,
          fun _ nb hnb hnbz => by rw [hn_get, Option.some.injEq] at hnb; subst hnb; exact absurd hnbz hnz,
          fun _ => rfl, fun h _ _ _ => absurd h hnz⟩
    obtain ⟨s1, hs1_exec, hcp1, hs1_now, hs1_own, hs1_ownl, hs1_ret, hs1_reach, hs1_up,
      hs1_oth, hs1_q, hs1_w0, hs1_noop, hs1_act⟩ := hstep1
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    have hasrc1 : nd.Nd.assigned_source Mem s1.nd = nd.Nd.assigned_source Mem s.nd := by
      unfold nd.Nd.assigned_source nd.Nd.owned; simp only [hs1_own, hs1_ownl]
    obtain ⟨s', hloop', hcp', hs'_now, hs'_own, hs'_ownl, hs'_ret, hs'_reach, hs'_up,
      hs'_prev, hs'_q, hs'_w0, hs'_noop, hs'_act⟩ := ih s1 hcp1 pl1 (by omega) (by omega)
    refine ⟨s', ?_, hcp', hs'_now.trans hs1_now, hs'_own.trans hs1_own, hs'_ownl.trans hs1_ownl,
      hs'_ret.trans hs1_ret, hs'_reach.trans hs1_reach, Nat.le_trans hs1_up hs'_up, ?_, ?_, ?_, ?_, ?_⟩
    · rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
        ite_eq_left hlt, mem_cache_ref, Std.bind_ok, hn, Std.bind_ok]
      have hbind_eq : ∀ (x : Result ArrayLink), x = ok s1 →
          (do let self1 ← x; let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1) =
            ok (s'.medium, s'.address, s'.addresses, s'.addresses_len,
              s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
              s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
              s'.now, s'.due, s'.unheld_since, s'.arp_due) := by
        intro x hx; rw [hx, Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop'
      apply hbind_eq
      rw [← hs1_exec]
      cases n.want_ns <;> cases n.entry.reach <;> simp only [Std.bind_ok, bind_tc_ok] <;> rfl
    · intro j hj
      rw [hs'_prev j (by omega), hs1_oth j (by omega) (by omega)]
    · intro j hj1 hj2 nb hnb hnbz hnbw
      by_cases hje : j = place.val
      · subst hje; rw [hs'_prev place.val (by omega)] at hnb
        exact hs1_q nb hnb hnbz hnbw
      · have := hs'_q j (by omega) hj2 nb hnb hnbz hnbw
        rwa [hs1_now, hs1_ret, hs1_reach] at this
    · intro has0 j hj1 hj2 nb hnb hnbz
      by_cases hje : j = place.val
      · subst hje; rw [hs'_prev place.val (by omega)] at hnb; exact hs1_w0 has0 nb hnb hnbz
      · exact hs'_w0 (hasrc1.trans has0) j (by omega) hj2 nb hnb hnbz
    · intro hall
      have hs1_id : s1 = s := hs1_noop (fun hnz => hall place.val (le_refl _) hpl8 n hn_get hnz)
      subst hs1_id
      exact hs'_noop (fun j hj1 hj2 => hall j (by omega) hj2)
    · intro hlt16 hup_eq j hj1 hj2 n0 hn0 h0nz h0r
      have hup1_eq : s1.owed_up_len.val = s.owed_up_len.val := by omega
      have hup2_eq : s'.owed_up_len.val = s1.owed_up_len.val := by omega
      by_cases hje : j = place.val
      · subst hje; rw [hn_get, Option.some.injEq] at hn0; subst hn0
        obtain ⟨nb, hnb, hnbz, hnbr⟩ := hs1_act h0nz h0r (by omega) hup1_eq
        exact ⟨nb, by rw [hs'_prev place.val (by omega)]; exact hnb, hnbz, hnbr⟩
      · have := hs'_act hlt16 hup2_eq j (by omega) hj2 n0 (by rw [hs1_oth j hj2 hje]; exact hn0) h0nz (by rwa [hs1_now, hs1_ret])
        rwa [hs1_now, hs1_ret] at this
/-- Pure noop spec for `discovery.Link.timers_loop2` when all routers are strictly live. -/
private theorem timers_loop2_noop :
    ∀ (m : Nat) (n : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      (∀ j, r.val ≤ j → j < 2 → ∀ rt, n.routers.val[j]? = some rt →
        rt.address ≠ 0#u128 → now.val < rt.since.val + rt.lifetime_ms.val) →
      discovery.Link.timers_loop2 Mem n now r = ok n := by
  intro m; induction m with
  | zero =>
    intro n now r hle hm _
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro n now r hle hm hlive
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    have hrt_get : n.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [routers_len_2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hcond_f : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = false := by
      by_cases hnz : rt.address ≠ 0#u128
      · have := hlive r.val (le_refl _) hr2 rt hrt_get hnz
        simp [hnz, show ¬ (rt.since.val + rt.lifetime_ms.val ≤ now.val) by omega]
      · simp [hnz]
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    rw [discovery.Link.timers_loop2.eq_1]
    simp only [routers_len_eq, Std.bind_ok, bind_tc_ok,
      ite_eq_left hlt, mem_routers_ref, array_as_ref_eq, hrt, elapsed_spec, hcond_f,
      Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hr1]
    exact ih n now r1 (by omega) (by omega) (fun j hj1 hj2 => hlive j (by omega) hj2)

/-- Pure totality and field-preservation spec for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_pure :
    ∀ (m : Nat) (nd0 : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      ∃ nd1 : ArrayNd,
        discovery.Link.timers_loop2 Mem nd0 now r = ok nd1 ∧
        nd1.own = nd0.own ∧ nd1.own_len = nd0.own_len ∧ nd1.cache = nd0.cache ∧
        nd1.retrans_ms = nd0.retrans_ms ∧ nd1.reachable_ms = nd0.reachable_ms ∧
        nd1.solicitations = nd0.solicitations ∧ nd1.solicit_at = nd0.solicit_at ∧
        nd1.enabled_at = nd0.enabled_at := by
  intro m; induction m with
  | zero =>
    intro nd0 now r hle hm
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    exact ⟨nd0, by rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro nd0 now r hle hm
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec nd0.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    by_cases hcond : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = true
    · obtain ⟨sl2, hsl2, -⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec nd0.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, routers_len_2]; omega))
      obtain ⟨nd_dr, hdr, hdr_eq, -, -⟩ := drop_router_spec { nd0 with routers := arrayMutBack nd0.routers sl2 } rt.address
      let nd_dr' : ArrayNd := { nd_dr with generation := core.num.U64.wrapping_add nd_dr.generation 1#u64 }
      obtain ⟨nd1, hloop1, hf⟩ := ih nd_dr' now r1 (by omega) (by omega)
      refine ⟨nd1, ?_, by
        rcases hf with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        dsimp only [nd_dr'] at h1 h2 h3 h4 h5 h6 h7 h8
        exact ⟨h1.trans (by rw [hdr_eq]), h2.trans (by rw [hdr_eq]), h3.trans (by rw [hdr_eq]),
          h4.trans (by rw [hdr_eq]), h5.trans (by rw [hdr_eq]), h6.trans (by rw [hdr_eq]),
          h7.trans (by rw [hdr_eq]), h8.trans (by rw [hdr_eq])⟩⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok, bind_tc_ok,
        ite_eq_left hlt, mem_routers_ref, array_as_ref_eq, hrt, elapsed_spec, hcond, ↓reduceIte,
        mem_routers_mut, array_as_mut_eq, hsl2, hdr, lift, uncurry_apply_pair, hr1]
      have hnd_repack : ({
          own := nd_dr.own, own_len := nd_dr.own_len, cache := nd_dr.cache, routers := nd_dr.routers,
          base_reachable_ms := nd_dr.base_reachable_ms, reachable_ms := nd_dr.reachable_ms,
          retrans_ms := nd_dr.retrans_ms, cur_hop_limit := nd_dr.cur_hop_limit,
          link_mtu := nd_dr.link_mtu, dad_transmits := nd_dr.dad_transmits,
          loopback := nd_dr.loopback, solicitations := nd_dr.solicitations,
          solicit_at := nd_dr.solicit_at, seed := nd_dr.seed,
          generation := core.num.U64.wrapping_add nd_dr.generation 1#u64,
          dests := nd_dr.dests, enabled := nd_dr.enabled, enabled_at := nd_dr.enabled_at,
          rs_delay := nd_dr.rs_delay, last_rs := nd_dr.last_rs, ns_unheld := nd_dr.ns_unheld,
          dest_next := nd_dr.dest_next } : ArrayNd) = nd_dr' := by cases nd_dr; rfl
      simpa only [hnd_repack] using hloop1
    · obtain ⟨nd1, hloop1, hf⟩ := ih nd0 now r1 (by omega) (by omega)
      refine ⟨nd1, ?_, hf⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok, bind_tc_ok,
        ite_eq_left hlt, mem_routers_ref, array_as_ref_eq, hrt, elapsed_spec, hcond,
        Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hr1]
      exact hloop1

/-- Helper: `timers` produces `TimersQuiescent` (when `s'.owed_up_len < 16`), clears all
`want_ns` when `assigned_source = 0`, is a no-op (modulo `solicit_at` and `due`) when already
quiescent + no unsendable `want_ns`, and is idempotent when `s'.owed_up_len < 16`. -/
theorem timers_quiescent_full {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue_le : s.due.val ≤ s.now.val) :
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, LinkLayerNdRecv.SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧
      s'.arp_due = s.arp_due ∧ s'.nd.own_len = s.nd.own_len ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      RsFieldsPreserved s s' ∧
      StateInv c s' q' ∧
      TimersQuiescent s' ∧
      discovery.Link.timers Mem s' s'.now = ok s' ∧
      (TimersQuiescent s →
        (nd.Nd.assigned_source Mem s.nd = ok 0#u128 → ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.want_ns = .Nothing) →
        s' = { s with nd := { s.nd with solicit_at := s'.nd.solicit_at }, due := s'.due }) := by
  obtain ⟨s', es, q', htim, hruns, hsil, hnow', hlive_r,
    ⟨halen, hnb, hunh, hkm, had, hownl, hup_mono, hrs⟩, inv'⟩ := LinkLayerNdCore.timers_spec inv hdue_le
  -- Also run the pure 3-phase decomposition to extract quiescence, no-want_ns, noop, and idempotence!
  obtain ⟨s1, -, q1, hl0, hs1_eq, hup0, _, hq0, hnoop0, inv1⟩ :=
    timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
  have hs1_own_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
  obtain ⟨s2, hl1, hcp2, hs2_now, hs2_own, hs2_ownl, hs2_ret, hs2_reach, hup1, _, hq1, hw01, hnoop1, _⟩ :=
    timers_loop1_quiescent_pure 8 s1 (cachePure_of_stateInv inv1) 0#usize (by decide) rfl
  -- Also use `timers_loop2_spec` from `NdCore` (via determinism with `htim`)
  have hs1_l0 : discovery.Link.timers_loop0 Mem s s.now 0#usize = ok
      (s1.medium, s1.address, s1.addresses, s1.addresses_len, s1.neighbours, s1.keep_ms,
       s1.nd.own, s1.nd.own_len, s1.nd.cache, s1.nd.routers, s1.nd.base_reachable_ms,
       s1.nd.reachable_ms, s1.nd.retrans_ms, s1.nd.cur_hop_limit, s1.nd.link_mtu,
       s1.nd.dad_transmits, s1.nd.loopback, s1.nd.solicitations, s1.nd.solicit_at,
       s1.nd.seed, s1.nd.generation, s1.nd.dests, s1.nd.enabled, s1.nd.enabled_at,
       s1.nd.rs_delay, s1.nd.last_rs, s1.nd.ns_unheld, s1.nd.dest_next,
       s1.owed, s1.owed_start, s1.owed_len, s1.owed_up, s1.owed_up_start, s1.owed_up_len,
       s1.now, s1.due, s1.unheld_since, s1.arp_due) := hl0
  -- Unfold `discovery.Link.timers` on `s` to relate `s'` directly to `s1` and `s2`!
  have htim_u := htim
  unfold discovery.Link.timers at htim_u
  rw [hs1_l0, Std.bind_ok] at htim_u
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
  simp only [uncurry_apply_pair, hs1_repack, ← hs1_now, hl1, Std.bind_ok] at htim_u
  -- Extract `n3` from `timers_loop2 Mem s2.nd s.now 0#usize`
  have hl2_ok : ∃ n3 : ArrayNd, discovery.Link.timers_loop2 Mem s2.nd s1.now 0#usize = ok n3 ∧
      n3.own = s2.nd.own ∧ n3.own_len = s2.nd.own_len ∧ n3.cache = s2.nd.cache ∧
      n3.retrans_ms = s2.nd.retrans_ms ∧ n3.reachable_ms = s2.nd.reachable_ms ∧
      n3.solicitations = s2.nd.solicitations ∧ n3.solicit_at = s2.nd.solicit_at ∧
      n3.enabled_at = s2.nd.enabled_at ∧
      s' = { s2 with nd := { n3 with solicit_at := s'.nd.solicit_at }, due := s'.due } ∧
      (s'.nd.solicit_at =
        if ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) &&
            decide (n3.enabled_at.val + 1001 ≤ s1.now.val)
        then core.num.U64.MAX else n3.solicit_at) ∧
      discovery.Link.next_due Mem { s2 with nd := { n3 with solicit_at := s'.nd.solicit_at } } = ok s'.due := by
    obtain ⟨n3, hl2, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      timers_loop2_pure 2 s2.nd s1.now 0#usize (by decide) rfl
    rw [hl2, Std.bind_ok] at htim_u
    have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
          (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
      have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
      rwa [this] at hr
    let sol3 : U64 :=
      if ((n3.solicit_at ≤ s1.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s1.now.val)
      then core.num.U64.MAX else n3.solicit_at
    have h1001v : (1001#u64).val = 1001 := rfl
    have hs2_repack : ({
        medium := s2.medium, address := s2.address, addresses := s2.addresses,
        addresses_len := s2.addresses_len, neighbours := s2.neighbours, keep_ms := s2.keep_ms,
        nd := { n3 with solicit_at := sol3 },
        owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
        owed_up := s2.owed_up, owed_up_start := s2.owed_up_start, owed_up_len := s2.owed_up_len,
        now := s2.now, due := s2.due, unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) =
        { s2 with nd := { n3 with solicit_at := sol3 } } := by cases s2; rfl
    simp only [h1001, Std.bind_ok, bind_tc_ok, elapsed_spec, h1001v] at htim_u
    have hsol_if : (if (((decide (n3.solicit_at ≤ s1.now) && decide (n3.solicitations = 0#u8)) &&
        decide (n3.enabled_at.val + 1001 ≤ s1.now.val)) = true) then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_if, Std.bind_ok] at htim_u
    obtain ⟨d', hd', -, -⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := sol3 } } (by change n3.own_len.val ≤ 4; rw [h2]; exact hcp2.2.2.1)
    let s2' : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
    have htim_u' : (do
        let i ← discovery.Link.next_due Mem s2'
        ok { s2' with due := i }) = ok s' := by
      simpa [s2', hs2_repack] using htim_u
    rw [hd', Std.bind_ok, ok.injEq] at htim_u'
    subst htim_u'
    exact ⟨n3, hl2, h1, h2, h3, h4, h5, h6, h7, h8, rfl, rfl, hd'⟩
  obtain ⟨n3, hl2, hn3_own, hn3_ownl, hn3_cache, hn3_ret, hn3_reach, hn3_sols, hn3_solat, hn3_enat,
    hs'_eq_s2, hsol_eq, hd'_eq⟩ := hl2_ok
  have hs'_up : s'.owed_up_len = s2.owed_up_len := by rw [hs'_eq_s2]
  have hs'_own : s'.nd.own = s1.nd.own := by rw [hs'_eq_s2]; exact hn3_own.trans hs2_own
  have hs'_ownl : s'.nd.own_len = s1.nd.own_len := by rw [hs'_eq_s2]; exact hn3_ownl.trans hs2_ownl
  have hs'_cache : s'.nd.cache = s2.nd.cache := by rw [hs'_eq_s2]; exact hn3_cache
  have hs'_ret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq_s2]; exact hn3_ret.trans (hs2_ret.trans hs1_ret)
  have hs'_reach : s'.nd.reachable_ms = s.nd.reachable_ms := by rw [hs'_eq_s2]; exact hn3_reach.trans (hs2_reach.trans (by rw [hs1_eq]))
  have hquiesc' : TimersQuiescent s' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi o ho ht hs
      rw [hnow', hs'_ret]
      rw [hs'_ownl] at hi
      rw [hs'_own] at ho
      have := hq0 i (Nat.zero_le _) hi o ho ht hs
      rwa [hs1_ret] at this
    · intro nb hnb hnbz hnbw
      rw [hs'_cache] at hnb
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hg : s2.nd.cache.val[j]? = some (s2.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
      rw [hnow', hs'_ret, hs'_reach]
      have hq := hq1 j (Nat.zero_le _) hj8 _ hg hnbz hnbw
      rwa [hs1_now, hs1_ret, (by rw [hs1_eq] : s1.nd.reachable_ms = s.nd.reachable_ms)] at hq
    · intro r hr hnz; rw [hnow']; exact hlive_r r hr hnz
  refine ⟨s', es, q', htim, hruns, hsil, hnow', halen, hnb, hunh, hkm, had, hownl, hup_mono,
    ⟨hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2⟩, inv', hquiesc', ?_, ?_⟩
  · -- Idempotence: `timers s' s'.now = ok s'`
    have hq_s' := hquiesc'
    -- Phase 0: `timers_loop0` is a no-op on `s'`
    obtain ⟨s'1, -, -, hl'0, _, _, _, _, hnoop'0, _⟩ :=
      timers_loop0_quiescent s'.nd.own_len.val inv' 0#usize (Nat.zero_le _) (by simp)
    have hs'1_id : s'1 = s' := hnoop'0 (fun j _ hj o ho ht hs => hq_s'.1 j hj o ho ht hs)
    subst s'1
    -- Phase 1: `timers_loop1` is a no-op on `s'`
    obtain ⟨s'2, hl'1, _, _, _, _, _, _, _, _, _, _, hnoop'1, _⟩ :=
      timers_loop1_quiescent_pure 8 s' (cachePure_of_stateInv inv') 0#usize (by decide) rfl
    have hs'2_id : s'2 = s' := hnoop'1 (fun j _ hj nb hnb hnbz => by
      refine ⟨fun hwn => hq_s'.2.1 nb (List.mem_of_getElem? hnb) hnbz hwn, ?_⟩
      intro has0
      have has0_s1 : nd.Nd.assigned_source Mem s1.nd = ok 0#u128 := by
        unfold nd.Nd.assigned_source nd.Nd.owned at has0 ⊢
        simpa only [hs'_own, hs'_ownl] using has0
      rw [hs'_cache] at hnb
      exact hw01 has0_s1 j (Nat.zero_le _) hj nb hnb hnbz)
    subst s'2
    -- Phase 2: `timers_loop2` is a no-op on `s'.nd`
    have hl'2 : discovery.Link.timers_loop2 Mem s'.nd s'.now 0#usize = ok s'.nd :=
      timers_loop2_noop 2 s'.nd s'.now 0#usize (by decide) rfl
        (fun j _ hj rt hrt hnz => hq_s'.2.2 rt (List.mem_of_getElem? hrt) hnz)
    -- Phase 3: RS solicitation window leaves `s'.nd.solicit_at` unchanged!
    have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
          (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
      have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
      rwa [this] at hr
    have hsol_noop : (if (((decide (s'.nd.solicit_at ≤ s'.now) && decide (s'.nd.solicitations = 0#u8)) &&
        decide (s'.nd.enabled_at.val + 1001 ≤ s'.now.val)) = true) then ok core.num.U64.MAX else ok s'.nd.solicit_at) =
        ok s'.nd.solicit_at := by
      have hsols_eq : s'.nd.solicitations = n3.solicitations := by rw [hs'_eq_s2]
      have henat_eq : s'.nd.enabled_at = n3.enabled_at := by rw [hs'_eq_s2]
      have hnow_eq : s'.now = s1.now := hnow'.trans hs1_now.symm
      rw [hsols_eq, henat_eq, hnow_eq]
      by_cases hc : (((decide (n3.solicit_at ≤ s1.now) && decide (n3.solicitations = 0#u8)) &&
          decide (n3.enabled_at.val + 1001 ≤ s1.now.val)) = true)
      · have hmax : s'.nd.solicit_at = core.num.U64.MAX := by rw [hsol_eq]; simp only [hc, ↓reduceIte]
        rw [hmax]; split_ifs <;> rfl
      · have hsame : s'.nd.solicit_at = n3.solicit_at := by rw [hsol_eq]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [hsame]; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    -- Phase 4: `next_due` returns `s'.due`!
    have hnd_eq : discovery.Link.next_due Mem s' = ok s'.due := by
      obtain ⟨d1, hd1, hdb1, hw1⟩ := LinkLayerNdCore.next_due_spec s' inv'.own_len_le
      obtain ⟨d2, hd2, hdb2, hw2⟩ := LinkLayerNdCore.next_due_spec { s2 with nd := { n3 with solicit_at := s'.nd.solicit_at } }
        (by change n3.own_len.val ≤ 4; rw [hn3_ownl, hs2_ownl]; exact inv1.own_len_le)
      rw [hd'_eq, ok.injEq] at hd2; subst hd2
      have hnd_s' : s'.nd = { n3 with solicit_at := s'.nd.solicit_at } := congrArg Link.nd hs'_eq_s2
      have hle1 : d1.val ≤ s'.due.val := by
        rcases hw2 with h | ⟨i, hi, o, ho, htent, h⟩ | ⟨nb, hnb, hnbz, h | ⟨hwn, h⟩⟩ | ⟨r, hr, hnz, h⟩
        · rw [h]; exact (hnd_s' ▸ hdb1.1)
        · rw [h]; exact hdb1.2.1 i (hnd_s' ▸ hi) o (hnd_s' ▸ ho) htent
        · rw [h]; exact (hdb1.2.2.1 nb (hnd_s' ▸ hnb) hnbz).1
        · rw [h, ← hnd_s']; exact (hdb1.2.2.1 nb (hnd_s' ▸ hnb) hnbz).2 hwn
        · rw [h]; exact hdb1.2.2.2 r (hnd_s' ▸ hr) hnz
      have hle2 : s'.due.val ≤ d1.val := by
        rcases hw1 with h | ⟨i, hi, o, ho, htent, h⟩ | ⟨nb, hnb, hnbz, h | ⟨hwn, h⟩⟩ | ⟨r, hr, hnz, h⟩
        · rw [h, hnd_s']; exact hdb2.1
        · rw [h]; exact hdb2.2.1 i (hnd_s' ▸ hi) o (hnd_s' ▸ ho) htent
        · rw [h]; exact (hdb2.2.2.1 nb (hnd_s' ▸ hnb) hnbz).1
        · rw [h, hnd_s']; exact (hdb2.2.2.1 nb (hnd_s' ▸ hnb) hnbz).2 hwn
        · rw [h]; exact hdb2.2.2.2 r (hnd_s' ▸ hr) hnz
      have hd1_eq : d1 = s'.due := UScalar.eq_of_val_eq (by omega)
      rwa [hd1_eq] at hd1
    have hs'_repack : ({
        medium := s'.medium, address := s'.address, addresses := s'.addresses,
        addresses_len := s'.addresses_len, neighbours := s'.neighbours, keep_ms := s'.keep_ms,
        nd := {
          own := s'.nd.own, own_len := s'.nd.own_len, cache := s'.nd.cache, routers := s'.nd.routers,
          base_reachable_ms := s'.nd.base_reachable_ms, reachable_ms := s'.nd.reachable_ms,
          retrans_ms := s'.nd.retrans_ms, cur_hop_limit := s'.nd.cur_hop_limit,
          link_mtu := s'.nd.link_mtu, dad_transmits := s'.nd.dad_transmits,
          loopback := s'.nd.loopback, solicitations := s'.nd.solicitations,
          solicit_at := s'.nd.solicit_at, seed := s'.nd.seed, generation := s'.nd.generation,
          dests := s'.nd.dests, enabled := s'.nd.enabled, enabled_at := s'.nd.enabled_at,
          rs_delay := s'.nd.rs_delay, last_rs := s'.nd.last_rs, ns_unheld := s'.nd.ns_unheld,
          dest_next := s'.nd.dest_next }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_start := s'.owed_up_start, owed_up_len := s'.owed_up_len,
        now := s'.now, due := s'.due, unheld_since := s'.unheld_since, arp_due := s'.arp_due } : ArrayLink) = s' := by
      cases s' with | mk _ _ _ _ _ _ nd' _ _ _ _ _ _ _ _ _ _ => cases nd'; rfl
    have h1001v : (1001#u64).val = 1001 := rfl
    unfold discovery.Link.timers
    rw [hl'0, Std.bind_ok]
    simp only [uncurry_apply_pair, hs'_repack, hl'1, Std.bind_ok, bind_tc_ok, hl'2, h1001, elapsed_spec, h1001v, hsol_noop]
    have hs'_repack2 : ({
        medium := s'.medium, address := s'.address, addresses := s'.addresses,
        addresses_len := s'.addresses_len, neighbours := s'.neighbours, keep_ms := s'.keep_ms,
        nd := { s'.nd with solicit_at := s'.nd.solicit_at },
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_start := s'.owed_up_start, owed_up_len := s'.owed_up_len,
        now := s'.now, due := s'.due, unheld_since := s'.unheld_since, arp_due := s'.arp_due } : ArrayLink) = s' := by
      cases s' with | mk _ _ _ _ _ _ nd' _ _ _ _ _ _ _ _ _ _ => cases nd'; rfl
    rw [hs'_repack2, hnd_eq, Std.bind_ok]
  · -- No-op when `TimersQuiescent s` and no unsendable `want_ns`
    intro hq_s hnw0
    have hs1_id : s1 = s := hnoop0 (fun j _ hj o ho ht hs => hq_s.1 j hj o ho ht hs)
    subst s1
    have hs2_id : s2 = s := hnoop1 (fun j _ hj nb hnb hnbz =>
      ⟨fun hwn => hq_s.2.1 nb (List.mem_of_getElem? hnb) hnbz hwn,
       fun has0 => hnw0 has0 nb (List.mem_of_getElem? hnb) hnbz⟩)
    subst s2
    have hl2_id := timers_loop2_noop 2 s.nd s.now 0#usize (by decide) rfl
      (fun j _ hj rt hrt hnz => hq_s.2.2 rt (List.mem_of_getElem? hrt) hnz)
    rw [hl2, ok.injEq] at hl2_id; subst hl2_id
    exact hs'_eq_s2

/-- `resolve6_now` preserves `TimersQuiescent` (any newly inserted entry has `since = s.now`
and `retrans_ms > 0`). -/
private theorem resolve6_now_preserves_quiescent {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (hrn : discovery.Link.resolve6_now Mem s s.now addr = ok s')
    (hq : TimersQuiescent s) :
    TimersQuiescent s' := by
  have hmcast := (is_multicast_spec addr).1
  by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true]
    unfold discovery.Link.resolve6_now at hrn
    rw [hmcast, Std.bind_ok, ite_eq_left hcond, ok.injEq] at hrn; subst hrn; exact hq
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      simp only [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm, Bool.or_false]
    unfold discovery.Link.resolve6_now at hrn
    simp only [hmcast, Std.bind_ok, bind_tc_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn
    obtain ⟨pl, hpl, hpl_le, _, hpl_lt, hpl_ne⟩ := place_spec s.nd addr
    rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok] at hrn
    have hret_pos : 0 < s.nd.retrans_ms.val := by have := inv.retrans_bounds.1; omega
    -- Helper: applying `nud_step none (.Send router)` via `apply6` preserves `TimersQuiescent`
    have happ_send : ∀ (s0 : ArrayLink) (q0 : _root_.Link.Calls.State) (inv0 : StateInv c s0 q0)
        (hq0 : TimersQuiescent s0) (rtr : nd.IsRouter) (s_out : ArrayLink),
        s0.now = s.now →
        activeCount s0.nd.cache.val + 1 < 8 →
        (∀ nb ∈ s0.nd.cache.val, nb.address ≠ addr) →
        discovery.Link.apply6 Mem s0 s.now addr (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
          { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s_out →
        TimersQuiescent s_out := by
      intro s0 q0 inv0 hq0 rtr s_out hs0_now hac_lt habs0 happ0
      obtain ⟨m0, hm0⟩ := exists_missedAt c q0.nd s0.now.val
      obtain ⟨s_a, -, -, happ_a, h_eq, hpost, -⟩ :=
        LinkLayerNdCore.apply6_spec inv0 addr
          (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
          { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No m0 hm0
          haddr_nz haddr_nm (fun _ _ _ => haddr_ne1)
          ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by simp [nd.NO_ACTIONS] at h⟩
          (fun _ _ _ _ h => by simp [nd.NO_ACTIONS] at h)
          (fun h => by simp [nd.NO_ACTIONS] at h)
          (fun _ _ _ _ => hac_lt)
          (fun _ nb hnb hna _ => absurd hna (habs0 nb hnb))
      rw [hs0_now] at happ_a; rw [happ_a, ok.injEq] at happ0; subst happ0
      have h_now : s_a.now = s0.now := by rw [h_eq]
      have h_own : s_a.nd.own = s0.nd.own := by rw [h_eq]
      have h_ownl : s_a.nd.own_len = s0.nd.own_len := by rw [h_eq]
      have h_ret : s_a.nd.retrans_ms = s0.nd.retrans_ms := by rw [h_eq]
      have h_rch : s_a.nd.reachable_ms = s0.nd.reachable_ms := by rw [h_eq]
      have h_rtr : s_a.nd.routers = s0.nd.routers := (hpost.2.2.2.2.2.2.2.1 (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS])).1
      refine ⟨?_, ?_, ?_⟩
      · intro i hi o ho ht hs; rw [h_now, h_ret]; rw [h_ownl] at hi; rw [h_own] at ho; exact hq0.1 i hi o ho ht hs
      · intro nb hnb hnbz hnbw
        rw [h_now, h_ret, h_rch]
        by_cases hna : nb.address = addr
        · obtain ⟨_, ha_eq, hen_eq, hcases, -⟩ := hpost.2.2.2.1 nb hnb hna
          cases ha_eq
          have hnb_rc : nb.entry.reach = .Incomplete := by rw [hen_eq]
          have hret0 : 0 < s0.nd.retrans_ms.val := by have := inv0.retrans_bounds.1; omega
          rcases hcases with ⟨nb0, hnb0_mem, hnb0_a, _⟩ | hsn
          · exact absurd hnb0_a (habs0 nb0 hnb0_mem)
          · refine ⟨(fun h => by rw [hnb_rc] at h; cases h), (fun h => by rw [hnb_rc] at h; cases h), fun _ => by rw [hsn]; omega⟩
        · exact hq0.2.1 nb (hpost.2.2.1 nb hnb hnbz hna) hnbz hnbw
      · intro r hr hnz; rw [h_now]; rw [h_rtr] at hr; exact hq0.2.2 r hr hnz
    by_cases hpl8 : pl < 8#usize
    · rw [ite_eq_left hpl8] at hrn
      have hpl_nat : pl.val < 8 := hpl8
      obtain ⟨en0, hen0, hen0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl_nat))
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, bind_tc_ok, hen0] at hrn
      obtain ⟨ac, hac, hacv⟩ := active_count_spec s.nd
      have hac_le8 : ac.val ≤ 8 := hacv.2
      obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      cases hrc : en0.entry.reach <;>
        simp only [hrc, Std.bind_ok, bind_tc_ok, hac, hac1, cache_len_eq,
          Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn
      · subst hrn; exact hq
      · subst hrn; exact hq
      · split_ifs at hrn with htrig
        · let s1 : ArrayLink := { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld en0.last_ns } }
          have hnote : discovery.Link.note_ns_evicted Mem s en0.last_ns = ok s1 := note_ns_evicted_spec s en0.last_ns
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s1.nd.cache.to_slice pl nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl_nat))
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s1.nd.cache sl2
          have hc_val : c_arr.val = s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            have hb : sl2.val = s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
              rw [hsl2v, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s1.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          let s2 : ArrayLink := { s1 with nd := { s1.nd with cache := c_arr } }
          have hq2 : TimersQuiescent s2 := by
            refine ⟨hq.1, ?_, hq.2.2⟩
            intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            by_cases hjp : j = pl.val
            · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
            · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
              exact hq.2.1 _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
          simp only [hnote, Std.bind_ok, bind_tc_ok, mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl2] at hrn
          obtain ⟨ac', hac', hac'v⟩ := active_count_spec s2.nd
          have hac'_le8 : ac'.val ≤ 8 := hac'v.2
          obtain ⟨ac'1, hac'1, hac'1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac') (y := 1#usize) (usize_add1_bound (by omega)))
          dsimp only [s2, c_arr] at hac'
          rw [hac', Std.bind_ok, hac'1, Std.bind_ok] at hrn
          by_cases hge : ac'1 ≥ 8#usize
          · rw [ite_eq_left hge, ok.injEq] at hrn; subst hrn; exact hq2
          · rw [ite_eq_right hge] at hrn
            have hac'1_lt : activeCount s2.nd.cache.val + 1 < 8 := by
              have h1 : ac'1.val = ac'.val + 1 := by simpa using hac'1v
              have h2 : ¬ (ac'1.val ≥ 8) := fun h => hge h
              rw [← hac'v.1]; omega
            obtain ⟨v, hv, -⟩ := victim_spec s2.nd
            dsimp only [s2, c_arr] at hv
            rw [hv, Std.bind_ok] at hrn
            by_cases hv8 : v = 8#usize
            · rw [ite_eq_left hv8, ok.injEq] at hrn; subst hrn; exact hq2
            · rw [ite_eq_right hv8] at hrn
              have hen0_get : s.nd.cache.val[pl.val]? = some en0 := by
                rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl_nat)]; simp only [Array.val_to_slice] at hen0v; rw [hen0v]
              obtain ⟨hen0_nz, nb_p, hnb_p_get, hnb_p_a⟩ := hpl_lt hpl_nat
              rw [hen0_get, Option.some.injEq] at hnb_p_get; subst hnb_p_get
              have hen0_addr : en0.address = addr := hnb_p_a
              have habs2 : ∀ nb ∈ s2.nd.cache.val, nb.address ≠ addr := by
                intro nb hnb heq; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at heq; exact haddr_nz (heq.symm.trans (by simp [nd.NO_NEIGHBOUR6]))
                · rw [List.getElem_set_ne (Ne.symm hjp)] at heq
                  exact inv.cache_nodup j pl.val hj8 hpl_nat hjp _ _
                    (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hen0_get
                    (heq ▸ haddr_nz) (by rw [hen0_addr]; exact hen0_nz) (heq.trans hen0_addr.symm)
              have happ_evict_eq : discovery.Link.apply6 Mem s s.now addr none nd.NO_ACTIONS discovery.Confirmed.No = ok s2 := by
                unfold discovery.Link.apply6
                simp only [nd.NO_ACTIONS, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
                  hpl, cache_len_eq, ite_eq_left hpl8, mem_cache_ref, array_as_ref_eq, hen0, hnote,
                  mem_cache_mut, array_as_mut_eq, hsl2, s2, c_arr]
              obtain ⟨m0, hm0⟩ := exists_missedAt c q.nd s.now.val
              obtain ⟨s2', -, q2, happ_evict, -, _, _, _, inv2⟩ :=
                LinkLayerNdCore.apply6_spec inv addr none nd.NO_ACTIONS discovery.Confirmed.No m0 hm0
                  haddr_nz haddr_nm (fun _ h => by cases h)
                  ⟨fun h => by simp [nd.NO_ACTIONS] at h, fun h => by simp [nd.NO_ACTIONS] at h⟩
                  (fun _ h => by cases h) (fun h => by simp [nd.NO_ACTIONS] at h)
                  (fun _ h => by cases h) (fun h => by simp [nd.NO_ACTIONS] at h)
              rw [happ_evict_eq, ok.injEq] at happ_evict; subst s2'
              have hb2 := is_router_spec s2.nd addr
              dsimp only [s2, c_arr] at hb2
              rw [hb2, Std.bind_ok] at hrn
              let b2 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s2.nd.routers.val, r.address = addr)
              let rtr : nd.IsRouter := if b2 then .Yes else .No
              have hrtr_eq : (if b2 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
                dsimp only [rtr]; cases b2 <;> rfl
              rw [hrtr_eq, Std.bind_ok] at hrn
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
              simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair] at hrn
              exact happ_send s2 q2 inv2 hq2 rtr s' rfl hac'1_lt habs2 hrn
        · rw [ok.injEq] at hrn; subst hrn; exact hq
      · subst hrn; exact hq
      · subst hrn; exact hq
    · rw [ite_eq_right hpl8] at hrn
      have habs_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
        intro nb hnb heq
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := fun h => hpl8 h; omega
        exact hpl_ne haddr_nz j (by omega) _ (List.getElem?_eq_getElem hj) heq
      obtain ⟨asrc, hasrc⟩ := assigned_source_pure s.nd inv.own_len_le
      rw [hasrc, Std.bind_ok] at hrn
      by_cases ha0 : asrc = 0#u128
      · rw [ite_eq_left ha0, ok.injEq] at hrn; subst hrn; exact hq
      · rw [ite_eq_right ha0] at hrn
        obtain ⟨ac, hac, hacv⟩ := active_count_spec s.nd
        have hac_le8 : ac.val ≤ 8 := hacv.2
        obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
        rw [hac, Std.bind_ok, hac1, Std.bind_ok] at hrn
        by_cases hge : ac1 ≥ 8#usize
        · rw [ite_eq_left hge, ok.injEq] at hrn; subst hrn; exact hq
        · rw [ite_eq_right hge] at hrn
          have hac1_lt : activeCount s.nd.cache.val + 1 < 8 := by
            have h1 : ac1.val = ac.val + 1 := by simpa using hac1v
            have h2 : ¬ (ac1.val ≥ 8) := fun h => hge h
            rw [← hacv.1]; omega
          obtain ⟨v, hv, -⟩ := victim_spec s.nd
          rw [hv, Std.bind_ok] at hrn
          by_cases hv8 : v = 8#usize
          · rw [ite_eq_left hv8, ok.injEq] at hrn; subst hrn; exact hq
          · rw [ite_eq_right hv8] at hrn
            have hb1 := is_router_spec s.nd addr
            rw [hb1, Std.bind_ok] at hrn
            let b1 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = addr)
            let rtr : nd.IsRouter := if b1 then .Yes else .No
            have hrtr_eq : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
              dsimp only [rtr]; cases b1 <;> rfl
            rw [hrtr_eq, Std.bind_ok] at hrn
            have hnud : nd.nud_step none (nd.Event.Send rtr) =
                ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
              unfold nd.nud_step nd.soliciting; simp [nd.NO_ACTIONS, Std.bind_ok]
            simp only [hnud, Std.bind_ok, bind_tc_ok, uncurry_apply_pair] at hrn
            exact happ_send s q inv hq rtr s' rfl hac1_lt habs_s hrn

/-- `prune_owed_loop0` preserves `TimersQuiescent`. -/
private theorem prune_owed_loop0_preserves_quiescent {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      TimersQuiescent s → TimersQuiescent s' := by
  intro m; induction m with
  | zero =>
    intro s s' q inv k hk hm hloop hq
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [discovery.Link.prune_owed_loop0.eq_1, ite_eq_right hnot, ok.injEq] at hloop
    have : s = s' := by cases s; cases s'; simp only [Prod.mk.injEq] at hloop; rcases hloop with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this; exact hq
  | succ m ih =>
    intro s s' q inv k hk hm hloop hq
    have hlt : k < s.owed_len := by scalar_tac
    have hkl : k.val < s.owed_len.val := hlt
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
      exact ih inv k1 (by omega) (by omega) hloop hq
    | Nd out =>
      obtain ⟨oe, hoe, -⟩ := entry_spec s.nd out.destination
      simp only [hoe, Std.bind_ok, bind_tc_ok] at hloop
      by_cases hcond : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oe) = true
      · simp only [hcond, ↓reduceIte] at hloop
        obtain ⟨s1, -, q1, hrn, -, -, hs1_now, _, _, hs1_olen, _, _, inv1⟩ := resolve6_now_spec inv out.destination
        simp only [hrn, Std.bind_ok, bind_tc_ok, hk1] at hloop
        have hq1 := resolve6_now_preserves_quiescent inv out.destination hrn hq
        exact ih inv1 k1 (by rw [hs1_olen]; omega) (by rw [hs1_olen]; omega) (hs1_now ▸ hloop) hq1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, bind_tc_ok, hk1] at hloop
        exact ih inv k1 (by omega) (by omega) hloop hq

/-- `prune_owed` preserves `TimersQuiescent` (note: if `s.owed_up_len = 16`, `timers` is a no-op on
already-quiescent slots when `TimersQuiescent s` holds, and `nsUnsendable` resets `since = s.now`
with `retrans_ms > 0`; `expire_anycast_owed` and `prune_owed_loop1` don't touch `nd`/`now`;
`prune_owed_loop0` preserves `TimersQuiescent`!). -/
theorem prune_owed_preserves_quiescent {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hq : TimersQuiescent s) :
    TimersQuiescent s' := by
  -- First phase: `if s.now ≥ s.due then timers else ok s`
  have hphase1 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ StateInv c s1 q1 ∧ TimersQuiescent s1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, -, q1, htim, -, -, hs1_now, _, _, _, _, _, _, _, _, inv1, hq1_lt16, _, _⟩ :=
        timers_quiescent_full inv hdue
      refine ⟨s1, q1, by rw [ite_eq_left hdue]; exact htim, hs1_now, inv1, ?_⟩
      -- Even if `s1.owed_up_len = 16`, `TimersQuiescent s` ALREADY held on `s`!
      -- Every DAD slot was quiescent -> `timers_loop0` was a no-op (`s0 = s`);
      -- Every cache slot with `want_ns = Nothing` was quiescent -> `neighbour_timer` was a no-op,
      -- and `nsUnsendable` sets `since := s.now` (quiescent since `retrans_ms > 0`)!
      -- Every router was live -> `timers_loop2` was a no-op!
      obtain ⟨s0, -, -, hl0, _, _, _, _, hnoop0, _⟩ :=
        timers_loop0_quiescent s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
      have hs0_id : s0 = s := hnoop0 (fun j _ hj o ho ht hs => hq.1 j hj o ho ht hs)
      subst s0
      obtain ⟨s2, hl1, _, hs2_now, hs2_own, hs2_ownl, hs2_ret, hs2_rch, _, _, hq1_lt, _, _, _⟩ :=
        timers_loop1_quiescent_pure 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl
      -- In `timers_loop1`, `neighbour_timer` NEVER fired (since `hq` held!), so `s2.owed_up_len = s.owed_up_len` and EVERY slot is quiescent!
      have hq_l1 : ∀ (m : Nat) (x : ArrayLink) (hcp : CachePure x) (pl : Usize),
          pl.val ≤ 8 → 8 - pl.val = m →
          (∀ n ∈ x.nd.cache.val, n.address ≠ 0#u128 → n.want_ns = .Nothing →
            (n.entry.reach = .Reachable → x.now.val < n.since.val + x.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → x.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → x.now.val < n.since.val + x.nd.retrans_ms.val)) →
          ∃ y : ArrayLink,
            discovery.Link.timers_loop1 Mem x x.now pl =
              ok (y.medium, y.address, y.addresses, y.addresses_len, y.neighbours, y.keep_ms,
                  y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
                  y.now, y.due, y.unheld_since, y.arp_due) ∧
            y.now = x.now ∧ y.nd.own = x.nd.own ∧ y.nd.own_len = x.nd.own_len ∧
            y.nd.routers = x.nd.routers ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.nd.reachable_ms = x.nd.reachable_ms ∧
            (∀ n ∈ y.nd.cache.val, n.address ≠ 0#u128 → n.want_ns = .Nothing →
              (n.entry.reach = .Reachable → y.now.val < n.since.val + y.nd.reachable_ms.val) ∧
              (n.entry.reach = .Delay → y.now.val < n.since.val + 5000) ∧
              ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → y.now.val < n.since.val + y.nd.retrans_ms.val)) := by
        intro m; induction m with
        | zero =>
          intro x _ pl hle hm hqx
          refine ⟨x, ?_, rfl, rfl, rfl, rfl, rfl, rfl, hqx⟩
          rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac)]
        | succ m ih =>
          intro x hcp pl hle hm hqx
          have hpl8 : pl.val < 8 := by omega
          obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
          have hn_get : x.nd.cache.val[pl.val]? = some n := by
            rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
          obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.2.2.1
          obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
          have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
          by_cases hnz : n.address ≠ 0#u128
          · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
            have hd_nt : decide (¬ true = true) = false := by decide
            have hd_nf : decide (¬ false = true) = true := by decide
            cases hwn : n.want_ns with
            | Nothing =>
              have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
              obtain ⟨x1, hnt, _, _, _, _, _, _, _, _, _, _, hnoop, _⟩ :=
                neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz hwn
              have hx1_id : x1 = x := hnoop (hqx n (List.mem_of_getElem? hn_get) hnz hwn)
              subst x1
              obtain ⟨y, hy, h1, h2, h3, h4, h5, h6, h7⟩ := ih x hcp pl1 (by omega) (by omega) hqx
              refine ⟨y, ?_, h1, h2, h3, h4, h5, h6, h7⟩
              have hlt : pl < 8#usize := hpl8
              rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
              simp only [Std.bind_ok, bind_tc_ok,
                mem_cache_ref, array_as_ref_eq, hn, hnz_b, ↓reduceIte, hwn, uncurry_apply_pair,
                hasrc, hd_nt, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq]
              by_cases hdl : n.deadline ≤ x.now
              · simp only [decide_eq_true hdl, ↓reduceIte, hnt, Std.bind_ok, bind_tc_ok, hpl1]; exact hy
              · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, bind_tc_ok, hpl1]; exact hy
            | Multicast | Unicast =>
              have hwn_nz : n.want_ns ≠ .Nothing := by rw [hwn]; intro h; cases h
              have hrc_ip := hcp.2.2.2.2.2.2.2.2.2 n (List.mem_of_getElem? hn_get) hnz hwn_nz
              by_cases ha0 : asrc = 0#u128
              · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
                have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
                  rw [hdl_nsv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
                obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hpl8))
                have hentry_n : entry = n := by
                  simp only [Array.val_to_slice] at hentry_eq hnv; rw [hentry_eq, ← hnv]
                let nb1 : nd.Neighbour6 :=
                  { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
                let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
                have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
                  have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by rw [hback_val, slice_set_val, Array.val_to_slice]
                  exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
                let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
                have hcp1 : CachePure x1 := by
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
                  · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = pl.val
                    · subst hjp; rw [List.getElem_set_self] at hnbw ⊢
                      unfold cacheDeadline; rcases hrc_ip with hr | hr <;> simp [nb1, x1, hr, hdl_ns_val]
                    · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                      exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
                  · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = pl.val
                    · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                    · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                      exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
                have hqx1 : ∀ nb ∈ x1.nd.cache.val, nb.address ≠ 0#u128 → nb.want_ns = .Nothing →
                    (nb.entry.reach = .Reachable → x1.now.val < nb.since.val + x1.nd.reachable_ms.val) ∧
                    (nb.entry.reach = .Delay → x1.now.val < nb.since.val + 5000) ∧
                    ((nb.entry.reach = .Incomplete ∨ nb.entry.reach = .Probe) → x1.now.val < nb.since.val + x1.nd.retrans_ms.val) := by
                  intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self]
                    have hretx : 0 < x.nd.retrans_ms.val := hcp.1
                    refine ⟨(fun hr => by rcases hrc_ip with h | h <;> rw [h] at hr <;> cases hr),
                      (fun hr => by rcases hrc_ip with h | h <;> rw [h] at hr <;> cases hr),
                      fun _ => by simp only [x1, nb1]; omega⟩
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                    exact hqx _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
                obtain ⟨y, hy, h1, h2, h3, h4, h5, h6, h7⟩ := ih x1 hcp1 pl1 (by omega) (by omega) hqx1
                refine ⟨y, ?_, h1, h2, h3, h4, h5, h6, h7⟩
                have hb1_true : (match n.entry.reach with | .Incomplete => ok true | .Reachable => ok false | .Stale => ok false | .Delay => ok false | .Probe => ok true) = ok true := by
                  rcases hrc_ip with hr | hr <;> simp [hr]
                have hlt : pl < 8#usize := hpl8
                rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
                simp only [Std.bind_ok, bind_tc_ok,
                  mem_cache_ref, array_as_ref_eq, hn, hnz_b, ↓reduceIte, hwn, uncurry_apply_pair,
                  hasrc, ha0, decide_true, hd_nf, not_false_eq_true, Bool.and_self, mem_cache_mut, array_as_mut_eq,
                  hidx_mut, lift, hentry_n]
                rcases hrc_ip with hr | hr <;>
                  simp only [hr, Std.bind_ok, bind_tc_ok, uncurry_apply_pair, ↓reduceIte, hdl_ns, hpl1] <;>
                  exact hy
              · obtain ⟨y, hy, h1, h2, h3, h4, h5, h6, h7⟩ := ih x hcp pl1 (by omega) (by omega) hqx
                refine ⟨y, ?_, h1, h2, h3, h4, h5, h6, h7⟩
                have hlt : pl < 8#usize := hpl8
                rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
                simp only [Std.bind_ok, bind_tc_ok,
                  mem_cache_ref, array_as_ref_eq, hn, hnz_b, ↓reduceIte, hwn, uncurry_apply_pair,
                  hasrc, decide_eq_false ha0, hd_nf, not_false_eq_true, decide_true, Bool.and_false, Bool.false_eq_true, Bool.false_and, hpl1]
                exact hy
          · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
            have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
            obtain ⟨y, hy, h1, h2, h3, h4, h5, h6, h7⟩ := ih x hcp pl1 (by omega) (by omega) hqx
            refine ⟨y, ?_, h1, h2, h3, h4, h5, h6, h7⟩
            have hlt : pl < 8#usize := hpl8
            rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
            simp only [Std.bind_ok, bind_tc_ok,
              mem_cache_ref, array_as_ref_eq, hn, hnz_f, Bool.false_eq_true, ↓reduceIte, hpl1]
            exact hy
      obtain ⟨y, hy, hy_now, hy_own, hy_ownl, hy_rtr, hy_ret, hy_rch, hy_q⟩ :=
        hq_l1 8 s (cachePure_of_stateInv inv) 0#usize (by decide) rfl hq.2.1
      have hl2_y : discovery.Link.timers_loop2 Mem y.nd s.now 0#usize = ok y.nd :=
        timers_loop2_noop 2 y.nd s.now 0#usize (by decide) rfl
          (fun j _ hj rt hrt hnz => hq.2.2 rt (by rw [← hy_rtr]; exact List.mem_of_getElem? hrt) hnz)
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
      simp only [uncurry_apply_pair, hs_repack, hy, Std.bind_ok, hl2_y] at htim_u
      -- `s1` only differs from `y` in `solicit_at` and `due`!
      have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
        obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
          (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
        have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
        rwa [this] at hr
      let sol_y : U64 :=
        if ((y.nd.solicit_at ≤ s.now) && (y.nd.solicitations = 0#u8)) && decide (y.nd.enabled_at.val + 1001 ≤ s.now.val)
        then core.num.U64.MAX else y.nd.solicit_at
      have h1001v : (1001#u64).val = 1001 := rfl
      simp only [h1001, Std.bind_ok, bind_tc_ok, elapsed_spec, h1001v] at htim_u
      have hsol_if : (if (((decide (y.nd.solicit_at ≤ s.now) && decide (y.nd.solicitations = 0#u8)) &&
          decide (y.nd.enabled_at.val + 1001 ≤ s.now.val)) = true) then ok core.num.U64.MAX else ok y.nd.solicit_at) = ok sol_y := by
        dsimp only [sol_y]; split_ifs <;> rfl
      rw [hsol_if, Std.bind_ok] at htim_u
      let y' : ArrayLink := { y with nd := { y.nd with solicit_at := sol_y } }
      obtain ⟨d_y, hd_y, -, -⟩ := LinkLayerNdCore.next_due_spec y' (by change y.nd.own_len.val ≤ 4; rw [hy_ownl]; exact inv.own_len_le)
      have hy_repack : ({
          medium := y.medium, address := y.address, addresses := y.addresses,
          addresses_len := y.addresses_len, neighbours := y.neighbours, keep_ms := y.keep_ms,
          nd := { y.nd with solicit_at := sol_y },
          owed := y.owed, owed_start := y.owed_start, owed_len := y.owed_len,
          owed_up := y.owed_up, owed_up_start := y.owed_up_start, owed_up_len := y.owed_up_len,
          now := y.now, due := y.due, unheld_since := y.unheld_since, arp_due := y.arp_due } : ArrayLink) = y' := by
        cases y; rfl
      have htim_u' : (do let i ← discovery.Link.next_due Mem y'; ok { y' with due := i }) = ok s1 := by
        simpa [hy_repack] using htim_u
      rw [hd_y, Std.bind_ok, ok.injEq] at htim_u'
      subst htim_u'
      refine ⟨?_, hy_q, ?_⟩
      · intro i hi o ho ht hs
        dsimp only [y'] at hi ho ⊢
        simpa only [hy_now, hy_own, hy_ownl, hy_ret] using hq.1 i (by simpa [hy_ownl] using hi) o (by simpa [hy_own] using ho) ht hs
      · intro r hr hnz
        dsimp only [y'] at hr ⊢
        simpa only [hy_now, hy_rtr] using hq.2.2 r (by simpa [hy_rtr] using hr) hnz
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, inv, hq⟩
  obtain ⟨s1, q1, hs1_exec, hs1_now, inv1, hq1⟩ := hphase1
  obtain ⟨s2, -, q2, hexp, -, -, hs2_eq, -, hnoexp2, -, inv2⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hq2 : TimersQuiescent s2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi o ho ht hs; rw [hs2_eq] at hi ho ⊢; exact hq1.1 i hi o ho ht hs
    · intro nb hnb hnbz hnbw; rw [hs2_eq] at hnb ⊢; exact hq1.2.1 nb hnb hnbz hnbw
    · intro r hr hnz; rw [hs2_eq] at hr ⊢; exact hq1.2.2 r hr hnz
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
  obtain ⟨s3, -, q3, hloop0, -, -, hs3_now, hs3_ow, hs3_st, hs3_len, hrest3, inv3⟩ :=
    prune_owed_loop0_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hq3 : TimersQuiescent s3 :=
    prune_owed_loop0_preserves_quiescent s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp) hloop0 hq2
  have hnoexp3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val < t0.val + 1001 := by
    rw [hs3_ow, hs3_st, hs3_len, hs3_now]
    intro out hout t0 ht0
    have := hnoexp2 out hout t0 ht0; rw [hs2_now, ← hs1_now]; exact this
  have hmax3 : s3.due = core.num.U64.MAX →
      ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax out hout hne
    obtain ⟨heq3, hfound⟩ := hrest3.2.2.2.2.2.2.2.2.2 hmax
    rw [heq3] at hout ⊢
    exact hfound out (by simpa using hout) hne
  obtain ⟨s4, -, -, hloop1, -, -, hs4_eq, _, _, _, _, _⟩ :=
    prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (by omega) hnoexp3 hmax3
      (fun out hout => by simp at hout)
  unfold discovery.Link.prune_owed at hpr
  rw [hs1_exec, Std.bind_ok, ← hs1_now, hexp, Std.bind_ok, mem_owed_ref,
    Std.bind_ok, hlen8, hs1_now, ← hs2_now] at hpr
  dsimp only at hpr
  rw [hloop0, Std.bind_ok] at hpr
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
  refine ⟨?_, ?_, ?_⟩
  · intro i hi o ho ht hs; rw [hs4_eq] at hi ho ⊢; exact hq3.1 i hi o ho ht hs
  · intro nb hnb hnbz hnbw; rw [hs4_eq] at hnb ⊢; exact hq3.2.1 nb hnb hnbz hnbw
  · intro r hr hnz; rw [hs4_eq] at hr ⊢; exact hq3.2.2 r hr hnz

/-- `NdRecvDeps.resolve6_spec` bridge: when `TimersQuiescent s`, `∃ a, q.nd.assigned a = true`,
and `(q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true`, `resolve6` only modifies
`cache`, `ns_unheld`, `solicit_at`, and `due`, emits only `.collect` / `.resolve`, and preserves
`(q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true`. -/
private theorem resolve6_ndRecv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hq : TimersQuiescent s) (hass : ∃ a, q.nd.assigned a = true)
    (addr : U128)
    (hall_inc : (q.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true) :
    ∃ s' es q',
      discovery.Link.resolve6 Mem s s.now addr = ok s' ∧
      s' = { s with
        nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
        due := s'.due } ∧
      (s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX) ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of addr)) ∧
      (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true ∧
      StateInv c s' q' := by
  have hmcast := (is_multicast_spec addr).1
  by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true]
    refine ⟨s, [], q, ?_, by cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
      Or.inl rfl, .nil rfl, by simp, hall_inc, inv⟩
    unfold discovery.Link.resolve6; rw [hmcast, Std.bind_ok, ite_eq_left hcond]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      simp only [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm, Bool.or_false]
    have hasrc_nz : nd.Nd.assigned_source Mem s.nd ≠ ok 0#u128 := by
      obtain ⟨asrc, hasrc, hnz⟩ := assigned_source_ne_zero_of_assigned inv hass
      rw [hasrc]; intro h; rw [ok.injEq] at h; exact hnz h
    -- Phase 1: `if s.now ≥ s.due then timers else ok s` only changes `solicit_at` and `due`, with ZERO RFC steps!
    have hphase1 : ∃ s1 : ArrayLink,
        (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with solicit_at := s1.nd.solicit_at }, due := s1.due } ∧
        (s1.nd.solicit_at = s.nd.solicit_at ∨ s1.nd.solicit_at = core.num.U64.MAX) ∧
        StateInv c s1 q := by
      by_cases hdue : s.due ≤ s.now
      · obtain ⟨s1, -, q1, htim, -, -, _, _, _, _, _, _, _, _, hrs1, inv1, _, _, hnoop1⟩ :=
          timers_quiescent_full inv hdue
        have hs1_eq := hnoop1 hq (fun h => absurd h hasrc_nz)
        -- `StateInv c s1 q` holds directly because `s1` only changed `solicit_at` (to `solicit_at` or `U64.MAX`) and `due` (with `inv1.due_bound`)!
        have inv1_q : StateInv c s1 q := by
          have hdue1 : dueBound s1 := inv1.due_bound
          have hrs_sat : s1.nd.solicit_at = s.nd.solicit_at ∨ s1.nd.solicit_at = core.num.U64.MAX := hrs1.2.2.2.2
          have hrs_sa' : s1.nd.solicit_at ≠ core.num.U64.MAX →
              s1.nd.enabled = nd.Enabled.Yes ∧
              _root_.Link.Nd.Host.RsTimes s1.nd.enabled_at.val q.nd.rs q.nd.ras ∧
              (∀ a ∈ q.nd.ras, a < s1.nd.enabled_at.val + s1.nd.rs_delay.val) ∧
              ∀ a ∈ q.nd.ras, ∀ t ∈ q.nd.rs, ¬ t ≤ a := by
            intro hne
            rcases hrs_sat with hsame | hmax
            · rw [hs1_eq] at hne ⊢; exact inv.rs_solicit_at (hsame ▸ hne)
            · exact absurd hmax hne
          refine
            { medium := by rw [hs1_eq]; exact inv.medium
              bareIp_false := inv.bareIp_false
              maxAddrs4_eq := inv.maxAddrs4_eq
              maxAddrs6_eq := inv.maxAddrs6_eq
              maxOwedUp_eq := inv.maxOwedUp_eq
              supportsLifetimes_eq := inv.supportsLifetimes_eq
              station_hrd := inv.station_hrd
              station_hw := by rw [hs1_eq]; exact inv.station_hw
              station_mac := by rw [hs1_eq]; exact inv.station_mac
              station_active := inv.station_active
              station_promisc := inv.station_promisc
              station_timeout := by rw [hs1_eq]; exact inv.station_timeout
              keep_ms_eq := by rw [hs1_eq]; exact inv.keep_ms_eq
              transmits_eq := by rw [hs1_eq]; exact inv.transmits_eq
              dad_one := by rw [hs1_eq]; exact inv.dad_one
              loopback_c := inv.loopback_c
              loopback_s := by rw [hs1_eq]; exact inv.loopback_s
              timerSlack_eq := inv.timerSlack_eq
              clock_eq := by rw [hs1_eq]; exact inv.clock_eq
              addrs4_len := by rw [hs1_eq]; exact inv.addrs4_len
              addrs4_nodup := by rw [hs1_eq]; exact inv.addrs4_nodup
              addrs4_eq := by rw [hs1_eq]; exact inv.addrs4_eq
              nb_nodup := by rw [hs1_eq]; exact inv.nb_nodup
              nb_resolved_in_table := by rw [hs1_eq]; exact inv.nb_resolved_in_table
              table_in_nb := by rw [hs1_eq]; exact inv.table_in_nb
              table_pro := by rw [hs1_eq]; exact inv.table_pro
              table_nodup := inv.table_nodup
              asked_bound := by rw [hs1_eq]; exact inv.asked_bound
              asked_spacing := inv.asked_spacing
              nb_asked_le := by rw [hs1_eq]; exact inv.nb_asked_le
              nb_want_unicast := by rw [hs1_eq]; exact inv.nb_want_unicast
              unheld_le := by rw [hs1_eq]; exact inv.unheld_le
              arp_due_bound := by rw [hs1_eq]; exact inv.arp_due_bound
              owed_start_lt := by rw [hs1_eq]; exact inv.owed_start_lt
              owed_len_le := by rw [hs1_eq]; exact inv.owed_len_le
              unresolved_owed_lt := by rw [hs1_eq]; exact inv.unresolved_owed_lt
              owed_arp_rel := by rw [hs1_eq]; exact inv.owed_arp_rel
              owed_nd_rel := by rw [hs1_eq]; exact inv.owed_nd_rel
              owed_up_start_lt := by rw [hs1_eq]; exact inv.owed_up_start_lt
              owed_up_len_le := by rw [hs1_eq]; exact inv.owed_up_len_le
              owed_up_eq := by rw [hs1_eq]; exact inv.owed_up_eq
              ipv6_enabled := inv.ipv6_enabled
              own_len_le := by rw [hs1_eq]; exact inv.own_len_le
              own_nonzero := by rw [hs1_eq]; exact inv.own_nonzero
              own_nodup := by rw [hs1_eq]; exact inv.own_nodup
              own_eq := by rw [hs1_eq]; exact inv.own_eq
              dups_mem := by rw [hs1_eq]; exact inv.dups_mem
              dups_false := inv.dups_false
              own_dad_inv := by rw [hs1_eq]; exact inv.own_dad_inv
              own_refused_inv := by (try rw [hs1_eq]); exact inv.own_refused_inv
              active_count_lt := by rw [hs1_eq]; exact inv.active_count_lt
              cache_nodup := by rw [hs1_eq]; exact inv.cache_nodup
              cache_nonmcast := by rw [hs1_eq]; exact inv.cache_nonmcast
              cache_eq := by rw [hs1_eq]; exact inv.cache_eq
              cache_fields := by rw [hs1_eq]; exact inv.cache_fields
              owedNs_perm := by rw [hs1_eq]; exact inv.owedNs_perm
              nsTimes_bound := by rw [hs1_eq]; exact inv.nsTimes_bound
              ns_unheld_le := by rw [hs1_eq]; exact inv.ns_unheld_le
              lastAnyNs_le := by rw [hs1_eq]; exact inv.lastAnyNs_le
              ns_unheld_le_last := by rw [hs1_eq]; exact inv.ns_unheld_le_last
              cache_last_ns_le_last := by rw [hs1_eq]; exact inv.cache_last_ns_le_last
              retransChangedAt_le := by rw [hs1_eq]; exact inv.retransChangedAt_le
              routers_nodup := by rw [hs1_eq]; exact inv.routers_nodup
              routers_eq := by rw [hs1_eq]; exact inv.routers_eq
              routers_fields := by rw [hs1_eq]; exact inv.routers_fields
              dests_nodup := by rw [hs1_eq]; exact inv.dests_nodup
              dests_nonmcast := by rw [hs1_eq]; exact inv.dests_nonmcast
              dest_next_lt := by rw [hs1_eq]; exact inv.dest_next_lt
              dests_eq := by rw [hs1_eq]; exact inv.dests_eq
              vars_eq := by rw [hs1_eq]; exact inv.vars_eq
              mtu_bounds := by rw [hs1_eq]; exact inv.mtu_bounds
              retrans_bounds := by rw [hs1_eq]; exact inv.retrans_bounds
              reachable_bounds := by rw [hs1_eq]; exact inv.reachable_bounds
              enabled_eq := by rw [hs1_eq]; exact inv.enabled_eq
              enabled_inv := by rw [hs1_eq]; exact inv.enabled_inv
              rs_len := by rw [hs1_eq]; exact inv.rs_len
              rs_last := by rw [hs1_eq]; exact inv.rs_last
              rs_solicit_at := hrs_sa'
              due_bound := hdue1 }
        exact ⟨s1, by rw [ite_eq_left hdue]; exact htim, hs1_eq, hrs1.2.2.2.2, inv1_q⟩
      · exact ⟨s, by rw [ite_eq_right hdue],
          by cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl, Or.inl rfl, inv⟩
    obtain ⟨s1, hs1_exec, hs1_eq, hsol1, inv1⟩ := hphase1
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    obtain ⟨s', es, q', hrn, hruns, _, _, _, _, _, hall_none, hf2, inv'⟩ :=
      LinkLayerNdCore.resolve6_now_spec inv1 addr
    have hs'_eq_s1 := hf2.2.2.2.2.2.2.2.2.2.2.1
    have hes_kind := hf2.2.2.2.2.2.2.2.2.2.2.2 hass
    have hs'_eq : s' = { s with
        nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld, solicit_at := s'.nd.solicit_at }
        due := s'.due } := by
      rw [hs'_eq_s1, hs1_eq]
    have hsol' : s'.nd.solicit_at = s.nd.solicit_at ∨ s'.nd.solicit_at = core.num.U64.MAX := by
      have : s'.nd.solicit_at = s1.nd.solicit_at := by rw [hs'_eq_s1]
      rw [this]; exact hsol1
    have hall_inc' : (q'.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true := by
      cases hc : q.nd.cache (ip6Of addr) with
      | none => exact hall_none hc
      | some en =>
        have hinc : en.reach = .incomplete := by simpa [hc] using hall_inc
        -- Since `q.nd.cache (ip6Of addr) = some en` with `en.reach = .incomplete`, `resolve6_now` returned `s' = s1` (no steps!)
        have hstep_pres : ∀ (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
            Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
            (∀ e ∈ xs, (∃ a, e = .collect s1.now.val a) ∨ e = .resolve s1.now.val (ip6Of addr)) →
            (qa.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true →
            (qb.nd.cache (ip6Of addr)).all (·.reach == .incomplete) = true := by
          intro qa qb xs hr hks hpre
          induction hr with
          | nil h => subst h; exact hpre
          | snoc _ hst ih =>
            have hmid := ih (fun e he => hks e (List.mem_append_left _ he))
            rcases hks _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | rfl
            · rcases hst with ⟨-, _, _, _, _, _, rfl⟩
              by_cases ha : ip6Of addr = a
              · simp [_root_.Link.Calls.NdState.setEntry, ha]
              · simpa [_root_.Link.Calls.NdState.setEntry, ha] using hmid
            · rcases hst with ⟨-, -, -, hca, -, -, -, -, -, rfl⟩
              simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
                _root_.Link.Nd.Host.nudStep, hca]
        exact hstep_pres q q' es hruns hes_kind hall_inc
    refine ⟨s', es, q', ?_, hs'_eq, hsol', hruns, by simpa [hs1_now] using hes_kind, hall_inc', inv'⟩
    unfold discovery.Link.resolve6
    rw [hmcast, Std.bind_ok]
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    rw [hs1_exec, Std.bind_ok, ← hs1_now]
    exact hrn

/-- Complete instantiation of all fields of `LinkLayerNdRecv.NdRecvDeps`. -/
theorem ndRecvDeps (c : _root_.Link.Calls.Config) : LinkLayerNdRecv.NdRecvDeps c where
  owned_spec := LinkLayerNdCore.owned_spec
  own_place_spec := LinkLayerNdCore.own_place_spec
  listens_spec := LinkLayerNdCore.listens_spec
  entry_spec := LinkLayerNdCore.entry_spec
  resolved_spec := fun n addr => by
    obtain ⟨r, hr, hrv⟩ := LinkLayerNdCore.resolved_spec n addr
    refine ⟨r, hr, ?_⟩
    rw [hrv]
    cases n.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
    | none => rfl
    | some nb => simp only [Option.bind_some]; cases nb.entry.reach <;> rfl
  set_dest_pure := LinkLayerNdCore.set_dest_pure
  owe_up_spec := LinkLayerNdCore.owe_up_spec
  owe_up_any_spec := LinkLayerNdCore.owe_up_any_spec
  unresolved_owed_count_spec := LinkLayerNdCore.unresolved_owed_count_spec
  drop_oldest_unresolved_spec := LinkLayerNdCore.drop_oldest_unresolved_spec
  next_due_spec := LinkLayerNdCore.next_due_spec
  found_duplicate_spec := LinkLayerNdCore.found_duplicate_spec
  refresh_deadlines_spec := LinkLayerNdCore.refresh_deadlines_spec
  router_lifetime_spec := LinkLayerNdCore.router_lifetime_spec
  group_link_spec := LinkLayerNdWire.group_link_spec
  owe_nd_na_writable := owe_nd_na_writable_bridge
  apply6_spec := apply6_ndRecv
  resolve6_spec := resolve6_ndRecv
  timers_spec := fun inv hdue_le => by
    obtain ⟨s', es, q', htim, hruns, hsil, hnow', _, _, _, _, _, _, _, hrs, inv', hq', _, _⟩ :=
      timers_quiescent_full inv hdue_le
    exact ⟨s', es, q', htim, hnow', hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2,
      hruns, hsil, fun hnm hnod => runs_silent_preserves_not_overdue hruns hsil hnm hnod (owedNsMatched_of_stateInv inv), inv', hq'⟩
  expire_anycast_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', hexp, hruns, hsil, hs'_eq, hs'_len, hnoexp, hcl, inv'⟩ :=
      LinkLayerNdCore.expire_anycast_owed_spec inv
    -- Every silent step in `expire_anycast_owed` only pops `owedNa` (or does nothing), leaving `own`/`cache`/`routers`/`dest`/`vars`/`ipv6Disabled` unchanged!
    have hq_fields : q'.nd.own = q.nd.own ∧ q'.nd.cache = q.nd.cache ∧ q'.nd.routers = q.nd.routers ∧
        q'.nd.dest = q.nd.dest ∧ q'.nd.vars = q.nd.vars ∧ q'.nd.ipv6Disabled = q.nd.ipv6Disabled := by
      have hs'_nd : s'.nd = s.nd := by rw [hs'_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, by rw [inv'.ipv6_enabled, inv.ipv6_enabled]⟩
      · rw [inv'.own_eq, inv.own_eq, hs'_nd]
      · funext a; rw [inv'.cache_eq, inv.cache_eq, hs'_nd]
      · funext a; rw [inv'.routers_eq, inv.routers_eq, hs'_nd]
      · funext a; rw [inv'.dests_eq, inv.dests_eq, hs'_nd]
      · rw [inv'.vars_eq, inv.vars_eq, hs'_nd]
    have hnoexp' : NoExpiredAnycast s' := by
      intro out hout t0 ht0
      have hs'_now : s'.now = s.now := by rw [hs'_eq]
      rw [hs'_now]; exact hnoexp out hout t0 ht0
    exact ⟨s', es, q', hexp, hs'_eq, hs'_len, hruns, hsil,
      hq_fields.1, hq_fields.2.1, hq_fields.2.2.1, hq_fields.2.2.2.1, hq_fields.2.2.2.2.1, hq_fields.2.2.2.2.2,
      fun hnm hnod => let ⟨h1, h2, _⟩ := hcl hnm hnod; ⟨h1, h2⟩, inv', hnoexp'⟩
  prune_owed_spec := fun inv => by
    obtain ⟨s', es, q', hpr, hruns, hsil, hnow', hnoexp, _, _,
      ⟨_, _, _, _, _, hup_mono, _, _, hrs⟩, inv'⟩ := LinkLayerNdCore.prune_owed_spec inv
    exact ⟨s', es, q', hpr, hnow', hrs.1, hrs.2.1, hrs.2.2.1, hrs.2.2.2.1, hrs.2.2.2.2, hup_mono,
      hruns, hsil, fun hnm hnod => runs_silent_preserves_not_overdue hruns hsil hnm hnod (owedNsMatched_of_stateInv inv), inv',
      fun hq => prune_owed_preserves_quiescent inv hpr hq, hnoexp⟩

end LinkLayerNdBridge
