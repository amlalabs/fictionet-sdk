import LinkLayerState
import LinkLayerReceive
import LinkLayerArp
import LinkLayerNdWire
import LinkLayerNdCore
import LinkLayerProgress

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

Provides the progress and quiescence bridge for `LinkLayerTop`:
1. `wakeRank` (`LinkLayerProgress.linkRank + 100 * knownNdCount`), `SolicitAtInv`,
   and monotonicity across `advance` and `request_header = none`.
2. `timers_rank_post` & `timers_rank_le` (plus strict decrease and post-timers quiescence).
3. `prune_owed_rank_post` & `prune_owed_rank_le`.
4. `prepare_none_not_overdue` (full `CleanAt (s'.now + 1)` from quiet `prepare = none` + `pull = .Nothing`).
5. `wake_step_progress` (Clause 4 of `MeetsRfc.progress`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerWakeProgress

/-! ## Section 1: `knownNdCount`, `wakeRank`, `SolicitAtInv`, and pure helpers -/

/-- Number of `Owed.Nd` entries in `s.owed` currently marked `TargetLink.Known`. -/
def knownNdCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP fun
    | .Arp _ => false
    | .Nd out => match out.target_link with | .Known => true | .Resolve => false

/-- True monotonic progress rank for `ArrayLink` (extends `LinkLayerProgress.linkRank`
with `100 * knownNdCount s` so `prune_owed` flipping a stale-evicted `.Known` NA to
`.Resolve` strictly decreases the rank, plus `(if s.now.val < U64.max / 2 then 1 else 0)`
so any wake advance crossing `U64.max / 2` strictly decreases the rank). -/
def wakeRank (s : ArrayLink) : Nat :=
  LinkLayerProgress.linkRank s + 100 * knownNdCount s +
    (if s.now.val < U64.max / 2 then 1 else 0)

def isTentative (o : nd.Own) : Bool :=
  match o.state with | .Tentative => true | _ => false

/-- Core rank terms before `unheldZeroLive`, `due < pureNextDue`, `arp_due < pureExactArpDue`,
and `now < U64.max / 2`. -/
def coreWakeRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  40 * unresolvedNoCacheCount s +
  100 * knownNdCount s

theorem wakeRank_eq_core (s : ArrayLink) :
    wakeRank s = coreWakeRank s +
      (if unheldZeroLive s then 4 else 0) +
      (if s.due.val < pureNextDue s then 1 else 0) +
      (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0) +
      (if s.now.val < U64.max / 2 then 1 else 0) := by
  have htent : ∀ (p : nd.Own → Bool), (∀ o, p o = isTentative o) → ∀ l : List nd.Own,
      l.countP p = l.countP isTentative :=
    fun p hp l => List.countP_congr fun o _ => by rw [hp o]
  unfold wakeRank coreWakeRank LinkLayerProgress.linkRank
  rw [htent _ (fun o => by cases h : o.state <;> simp [isTentative, h])]
  omega

/-- Exact value invariant for `s.nd.solicit_at` (tracked in `TopExtra`). -/
def SolicitAtInv (s : ArrayLink) : Prop :=
  s.nd.solicit_at ≠ core.num.U64.MAX →
    (s.nd.solicitations = 0#u8 ∧
      s.nd.solicit_at.val = activeAt (s.nd.enabled_at.val + s.nd.rs_delay.val)) ∨
    (0 < s.nd.solicitations.val ∧ s.nd.solicitations.val < 3 ∧
      ∃ l : U64, s.nd.last_rs = .At l ∧
        s.nd.solicit_at.val = activeAt (l.val + 4000))

theorem wakeRank_advance_le (s : ArrayLink) (now' : U64) (hle : s.now.val ≤ now'.val) :
    wakeRank { s with now := now' } ≤ wakeRank s := by
  unfold wakeRank
  have hk : knownNdCount { s with now := now' } = knownNdCount s := rfl
  have hl := linkRank_advance_le s now' hle
  rw [hk]
  by_cases h1 : s.now.val < U64.max / 2 <;> by_cases h2 : now'.val < U64.max / 2 <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

theorem wakeRank_advance_strict_half (s : ArrayLink) (now' : U64)
    (hs : s.now.val < U64.max / 2) (hn : U64.max / 2 ≤ now'.val) :
    wakeRank { s with now := now' } < wakeRank s := by
  unfold wakeRank
  have hk : knownNdCount { s with now := now' } = knownNdCount s := rfl
  have hl := linkRank_advance_le s now' (by omega)
  rw [hk]
  have h1 : ¬ (now'.val < U64.max / 2) := by omega
  simp only [hs, h1, ↓reduceIte]
  omega

theorem wakeRank_request_header_none_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s')) :
    wakeRank s' ≤ wakeRank s := by
  obtain ⟨hs'_eq, -, -⟩ := request_header_none_exact inv hreq
  unfold wakeRank
  have hk : knownNdCount s' = knownNdCount s := by rw [hs'_eq]; rfl
  have hnow : s'.now = s.now := by rw [hs'_eq]
  have hl := linkRank_request_header_none_le inv hreq
  rw [hk, hnow]; omega

theorem wakeRank_request_header_none_strict {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hhalf : s.now.val < U64.max / 2)
    (hge : s.arp_due.val ≤ s.now.val) :
    s'.arp_due.val = pureExactArpDue s ∧
    (s.now.val < pureExactArpDue s → wakeRank s' < wakeRank s) := by
  obtain ⟨hs'_eq, -, -⟩ := request_header_none_exact inv hreq
  obtain ⟨hval, hstrict⟩ := linkRank_request_header_none_strict inv hreq hhalf hge
  refine ⟨hval, fun hlt => ?_⟩
  unfold wakeRank
  have hk : knownNdCount s' = knownNdCount s := by rw [hs'_eq]; rfl
  have hnow : s'.now = s.now := by rw [hs'_eq]
  have hl := hstrict hlt
  rw [hk, hnow]; omega

theorem list_sum_map_set {α : Type} (f : α → Nat) (l : List α) (i : Nat) (x : α)
    (hi : i < l.length) :
    ((l.set i x).map f).sum + f (l[i]'hi) = (l.map f).sum + f x := by
  induction l generalizing i with
  | nil => cases hi
  | cons a tl ih =>
    cases i with
    | zero => simp [List.set, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    | succ j =>
      have hj : j < tl.length := by simp at hi; omega
      have h := ih j hj
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

theorem countP_filter_le {α : Type} (p q : α → Bool) (l : List α) :
    (l.filter q).countP p ≤ l.countP p := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases q a <;> simp only [List.countP_cons, Bool.false_eq_true, ↓reduceIte] <;>
      (cases p a <;> simp <;> omega)

theorem countP_mono {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) (l : List α) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.countP_cons]
    cases hp : p a with
    | false => cases q a <;> simp <;> omega
    | true => rw [h a hp]; simp; omega

private theorem foldl_min_le_init {α : Type} (l : List α) (f : α → Nat) (acc : Nat) :
    l.foldl (fun a x => min a (f x)) acc ≤ acc := by
  induction l generalizing acc with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (ih (min acc (f x))) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (l : List α) (f : α → Nat) (acc : Nat) :
    ∀ x ∈ l, l.foldl (fun a y => min a (f y)) acc ≤ f x := by
  induction l generalizing acc with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    intro x hx
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init ys f (min acc (f x))) (Nat.min_le_right _ _)
    · exact ih (min acc (f y)) x hmem

private theorem le_foldl_min {α : Type} (l : List α) (f : α → Nat) (acc d : Nat)
    (hd_acc : d ≤ acc) (hd_all : ∀ x ∈ l, d ≤ f x) :
    d ≤ l.foldl (fun a x => min a (f x)) acc := by
  induction l generalizing acc with
  | nil => exact hd_acc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (min acc (f x)) (le_min hd_acc (hd_all x List.mem_cons_self))
      (fun y hy => hd_all y (List.mem_cons_of_mem _ hy))

/-- Exact equality between `discovery.Link.next_due` and `LinkLayerProgress.pureNextDue`. -/
theorem next_due_eq_pureNextDue (s : ArrayLink) (hown : s.nd.own_len.val ≤ 4) {d : U64}
    (hd : discovery.Link.next_due Mem s = ok d) :
    d.val = pureNextDue s := by
  obtain ⟨d', hd', hdb, hwit⟩ := LinkLayerNdCore.next_due_spec s hown
  rw [hd, ok.injEq] at hd'; subst hd'
  obtain ⟨hdb_sol, hdb_own, hdb_cache, hdb_rtr⟩ := hdb
  dsimp only at hdb_sol hdb_own hdb_cache hdb_rtr
  let fOwn : nd.Own → Nat := fun o => match o.state with | .Tentative => o.deadline.val | _ => U64.max
  let fCache : nd.Neighbour6 → Nat := fun n =>
    if n.address == 0#u128 then U64.max
    else
      match n.want_ns with
      | .Nothing => n.deadline.val
      | _ => min n.deadline.val (activeAt (whenReady (whenMax s.nd.ns_unheld n.last_ns) s.nd.retrans_ms.val))
  let fRtr : nd.Router6 → Nat := fun r => if r.address == 0#u128 then U64.max else r.until.val
  have hu64_le : ∀ x : U64, x.val ≤ U64.max := fun x => by
    have := x.hBounds; have := u64_max_nat; simp [UScalarTy.numBits] at *; omega
  have hstep_own : ∀ {g : Nat → nd.Own → Nat},
      (∀ acc o, g acc o = match o.state with | .Tentative => min acc o.deadline.val | _ => acc) →
      ∀ (l : List nd.Own) (acc : Nat), acc ≤ U64.max →
      l.foldl g acc = l.foldl (fun acc o => min acc (fOwn o)) acc := by
    intro g hg l acc hacc
    induction l generalizing acc with
    | nil => rfl
    | cons o os ih =>
      simp only [List.foldl_cons, hg]
      cases hst : o.state with
      | Tentative =>
        simp only [fOwn, hst]
        exact ih (min acc o.deadline.val) (Nat.le_trans (Nat.min_le_left _ _) hacc)
      | Assigned | Duplicate =>
        simp only [fOwn, hst, Nat.min_eq_left hacc]
        exact ih acc hacc
  have hstep_cache : ∀ {g : Nat → nd.Neighbour6 → Nat},
      (∀ acc n, g acc n =
        if n.address == 0#u128 then acc
        else
          let acc1 := min acc n.deadline.val
          match n.want_ns with
          | .Nothing => acc1
          | _ => min acc1 (activeAt (whenReady (whenMax s.nd.ns_unheld n.last_ns) s.nd.retrans_ms.val))) →
      ∀ (l : List nd.Neighbour6) (acc : Nat), acc ≤ U64.max →
      l.foldl g acc = l.foldl (fun acc n => min acc (fCache n)) acc := by
    intro g hg l acc hacc
    induction l generalizing acc with
    | nil => rfl
    | cons n ns ih =>
      simp only [List.foldl_cons, hg]
      by_cases hz : (n.address == 0#u128) = true
      · simp only [hz, ↓reduceIte, fCache, Nat.min_eq_left hacc]
        exact ih acc hacc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, fCache]
        cases hwn : n.want_ns with
        | Nothing =>
          exact ih (min acc n.deadline.val) (Nat.le_trans (Nat.min_le_left _ _) hacc)
        | Multicast | Unicast =>
          rw [Nat.min_assoc]
          exact ih _ (Nat.le_trans (Nat.min_le_left _ _) hacc)
  have hstep_rtr : ∀ (l : List nd.Router6) (acc : Nat), acc ≤ U64.max →
      l.foldl (fun acc r => if r.address == 0#u128 then acc else min acc r.until.val) acc =
      l.foldl (fun acc r => min acc (fRtr r)) acc := by
    intro l acc hacc
    induction l generalizing acc with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.foldl_cons]
      by_cases hz : (r.address == 0#u128) = true
      · simp only [hz, ↓reduceIte, fRtr, Nat.min_eq_left hacc]
        exact ih acc hacc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, fRtr]
        exact ih (min acc r.until.val) (Nat.le_trans (Nat.min_le_left _ _) hacc)
  have hpure_eq : pureNextDue s =
      s.nd.routers.val.foldl (fun acc r => min acc (fRtr r))
        (s.nd.cache.val.foldl (fun acc n => min acc (fCache n))
          ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val)) := by
    unfold pureNextDue; dsimp only
    have h0 : s.nd.solicit_at.val ≤ U64.max := hu64_le s.nd.solicit_at
    rw [hstep_own (fun acc o => by cases h : o.state <;> simp [h]) _ _ h0]
    have h1 : (s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val ≤ U64.max :=
      Nat.le_trans (foldl_min_le_init _ _ _) h0
    rw [hstep_cache (fun acc n => by
        by_cases hz : (n.address == 0#u128) = true
        · simp [hz]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]; cases h : n.want_ns <;> simp [h])
      s.nd.cache.val ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val) h1]
    have h2 : s.nd.cache.val.foldl (fun acc n => min acc (fCache n))
        ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val) ≤ U64.max :=
      Nat.le_trans (foldl_min_le_init _ _ _) h1
    rw [hstep_rtr s.nd.routers.val
      (s.nd.cache.val.foldl (fun acc n => min acc (fCache n))
        ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val)) h2]
  let target : Nat :=
    s.nd.routers.val.foldl (fun acc r => min acc (fRtr r))
      (s.nd.cache.val.foldl (fun acc n => min acc (fCache n))
        ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val))
  rw [hpure_eq]
  have hle1 : d.val ≤ target := by
    dsimp only [target]
    apply le_foldl_min
    · apply le_foldl_min
      · apply le_foldl_min _ _ _ _ hdb_sol
        intro o ho
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho
        have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
        have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
        have hi2 : i < s.nd.own.val.length := by omega
        have hget' : s.nd.own.val[i]? = some o := by
          rw [List.getElem?_eq_getElem hi2]; rw [List.getElem_take] at hget; exact congrArg some hget
        cases hst : o.state with
        | Tentative => simp only [fOwn, hst]; exact hdb_own i hi1 o hget' hst
        | Assigned | Duplicate => simp only [fOwn, hst]; exact hu64_le d
      · intro n hn
        by_cases hnz : n.address = 0#u128
        · simp [fCache, hnz]; exact hu64_le d
        · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          simp only [fCache, hbz, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hd1, hd2⟩ := hdb_cache n hn hnz
          cases hwn : n.want_ns with
          | Nothing => exact hd1
          | Multicast | Unicast => exact le_min hd1 (hd2 (by simp [hwn]))
    · intro r hr
      by_cases hnz : r.address = 0#u128
      · simp [fRtr, hnz]; exact hu64_le d
      · have hbz : (r.address == 0#u128) = false := beq_false_of_ne hnz
        simp only [fRtr, hbz, Bool.false_eq_true, ↓reduceIte]
        exact hdb_rtr r hr hnz
  have hle2 : target ≤ d.val := by
    dsimp only [target]
    rcases hwit with rfl | ⟨i, hi, o, ho, hst, rfl⟩ | ⟨n, hn, hnz, hnc⟩ | ⟨r, hr, hnz, rfl⟩
    · exact Nat.le_trans (foldl_min_le_init _ _ _)
        (Nat.le_trans (foldl_min_le_init _ _ _) (foldl_min_le_init _ _ _))
    · have ho_take : o ∈ s.nd.own.val.take s.nd.own_len.val := by
        have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
        have hget : (s.nd.own.val.take s.nd.own_len.val)[i]? = some o := by
          rw [List.getElem?_take_of_lt hi]; exact ho
        exact List.mem_of_getElem? hget
      have h1 := foldl_min_le_mem (s.nd.own.val.take s.nd.own_len.val) fOwn s.nd.solicit_at.val o ho_take
      simp only [fOwn, hst] at h1
      exact Nat.le_trans (foldl_min_le_init _ _ _) (Nat.le_trans (foldl_min_le_init _ _ _) h1)
    · have h1 := foldl_min_le_mem s.nd.cache.val fCache
        ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val) n hn
      have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [fCache, hbz, Bool.false_eq_true, ↓reduceIte] at h1
      rcases hnc with rfl | ⟨hwn, hval⟩
      · have h2 : fCache n ≤ n.deadline.val := by
          simp only [fCache, hbz, Bool.false_eq_true, ↓reduceIte]
          cases n.want_ns <;> first | exact le_refl _ | exact Nat.min_le_left _ _
        simp only [fCache, hbz, Bool.false_eq_true, ↓reduceIte] at h2
        exact Nat.le_trans (foldl_min_le_init _ _ _) (Nat.le_trans h1 h2)
      · have h2 : (match n.want_ns with
            | .Nothing => n.deadline.val
            | _ => min n.deadline.val (activeAt (whenReady (whenMax s.nd.ns_unheld n.last_ns) s.nd.retrans_ms.val))) ≤
            activeAt (whenReady (whenMax s.nd.ns_unheld n.last_ns) s.nd.retrans_ms.val) := by
          cases hw' : n.want_ns with
          | Nothing => exact absurd hw' hwn
          | Multicast | Unicast => exact Nat.min_le_right _ _
        rw [hval]
        exact Nat.le_trans (foldl_min_le_init _ _ _) (Nat.le_trans h1 h2)
    · have h1 := foldl_min_le_mem s.nd.routers.val fRtr
        (s.nd.cache.val.foldl (fun acc n => min acc (fCache n))
          ((s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val)) r hr
      have hbz : (r.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [fRtr, hbz, Bool.false_eq_true, ↓reduceIte] at h1
      exact h1
  omega

/-- Under `StateInv`, an `Owed.Nd` whose destination has a non-`Incomplete` Neighbor Cache entry
cannot have `target_link = .Resolve` (hence must already have `target_link = .Known`). -/
theorem resolved_not_resolve_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {out : ndwire.NdOut} (hout : Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
    {n : nd.Neighbour6} (hn : n ∈ s.nd.cache.val) (hnz : n.address ≠ 0#u128)
    (haddr : n.address = out.destination) (hreach : n.entry.reach ≠ .Incomplete) :
    out.target_link = .Known := by
  obtain ⟨dr, lv, -, -, hlive⟩ := inv.owed_nd_rel
  have hout_nd : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    unfold owedNds
    rw [List.mem_filterMap]
    exact ⟨Owed.Nd out, hout, rfl⟩
  obtain ⟨sol, -, hrel⟩ := list_forall2_mem_left hlive hout_nd
  have hdst_eq : ip6Of out.destination =
      (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination :=
    hrel.2.2.1
  have hcache_some : ∃ en, q.nd.cache (ip6Of out.destination) = some en ∧ en.reach ≠ .incomplete := by
    rw [inv.cache_eq]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hpred : (fun nb : nd.Neighbour6 => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of out.destination))
        (s.nd.cache.val[j]'hj) = true := by
      have hne0 : out.destination ≠ 0#u128 := haddr ▸ hnz
      simp [bne_iff_ne, hne0, haddr]
    cases hfind : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of out.destination)) with
    | none =>
      exact absurd hpred (by have := List.find?_eq_none.mp hfind _ (List.getElem_mem hj); simpa using this)
    | some nb =>
      have hnb_mem := List.mem_of_find?_eq_some hfind
      have hnb_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnb_pred
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hnb_mem
      have hjeq : j' = j := by
        by_contra hne
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hj'8 : j' < 8 := by rw [cache_len_8] at hj'; exact hj'
        exact inv.cache_nodup j' j hj'8 hj8 hne _ _ (List.getElem?_eq_getElem hj') (List.getElem?_eq_getElem hj)
          hnb_pred.1 hnz (ip6Of_inj (hnb_pred.2.trans (congrArg ip6Of haddr.symm)))
      subst hjeq
      refine ⟨readEntry (s.nd.cache.val[j']'hj').entry, by simp, ?_⟩
      cases hr : (s.nd.cache.val[j']'hj').entry.reach <;> simp [readEntry, readReach, hr] at hreach ⊢
  cases htl : out.target_link with
  | Known => rfl
  | Resolve =>
    exfalso
    have htl_rel := hrel.2.2.2.2.1
    rw [htl] at htl_rel
    obtain ⟨en, hc_en, hrc_ne⟩ := hcache_some
    have hall := htl_rel.2
    rw [← hdst_eq, hc_en] at hall
    simp only [Option.all_some, beq_iff_eq] at hall
    exact hrc_ne hall

/-! ## Section 2: `resolve_owed_na`, `finish_apply6`, and `timers` rank & quiescence -/

/-- When every queued `Owed.Nd` to `dst` already has `target_link = .Known`,
`resolve_owed_na_loop` never increases `knownNdCount` and never creates any `.Resolve` item. -/
theorem resolve_owed_na_loop_rank (dst : U128) (link : Std.Array U8 6#usize) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      (∀ out, Owed.Nd out ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val →
        out.destination = dst → out.target_link = .Known) →
      ∃ s' : ArrayLink,
        discovery.Link.resolve_owed_na_loop Mem s s.now dst link 8#usize k =
          ok (s'.medium, s'.address, s'.addresses, s'.addresses_len,
            s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        knownNdCount s' ≤ knownNdCount s ∧
        unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s := by
  intro m
  induction m with
  | zero =>
    intro s k hst hlen hk hm _
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s, rfl, rfl, hst, le_refl _, le_refl _, le_refl _⟩
  | succ m ih =>
    intro s k hst hlen hk hm hall
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    have hk_lt : k.val < s.owed_len.val := hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hst (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; omega))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [howed8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    have hdrop_split : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), hitem_eq]
    cases hitem_c : item with
    | Arp a =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      have hall1 : ∀ out, Owed.Nd out ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k1.val →
          out.destination = dst → out.target_link = .Known := by
        intro out hout; rw [hk1e] at hout
        exact hall out (by rw [hdrop_split]; exact List.mem_cons_of_mem _ hout)
      obtain ⟨s', hs', hs'_eq, hst', hlen', hkn', hunr'⟩ := ih s k1 hst hlen (by omega) (by omega) hall1
      exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, hst', hlen', hkn', hunr'⟩
    | Nd out =>
      by_cases hdeq : out.destination = dst
      · simp only [hdeq, ↓reduceIte]
        have hout_known : out.target_link = .Known :=
          hall out (by rw [hdrop_split, hitem_c]; exact List.mem_cons_self) hdeq
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
          rwa [this] at hr
        have hstep_res : ∀ (w : When) (expired : Bool),
            ∃ s' : ArrayLink,
              (if expired = true then do
                  let (_, self1) ← Link.pop_owed Mem s k
                  discovery.Link.resolve_owed_na_loop Mem self1 s.now dst link 8#usize k
                else do
                  let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed
                  let s2 ← s1.update idx (Owed.Nd { out with «to» := link, anycast_at := w, target_link := .Known })
                  let k1 ← k + 1#usize
                  discovery.Link.resolve_owed_na_loop Mem { s with owed := as_mut_back s2 } s.now dst link 8#usize k1) =
                ok (s'.medium, s'.address, s'.addresses, s'.addresses_len,
                  s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
                  s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
                  s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
              s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
              s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
              knownNdCount s' ≤ knownNdCount s ∧
              unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s := by
          intro w expired
          by_cases hex : expired = true
          · simp only [hex, ↓reduceIte]
            obtain ⟨popped, s1, hpop, hs1_st, hs1_len, hs1_eq, hpop_split, hpop_ring⟩ :=
              pop_owed_spec s k hst hlen hk_lt
            have hs1_now : s1.now = s.now := by rw [hs1_eq]
            have hs1_nd : s1.nd = s.nd := by rw [hs1_eq]
            have hkn1 : knownNdCount s1 ≤ knownNdCount s := by
              unfold knownNdCount
              rw [hpop_ring, List.countP_append]
              conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
              omega
            have hunr1 : unresolvedNoCacheCount s1 ≤ unresolvedNoCacheCount s := by
              unfold unresolvedNoCacheCount
              rw [hs1_nd, hpop_ring, List.countP_append]
              conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
              omega
            have hall1 : ∀ out', Owed.Nd out' ∈ (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).drop k.val →
                out'.destination = dst → out'.target_link = .Known := by
              intro out' hout'
              rw [hpop_ring, List.drop_append_of_le_length (by simp [List.length_take, hrl]; omega)] at hout'
              have hdrop_t : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).drop k.val = [] := by
                rw [List.drop_eq_nil_iff]; simp [List.length_take]
              rw [hdrop_t, List.nil_append] at hout'
              exact hall out' (by rw [hdrop_split]; exact List.mem_cons_of_mem _ hout')
            obtain ⟨s', hs', hs'_eq, hst', hlen', hkn', hunr'⟩ := ih s1 k hs1_st (by omega) (by omega) (by omega) hall1
            refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], hst', by omega, by omega, by omega⟩
            rw [hpop, Std.bind_ok, ← hs1_now]; exact hs'
          · simp only [eq_false hex, Bool.false_eq_true, ↓reduceIte]
            let out_k : ndwire.NdOut := { out with «to» := link, anycast_at := w, target_link := .Known }
            obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx (Owed.Nd out_k) (by simp [Slice.length, Array.val_to_slice, howed8]; omega))
            let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
            have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out_k) := by
              have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out_k) := by rw [hsl2v, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
            let s1 : ArrayLink := { s with owed := ow_arr }
            have hs1_len : s1.owed_len = s.owed_len := rfl
            have hring1 : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set k.val (Owed.Nd out_k) := by
              rw [how_val, hidxv]
              exact ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 k.val (Owed.Nd out_k) howed8 hst hlen hk_lt
            have hkn1 : knownNdCount s1 = knownNdCount s := by
              unfold knownNdCount
              change (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).countP _ = _
              rw [hring1]
              have hc := countP_set (fun | Owed.Arp _ => false | Owed.Nd o => match o.target_link with | .Known => true | .Resolve => false)
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) k.val (Owed.Nd out_k) (by omega)
              rw [hitem_eq, hitem_c] at hc; simp [out_k, hout_known] at hc; omega
            have hunr1 : unresolvedNoCacheCount s1 = unresolvedNoCacheCount s := by
              unfold unresolvedNoCacheCount
              change (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).countP _ = _
              rw [hring1]
              have hc := countP_set (fun | Owed.Arp _ => false | Owed.Nd o => match o.target_link with
                  | .Resolve => !(s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == o.destination)
                  | .Known => false)
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) k.val (Owed.Nd out_k) (by omega)
              rw [hitem_eq, hitem_c] at hc; simp [out_k, hout_known] at hc; omega
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
            have hall1 : ∀ out', Owed.Nd out' ∈ (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).drop k1.val →
                out'.destination = dst → out'.target_link = .Known := by
              intro out' hout'
              change Owed.Nd out' ∈ (ringElems ow_arr.val s.owed_start.val s.owed_len.val 8).drop k1.val at hout'
              rw [hring1, hk1e] at hout'
              have hdrop_set : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set k.val (Owed.Nd out_k)).drop (k.val + 1) =
                  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  simp only [List.getElem_drop]
                  exact List.getElem_set_ne (by omega) _
              rw [hdrop_set] at hout'
              exact hall out' (by rw [hdrop_split]; exact List.mem_cons_of_mem _ hout')
            obtain ⟨s', hs', hs'_eq, hst', hlen', hkn', hunr'⟩ := ih s1 k1 hst hlen (by rw [hs1_len]; omega) (by rw [hs1_len]; omega) hall1
            refine ⟨s', ?_, by rw [hs'_eq], hst', hlen', by omega, by omega⟩
            simp only [mem_owed_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair]
            rw [show Owed.Nd { out with «to» := link, anycast_at := w, target_link := .Known } = Owed.Nd out_k from rfl,
              hsl2, Std.bind_ok, hk1, Std.bind_ok]
            exact hs'
        cases hat : out.anycast_at with
        | Never =>
          obtain ⟨s', hs', rest⟩ := hstep_res When.Never false
          refine ⟨s', ?_, rest⟩
          simpa only [Std.bind_ok, uncurry_apply_pair, ← hdeq, mem_owed_mut] using hs'
        | At t =>
          have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
            simpa using elapsed_spec s.now t 1001#u64
          obtain ⟨s', hs', rest⟩ := hstep_res (When.At t) (decide (t.val + 1001 ≤ s.now.val))
          refine ⟨s', ?_, rest⟩
          simpa only [h1001, Std.bind_ok, hel, uncurry_apply_pair, ← hdeq, mem_owed_mut] using hs'
      · simp only [hdeq, ↓reduceIte]
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
        have hall1 : ∀ out', Owed.Nd out' ∈ (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k1.val →
            out'.destination = dst → out'.target_link = .Known := by
          intro out' hout'; rw [hk1e] at hout'
          exact hall out' (by rw [hdrop_split]; exact List.mem_cons_of_mem _ hout')
        obtain ⟨s', hs', hs'_eq, hst', hlen', hkn', hunr'⟩ := ih s k1 hst hlen (by omega) (by omega) hall1
        exact ⟨s', by simp only [hk1, Std.bind_ok, hs'], hs'_eq, hst', hlen', hkn', hunr'⟩

theorem resolve_owed_na_rank (s : ArrayLink) (dst : U128) (en : nd.Entry)
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hall : en.reach ≠ .Incomplete → dst ≠ nd.ALL_NODES →
      ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
        out.destination = dst → out.target_link = .Known) :
    ∃ s', discovery.Link.resolve_owed_na Mem s s.now dst en = ok s' ∧
      s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      knownNdCount s' ≤ knownNdCount s ∧
      unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s ∧
      (en.reach = .Incomplete → s' = s) := by
  unfold discovery.Link.resolve_owed_na
  by_cases hinc : en.reach = .Incomplete
  · refine ⟨s, by simp [hinc], rfl, hst, le_refl _, le_refl _, le_refl _, fun _ => rfl⟩
  · have hmatch : (match en.reach with
        | nd.Reach.Incomplete => ok true | nd.Reach.Reachable => ok false | nd.Reach.Stale => ok false
        | nd.Reach.Delay => ok false | nd.Reach.Probe => ok false) = ok false := by
      cases h : en.reach <;> simp [h] at hinc ⊢
    by_cases hskip : s.owed_len = 0#usize ∨ dst = nd.ALL_NODES
    · refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _, le_refl _, fun h => absurd h hinc⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      rcases hskip with h0 | hall0
      · simp [h0]
      · simp [hall0]
    · have hne1 : s.owed_len ≠ 0#usize := fun h => hskip (Or.inl h)
      have hne2 : dst ≠ nd.ALL_NODES := fun h => hskip (Or.inr h)
      obtain ⟨s', hs', hs'_eq, hst', hlen', hkn', hunr'⟩ :=
        resolve_owed_na_loop_rank dst en.link s.owed_len.val s 0#usize hst hlen (Nat.zero_le _) (by simp)
          (by simpa using hall hinc hne2)
      refine ⟨s', ?_, hs'_eq, hst', hlen', hkn', hunr', fun h => absurd h hinc⟩
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      have hlen8 : s.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
      simp [hne1, hne2, mem_owed_ref, array_as_ref_eq, hlen8, hs']

/-- Pure data and rank characterization of `discovery.Link.finish_apply6`. -/
theorem finish_apply6_rank (s : ArrayLink) (at' : Usize) (place : nd.Neighbour6)
    (hown : s.nd.own_len.val ≤ 4)
    (hown_nz : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address ≠ 0#u128)
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hat : at'.val < 8)
    (hall : place.entry.reach ≠ .Incomplete → place.address ≠ nd.ALL_NODES →
      ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
        out.destination = place.address → out.target_link = .Known) :
    ∃ (s' : ArrayLink) (place' : nd.Neighbour6) (asrc : U128),
      nd.Nd.assigned_source Mem s.nd = ok asrc ∧
      discovery.Link.finish_apply6 Mem s s.now at' place = ok s' ∧
      place'.address = place.address ∧
      place'.entry = place.entry ∧
      place'.last_ns = place.last_ns ∧
      (place.want_ns = .Nothing ∨ asrc ≠ 0#u128 → place' = place) ∧
      (place.want_ns ≠ .Nothing → asrc = 0#u128 →
        place'.want_ns = .Nothing ∧
        place'.sent = core.num.U8.saturating_add place.sent 1#u8 ∧
        place'.since = s.now ∧
        ((place.entry.reach = .Incomplete ∨ place.entry.reach = .Probe) →
          place'.deadline.val = activeAt (min U64.max (s.now.val + s.nd.retrans_ms.val)))) ∧
      s' = { s with
        nd := { s.nd with cache := s'.nd.cache }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        due := s'.due } ∧
      s'.nd.cache.val = s.nd.cache.val.set at'.val place' ∧
      knownNdCount s' ≤ knownNdCount s ∧
      (place.entry.reach = .Incomplete →
        s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len) ∧
      (place.entry.reach ≠ .Incomplete →
        unresolvedNoCacheCount s' ≤
          unresolvedNoCacheCount { s with nd := { s.nd with cache := s'.nd.cache } }) ∧
      s'.due.val ≤ s.due.val ∧
      (place'.want_ns ≠ .Nothing →
        s'.due.val ≤ activeAt (whenReady (whenMax s.nd.ns_unheld place'.last_ns) s.nd.retrans_ms.val)) ∧
      (s.now.val < s.due.val → s.now.val < place'.deadline.val →
        (place'.want_ns ≠ .Nothing →
          s.now.val < activeAt (whenReady (whenMax s.nd.ns_unheld place'.last_ns) s.nd.retrans_ms.val)) →
        s.now.val < s'.due.val) := by
  unfold discovery.Link.finish_apply6
  obtain ⟨asrc, hasrc, -, -⟩ := assigned_source_spec s.nd hown hown_nz
  -- Step 1: evaluate the `(want_ns ≠ Nothing && asrc = 0)` branch
  have hstep1 : ∃ place' : nd.Neighbour6,
      (do
        let (s0, b) ←
          match place.want_ns with
          | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
          | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
          | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
        let i ← nd.Nd.assigned_source Mem s.nd
        let (n, e, i1, i2, i3, s1) ←
          if (¬ b) && (i = 0#u128) then do
            let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
            let (r, b1) ←
              match place.entry.reach with
              | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, true)
              | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
              | nd.Reach.Stale => ok (nd.Reach.Stale, false)
              | nd.Reach.Delay => ok (nd.Reach.Delay, false)
              | nd.Reach.Probe => ok (nd.Reach.Probe, true)
            let (n1, i5) ←
              if b1 then do
                let i6 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
                let i7 ← discovery.active_at i6
                ok (s.nd, i7)
              else ok (s.nd, place.deadline)
            ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
          else ok (s.nd, place.entry, place.since, place.deadline, place.sent, s0)
        ok (n, { place with entry := e, since := i1, deadline := i2, sent := i3, want_ns := s1 })) =
      ok (s.nd, place') ∧
      place'.address = place.address ∧ place'.entry = place.entry ∧ place'.last_ns = place.last_ns ∧
      (place.want_ns = .Nothing ∨ asrc ≠ 0#u128 → place' = place) ∧
      (place.want_ns ≠ .Nothing → asrc = 0#u128 →
        place'.want_ns = .Nothing ∧
        place'.sent = core.num.U8.saturating_add place.sent 1#u8 ∧
        place'.since = s.now ∧
        ((place.entry.reach = .Incomplete ∨ place.entry.reach = .Probe) →
          place'.deadline.val = activeAt (min U64.max (s.now.val + s.nd.retrans_ms.val)))) := by
    cases hwn : place.want_ns with
    | Nothing =>
      refine ⟨place, ?_, rfl, rfl, rfl, fun _ => rfl, fun h => absurd rfl h⟩
      simp only [Std.bind_ok, uncurry_apply_pair, hasrc, not_true_eq_false, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      cases place; simp at hwn; subst hwn; rfl
    | Multicast | Unicast =>
      by_cases has0 : asrc = 0#u128
      · have hact : ∃ dl1 : U64,
            (do
              let (r, b1) ←
                match place.entry.reach with
                | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, true)
                | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
                | nd.Reach.Stale => ok (nd.Reach.Stale, false)
                | nd.Reach.Delay => ok (nd.Reach.Delay, false)
                | nd.Reach.Probe => ok (nd.Reach.Probe, true)
              let (n1, i5) ←
                if b1 then do
                  let i6 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
                  let i7 ← discovery.active_at i6
                  ok (s.nd, i7)
                else ok (s.nd, place.deadline)
              ok (n1, { place.entry with reach := r }, i5)) = ok (s.nd, place.entry, dl1) ∧
            ((place.entry.reach = .Incomplete ∨ place.entry.reach = .Probe) →
              dl1.val = activeAt (min U64.max (s.now.val + s.nd.retrans_ms.val))) := by
          cases hrc : place.entry.reach with
          | Incomplete | Probe =>
            obtain ⟨dl1, hdl1, hdl1v, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
            refine ⟨dl1, ?_, fun _ => by rw [hdl1v, u64_saturating_add_val]; rfl⟩
            simp only [Std.bind_ok, uncurry_apply_pair, lift, ↓reduceIte, hdl1]
            cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc; subst hrc; rfl
          | Reachable | Stale | Delay =>
            refine ⟨place.deadline, ?_, fun h => by rcases h with h | h <;> cases h⟩
            simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
            cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc; subst hrc; rfl
        obtain ⟨dl1, hdl1_ok, hdl1_val⟩ := hact
        let place' : nd.Neighbour6 :=
          { place with since := s.now, deadline := dl1, sent := core.num.U8.saturating_add place.sent 1#u8, want_ns := .Nothing }
        refine ⟨place', ?_, rfl, rfl, rfl, fun h => by rcases h with h | h <;> [cases h; exact absurd has0 h],
          fun _ _ => ⟨rfl, rfl, rfl, hdl1_val⟩⟩
        simp only [Std.bind_ok, uncurry_apply_pair, hasrc, has0, Bool.false_eq_true, not_false_eq_true, decide_true,
          Bool.and_self, ↓reduceIte, lift]
        cases hrc : place.entry.reach with
        | Incomplete | Probe =>
          simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, lift] at hdl1_ok ⊢
          cases hpe : place.entry
          rw [hpe] at hrc; dsimp only at hrc; subst hrc
          simp only [hpe] at hdl1_ok
          obtain ⟨dl2, hdl2, -, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
          simp only [hdl2, Std.bind_ok, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hdl1_ok ⊢
          rcases hdl1_ok with ⟨-, -, hdl_eq⟩
          rw [hdl_eq]; dsimp only [place']; rw [hpe]; exact ⟨trivial, rfl⟩
        | Reachable | Stale | Delay =>
          simp only [hrc, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift] at hdl1_ok ⊢
          cases hpe : place.entry
          rw [hpe] at hrc; dsimp only at hrc; subst hrc
          simp only [hpe] at hdl1_ok
          simp only [ok.injEq, Prod.mk.injEq] at hdl1_ok ⊢
          rcases hdl1_ok with ⟨-, -, hdl_eq⟩
          rw [hdl_eq]; dsimp only [place']; rw [hpe]; exact ⟨trivial, rfl⟩
      · refine ⟨place, ?_, rfl, rfl, rfl, fun _ => rfl, fun _ h => absurd h has0⟩
        simp only [Std.bind_ok, uncurry_apply_pair, hasrc, has0, Bool.false_eq_true, not_false_eq_true, decide_true,
          decide_false, Bool.and_false, ↓reduceIte]
        cases place; simp at hwn; subst hwn; rfl
  obtain ⟨place', hstep1_ok, hp_addr, hp_ent, hp_last, hp_same, hp_uns⟩ := hstep1
  obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at' place' (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
  let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache sl3
  have hc_val : c_arr.val = s.nd.cache.val.set at'.val place' := by
    have hb : sl3.val = s.nd.cache.val.set at'.val place' := by rw [hsl3v, slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  let s_c : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
  let s1 : ArrayLink := { s_c with due := if place'.deadline < s_c.due then place'.deadline else s_c.due }
  have hsch1 : Link.schedule Mem s_c place'.deadline = ok s1 := schedule_spec s_c place'.deadline
  have hs1_due_eq : s1.due.val = min place'.deadline.val s.due.val := by
    dsimp only [s1, s_c]; split_ifs with hc <;> [exact (Nat.min_eq_left (by scalar_tac)).symm; exact (Nat.min_eq_right (by scalar_tac)).symm]
  have hs1_due_le : s1.due.val ≤ s.due.val := by omega
  have hstep2 : ∃ s2 : ArrayLink,
      (do
        let b1 ← match place'.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        if b1 then ok s1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem s1 place'.last_ns
          let i5 ← discovery.active_at i4
          Link.schedule Mem s1 i5) = ok s2 ∧
      s2 = { s1 with due := s2.due } ∧
      s2.due.val ≤ s1.due.val ∧
      (place'.want_ns ≠ .Nothing →
        s2.due.val ≤ activeAt (whenReady (whenMax s.nd.ns_unheld place'.last_ns) s.nd.retrans_ms.val)) ∧
      (s.now.val < s1.due.val →
        (place'.want_ns ≠ .Nothing →
          s.now.val < activeAt (whenReady (whenMax s.nd.ns_unheld place'.last_ns) s.nd.retrans_ms.val)) →
        s.now.val < s2.due.val) := by
    cases hwn' : place'.want_ns with
    | Nothing =>
      exact ⟨s1, by simp [Std.bind_ok], rfl, le_refl _, fun h => absurd rfl h, fun h1 _ => h1⟩
    | Multicast | Unicast =>
      obtain ⟨rdy, hrdy, hrdyv⟩ := LinkLayerNdCore.ns_ready_at_spec s1 place'.last_ns
      obtain ⟨act, hact, hactv, -⟩ := active_at_val rdy
      let s2 : ArrayLink := { s1 with due := if act < s1.due then act else s1.due }
      have hsch2 : Link.schedule Mem s1 act = ok s2 := schedule_spec s1 act
      have hs2_val : s2.due.val = min act.val s1.due.val := by
        dsimp only [s2]; split_ifs with hc <;> [exact (Nat.min_eq_left (by scalar_tac)).symm; exact (Nat.min_eq_right (by scalar_tac)).symm]
      have hact_eq : act.val = activeAt (whenReady (whenMax s.nd.ns_unheld place'.last_ns) s.nd.retrans_ms.val) := by
        rw [hactv, hrdyv]; rfl
      refine ⟨s2, ?_, rfl, by omega, fun _ => by omega, fun h1 h2 => ?_⟩
      · simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hrdy, hact, hsch2]
      · have h2' := h2 (by simp)
        omega
  obtain ⟨s2, hstep2_ok, hs2_eq, hs2_due_le, hs2_ns_due, hs2_gt⟩ := hstep2
  have hs2_base : s2 = { s with nd := { s.nd with cache := c_arr }, due := s2.due } := by
    rw [hs2_eq]
  obtain ⟨s', hres_ok, hs'_eq, -, -, hkn', hunr', hinc_eq⟩ :=
    resolve_owed_na_rank s2 place'.address place'.entry
      (by rw [hs2_base]; exact hst) (by rw [hs2_base]; exact hlen)
      (by
        intro h1 h2 out hout hdst
        rw [hs2_base] at hout
        exact hall (hp_ent ▸ h1) (hp_addr ▸ h2) out hout (hdst.trans hp_addr))
  have hs'_final : s' = { s with
      nd := { s.nd with cache := s'.nd.cache }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
      due := s'.due } := by
    rw [hs'_eq, hs2_base]
  have hs'_cache : s'.nd.cache = c_arr := by rw [hs'_eq, hs2_base]
  have hs'_due : s'.due = s2.due := by rw [hs'_eq]
  have hs2_kn : knownNdCount s2 = knownNdCount s := by rw [hs2_base]; rfl
  have hs2_unr : unresolvedNoCacheCount s2 = unresolvedNoCacheCount { s with nd := { s.nd with cache := s'.nd.cache } } := by
    rw [hs2_base, hs'_cache]; rfl
  refine ⟨s', place', asrc, hasrc, ?_, hp_addr, hp_ent, hp_last, hp_same, hp_uns,
    hs'_final, by rw [hs'_cache, hc_val], by omega,
    fun hinc => by have h := hinc_eq (by rw [hp_ent, hinc]); rw [h, hs2_base]; exact ⟨rfl, rfl, rfl⟩,
    fun _ => by omega,
    by rw [hs'_due]; omega,
    fun hwn' => by rw [hs'_due]; exact hs2_ns_due hwn',
    fun h1 h2 h3 => by rw [hs'_due]; exact hs2_gt (by omega) h3⟩
  -- Chain `hstep1_ok`, `hsl3`, `hsch1`, `hstep2_ok`, `hres_ok`
  have hrewrite : (do
      let (s0, b) ←
        match place.want_ns with
        | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
        | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
        | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
      let i ← nd.Nd.assigned_source Mem s.nd
      let (n, e, i1, i2, i3, s1_) ←
        if (¬ b) && (i = 0#u128) then do
          let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
          let (r, b1) ←
            match place.entry.reach with
            | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, true)
            | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
            | nd.Reach.Stale => ok (nd.Reach.Stale, false)
            | nd.Reach.Delay => ok (nd.Reach.Delay, false)
            | nd.Reach.Probe => ok (nd.Reach.Probe, true)
          let (n1, i5) ←
            if b1 then do
              let i6 ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
              let i7 ← discovery.active_at i6
              ok (s.nd, i7)
            else ok (s.nd, place.deadline)
          ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
        else ok (s.nd, place.entry, place.since, place.deadline, place.sent, s0)
      let (s2_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut n.cache
      let s3_ ← Slice.update s2_ at' { place with entry := e, since := i1, deadline := i2, sent := i3, want_ns := s1_ }
      let t := as_mut_back s3_
      let self1 ← Link.schedule Mem { s with nd := { n with cache := t } } i2
      let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
      let self2 ←
        if b1 then ok self1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem self1 place.last_ns
          let i5 ← discovery.active_at i4
          Link.schedule Mem self1 i5
      discovery.Link.resolve_owed_na Mem self2 s.now place.address e) = ok s' := by
    have hsplit := congrArg (fun r => Std.bind r (fun p : ArrayNd × nd.Neighbour6 => do
      let (s2_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut p.1.cache
      let s3_ ← Slice.update s2_ at' p.2
      let t := as_mut_back s3_
      let self1 ← Link.schedule Mem { s with nd := { p.1 with cache := t } } p.2.deadline
      let b1 ← match p.2.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
      let self2 ←
        if b1 then ok self1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem self1 p.2.last_ns
          let i5 ← discovery.active_at i4
          Link.schedule Mem self1 i5
      discovery.Link.resolve_owed_na Mem self2 s.now p.2.address p.2.entry)) hstep1_ok
    have hcont : (do
      let (s2_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut s.nd.cache
      let s3_ ← Slice.update s2_ at' place'
      let t := as_mut_back s3_
      let self1 ← Link.schedule Mem { s with nd := { s.nd with cache := t } } place'.deadline
      let b1 ← match place'.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
      let self2 ←
        if b1 then ok self1
        else do
          let i4 ← discovery.Link.ns_ready_at Mem self1 place'.last_ns
          let i5 ← discovery.active_at i4
          Link.schedule Mem self1 i5
      discovery.Link.resolve_owed_na Mem self2 s.now place'.address place'.entry) = ok s' := by
      simp only [mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hsl3]
      change (do
        let self1 ← Link.schedule Mem s_c place'.deadline
        let b1 ← match place'.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let self2 ←
          if b1 then ok self1
          else do
            let i4 ← discovery.Link.ns_ready_at Mem self1 place'.last_ns
            let i5 ← discovery.active_at i4
            Link.schedule Mem self1 i5
        discovery.Link.resolve_owed_na Mem self2 s.now place'.address place'.entry) = ok s'
      rw [hsch1, Std.bind_ok]
      have hs2_now : s2.now = s.now := by rw [hs2_base]
      cases hwn' : place'.want_ns <;> simp only [hwn', Std.bind_ok, ↓reduceIte, Bool.false_eq_true] at hstep2_ok ⊢
      · rw [ok.injEq] at hstep2_ok; subst hstep2_ok; exact hs2_now ▸ hres_ok
      · rw [hstep2_ok, Std.bind_ok]; exact hs2_now ▸ hres_ok
      · rw [hstep2_ok, Std.bind_ok]; exact hs2_now ▸ hres_ok
    -- Reduce LHS of `hsplit` to match the goal
    cases hwn : place.want_ns <;>
      simp only [hwn, Std.bind_ok, uncurry_apply_pair, hasrc] at hsplit ⊢
    all_goals
      by_cases has0 : asrc = 0#u128
      · simp only [has0, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, decide_true,
          decide_false, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte, Std.bind_ok,
          uncurry_apply_pair, lift] at hsplit ⊢
        first
        | exact hsplit.trans hcont
        | (cases hrc : place.entry.reach <;>
            simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, lift] at hsplit ⊢ <;>
            first
            | exact hsplit.trans hcont
            | (obtain ⟨dl2, hdl2, -, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms);
               simp only [hdl2, Std.bind_ok, uncurry_apply_pair] at hsplit ⊢;
               exact hsplit.trans hcont))
      · simp only [has0, not_true_eq_false, Bool.false_eq_true, not_false_eq_true, decide_true,
          decide_false, Bool.and_self, Bool.and_false, Bool.false_and, ↓reduceIte, Std.bind_ok,
          uncurry_apply_pair, lift] at hsplit ⊢
        exact hsplit.trans hcont
  exact hrewrite

/-- `coreWakeRank` decreases strictly when `dad_timer` transitions a tentative address to `.Assigned`. -/
theorem dad_timer_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative) :
    ∃ s' es q',
      discovery.Link.dad_timer Mem s s.now at' = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with
        nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      coreWakeRank s' ≤ coreWakeRank s ∧
      (∀ j < s.nd.own_len.val, j ≠ at'.val → s'.nd.own.val[j]? = s.nd.own.val[j]?) ∧
      (∀ o', s'.nd.own.val[at'.val]? = some o' →
        o'.state = .Tentative →
        o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val) ∧
      (o.dad.sent.val = 1 → o.last.val + s.nd.retrans_ms.val ≤ s.now.val →
        coreWakeRank s' + 10 = coreWakeRank s) ∧
      (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own) ∧
      StateInv c s' q' := by
  obtain ⟨s', es, q', hdad, hruns, hsil, hs'_eq, hother, hpost, inv'⟩ :=
    dad_timer_spec inv at' hat o ho hst
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hown4' : s'.nd.own.val.length = 4 := s'.nd.own.property
  have hlen_le := inv.own_len_le
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4]; omega
  have htake_len' : (s'.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4']; omega
  have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
    have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
    rw [List.getElem?_take_of_lt hat, ho] at h
    exact Option.some.inj h.symm
  obtain ⟨o', ho'⟩ : ∃ o', s'.nd.own.val[at'.val]? = some o' :=
    ⟨s'.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
  have htake_set : s'.nd.own.val.take s.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
    apply List.ext_getElem
    · simp [htake_len, htake_len']
    · intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja
        rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1
        rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
  have hdad_cases :
      ((o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∧
        o'.state = .Assigned ∧ s.owed_up_len.val ≤ s'.owed_up_len.val) ∨
      (¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∧
        s' = s) := by
    have hdad_e := hdad
    unfold discovery.Link.dad_timer at hdad_e
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
    have ho0_eq : o0 = o := by
      have h := List.getElem?_eq_getElem (by omega : at'.val < s.nd.own.val.length)
      rw [ho] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
    rw [ho0_eq] at ho0
    have htr : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
      rw [inv.dad_one]; decide
    obtain ⟨v, hv_exec, hv_rfc⟩ := LinkStationSend.ok_of_spec
      (LinkNdHostRfc.dad_done_rfc 1#u32 s.nd.retrans_ms o.last s.now o.dad)
    have hv_unique_iff : v = .Unique ↔ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := by
      have h1 : (1#u32).val = 1 := rfl
      have hrec0 : o.dad.received.val = 0 := by
        have := (inv.own_dad_inv at'.val hat o ho hst).2.1
        rw [this]; rfl
      have hsent_le : o.dad.sent.val ≤ 1 := (inv.own_dad_inv at'.val hat o ho hst).1
      unfold _root_.Link.Nd.Host.dadDone at hv_rfc
      rw [h1, hrec0] at hv_rfc
      constructor
      · intro hv; rw [hv] at hv_rfc
        by_cases hc : 1 ≤ o.dad.sent.val ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val
        · exact ⟨by omega, hc.2⟩
        · have hnot0 : ¬ (0 < 0) := Nat.lt_irrefl 0
          have hc' : ¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) :=
            fun h => hc ⟨by omega, h.2⟩
          simp only [hnot0, hc, hc', ↓reduceIte] at hv_rfc
          cases hv_rfc
      · rintro ⟨hs1, hle⟩
        have hc : 1 ≤ o.dad.sent.val ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val := ⟨by omega, hle⟩
        have hnot0 : ¬ (0 < 0) := Nat.lt_irrefl 0
        cases hv : v <;> rw [hv] at hv_rfc <;> simp only [hnot0, hc, hs1, ↓reduceIte] at hv_rfc
        · cases hv_rfc
        · cases hv_rfc
    simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho0, lift, htr, hv_exec] at hdad_e
    cases hv : v with
    | Pending | Duplicate =>
      have hnot_u : ¬ (o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) := by
        intro hc; have := hv_unique_iff.mpr hc; rw [hv] at this; cases this
      simp only [hv, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hdad_e
      exact Or.inr ⟨hnot_u, hdad_e.symm⟩
    | Unique =>
      have hu := hv_unique_iff.mp hv
      simp only [hv, Std.bind_ok, ↓reduceIte,
        mem_own_mut, array_as_mut_eq, uncurry_apply_pair] at hdad_e
      obtain ⟨⟨o1, hb1⟩, hm1, -, hb1v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
      rw [hm1, Std.bind_ok] at hdad_e
      let t_mid : Std.Array nd.Own 4#usize := arrayMutBack s.nd.own (hb1 { o1 with state := .Assigned })
      obtain ⟨⟨o2, hb2⟩, hm2, ho2v, hb2v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec t_mid.to_slice at' (by simp [Slice.length, Array.val_to_slice, t_mid.property]; omega))
      change (do
        let p ← Slice.index_mut_usize t_mid.to_slice at'
        let (_, self1) ← Link.owe_up Mem { s with nd := { s.nd with
            own := arrayMutBack t_mid (p.2 { p.1 with deadline := core.num.U64.MAX }),
            generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } } (OwedUp.Address (.Assigned o.address))
        ok self1) = ok s' at hdad_e
      rw [hm2, Std.bind_ok] at hdad_e; dsimp only at hdad_e
      let s_pre_up : ArrayLink := { s with nd := { s.nd with
          own := arrayMutBack t_mid (hb2 { o2 with deadline := core.num.U64.MAX }),
          generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } }
      obtain ⟨_, s1, howe, -, -, hulen_mono, hs1_eq, -⟩ :=
        owe_up_any_spec s_pre_up (OwedUp.Address (.Assigned o.address)) inv.owed_up_start_lt inv.owed_up_len_le
      rw [howe, Std.bind_ok] at hdad_e; simp only [uncurry_apply_pair, ok.injEq] at hdad_e
      have hs'_s1 : s' = s1 := hdad_e.symm
      have ht4 : t_mid.val.length = 4 := t_mid.property
      have hs1_own : s1.nd.own.val = t_mid.val.set at'.val { o2 with deadline := core.num.U64.MAX } := by
        rw [hs1_eq]
        have hb : (hb2 { o2 with deadline := core.num.U64.MAX }).val = t_mid.val.set at'.val { o2 with deadline := core.num.U64.MAX } := by
          rw [show hb2 _ = t_mid.to_slice.set at' _ from congrFun hb2v _, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val t_mid _ (by rw [hb, List.length_set, t_mid.property])).trans hb
      have hmid_val : t_mid.val = s.nd.own.val.set at'.val { o1 with state := .Assigned } := by
        have hb : (hb1 { o1 with state := .Assigned }).val = s.nd.own.val.set at'.val { o1 with state := .Assigned } := by
          rw [show hb1 _ = s.nd.own.to_slice.set at' _ from congrFun hb1v _, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val s.nd.own _ (by rw [hb, List.length_set, hown4]; rfl)).trans hb
      have ho2_st : o2.state = .Assigned := by
        simp only [Array.val_to_slice] at ho2v
        have hget : t_mid.val[at'.val]? = some { o1 with state := .Assigned } := by
          rw [hmid_val, List.getElem?_set_self (by omega)]
        have h2 := List.getElem?_eq_getElem (by omega : at'.val < t_mid.val.length)
        rw [hget, ← ho2v, Option.some.injEq] at h2
        rw [← h2]
      have ho'_st : o'.state = .Assigned := by
        rw [hs'_s1, hs1_own, List.getElem?_set_self (by omega), Option.some.injEq] at ho'
        rw [← ho']; exact ho2_st
      exact Or.inl ⟨hu, ho'_st, by rw [hs'_s1]; exact hulen_mono⟩
  have hup_le : s.owed_up_len.val ≤ s'.owed_up_len.val := by
    rcases hdad_cases with ⟨-, -, hulen⟩ | ⟨-, rfl⟩ <;> omega
  have hcore_eq :
      coreWakeRank s' + (if isTentative o then 10 else 0) =
      coreWakeRank s + (if isTentative o' then 10 else 0) := by
    have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    rw [ho_take] at hcnt
    have hcore_s' : coreWakeRank s' =
        (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
        10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((s'.nd.own.val.take s.nd.own_len.val).countP isTentative) +
        (s.nd.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount s +
        100 * knownNdCount s := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount
      conv_lhs => rw [hs'_eq]
    rw [hcore_s', htake_set]
    unfold coreWakeRank
    cases ho_st : o.state <;> cases ho'_st : o'.state <;> simp [isTentative, ho_st, ho'_st] at hcnt ⊢ <;> omega
  have hcore_le : coreWakeRank s' ≤ coreWakeRank s := by
    cases ho'_st : o'.state <;> simp [isTentative, hst, ho'_st] at hcore_eq <;> omega
  refine ⟨s', es, q', hdad, hruns, hsil, hs'_eq, hup_le, hcore_le, hother, hpost, ?_, ?_, inv'⟩
  · intro hs1 hle
    rcases hdad_cases with ⟨-, ho'_ass, -⟩ | ⟨hnot, -⟩
    · simp [isTentative, hst, ho'_ass] at hcore_eq
      omega
    · exact absurd ⟨hs1, hle⟩ hnot
  · intro hceq
    rcases hdad_cases with ⟨-, ho'_ass, -⟩ | ⟨-, hs'_s⟩
    · simp [isTentative, hst, ho'_ass] at hcore_eq; omega
    · rw [hs'_s]

/-- Loop rank & quiescence postcondition for `discovery.Link.timers_loop0`. -/
theorem timers_loop0_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      ∃ s' es q',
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
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with
          nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
        s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        coreWakeRank s' ≤ coreWakeRank s ∧
        (∀ j < at'.val, s'.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        (∀ j, at'.val ≤ j → j < s.nd.own_len.val → ∀ o', s'.nd.own.val[j]? = some o' →
          o'.state = .Tentative →
          o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val) ∧
        ((∃ j, at'.val ≤ j ∧ j < s.nd.own_len.val ∧ ∃ o, s.nd.own.val[j]? = some o ∧
            o.state = .Tentative ∧ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) →
          coreWakeRank s' < coreWakeRank s) ∧
        (coreWakeRank s' = coreWakeRank s → s'.nd.own = s.nd.own) ∧
        StateInv c s' q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv at' hle hdiff
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ _ => rfl,
      fun j h1 h2 => by omega, fun ⟨j, h1, h2, _⟩ => by omega, fun _ => rfl, inv⟩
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
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    have hstep1 : ∃ s1 es1 q1,
        (do
          let b ← match o.state with | .Tentative => ok true | .Assigned => ok false | .Duplicate => ok false
          if b && (o.deadline <= s.now) then discovery.Link.dad_timer Mem s s.now at' else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with own := s1.nd.own, generation := s1.nd.generation }
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (∀ j < s.nd.own_len.val, j ≠ at'.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        (∀ o', s1.nd.own.val[at'.val]? = some o' → o'.state = .Tentative →
          o'.dad.sent.val = 0 ∨ s.now.val < o'.last.val + s.nd.retrans_ms.val) ∧
        (o.state = .Tentative → o.dad.sent.val = 1 → o.last.val + s.nd.retrans_ms.val ≤ s.now.val →
          coreWakeRank s1 < coreWakeRank s) ∧
        (coreWakeRank s1 = coreWakeRank s → s1.nd.own = s.nd.own) ∧
        StateInv c s1 q1 := by
      cases hst : o.state with
      | Tentative =>
        by_cases hdl : o.deadline ≤ s.now
        · obtain ⟨s1, es1, q1, hdad, hr1, hs1, h1eq, hup1, hcore1, hoth1, hpost1, hstr1, hceq1, hinv1⟩ :=
            dad_timer_rank_post inv at' hlt_nat o ho_get hst
          refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hcore1, hoth1,
            fun o' ho' ht' => hpost1 o' ho' ht',
            fun _ hs1v hle_t => by have := hstr1 hs1v hle_t; omega, hceq1, hinv1⟩
          have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [Std.bind_ok, Bool.true_and, hd_dl, ↓reduceIte, hdad]
        · have hnow_lt_dl : s.now.val < o.deadline.val := by scalar_tac
          obtain ⟨hsent_le, -, -, -, hsent1⟩ := inv.own_dad_inv at'.val hlt_nat o ho_get hst
          refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv⟩
          · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
            simp only [Std.bind_ok, Bool.true_and, hd_dl, Bool.false_eq_true, ↓reduceIte]
          · intro o' ho' _
            rw [ho_get, Option.some.injEq] at ho'; subst ho'
            by_cases hs0 : o.dad.sent.val = 0
            · exact Or.inl hs0
            · right
              have hdl1 := (hsent1 (by omega)).2.2
              have hact : activeAt (o.last.val + s.nd.retrans_ms.val) ≤ o.last.val + s.nd.retrans_ms.val :=
                Nat.min_le_left _ _
              omega
          · intro _ hs1v hle_t
            exfalso
            have hdl1 := (hsent1 hs1v).2.2
            have hact : activeAt (o.last.val + s.nd.retrans_ms.val) ≤ o.last.val + s.nd.retrans_ms.val :=
              Nat.min_le_left _ _
            omega
      | Assigned | Duplicate =>
        refine ⟨s, [], q, by simp [Std.bind_ok], .nil rfl, by simp, rfl, le_refl _, le_refl _,
          fun _ _ _ => rfl, ?_, (fun h => by cases h), fun _ => rfl, inv⟩
        intro o' ho' ht'; rw [ho_get, Option.some.injEq] at ho'; subst ho'; rw [hst] at ht'; cases ht'
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hcore1, hoth1, hpost1, hstr1, hceq1, hinv1⟩ := hstep1
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hcore2, hpre2, hpost2, hstr2, hceq2, hinv'⟩ :=
      ih hinv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega, ?_, ?_, ?_,
      fun hceq => (hceq2 (by omega)).trans (hceq1 (by omega)), hinv'⟩
    · rw [discovery.Link.timers_loop0, ite_eq_left hlt]
      simp only [mem_own_ref, array_as_ref_eq, Std.bind_ok, ho]
      cases hst : o.state <;> simp only [hst, Std.bind_ok, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
      · by_cases hdl : o.deadline ≤ s.now
        · have hd_dl : decide (o.deadline ≤ s.now) = true := decide_eq_true hdl
          simp only [hd_dl, ↓reduceIte] at hs1_exec ⊢
          rw [hs1_exec, Std.bind_ok, hat1, Std.bind_ok, ← hs1_now]; exact hloop2
        · have hd_dl : decide (o.deadline ≤ s.now) = false := decide_eq_false hdl
          simp only [hd_dl, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
          rw [ok.injEq] at hs1_exec; subst hs1_exec
          rw [Std.bind_ok, hat1, Std.bind_ok]; exact hloop2
      · rw [ok.injEq] at hs1_exec; subst hs1_exec; rw [hat1, Std.bind_ok]; exact hloop2
      · rw [ok.injEq] at hs1_exec; subst hs1_exec; rw [hat1, Std.bind_ok]; exact hloop2
    · intro j hj
      rw [hpre2 j (by omega), hoth1 j (by omega) (by omega)]
    · intro j hj1 hj2 o' ho' ht'
      by_cases hja : j = at'.val
      · subst hja
        rw [hpre2 at'.val (by omega)] at ho'
        exact hpost1 o' ho' ht'
      · rw [← hs1_now, ← hs1_ret]
        exact hpost2 j (by omega) (by rw [hs1_len]; exact hj2) o' ho' ht'
    · rintro ⟨j, hj1, hj2, oj, hoj, hstj, hs1j, hlej⟩
      by_cases hja : j = at'.val
      · subst hja
        rw [ho_get, Option.some.injEq] at hoj; subst hoj
        have := hstr1 hstj hs1j hlej
        omega
      · have hoj1 : s1.nd.own.val[j]? = some oj := by rw [hoth1 j hj2 hja]; exact hoj
        have := hstr2 ⟨j, by omega, by rw [hs1_len]; exact hj2, oj, hoj1, hstj, hs1j, by rw [hs1_now, hs1_ret]; exact hlej⟩
        omega

private theorem u8_sat_add_1 (x : U8) (hx : x.val < 255) :
    (core.num.U8.saturating_add x 1#u8).val = x.val + 1 := by
  have h := UScalar.saturating_add_val_eq x 1#u8
  change (core.num.U8.saturating_add x 1#u8).val = min (UScalar.max .U8) (x.val + (1#u8).val) at h
  have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [UScalar.max, U8.max, U8.numBits]
  have h1 : (1#u8).val = 1 := rfl
  omega

/-- Rank, quiescence, and strict-decrease postcondition for `discovery.Link.neighbour_timer`. -/
theorem neighbour_timer_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn : n.want_ns = .Nothing) :
    ∃ s' es q',
      discovery.Link.neighbour_timer Mem s s.now n = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      coreWakeRank s' ≤ coreWakeRank s ∧
      (∀ j < 8, j ≠ place.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (∀ n', s'.nd.cache.val[place.val]? = some n' → n'.address ≠ 0#u128 →
        (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
        (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
        ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
          s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
        (n'.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
      ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
       (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
       ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val) →
        coreWakeRank s' < coreWakeRank s) ∧
      (coreWakeRank s' = coreWakeRank s → s' = s) ∧
      StateInv c s' q' := by
  obtain ⟨s', es, q', hnt, hruns, hsil, hs'_eq, hdue_le, inv'⟩ :=
    neighbour_timer_spec inv place hpl n hn hnz hwn
  have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hplace_ok : nd.Nd.place Mem s.nd n.address = ok place := by
    obtain ⟨pl, hpl_ok, hpl_le, -, hpl_lt, hpl_ne⟩ := place_spec s.nd n.address
    have hpeq : pl = place := by
      by_cases hlt8 : pl.val < 8
      · obtain ⟨-, nb, hnb, haddr⟩ := hpl_lt hlt8
        apply UScalar.eq_of_val_eq
        by_contra hne
        exact inv.cache_nodup pl.val place.val hlt8 hpl hne nb n hnb hn (haddr ▸ hnz) hnz haddr
      · exfalso
        exact hpl_ne (by omega) place.val (by omega) n hn rfl
    rwa [← hpeq]
  have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
  have hn_el : s.nd.cache.val[place.val]'(by omega) = n := by
    have h := List.getElem?_eq_getElem (by omega : place.val < s.nd.cache.val.length)
    rw [hn] at h; exact Option.some.inj h.symm
  -- Helper: updating slot `place` with same address `n.address` preserves `unresolvedNoCacheCount`
  have hunr_same_addr : ∀ (c' : Std.Array nd.Neighbour6 8#usize) (n' : nd.Neighbour6),
      c'.val = s.nd.cache.val.set place.val n' → n'.address = n.address →
      unresolvedNoCacheCount { s with nd := { s.nd with cache := c' } } = unresolvedNoCacheCount s := by
    intro c' n' hc' haddr'
    unfold unresolvedNoCacheCount
    apply List.countP_congr
    intro item _
    cases item with
    | Arp _ => exact Iff.rfl
    | Nd out =>
      dsimp only
      cases out.target_link with
      | Known => exact Iff.rfl
      | Resolve =>
        simp only [Bool.not_eq_true', Bool.eq_false_iff, not_iff_not, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        constructor
        · rintro ⟨nb, hnb, hnbz, hnba⟩
          rw [hc'] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [List.getElem_set_self] at hnba
            exact ⟨n, hn_mem, hnz, haddr' ▸ hnba⟩
          · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnba
            exact ⟨s.nd.cache.val[j]'(by simpa using hj), List.getElem_mem (by simpa using hj), hnbz, hnba⟩
        · rintro ⟨nb, hnb, hnbz, hnba⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp
            refine ⟨n', ?_, haddr' ▸ hnz, ?_⟩
            · rw [hc']
              have hm := List.getElem_mem (l := s.nd.cache.val.set place.val n') (n := place.val) (by rw [List.length_set]; exact hj)
              rwa [List.getElem_set_self] at hm
            · rw [haddr', ← hn_el]; exact hnba
          · refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba⟩
            rw [hc']
            have hm := List.getElem_mem (l := s.nd.cache.val.set place.val n') (n := j) (by rw [List.length_set]; exact hj)
            rwa [List.getElem_set_ne (Ne.symm hjp)] at hm
  -- Helper: when `s' = finish_apply6 s place n_new` (updating `place` in-place, same address, no router/own/owed_up changes)
  have hfin_same : ∀ (n_new : nd.Neighbour6) (hs_fin : discovery.Link.finish_apply6 Mem s s.now place n_new = ok s'),
      n_new.address = n.address →
      (n_new.entry.reach ≠ .Incomplete → n.entry.reach ≠ .Incomplete) →
      (∃ place' asrc,
        nd.Nd.assigned_source Mem s.nd = ok asrc ∧
        place'.address = n.address ∧ place'.entry = n_new.entry ∧
        (n_new.want_ns = .Nothing ∨ asrc ≠ 0#u128 → place' = n_new) ∧
        (n_new.want_ns ≠ .Nothing → asrc = 0#u128 →
          place'.want_ns = .Nothing ∧ place'.sent = core.num.U8.saturating_add n_new.sent 1#u8 ∧
          place'.since = s.now) ∧
        s'.owed_up_len = s.owed_up_len ∧
        s'.nd.routers = s.nd.routers ∧
        s'.nd.cache.val = s.nd.cache.val.set place.val place' ∧
        knownNdCount s' ≤ knownNdCount s ∧
        unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s) := by
    intro n_new hs_fin haddr_new hres_pre
    obtain ⟨s1, place', asrc, hasrc, hfin1, hp_addr, hp_ent, -, hp_same, hp_uns, hs1_eq,
      hs1_c, hkn1, hinc1, hninc1, -, -, -⟩ :=
      finish_apply6_rank s place n_new inv.own_len_le (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
        inv.owed_start_lt inv.owed_len_le hpl
        (fun hne _ out hout hdst =>
          resolved_not_resolve_of_stateInv inv hout hn_mem hnz (haddr_new.symm.trans hdst.symm) (hres_pre hne))
    rw [hfin1, ok.injEq] at hs_fin; subst hs_fin
    have hunr_le : unresolvedNoCacheCount s1 ≤ unresolvedNoCacheCount s := by
      have hunr_c := hunr_same_addr s1.nd.cache place' hs1_c (hp_addr.trans haddr_new)
      by_cases hinc : n_new.entry.reach = .Incomplete
      · obtain ⟨ho1, ho2, ho3⟩ := hinc1 hinc
        have : unresolvedNoCacheCount s1 = unresolvedNoCacheCount { s with nd := { s.nd with cache := s1.nd.cache } } := by
          unfold unresolvedNoCacheCount; rw [ho1, ho2, ho3]
        omega
      · exact Nat.le_trans (hninc1 hinc) (le_of_eq hunr_c)
    exact ⟨place', asrc, hasrc, hp_addr.trans haddr_new, hp_ent, hp_same,
      fun h1 h2 => let ⟨a, b, c, _⟩ := hp_uns h1 h2; ⟨a, b, c⟩,
      by rw [hs1_eq], by rw [hs1_eq], hs1_c, hkn1, hunr_le⟩
  cases hrc : n.entry.reach with
  | Stale =>
    have hs'_id : s' = s := by
      unfold discovery.Link.neighbour_timer at hnt; rw [hrc, ok.injEq] at hnt; exact hnt.symm
    subst s'
    refine ⟨s, es, q', hnt, hruns, hsil, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv'⟩
    · intro n' hn' _; rw [hn, Option.some.injEq] at hn'; subst hn'
      exact ⟨fun h => (by simp [hrc] at h), fun h => (by simp [hrc] at h),
        fun h _ => (by rcases h with h | h <;> simp [hrc] at h),
        fun hw => absurd hwn hw⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -⟩) <;> cases h
  | Reachable =>
    by_cases hel : n.since.val + s.nd.reachable_ms.val ≤ s.now.val
    · have hel_t : elapsed s.now n.since s.nd.reachable_ms = ok true := by
        rw [elapsed_spec, decide_eq_true hel]
      let after1 : nd.Entry := { n.entry with reach := .Stale }
      have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some after1, nd.NO_ACTIONS) := by
        dsimp only [after1]
        rcases hne : n.entry with ⟨rc, lk, rt⟩
        rw [hne] at hrc; dsimp only at hrc; subst hrc
        unfold nd.nud_step nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
      have hs_fin : discovery.Link.finish_apply6 Mem s s.now place
          { address := n.address, entry := after1, since := s.now, deadline := core.num.U64.MAX,
            sent := 0#u8, want_ns := .Nothing, last_ns := n.last_ns } = ok s' := by
        unfold discovery.Link.neighbour_timer at hnt
        rw [hrc, hel_t, Std.bind_ok] at hnt
        simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
        unfold discovery.Link.apply6 at hnt
        have hq : nd.NO_ACTIONS.queued = .Keep := by simp [nd.NO_ACTIONS]
        have hnr : nd.NO_ACTIONS.routers = .Keep := by simp [nd.NO_ACTIONS]
        have hns : nd.NO_ACTIONS.solicit = .Nothing := by simp [nd.NO_ACTIONS]
        have hne8 : place ≠ 8#usize := fun h => by rw [h] at hpl; simp at hpl
        have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
        simp only [hnr, hq, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hplace_ok, cache_len_eq,
          hne8, mem_cache_ref, array_as_ref_eq, hidx, decide_false, Bool.false_and,
          same_reach_spec, hrc, after1, hns, Bool.true_or, Bool.or_true, not_false_eq_true,
          decide_true, Bool.and_false, Bool.or_false] at hnt
        simp only [hrc, reduceCtorEq, decide_false, Bool.false_or, not_false_eq_true, decide_true, Bool.true_or,
          ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at hnt
        exact hnt
      obtain ⟨place', asrc, hasrc, hp_addr, hp_ent, hp_same, -, hup_eq, hrtr_eq, hc_eq, hkn_le, hunr_le⟩ :=
        hfin_same _ hs_fin rfl (fun _ => by rw [hrc]; intro h; cases h)
      have hp_eq := hp_same (Or.inl rfl)
      have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val place' (by omega)
      rw [hn_el] at hsum
      have hw_old : cacheSlotWeight n = 60 := by
        simp [cacheSlotWeight, beq_false_of_ne hnz, hrc]
      have hw_new : cacheSlotWeight place' = 0 := by
        rw [hp_eq]; simp [cacheSlotWeight, beq_false_of_ne hnz, after1]
      have hcore_lt : coreWakeRank s' < coreWakeRank s := by
        have hcore_s' : coreWakeRank s' =
            (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
            10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
            (s'.nd.cache.val.map cacheSlotWeight).sum +
            40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
          unfold coreWakeRank; conv_lhs => rw [hs'_eq]; rw [hrtr_eq]
          rfl
        rw [hcore_s', hc_eq]; unfold coreWakeRank; omega
      refine ⟨s', es, q', hnt, hruns, hsil, hs'_eq, by rw [hup_eq], by omega,
        fun j hj hne => by rw [hc_eq, List.getElem?_set_ne (Ne.symm hne)], ?_, fun _ => hcore_lt,
        fun h => by omega, inv'⟩
      intro n' hn' _
      rw [hc_eq, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
      rw [hp_eq]
      exact ⟨fun h => (by cases h), fun h => (by cases h),
        fun h _ => (by rcases h with h | h <;> cases h), fun hw => absurd rfl hw⟩
    · have hel_f : elapsed s.now n.since s.nd.reachable_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      have hs'_id : s' = s := by
        unfold discovery.Link.neighbour_timer at hnt
        rw [hrc, hel_f, Std.bind_ok] at hnt
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; exact hnt.symm
      subst s'
      refine ⟨s, es, q', hnt, hruns, hsil, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv'⟩
      · intro n' hn' _; rw [hn, Option.some.injEq] at hn'; subst hn'
        exact ⟨fun _ => (by omega), fun h => (by simp [hrc] at h),
          fun h _ => (by rcases h with h | h <;> simp [hrc] at h),
          fun hw => absurd hwn hw⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h | h, -⟩)
        · exact absurd h hel
        · cases h
        · cases h
        · cases h
  | Delay =>
    by_cases hel : n.since.val + 5000 ≤ s.now.val
    · have hel_t : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok true := by
        rw [elapsed_spec, h5000, decide_eq_true hel]
      let after1 : nd.Entry := { n.entry with reach := .Probe }
      let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Unicast }
      have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some after1, acts) := by
        dsimp only [after1, acts]
        rcases hne : n.entry with ⟨rc, lk, rt⟩
        rw [hne] at hrc; dsimp only at hrc; subst hrc
        unfold nd.nud_step nd.soliciting nd.in_state; simp [nd.NO_ACTIONS, Std.bind_ok]
      have hs_fin : discovery.Link.finish_apply6 Mem s s.now place
          { address := n.address, entry := after1, since := s.now, deadline := core.num.U64.MAX,
            sent := 0#u8, want_ns := .Unicast, last_ns := n.last_ns } = ok s' := by
        unfold discovery.Link.neighbour_timer at hnt
        rw [hrc, hel_t, Std.bind_ok] at hnt
        simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
        unfold discovery.Link.apply6 at hnt
        have hq : acts.queued = .Keep := by simp [acts, nd.NO_ACTIONS]
        have hnr : acts.routers = .Keep := by simp [acts, nd.NO_ACTIONS]
        have hns : acts.solicit = .Unicast := by simp [acts]
        have hne8 : place ≠ 8#usize := fun h => by rw [h] at hpl; simp at hpl
        have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
        simp only [hnr, hq, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hplace_ok, cache_len_eq,
          hne8, mem_cache_ref, array_as_ref_eq, hidx, decide_false, Bool.false_and,
          same_reach_spec, hrc, after1, hns, Bool.true_or, Bool.or_true, not_false_eq_true,
          decide_true, Bool.and_false, Bool.or_false] at hnt
        simp only [hrc, reduceCtorEq, decide_false, Bool.false_or, not_false_eq_true, decide_true, Bool.true_or,
          ↓reduceIte, Std.bind_ok, uncurry_apply_pair] at hnt
        exact hnt
      obtain ⟨place', asrc, hasrc, hp_addr, hp_ent, hp_same, hp_uns, hup_eq, hrtr_eq, hc_eq, hkn_le, hunr_le⟩ :=
        hfin_same _ hs_fin rfl (fun _ => by rw [hrc]; intro h; cases h)
      have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val place' (by omega)
      rw [hn_el] at hsum
      have hw_old : cacheSlotWeight n = 40 := by
        simp [cacheSlotWeight, beq_false_of_ne hnz, hrc]
      have hw_new : cacheSlotWeight place' ≤ 18 := by
        unfold cacheSlotWeight
        rw [hp_addr, hp_ent, beq_false_of_ne hnz]
        simp only [Bool.false_eq_true, ↓reduceIte, after1]
        cases place'.want_ns <;> dsimp only <;> omega
      have hcore_lt : coreWakeRank s' < coreWakeRank s := by
        have hcore_s' : coreWakeRank s' =
            (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
            10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
            (s'.nd.cache.val.map cacheSlotWeight).sum +
            40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
          unfold coreWakeRank; conv_lhs => rw [hs'_eq]; rw [hrtr_eq]
          rfl
        rw [hcore_s', hc_eq]; unfold coreWakeRank; omega
      refine ⟨s', es, q', hnt, hruns, hsil, hs'_eq, by rw [hup_eq], by omega,
        fun j hj hne => by rw [hc_eq, List.getElem?_set_ne (Ne.symm hne)], ?_, fun _ => hcore_lt,
        fun h => by omega, inv'⟩
      intro n' hn' _
      rw [hc_eq, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
      refine ⟨fun h => (by rw [hp_ent] at h; cases h), fun h => (by rw [hp_ent] at h; cases h), fun _ hwn' => ?_, fun hwn' => ?_⟩
      · by_cases has0 : asrc = 0#u128
        · have hsince' := (hp_uns (by simp) has0).2.2
          have hret_pos := inv.retrans_bounds.1
          rw [hsince']; omega
        · have hp_eq := hp_same (Or.inr has0)
          rw [hp_eq] at hwn'; cases hwn'
      · by_cases has0 : asrc = 0#u128
        · exact absurd (hp_uns (by simp) has0).1 hwn'
        · exact ⟨asrc, hasrc, has0⟩
    · have hel_f : elapsed s.now n.since nd.DELAY_FIRST_PROBE_TIME_MS = ok false := by
        rw [elapsed_spec, h5000, decide_eq_false hel]
      have hs'_id : s' = s := by
        unfold discovery.Link.neighbour_timer at hnt
        rw [hrc, hel_f, Std.bind_ok] at hnt
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; exact hnt.symm
      subst s'
      refine ⟨s, es, q', hnt, hruns, hsil, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv'⟩
      · intro n' hn' _; rw [hn, Option.some.injEq] at hn'; subst hn'
        exact ⟨fun h => (by simp [hrc] at h), fun _ => (by omega),
          fun h _ => (by rcases h with h | h <;> simp [hrc] at h),
          fun hw => absurd hwn hw⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨h | h, -⟩)
        · cases h
        · exact absurd h hel
        · cases h
        · cases h
  | Incomplete | Probe =>
    by_cases hel : n.since.val + s.nd.retrans_ms.val ≤ s.now.val
    · have hel_t : elapsed s.now n.since s.nd.retrans_ms = ok true := by
        rw [elapsed_spec, decide_eq_true hel]
      have hsent_le3 : n.sent.val ≤ 3 := hn_cf.2.2.2.1
      by_cases hlt3 : n.sent.val < 3
      · -- RetransTimeout with `sent < 3`: re-solicit!
        let sol_a : nd.Solicit := match n.entry.reach with | .Incomplete => .Multicast | _ => .Unicast
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := sol_a }
        have hsol_nz : sol_a ≠ .Nothing := by dsimp only [sol_a]; rw [hrc]; intro h; cases h
        have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, acts) := by
          dsimp only [acts, sol_a]
          have hlt_u8 : n.sent < 3#u8 := hlt3
          rcases hne : n.entry with ⟨rc, lk, rt⟩
          rw [hne] at hrc; dsimp only at hrc ⊢; subst hrc
          unfold nd.nud_step nd.retrans_timeout nd.soliciting
          simp only [nd.NO_ACTIONS, nd.MAX_MULTICAST_SOLICIT, nd.MAX_UNICAST_SOLICIT, Std.bind_ok]
          rw [ite_eq_left hlt_u8]
        have hs_fin : discovery.Link.finish_apply6 Mem s s.now place
            { address := n.address, entry := n.entry, since := s.now, deadline := core.num.U64.MAX,
              sent := n.sent, want_ns := sol_a, last_ns := n.last_ns } = ok s' := by
          unfold discovery.Link.neighbour_timer at hnt
          rw [hrc, hel_t, Std.bind_ok] at hnt
          simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
          unfold discovery.Link.apply6 at hnt
          have hq : acts.queued = .Keep := by simp [acts, nd.NO_ACTIONS]
          have hnr : acts.routers = .Keep := by simp [acts, nd.NO_ACTIONS]
          have hns : acts.solicit = sol_a := by simp [acts]
          have hne8 : place ≠ 8#usize := fun h => by rw [h] at hpl; simp at hpl
          have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
          cases hsol_c : sol_a with
          | Nothing => exact absurd hsol_c hsol_nz
          | Multicast | Unicast =>
            simp only [hnr, hq, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hplace_ok, cache_len_eq,
              hne8, mem_cache_ref, array_as_ref_eq, hidx, decide_false, Bool.false_and,
              same_reach_spec, hrc, hns, hsol_c, Bool.true_or, Bool.or_true, not_true_eq_false,
              not_false_eq_true, decide_true, Bool.and_false, Bool.or_false, Bool.and_self] at hnt
            exact hnt
        obtain ⟨place', asrc, hasrc, hp_addr, hp_ent, hp_same, hp_uns, hup_eq, hrtr_eq, hc_eq, hkn_le, hunr_le⟩ :=
          hfin_same _ hs_fin rfl id
        have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val place' (by omega)
        rw [hn_el] at hsum
        have hw_lt : cacheSlotWeight place' < cacheSlotWeight n := by
          by_cases has0 : asrc = 0#u128
          · obtain ⟨hwn', hsent', -⟩ := hp_uns hsol_nz has0
            have hsent_val : place'.sent.val = n.sent.val + 1 := by
              rw [hsent', u8_sat_add_1 n.sent (by omega)]
            have h1 := cacheSlotWeight_sent_inc n place'.sent hnz (by simp [hrc]) (by omega) hsent_val
            have hpeq : cacheSlotWeight place' = cacheSlotWeight { n with sent := place'.sent, want_ns := .Nothing } := by
              unfold cacheSlotWeight; rw [hp_addr, hp_ent, hwn']
            omega
          · have hp_eq := hp_same (Or.inr has0)
            have h1 := cacheSlotWeight_retrans_want_ns n sol_a hnz (by simp [hrc]) hwn hsol_nz
            have hpeq : cacheSlotWeight place' = cacheSlotWeight { n with want_ns := sol_a } := by
              rw [hp_eq]; unfold cacheSlotWeight; rfl
            omega
        have hcore_lt : coreWakeRank s' < coreWakeRank s := by
          have hcore_s' : coreWakeRank s' =
              (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
              10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
              (s'.nd.cache.val.map cacheSlotWeight).sum +
              40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
            unfold coreWakeRank; conv_lhs => rw [hs'_eq]; rw [hrtr_eq]
            rfl
          rw [hcore_s', hc_eq]; unfold coreWakeRank; omega
        refine ⟨s', es, q', hnt, hruns, hsil, hs'_eq, by rw [hup_eq], by omega,
          fun j hj hne => by rw [hc_eq, List.getElem?_set_ne (Ne.symm hne)], ?_, fun _ => hcore_lt,
          fun h => by omega, inv'⟩
        intro n' hn' _
        rw [hc_eq, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
        refine ⟨fun h => (by rw [hp_ent, hrc] at h; cases h), fun h => (by rw [hp_ent, hrc] at h; cases h), fun _ hwn' => ?_, fun hwn' => ?_⟩
        · by_cases has0 : asrc = 0#u128
          · have hsince' := (hp_uns hsol_nz has0).2.2
            have hret_pos := inv.retrans_bounds.1
            rw [hsince']; omega
          · have hp_eq := hp_same (Or.inr has0)
            rw [hp_eq] at hwn'; exact absurd hwn' hsol_nz
        · by_cases has0 : asrc = 0#u128
          · exact absurd (hp_uns hsol_nz has0).1 hwn'
          · exact ⟨asrc, hasrc, has0⟩
      · -- RetransTimeout with `sent = 3`: delete entry unconditionally!
        have hsent3 : n.sent = 3#u8 := UScalar.eq_of_val_eq (by change n.sent.val = 3; omega)
        have hrc_or : n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe := by rw [hrc]; simp
        rcases hrc_or with hrc_i | hrc_p
        · let acts : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
          have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, acts) := by
            rw [hsent3]; dsimp only [acts]
            rcases hne : n.entry with ⟨rc, lk, rt⟩
            rw [hne] at hrc_i; dsimp only at hrc_i; subst hrc_i
            unfold nd.nud_step nd.retrans_timeout
            simp only [nd.MAX_MULTICAST_SOLICIT, Std.bind_ok]
            rw [ite_eq_right (show ¬ (3#u8 < 3#u8) by decide)]
          have happly : discovery.Link.apply6 Mem s s.now n.address none acts .No = ok s' := by
            unfold discovery.Link.neighbour_timer at hnt
            rw [hrc_i, hel_t, Std.bind_ok] at hnt
            simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
            exact hnt
          unfold discovery.Link.apply6 at happly
          obtain ⟨_, s2, howe, hs2_ust, -, hs2_umono, hs2_eq, -⟩ :=
            owe_up_any_spec s (OwedUp.Unreachable n.address) inv.owed_up_start_lt inv.owed_up_len_le
          obtain ⟨s3, hdrop, hs3_eq, -, -, hs3_ring⟩ :=
            drop_owed_na_to_spec s2 n.address (by rw [hs2_eq]; exact inv.owed_start_lt) (by rw [hs2_eq]; exact inv.owed_len_le)
          have hs3_nd_cache : s3.nd.cache = s.nd.cache := by rw [hs3_eq, hs2_eq]
          have hs3_place : nd.Nd.place Mem s3.nd n.address = ok place := by
            unfold nd.Nd.place at hplace_ok ⊢; rw [hs3_nd_cache]; exact hplace_ok
          have hpl_lt8 : place < 8#usize := hpl
          have hidx : Slice.index_usize s3.nd.cache.to_slice place = ok n := by
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hs3_nd_cache, hn]
          let s4 : ArrayLink := { s3 with nd := { s3.nd with ns_unheld := whenMax s3.nd.ns_unheld n.last_ns } }
          have hnote : discovery.Link.note_ns_evicted Mem s3 n.last_ns = ok s4 := note_ns_evicted_spec s3 n.last_ns
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s4.nd.cache.to_slice place nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s4.nd.cache sl2
          have hc_val : c_arr.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
            have h4c : s4.nd.cache = s.nd.cache := hs3_nd_cache
            have hb : sl2.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
              rw [hsl2v, slice_set_val, Array.val_to_slice, h4c]
            exact (arrayMutBack_val s4.nd.cache sl2 (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
          have hs'_val : s' = { s4 with nd := { s4.nd with cache := c_arr } } := by
            have hr0 : acts.routers = .Keep := rfl
            have hq0 : acts.queued = .Unreachable := rfl
            simp only [hr0, hq0, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, howe, uncurry_apply_pair, hdrop,
              hs3_place, cache_len_eq, hpl_lt8, mem_cache_ref, array_as_ref_eq, hidx, hnote,
              mem_cache_mut, array_as_mut_eq, hsl2, ok.injEq] at happly
            exact happly.symm
          have hup_mono' : s.owed_up_len.val ≤ s'.owed_up_len.val := by
            rw [hs'_val]; change s.owed_up_len.val ≤ s3.owed_up_len.val; rw [hs3_eq]; exact hs2_umono
          have hrtr_eq' : s'.nd.routers = s.nd.routers := by
            rw [hs'_val]; change s3.nd.routers = _; rw [hs3_eq, hs2_eq]
          have hring_s' : ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 =
              (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).filter fun
                | .Arp _ => true
                | .Nd out => !((out.destination == n.address) && (out.destination != nd.ALL_NODES)) := by
            have hs2_ow : s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len := by
              rw [hs2_eq]; exact ⟨rfl, rfl, rfl⟩
            have hs'_ow : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len := by
              rw [hs'_val]; exact ⟨rfl, rfl, rfl⟩
            rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2, hs3_ring, hs2_ow.1, hs2_ow.2.1, hs2_ow.2.2]
            apply List.filter_congr; intro x _; cases x <;> rfl
          have hkn_le : knownNdCount s' ≤ knownNdCount s := by
            unfold knownNdCount; rw [hring_s']; exact countP_filter_le _ _ _
          have hunr_le : unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s := by
            unfold unresolvedNoCacheCount; rw [hring_s']
            have hcache_s' : s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by rw [hs'_val]; exact hc_val
            rw [hcache_s']
            have haddr_ne_all : n.address ≠ nd.ALL_NODES := by
              intro hall; have hnm := inv.cache_nonmcast n hn_mem hnz; rw [hall] at hnm
              exact hnm ((isMulticast_ip6Of_iff nd.ALL_NODES).mp (by rw [ip6Of_allNodes]; decide))
            have hstep_f : ∀ l : List Owed,
                (l.filter fun | .Arp _ => true | .Nd out => !((out.destination == n.address) && (out.destination != nd.ALL_NODES))).countP
                  (fun | .Arp _ => false | .Nd out => match out.target_link with
                    | .Resolve => !((s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6).any fun nb => nb.address != 0#u128 && nb.address == out.destination)
                    | .Known => false) ≤
                l.countP (fun | .Arp _ => false | .Nd out => match out.target_link with
                    | .Resolve => !(s.nd.cache.val.any fun nb => nb.address != 0#u128 && nb.address == out.destination)
                    | .Known => false) := by
              intro l; induction l with
              | nil => simp
              | cons x xs ih =>
                cases x with
                | Arp a => simp only [List.filter_cons, ↓reduceIte, List.countP_cons, Bool.false_eq_true, Nat.add_zero]; exact ih
                | Nd out =>
                  simp only [List.filter_cons, List.countP_cons]
                  by_cases hdrop_o : out.destination = n.address
                  · have hd_t : ((out.destination == n.address) && (out.destination != nd.ALL_NODES)) = true := by
                      simp [hdrop_o, haddr_ne_all]
                    simp only [hd_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
                  · have hd_f : ((out.destination == n.address) && (out.destination != nd.ALL_NODES)) = false := by
                      simp [beq_false_of_ne hdrop_o]
                    simp only [hd_f, Bool.not_false, ↓reduceIte, List.countP_cons]
                    have hany_eq : ((s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6).any fun nb =>
                        nb.address != 0#u128 && nb.address == out.destination) =
                        (s.nd.cache.val.any fun nb => nb.address != 0#u128 && nb.address == out.destination) := by
                      apply Bool.eq_iff_iff.mpr
                      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
                      constructor
                      · rintro ⟨nb, hnb, hnbz, hnba⟩
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                        by_cases hjp : j = place.val
                        · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnba
                          exact ⟨s.nd.cache.val[j]'(by simpa using hj), List.getElem_mem (by simpa using hj), hnbz, hnba⟩
                      · rintro ⟨nb, hnb, hnbz, hnba⟩
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                        by_cases hjp : j = place.val
                        · subst hjp; rw [hn_el] at hnba; exact absurd hnba.symm hdrop_o
                        · refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba⟩
                          have hm := List.getElem_mem (l := s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6)
                            (n := j) (by rw [List.length_set]; exact hj)
                          rwa [List.getElem_set_ne (Ne.symm hjp)] at hm
                    have hpred_eq : (if (match out.target_link with
                        | .Resolve => !((s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6).any fun nb => nb.address != 0#u128 && nb.address == out.destination)
                        | .Known => false) = true then 1 else 0) =
                        (if (match out.target_link with
                        | .Resolve => !(s.nd.cache.val.any fun nb => nb.address != 0#u128 && nb.address == out.destination)
                        | .Known => false) = true then 1 else 0) := by
                      cases out.target_link <;> simp [hany_eq]
                    omega
            exact hstep_f _
          have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val nd.NO_NEIGHBOUR6 (by omega)
          rw [hn_el] at hsum
          have hw_del := cacheSlotWeight_delete n hnz (Or.inl hrc_i) hsent_le3
          have hcore_lt : coreWakeRank s' < coreWakeRank s := by
            have hcore_s' : coreWakeRank s' =
                (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
                10 * (s'.nd.routers.val.countP fun r => r.address != 0#u128) +
                10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
                (s'.nd.cache.val.map cacheSlotWeight).sum +
                40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
              unfold coreWakeRank
              conv_lhs => rw [hs'_eq]
              rfl
            have hc_s' : s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by rw [hs'_val]; exact hc_val
            rw [hcore_s', hrtr_eq', hc_s']; unfold coreWakeRank; omega
          refine ⟨s', es, q', hnt, hruns, hsil, hs'_eq, hup_mono', by omega,
            fun j hj hne => by rw [hs'_val]; dsimp only; rw [hc_val, List.getElem?_set_ne (Ne.symm hne)],
            ?_, fun _ => hcore_lt, fun h => by omega, inv'⟩
          intro n' hn' hnz'
          rw [hs'_val] at hn'; dsimp only at hn'
          rw [hc_val, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
          simp [nd.NO_NEIGHBOUR6] at hnz'
        · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
            rw [hsent3]
            rcases hne : n.entry with ⟨rc, lk, rt⟩
            rw [hne] at hrc_p; dsimp only at hrc_p; subst hrc_p
            unfold nd.nud_step nd.retrans_timeout
            simp only [nd.MAX_UNICAST_SOLICIT, Std.bind_ok]
            rw [ite_eq_right (show ¬ (3#u8 < 3#u8) by decide)]
          have happly : discovery.Link.apply6 Mem s s.now n.address none nd.NO_ACTIONS .No = ok s' := by
            unfold discovery.Link.neighbour_timer at hnt
            rw [hrc_p, hel_t, Std.bind_ok] at hnt
            simp only [↓reduceIte, hnud, Std.bind_ok, uncurry_apply_pair] at hnt
            exact hnt
          unfold discovery.Link.apply6 at happly
          have hpl_lt8 : place < 8#usize := hpl
          have hidx : Slice.index_usize s.nd.cache.to_slice place = ok n := by
            simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hn]
          let s4 : ArrayLink := { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld n.last_ns } }
          have hnote : discovery.Link.note_ns_evicted Mem s n.last_ns = ok s4 := note_ns_evicted_spec s n.last_ns
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s4.nd.cache.to_slice place nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s4.nd.cache sl2
          have hc_val : c_arr.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
            have hb : sl2.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
              rw [hsl2v, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s4.nd.cache sl2 (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
          have hs'_val : s' = { s4 with nd := { s4.nd with cache := c_arr } } := by
            have hr0 : nd.NO_ACTIONS.routers = .Keep := by simp [nd.NO_ACTIONS]
            have hq0 : nd.NO_ACTIONS.queued = .Keep := by simp [nd.NO_ACTIONS]
            simp only [hr0, hq0, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
              hplace_ok, cache_len_eq, hpl_lt8, mem_cache_ref, array_as_ref_eq, hidx, hnote,
              mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl2, ok.injEq] at happly
            exact happly.symm
          have hunr_eq : unresolvedNoCacheCount s' = unresolvedNoCacheCount s := by
            have hcache_s' : s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by rw [hs'_val]; exact hc_val
            have how_s' : s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
              rw [hs'_val]; exact ⟨rfl, rfl, rfl⟩
            unfold unresolvedNoCacheCount
            rw [how_s'.1, how_s'.2.1, how_s'.2.2, hcache_s']
            apply List.countP_congr
            intro x hx
            cases x with
            | Arp _ => rfl
            | Nd out =>
              cases htl : out.target_link with
              | Known => simp [htl]
              | Resolve =>
                have hne_dst : out.destination ≠ n.address := by
                  intro hdst
                  have hkn := resolved_not_resolve_of_stateInv inv hx hn_mem hnz hdst.symm (by rw [hrc_p]; intro h; cases h)
                  rw [htl] at hkn; cases hkn
                have hany_eq : ((s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6).any fun nb =>
                    nb.address != 0#u128 && nb.address == out.destination) =
                    (s.nd.cache.val.any fun nb => nb.address != 0#u128 && nb.address == out.destination) := by
                  apply Bool.eq_iff_iff.mpr
                  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
                  constructor
                  · rintro ⟨nb, hnb, hnbz, hnba⟩
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = place.val
                    · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                    · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnba
                      exact ⟨s.nd.cache.val[j]'(by simpa using hj), List.getElem_mem (by simpa using hj), hnbz, hnba⟩
                  · rintro ⟨nb, hnb, hnbz, hnba⟩
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = place.val
                    · subst hjp; rw [hn_el] at hnba; exact absurd hnba.symm hne_dst
                    · refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba⟩
                      have hm := List.getElem_mem (l := s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6)
                        (n := j) (by rw [List.length_set]; exact hj)
                      rwa [List.getElem_set_ne (Ne.symm hjp)] at hm
                simp [htl, hany_eq]
          have hkn_eq : knownNdCount s' = knownNdCount s := by rw [hs'_val]; rfl
          have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val nd.NO_NEIGHBOUR6 (by omega)
          rw [hn_el] at hsum
          have hw_del := cacheSlotWeight_delete n hnz (Or.inr hrc_p) hsent_le3
          have hcore_lt : coreWakeRank s' < coreWakeRank s := by
            have hcore_s' : coreWakeRank s' =
                (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
                10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
                10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
                ((s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6).map cacheSlotWeight).sum +
                40 * unresolvedNoCacheCount s' + 100 * knownNdCount s' := by
              have h1 : s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.routers = s.nd.routers ∧
                  s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
                  s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
                rw [hs'_val]; exact ⟨rfl, rfl, rfl, rfl, hc_val⟩
              unfold coreWakeRank; rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2]
            rw [hcore_s', hunr_eq, hkn_eq]; unfold coreWakeRank; omega
          refine ⟨s', es, q', hnt, hruns, hsil, hs'_eq, by rw [hs'_val], by omega,
            fun j hj hne => by rw [hs'_val]; dsimp only; rw [hc_val, List.getElem?_set_ne (Ne.symm hne)],
            ?_, fun _ => hcore_lt, fun h => by omega, inv'⟩
          intro n' hn' hnz'
          rw [hs'_val] at hn'; dsimp only at hn'
          rw [hc_val, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
          simp [nd.NO_NEIGHBOUR6] at hnz'
    · have hel_f : elapsed s.now n.since s.nd.retrans_ms = ok false := by
        rw [elapsed_spec, decide_eq_false hel]
      have hs'_id : s' = s := by
        unfold discovery.Link.neighbour_timer at hnt
        rw [hrc, hel_f, Std.bind_ok] at hnt
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; exact hnt.symm
      subst s'
      refine ⟨s, es, q', hnt, hruns, hsil, rfl, le_refl _, le_refl _, fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv'⟩
      · intro n' hn' _; rw [hn, Option.some.injEq] at hn'; subst hn'
        exact ⟨fun h => (by simp [hrc] at h), fun h => (by simp [hrc] at h),
          fun _ _ => (by omega), fun hw => absurd hwn hw⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
        · cases h
        · cases h
        · exact absurd h hel

/-- Local helper for the `nsUnsendable` branch inside `discovery.Link.timers_loop1`. -/
private theorem timers_loop1_ns_unsendable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hdue_le : s.due.val ≤ s.now.val)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn_get : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn_nz : n.want_ns ≠ .Nothing) (hno_ass : ¬ ∃ a, q.nd.assigned a = true) :
    let sent1 := core.num.U8.saturating_add n.sent 1#u8
    ∃ dl1 s' es q',
      discovery.active_at (core.num.U64.saturating_add s.now s.nd.retrans_ms) = ok dl1 ∧
      s' = { s with
        nd := { s.nd with
          cache := arrayMutBack s.nd.cache
            (s.nd.cache.to_slice.set place { n with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }) } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      StateInv c s' q' := by
  intro sent1
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn_get
  have hn_cf := inv.cache_fields n hn_mem hnz
  obtain ⟨hsent_lt3, hreach_ip⟩ := hn_cf.2.2.2.2.2.2.1 hwn_nz
  obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit n.want_ns = some act := by
    cases h : n.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
  obtain ⟨dl1, hdl1, hdl1v, hdl1_lt⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
    rw [hdl1v, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  have hsent1_val : sent1.val = n.sent.val + 1 := by
    have h := UScalar.saturating_add_val_eq n.sent 1#u8
    change sent1.val = min (UScalar.max .U8) (n.sent.val + (1#u8).val) at h
    have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [UScalar.max, U8.max, U8.numBits]
    have h1 : (1#u8).val = 1 := rfl
    omega
  let n1 : nd.Neighbour6 := { n with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }
  let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s.nd.cache (s.nd.cache.to_slice.set place n1)
  have hc_val : c_arr.val = s.nd.cache.val.set place.val n1 := by
    have hb : (s.nd.cache.to_slice.set place n1).val = s.nd.cache.val.set place.val n1 := by
      rw [slice_set_val, Array.val_to_slice]
    exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
  let s' : ArrayLink := { s with nd := { s.nd with cache := c_arr } }
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State := { q with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (ip6Of n.address, act),
      sent := fun x => if x = ip6Of n.address then q.nd.sent x + 1 else q.nd.sent x,
      since := fun x => if x = ip6Of n.address then s.now.val else q.nd.since x,
      missedDeadline := m } }
  have hmem_ns : (ip6Of n.address, act) ∈ q.nd.owedNs := by
    apply inv.owedNs_perm.symm.subset
    exact List.mem_filterMap.mpr ⟨n, hn_mem, by simp [hnz, hact_eq]⟩
  have hstep : _root_.Link.Calls.Step c q (.nsUnsendable s.now.val (ip6Of n.address) act) q' := by
    refine ⟨by rw [inv.clock_eq], inv.ipv6_enabled, hmem_ns, hno_ass, m, hm, ?_⟩
    dsimp only [q']; rw [state_at_self q s.now.val inv.clock_eq]
  have hn_el : s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl) = n := by
    have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl : place.val < s.nd.cache.val.length)
    rw [hn_get] at h; exact Option.some.inj h.symm
  have hother_ne : ∀ j < 8, j ≠ place.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj hne nb hnb heq
    exact inv.cache_nodup j place.val hj hpl hne _ _ hnb hn_get (heq ▸ hnz) hnz heq
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  refine ⟨dl1, s', [.nsUnsendable s.now.val (ip6Of n.address) act], q', hdl1, rfl, LinkLayerNdCore.runs_single_step hstep,
    fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, ?_⟩
  exact
    { hinv_m with
      active_count_lt := by
        change activeCount c_arr.val < 8; rw [hc_val]
        have h1 := activeCount_set s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
        rw [hn_el] at h1
        have : activeCount (s.nd.cache.val.set place.val n1) = activeCount s.nd.cache.val :=
          Nat.add_right_cancel h1
        rw [this]; exact inv.active_count_lt
      cache_nodup := by
        intro i j hi hj hij x y hx hy h1nz h2nz
        change c_arr.val[i]? = some x at hx; change c_arr.val[j]? = some y at hy; rw [hc_val] at hx hy
        by_cases hi0 : i = place.val
        · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hx; cases hx
          rw [List.getElem?_set_ne hij] at hy
          exact Ne.symm (hother_ne j hj (Ne.symm hij) y hy)
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
          by_cases hj0 : j = place.val
          · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl)] at hy; cases hy
            exact hother_ne i hi hi0 x hx
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
            exact inv.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
      cache_nonmcast := by
        intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self]; exact inv.cache_nonmcast n hn_mem hnz
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
      cache_eq := by
        intro a; dsimp only [q', s']; rw [hc_val]
        rw [inv.cache_eq a]
        have hfind := cache_find?_set_other s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a
        rw [hfind, hn_el]; dsimp only [n1]
        by_cases ha : a = ip6Of n.address
        · subst ha
          have hfd_s : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of n.address)) = some n := by
            have hcf := cache_find_iff_place s.nd n.address place (by omega)
              (fun h => absurd h hnz) (fun _ => ⟨hnz, n, hn_get, rfl⟩)
              (fun _ j hj nb hnb => hother_ne j (by omega) (by omega) nb hnb)
            rw [ite_eq_left hpl, hn_get] at hcf; exact hcf
          rw [hfd_s]; simp [hnz]
        · simp [ha]
      cache_fields := by
        intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self]
          refine ⟨by simp [s', n1, q'], by simp [s', n1],
            by simp [s', n1, q', hsent1_val, hn_cf.2.2.1], by simp [s', n1, hsent1_val]; omega,
            by simp [s', n1], by simp [s', n1], by simp [s', n1],
            fun h => hn_cf.2.2.2.2.2.2.2.1 h,
            by dsimp only [s', n1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val],
            hn_cf.2.2.2.2.2.2.2.2.2⟩
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          have hne_a := hother_ne j hj8 hjp _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
          have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of n.address :=
            fun e => hne_a (ip6Of_inj e)
          have hcf := inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnbz
          have hdl_eq : cacheDeadline s'.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
              cacheDeadline s.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := rfl
          simpa [q', hne_ip, hdl_eq] using hcf
      owedNs_perm := by
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun x => if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val place.val n1 (by rw [cache_len_8]; exact hpl)
        have hf0 : (f (s.nd.cache.val[place.val]'(by rw [cache_len_8]; exact hpl))).toList = [(ip6Of n.address, act)] := by
          rw [hn_el]; simp [f, hnz, hact_eq]
        have hf1 : (f n1).toList = [] := by simp [f, n1, readSolicit]
        change (q.nd.owedNs.erase (ip6Of n.address, act)).Perm (c_arr.val.filterMap f)
        rw [hc_val, hfm.1, hf1, List.append_nil]
        have hop : q.nd.owedNs.Perm (s.nd.cache.val.filterMap f) := inv.owedNs_perm
        have hp1 := (hfm.2 ▸ hop).erase (ip6Of n.address, act)
        rw [hf0] at hp1
        have hrot : (((s.nd.cache.val.take place.val).filterMap f ++ [(ip6Of n.address, act)] ++
            (s.nd.cache.val.drop (place.val + 1)).filterMap f)).Perm
            ((ip6Of n.address, act) :: ((s.nd.cache.val.take place.val).filterMap f ++
              (s.nd.cache.val.drop (place.val + 1)).filterMap f)) := by
          simpa only [List.append_assoc, List.singleton_append] using (List.perm_middle (a := (ip6Of n.address, act))
            (l₁ := (s.nd.cache.val.take place.val).filterMap f)
            (l₂ := (s.nd.cache.val.drop (place.val + 1)).filterMap f))
        have hp2 := hp1.trans (hrot.erase (ip6Of n.address, act))
        simpa [List.erase_cons_head] using hp2
      nsTimes_bound := by
        intro a t ht
        rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | h2
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjp : j = place.val
          · subst hjp; rw [hn_el] at hnba hnl
            left; refine ⟨n1, ?_, hnz, hnba, l, hnl, htl⟩
            change n1 ∈ c_arr.val; rw [hc_val]
            have hms : (s.nd.cache.val.set place.val n1)[place.val]'(by rw [List.length_set]; exact hj) = n1 := List.getElem_set_self _
            have hmem := List.getElem_mem (l := s.nd.cache.val.set place.val n1) (n := place.val) (by rw [List.length_set]; exact hj)
            rw [hms] at hmem; exact hmem
          · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
            change _ ∈ c_arr.val; rw [hc_val]
            have hms : (s.nd.cache.val.set place.val n1)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj := List.getElem_set_ne (Ne.symm hjp) _
            have hmem := List.getElem_mem (l := s.nd.cache.val.set place.val n1) (n := j) (by rw [List.length_set]; exact hj)
            rw [hms] at hmem; exact hmem
        · exact Or.inr h2
      cache_last_ns_le_last := by
        intro nb hnb hnbz l hl; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self] at hl; exact inv.cache_last_ns_le_last n hn_mem hnz l hl
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl
          exact inv.cache_last_ns_le_last _ (List.getElem_mem (by simpa using hj)) hnbz l hl
      due_bound := by
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨d1, d2, ?_, d4⟩
        intro nb hnb hnbz; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        by_cases hjp : j = place.val
        · subst hjp; rw [List.getElem_set_self]
          refine ⟨?_, fun h => absurd rfl h⟩
          have hd_lt : s.due.val ≤ U64.max - 1 := by
            have := (d3 n hn_mem hnz).2 hwn_nz; unfold activeAt at this; omega
          dsimp only [s', n1]; rw [hdl1_val]; unfold activeAt; omega
        · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
          exact d3 _ (List.getElem_mem (by simpa using hj)) hnbz }

/-- Loop rank & quiescence postcondition for `discovery.Link.timers_loop1`. -/
theorem timers_loop1_rank_post {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize),
      place.val ≤ 8 → 8 - place.val = k →
      s.due.val ≤ s.now.val →
      ∃ s' es q',
        discovery.Link.timers_loop1 Mem s s.now place = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e) ∧
        s' = { s with
          nd := { s.nd with
            cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
            generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
          owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
          owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
          due := s'.due } ∧
        s.owed_up_len.val ≤ s'.owed_up_len.val ∧
        s'.due.val ≤ s.due.val ∧
        coreWakeRank s' ≤ coreWakeRank s ∧
        (∀ j < place.val, s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ j, place.val ≤ j → j < 8 → ∀ n', s'.nd.cache.val[j]? = some n' → n'.address ≠ 0#u128 →
          (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
          (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
          ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
            s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
          (n'.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        ((∃ j, place.val ≤ j ∧ j < 8 ∧ ∃ n, s.nd.cache.val[j]? = some n ∧ n.address ≠ 0#u128 ∧
            ((n.want_ns = .Nothing ∧
              ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
               (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
               ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
             (n.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s.nd = ok 0#u128))) →
          coreWakeRank s' < coreWakeRank s) ∧
        (coreWakeRank s' = coreWakeRank s → s' = s) ∧
        StateInv c s' q' := by
  intro k
  induction k with
  | zero =>
    intro s q inv place hpl hdiff _
    have hge : ¬ (place < 8#usize) := fun h => by have : place.val < 8 := h; omega
    refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _,
      fun _ _ => rfl, fun j h1 h2 => by omega, fun ⟨j, h1, h2, _⟩ => by omega, fun _ => rfl, inv⟩
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro s q inv place hpl hdiff hdue_le
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    have hn_el : s.nd.cache.val[place.val]'(by omega) = n := by
      have h := List.getElem?_eq_getElem (by omega : place.val < s.nd.cache.val.length)
      rw [hn_get] at h; exact Option.some.inj h.symm
    obtain ⟨asrc, hasrc, -, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
      (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
    have hbody : ∃ s1 es1 q1,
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
            else
              let b1 ← match s1_ with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              if b1 && (n.deadline <= s.now) then discovery.Link.neighbour_timer Mem s s.now { n with want_ns := s1_ } else ok s
          else ok s) = ok s1 ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 ∧
        (∀ e ∈ es1, SilentAt c s.now.val e) ∧
        s1 = { s with
          nd := { s.nd with
            cache := s1.nd.cache, routers := s1.nd.routers, dests := s1.nd.dests,
            generation := s1.nd.generation, ns_unheld := s1.nd.ns_unheld }
          owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len
          owed_up := s1.owed_up, owed_up_len := s1.owed_up_len
          due := s1.due } ∧
        s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        s1.due.val ≤ s.due.val ∧
        coreWakeRank s1 ≤ coreWakeRank s ∧
        (∀ j < 8, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ n', s1.nd.cache.val[place.val]? = some n' → n'.address ≠ 0#u128 →
          (n'.entry.reach = .Reachable → s.now.val < n'.since.val + s.nd.reachable_ms.val) ∧
          (n'.entry.reach = .Delay → s.now.val < n'.since.val + 5000) ∧
          ((n'.entry.reach = .Incomplete ∨ n'.entry.reach = .Probe) → n'.want_ns = .Nothing →
            s.now.val < n'.since.val + s.nd.retrans_ms.val) ∧
          (n'.want_ns ≠ .Nothing → asrc ≠ 0#u128)) ∧
        (n.address ≠ 0#u128 →
          ((n.want_ns = .Nothing ∧
            ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
             (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
             ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
           (n.want_ns ≠ .Nothing ∧ asrc = 0#u128)) →
          coreWakeRank s1 < coreWakeRank s) ∧
        (coreWakeRank s1 = coreWakeRank s → s1 = s) ∧
        StateInv c s1 q1 := by
      by_cases hnz : n.address = 0#u128
      · refine ⟨s, [], q, by simp [hnz], .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _,
          fun _ _ _ => rfl, ?_, fun h => absurd hnz h, fun _ => rfl, inv⟩
        intro n' hn' hnz'; rw [hn_get, Option.some.injEq] at hn'; subst hn'; exact absurd hnz hnz'
      · have hnz_b : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
        have hcf := inv.cache_fields n (List.mem_of_getElem? hn_get) hnz
        cases hwn : n.want_ns with
        | Nothing =>
          have hrec_n : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp at hwn; subst hwn; rfl
          have hd_nt : decide (¬ true = true) = false := by decide
          have hd_nT : decide (¬ True) = false := by decide
          by_cases hdl : n.deadline ≤ s.now
          · have hd_dl : decide (n.deadline ≤ s.now) = true := decide_eq_true hdl
            obtain ⟨s1, es1, q1, hnt, hr1, hs1, h1eq, hup1, hcore1, hoth1, hpost1, hstr1, hrtr1, hinv1⟩ :=
              neighbour_timer_rank_post inv place hpl8 n hn_get hnz hwn
            have hdue1 : s1.due.val ≤ s.due.val := by
              obtain ⟨s1', -, -, hnt', -, -, -, hd1, -⟩ := neighbour_timer_spec inv place hpl8 n hn_get hnz hwn
              rw [hnt, ok.injEq] at hnt'; subst hnt'; exact hd1
            refine ⟨s1, es1, q1, ?_, hr1, hs1, h1eq, hup1, hdue1, hcore1, hoth1, ?_, ?_, hrtr1, hinv1⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and,
                Bool.false_eq_true, Bool.true_and, hd_dl, hrec_n, hnt]
            · intro n' hn' hnz'
              obtain ⟨p1, p2, p3, p4⟩ := hpost1 n' hn' hnz'
              refine ⟨p1, p2, p3, fun hwn' => ?_⟩
              obtain ⟨asrc', hasrc', hne'⟩ := p4 hwn'
              rw [hasrc, ok.injEq] at hasrc'; subst hasrc'; exact hne'
            · rintro _ (⟨-, hcond⟩ | ⟨hwn', -⟩)
              · exact hstr1 hcond
              · exact absurd rfl hwn'
          · have hd_dl : decide (n.deadline ≤ s.now) = false := decide_eq_false hdl
            have hnow_lt_dl : s.now.val < n.deadline.val := by scalar_tac
            have hdl_eq : n.deadline.val = cacheDeadline s.nd n := hcf.2.2.2.2.2.2.2.2.1
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _,
              fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and,
                Bool.false_eq_true, Bool.true_and, hd_dl]
            · intro n' hn' _
              rw [hn_get, Option.some.injEq] at hn'; subst hn'
              refine ⟨fun hr => ?_, fun hr => ?_, fun hr _ => ?_, fun hw => absurd hwn hw⟩
              · simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.reachable_ms.val) (U64.max - 1); omega
              · simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + 5000) (U64.max - 1); omega
              · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq <;>
                  have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1) <;> omega
            · rintro _ (⟨-, ⟨hr, hle⟩ | ⟨hr, hle⟩ | ⟨hr | hr, hle⟩⟩ | ⟨hwn', -⟩)
              · exfalso; simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.reachable_ms.val) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + 5000) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1); omega
              · exfalso; simp only [cacheDeadline, hr, hwn, activeAt] at hdl_eq
                have := Nat.min_le_left (n.since.val + s.nd.retrans_ms.val) (U64.max - 1); omega
              · exact absurd rfl hwn'
        | Multicast | Unicast =>
          have hwn_nz : n.want_ns ≠ .Nothing := by simp [hwn]
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nF : decide (¬ False) = true := by decide
          by_cases has0 : asrc = 0#u128
          · have hno_ass : ¬ ∃ a, q.nd.assigned a = true := by
              rintro ⟨a, ha⟩
              unfold _root_.Link.Calls.NdState.assigned at ha
              rw [inv.own_eq, List.any_eq_true] at ha
              obtain ⟨x, hx, hxp⟩ := ha
              obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
              cases hst : o.state <;> simp [hst] at hfm
              · subst hfm; simp at hxp
              · exact hasrc_z has0 o ho hst
            obtain ⟨dl1, s1, es1, q1, hdl1, hs1_def, hr1, hs1, hinv1⟩ :=
              timers_loop1_ns_unsendable inv hdue_le place hpl8 n hn_get hnz hwn_nz hno_ass
            obtain ⟨⟨en0, hb0⟩, hm0, hen0v, hb0v⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
            have hen0_eq : en0 = n := by
              have h := List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8 : place.val < s.nd.cache.val.length)
              rw [hn_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
            have hreach_ip := (hcf.2.2.2.2.2.2.1 hwn_nz).2
            have hsent_lt3 := (hcf.2.2.2.2.2.2.1 hwn_nz).1
            have hd_as0 : decide (asrc = 0#u128) = true := decide_eq_true has0
            let n_new : nd.Neighbour6 :=
              { n with since := s.now, deadline := dl1, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
            have hs1_cval : s1.nd.cache.val = s.nd.cache.val.set place.val n_new := by
              rw [hs1_def]
              have hb : (s.nd.cache.to_slice.set place n_new).val = s.nd.cache.val.set place.val n_new := by
                rw [slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.nd.cache _ (by rw [hb, List.length_set, hcache8]; rfl)).trans hb
            have hunr_eq : unresolvedNoCacheCount s1 = unresolvedNoCacheCount s := by
              have hs1_ow : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len := by
                rw [hs1_def]; exact ⟨rfl, rfl, rfl⟩
              unfold unresolvedNoCacheCount
              rw [hs1_ow.1, hs1_ow.2.1, hs1_ow.2.2]
              apply List.countP_congr
              intro item _
              cases item with
              | Arp _ => exact Iff.rfl
              | Nd out =>
                dsimp only
                cases out.target_link with
                | Known => exact Iff.rfl
                | Resolve =>
                  simp only [Bool.not_eq_true', Bool.eq_false_iff, not_iff_not, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
                  constructor
                  · rintro ⟨nb, hnb, hnbz, hnba⟩
                    rw [hs1_cval] at hnb
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = place.val
                    · subst hjp; rw [List.getElem_set_self] at hnba; exact ⟨n, List.mem_of_getElem? hn_get, hnz, hnba⟩
                    · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnba
                      exact ⟨s.nd.cache.val[j]'(by simpa using hj), List.getElem_mem (by simpa using hj), hnbz, hnba⟩
                  · rintro ⟨nb, hnb, hnbz, hnba⟩
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjp : j = place.val
                    · subst hjp
                      refine ⟨n_new, ?_, hnz, by dsimp only [n_new]; rw [← hn_el]; exact hnba⟩
                      rw [hs1_cval]
                      have hm := List.getElem_mem (l := s.nd.cache.val.set place.val n_new) (n := place.val) (by rw [List.length_set]; exact hj)
                      rwa [List.getElem_set_self] at hm
                    · refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba⟩
                      rw [hs1_cval]
                      have hm := List.getElem_mem (l := s.nd.cache.val.set place.val n_new) (n := j) (by rw [List.length_set]; exact hj)
                      rwa [List.getElem_set_ne (Ne.symm hjp)] at hm
            have hsum := list_sum_map_set cacheSlotWeight s.nd.cache.val place.val n_new (by omega)
            rw [hn_el] at hsum
            have hsent_val : n_new.sent.val = n.sent.val + 1 := by
              dsimp only [n_new]; exact u8_sat_add_1 n.sent (by omega)
            have hw_lt : cacheSlotWeight n_new + 2 ≤ cacheSlotWeight n := by
              have h1 := cacheSlotWeight_sent_inc n n_new.sent hnz hreach_ip (by omega) hsent_val
              have h2 : cacheSlotWeight n_new = cacheSlotWeight { n with sent := n_new.sent, want_ns := .Nothing } := by
                unfold cacheSlotWeight; rfl
              omega
            have hcore_lt : coreWakeRank s1 < coreWakeRank s := by
              have hcore_s1 : coreWakeRank s1 =
                  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
                  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
                  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
                  ((s.nd.cache.val.set place.val n_new).map cacheSlotWeight).sum +
                  40 * unresolvedNoCacheCount s1 + 100 * knownNdCount s := by
                have hkn1 : knownNdCount s1 = knownNdCount s := by rw [hs1_def]; rfl
                unfold coreWakeRank; rw [hkn1, hs1_cval]; conv_lhs => rw [hs1_def]
                rw [← hs1_cval, hs1_def]
              rw [hcore_s1, hunr_eq]; unfold coreWakeRank; omega
            refine ⟨s1, es1, q1, ?_, hr1, hs1, by rw [hs1_def], by rw [hs1_def], by rw [hs1_def],
              by omega, fun j hj hne => by rw [hs1_cval, List.getElem?_set_ne (Ne.symm hne)],
              ?_, fun _ _ => hcore_lt, fun h => by omega, hinv1⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_nF, hd_as0, Bool.true_and,
                mem_cache_mut, array_as_mut_eq, hm0, lift]
              rcases hreach_ip with hrc | hrc <;>
                (simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1]; rw [hs1_def, hen0_eq, hb0v])
            · intro n' hn' _
              rw [hs1_cval, List.getElem?_set_self (by omega), Option.some.injEq] at hn'; subst hn'
              have hret_pos := inv.retrans_bounds.1
              refine ⟨fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun _ _ => (by dsimp only [n_new]; omega),
                fun h => absurd rfl h⟩
          · have hd_as0 : decide (asrc = 0#u128) = false := decide_eq_false has0
            have hreach_ip := (hcf.2.2.2.2.2.2.1 hwn_nz).2
            refine ⟨s, [], q, ?_, .nil rfl, by simp, rfl, le_refl _, le_refl _, le_refl _,
              fun _ _ _ => rfl, ?_, ?_, fun _ => rfl, inv⟩
            · simp only [hnz_b, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, hasrc, hd_nf, hd_nF, hd_as0,
                Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            · intro n' hn' _
              rw [hn_get, Option.some.injEq] at hn'; subst hn'
              exact ⟨fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun h => (by rcases hreach_ip with h1 | h1 <;> rw [h1] at h <;> cases h),
                fun _ h => (by simp [hwn] at h), fun _ => has0⟩
            · rintro _ (⟨h, -⟩ | ⟨-, h⟩)
              · cases h
              · exact absurd h has0
    obtain ⟨s1, es1, q1, hs1_exec, hruns1, hsil1, hs1_eq, hup1, hdue1, hcore1, hoth1, hpost1, hstr1, hrtr1, hinv1⟩ := hbody
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hs1_now : s1.now = s.now := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_asrc : nd.Nd.assigned_source Mem s1.nd = ok asrc := by
      have hown_eq : s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]; exact ⟨rfl, rfl⟩
      unfold nd.Nd.assigned_source at hasrc ⊢
      unfold nd.Nd.owned at hasrc ⊢
      rw [hown_eq.1, hown_eq.2]; exact hasrc
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    obtain ⟨s', es2, q', hloop2, hruns2, hsil2, hs'_eq, hup2, hdue2, hcore2, hpre2, hpost2, hstr2, hrtr2, hinv'⟩ :=
      ih hinv1 pl1 (by omega) (by omega) (by rw [hs1_now]; omega)
    refine ⟨s', es1 ++ es2, q', ?_, LinkLayerState.runs_append hruns1 hruns2,
      fun e he => (List.mem_append.mp he).elim (hsil1 e) (fun h => hs1_now ▸ hsil2 e h),
      by rw [hs'_eq, hs1_eq], by omega, by omega, by omega, ?_, ?_, ?_,
      fun hceq => (hrtr2 (by omega)).trans (hrtr1 (by omega)), hinv'⟩
    · rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok, hn]
      exact (congrArg (fun r => Std.bind r (fun self1 => do let place1 ← place + 1#usize; discovery.Link.timers_loop1 Mem self1 s.now place1)) hs1_exec).trans
        (by rw [Std.bind_ok, hpl1, Std.bind_ok, ← hs1_now]; exact hloop2)
    · intro j hj; rw [hpre2 j (by omega), hoth1 j (by omega) (by omega)]
    · intro j hj1 hj2 n' hn' hnz'
      by_cases hjp : j = place.val
      · subst hjp
        rw [hpre2 place.val (by omega)] at hn'
        obtain ⟨p1, p2, p3, p4⟩ := hpost1 n' hn' hnz'
        exact ⟨p1, p2, p3, fun hwn' => ⟨asrc, hasrc, p4 hwn'⟩⟩
      · obtain ⟨p1, p2, p3, p4⟩ := hpost2 j (by omega) hj2 n' hn' hnz'
        rw [hs1_now, hs1_rch] at p1; rw [hs1_now] at p2; rw [hs1_now, hs1_ret] at p3
        refine ⟨p1, p2, p3, fun hwn' => ?_⟩
        obtain ⟨asrc', hasrc', hne'⟩ := p4 hwn'
        rw [hs1_asrc, ok.injEq] at hasrc'; subst hasrc'
        exact ⟨asrc, hasrc, hne'⟩
    · rintro ⟨j, hj1, hj2, nj, hnj, hnjz, hcond⟩
      by_cases hjp : j = place.val
      · subst hjp
        rw [hn_get, Option.some.injEq] at hnj; subst hnj
        have hcond' : (n.want_ns = .Nothing ∧
            ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
             (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
             ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
            (n.want_ns ≠ .Nothing ∧ asrc = 0#u128) := by
          rcases hcond with h1 | ⟨hwn', has0'⟩
          · exact Or.inl h1
          · rw [hasrc, ok.injEq] at has0'; exact Or.inr ⟨hwn', has0'⟩
        have := hstr1 hnjz hcond'
        omega
      · have hnj1 : s1.nd.cache.val[j]? = some nj := by rw [hoth1 j hj2 hjp]; exact hnj
        have hcond1 : (nj.want_ns = .Nothing ∧
            ((nj.entry.reach = .Reachable ∧ nj.since.val + s1.nd.reachable_ms.val ≤ s1.now.val) ∨
             (nj.entry.reach = .Delay ∧ nj.since.val + 5000 ≤ s1.now.val) ∨
             ((nj.entry.reach = .Incomplete ∨ nj.entry.reach = .Probe) ∧ nj.since.val + s1.nd.retrans_ms.val ≤ s1.now.val))) ∨
            (nj.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s1.nd = ok 0#u128) := by
          rw [hs1_now, hs1_rch, hs1_ret]
          rcases hcond with h1 | ⟨hwn', has0'⟩
          · exact Or.inl h1
          · rw [hasrc, ok.injEq] at has0'; exact Or.inr ⟨hwn', has0' ▸ hs1_asrc⟩
        have := hstr2 ⟨j, by omega, hj2, nj, hnj1, hnjz, hcond1⟩
        omega

/-- Pure slot-wise characterization of `discovery.Link.timers_loop2` (no `StateInv` needed). -/
private theorem timers_loop2_pure :
    ∀ (k : Nat) (nd0 : ArrayNd) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = k →
      ∃ n' : ArrayNd,
        discovery.Link.timers_loop2 Mem nd0 now r = ok n' ∧
        (∀ j < r.val, n'.routers.val[j]? = nd0.routers.val[j]?) ∧
        (∀ j, r.val ≤ j → j < 2 → ∀ rt rt',
          nd0.routers.val[j]? = some rt → n'.routers.val[j]? = some rt' →
          rt' = if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)
            then nd.NO_ROUTER6 else rt) := by
  intro k
  induction k with
  | zero =>
    intro nd0 now r hr hdiff
    have hge : ¬ (r < 2#usize) := fun h => by have : r.val < 2 := h; omega
    refine ⟨nd0, ?_, fun _ _ => rfl, fun j h1 h2 => by omega⟩
    rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge)]
  | succ k ih =>
    intro nd0 now r hr hdiff
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    have hlen2 : nd0.routers.val.length = 2 := routers_len_2 nd0
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec nd0.routers.to_slice r (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
    have hrt_get : nd0.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [hlen2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hel_eq : elapsed now rt.since rt.lifetime_ms = ok (decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) :=
      elapsed_spec now rt.since rt.lifetime_ms
    have hstep1 : ∃ n1 : ArrayNd,
        (if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val) then do
            let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut nd0.routers
            let s2 ← Slice.update s1 r nd.NO_ROUTER6
            let t3 := as_mut_back s2
            let n1_ ← nd.Nd.drop_router Mem { nd0 with routers := t3 } rt.address
            let i15 ← lift (core.num.U64.wrapping_add n1_.generation 1#u64)
            ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
              n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
              n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
              n1_.seed, i15, n1_.dests, n1_.enabled, n1_.enabled_at, n1_.rs_delay,
              n1_.last_rs, n1_.ns_unheld, n1_.dest_next)
          else
            ok (nd0.own, nd0.own_len, nd0.cache, nd0.routers, nd0.base_reachable_ms,
              nd0.reachable_ms, nd0.retrans_ms, nd0.cur_hop_limit, nd0.link_mtu,
              nd0.dad_transmits, nd0.loopback, nd0.solicitations, nd0.solicit_at,
              nd0.seed, nd0.generation, nd0.dests, nd0.enabled, nd0.enabled_at, nd0.rs_delay,
              nd0.last_rs, nd0.ns_unheld, nd0.dest_next)) = ok
          (n1.own, n1.own_len, n1.cache, n1.routers, n1.base_reachable_ms,
           n1.reachable_ms, n1.retrans_ms, n1.cur_hop_limit, n1.link_mtu,
           n1.dad_transmits, n1.loopback, n1.solicitations, n1.solicit_at,
           n1.seed, n1.generation, n1.dests, n1.enabled, n1.enabled_at, n1.rs_delay,
           n1.last_rs, n1.ns_unheld, n1.dest_next) ∧
        n1.routers.val = nd0.routers.val.set r.val
          (if (rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)
            then nd.NO_ROUTER6 else rt) := by
      by_cases hc : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = true
      · obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec nd0.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hlen2]; omega))
        let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack nd0.routers sl2
        have hr_val : r_arr.val = nd0.routers.val.set r.val nd.NO_ROUTER6 := by
          have hb : sl2.val = nd0.routers.val.set r.val nd.NO_ROUTER6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val nd0.routers sl2 (by rw [hb, List.length_set, hlen2]; rfl)).trans hb
        obtain ⟨n_drop, hdrop, hdrop_eq, -, -⟩ := drop_router_spec { nd0 with routers := r_arr } rt.address
        let n1 : ArrayNd := { n_drop with generation := core.num.U64.wrapping_add n_drop.generation 1#u64 }
        refine ⟨n1, ?_, by simp only [hc, ↓reduceIte, n1]; rw [hdrop_eq]; exact hr_val⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        simp only [mem_routers_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hsl2, lift]
        change (do
          let n1_ ← nd.Nd.drop_router Mem { nd0 with routers := r_arr } rt.address
          ok (n1_.own, n1_.own_len, n1_.cache, n1_.routers, n1_.base_reachable_ms,
            n1_.reachable_ms, n1_.retrans_ms, n1_.cur_hop_limit, n1_.link_mtu,
            n1_.dad_transmits, n1_.loopback, n1_.solicitations, n1_.solicit_at,
            n1_.seed, core.num.U64.wrapping_add n1_.generation 1#u64, n1_.dests,
            n1_.enabled, n1_.enabled_at, n1_.rs_delay, n1_.last_rs, n1_.ns_unheld,
            n1_.dest_next)) = _
        rw [hdrop, bind_tc_ok]
      · refine ⟨nd0, by rw [ite_eq_right_of_eq_false _ _ (eq_false hc)], ?_⟩
        simp only [hc, ↓reduceIte]
        have hself : nd0.routers.val.set r.val rt = nd0.routers.val := by
          apply List.ext_getElem (by simp)
          intro j hj1 hj2
          by_cases hjr : j = r.val
          · subst hjr; rw [List.getElem_set_self]
            have h := List.getElem?_eq_getElem hj2; rw [hrt_get] at h; exact Option.some.inj h
          · rw [List.getElem_set_ne (Ne.symm hjr)]
        exact hself.symm
    obtain ⟨n1, hn1_exec, hn1_rtr⟩ := hstep1
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    obtain ⟨n', hloop2, hpre2, hpost2⟩ := ih n1 now r1 (by omega) (by omega)
    refine ⟨n', ?_, ?_, ?_⟩
    · rw [discovery.Link.timers_loop2, routers_len_eq, Std.bind_ok, ite_eq_left hlt]
      simp only [mem_routers_ref, array_as_ref_eq, Std.bind_ok, hrt, hel_eq, hn1_exec, uncurry_apply_pair, hr1]
      exact hloop2
    · intro j hj; rw [hpre2 j (by omega), hn1_rtr, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2 rt0 rt' h0 h'
      by_cases hjr : j = r.val
      · subst hjr
        rw [hrt_get, Option.some.injEq] at h0; subst h0
        rw [hpre2 r.val (by omega), hn1_rtr, List.getElem?_set_self (by omega), Option.some.injEq] at h'
        exact h'.symm
      · have h0' : n1.routers.val[j]? = some rt0 := by rw [hn1_rtr, List.getElem?_set_ne (Ne.symm hjr)]; exact h0
        exact hpost2 j (by omega) hj2 rt0 rt' h0' h'

/-- Loop rank & strict-decrease postcondition for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    ∃ n' es q',
      discovery.Link.timers_loop2 Mem s.nd s.now 0#usize = ok n' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      n' = { s.nd with routers := n'.routers, dests := n'.dests, generation := n'.generation } ∧
      (∀ r ∈ n'.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) ∧
      coreWakeRank { s with nd := n' } ≤ coreWakeRank s ∧
      ((∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) →
        coreWakeRank { s with nd := n' } < coreWakeRank s) ∧
      (coreWakeRank { s with nd := n' } = coreWakeRank s → n'.routers = s.nd.routers) ∧
      StateInv c { s with nd := n' } q' := by
  obtain ⟨n', es, q', hl2, hruns, hsil, hn'_eq, hlive, -, inv'⟩ :=
    timers_loop2_spec 2 inv 0#usize (by decide) rfl
  obtain ⟨n_p, hl2_p, -, hpost_p⟩ := timers_loop2_pure 2 s.nd s.now 0#usize (by decide) rfl
  rw [hl2, ok.injEq] at hl2_p; subst hl2_p
  have hlive_mem : ∀ r ∈ n'.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val := by
    intro r hr hnz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj2 : j < 2 := by rw [routers_len_2] at hj; exact hj
    exact hlive j hj2 (Nat.zero_le _) _ (List.getElem?_eq_getElem hj) hnz
  have hlen2 : s.nd.routers.val.length = 2 := routers_len_2 s.nd
  have hlen2' : n'.routers.val.length = 2 := routers_len_2 n'
  have hpair : ∃ ra rb : nd.Router6, s.nd.routers.val = [ra, rb] := by
    cases h : s.nd.routers.val with
    | nil => simp [h] at hlen2
    | cons a tl =>
      cases tl with
      | nil => simp [h] at hlen2
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen2
        | nil => exact ⟨a, b, rfl⟩
  have hpair' : ∃ ra' rb' : nd.Router6, n'.routers.val = [ra', rb'] := by
    cases h : n'.routers.val with
    | nil => simp [h] at hlen2'
    | cons a tl =>
      cases tl with
      | nil => simp [h] at hlen2'
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen2'
        | nil => exact ⟨a, b, rfl⟩
  obtain ⟨ra, rb, hp⟩ := hpair
  obtain ⟨ra', rb', hp'⟩ := hpair'
  have ha' := hpost_p 0 (Nat.zero_le _) (by decide) ra ra' (by rw [hp]; rfl) (by rw [hp']; rfl)
  have hb' := hpost_p 1 (Nat.zero_le _) (by decide) rb rb' (by rw [hp]; rfl) (by rw [hp']; rfl)
  have hcnt_le : (n'.routers.val.countP fun r => r.address != 0#u128) ≤
      (s.nd.routers.val.countP fun r => r.address != 0#u128) := by
    rw [hp, hp', ha', hb']
    simp only [List.countP_cons, List.countP_nil]
    by_cases h1 : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = true <;>
      by_cases h2 : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = true <;>
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, nd.NO_ROUTER6, bne_self_eq_false] <;>
      (cases ra.address != 0#u128 <;> cases rb.address != 0#u128 <;> decide)
  have hcore_eq : ∀ a b : Nat,
      (n'.routers.val.countP fun r => r.address != 0#u128) = a →
      (s.nd.routers.val.countP fun r => r.address != 0#u128) = b →
      coreWakeRank { s with nd := n' } + 10 * b = coreWakeRank s + 10 * a := by
    intro a b ha hb
    have hcore_n' : coreWakeRank { s with nd := n' } =
        (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
        10 * (n'.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
        (s.nd.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount s + 100 * knownNdCount s := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount
      conv_lhs => rw [hn'_eq]
    rw [hcore_n', ha]; unfold coreWakeRank; rw [hb]; omega
  have hstr_rtr : (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) →
      coreWakeRank { s with nd := n' } < coreWakeRank s := by
    rintro ⟨r, hr, hnz, hle⟩
    have hcnt_lt : (n'.routers.val.countP fun r => r.address != 0#u128) <
        (s.nd.routers.val.countP fun r => r.address != 0#u128) := by
      rw [hp] at hr
      rw [hp, hp', ha', hb']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [List.countP_cons, List.countP_nil]
      rcases hr with rfl | rfl
      · have hca : ((r.address != 0#u128) && decide (r.since.val + r.lifetime_ms.val ≤ s.now.val)) = true := by
          simp [hnz, hle]
        simp only [hca, ↓reduceIte, nd.NO_ROUTER6, bne_self_eq_false, bne_iff_ne.mpr hnz]
        by_cases h2 : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = true <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true, nd.NO_ROUTER6, bne_self_eq_false] <;>
          (cases rb.address != 0#u128 <;> simp [hle])
      · have hcb : ((r.address != 0#u128) && decide (r.since.val + r.lifetime_ms.val ≤ s.now.val)) = true := by
          simp [hnz, hle]
        simp only [hcb, ↓reduceIte, nd.NO_ROUTER6, bne_self_eq_false, bne_iff_ne.mpr hnz]
        by_cases h1 : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true, nd.NO_ROUTER6, bne_self_eq_false] <;>
          (cases ra.address != 0#u128 <;> simp [hle])
    have := hcore_eq _ _ rfl rfl; omega
  refine ⟨n', es, q', hl2, hruns, hsil, hn'_eq, hlive_mem, (by have := hcore_eq _ _ rfl rfl; omega), hstr_rtr, ?_, inv'⟩
  intro hceq
  have hna : ((ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)) = false := by
    cases hc : (ra.address != 0#u128) && decide (ra.since.val + ra.lifetime_ms.val ≤ s.now.val)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      have := hstr_rtr ⟨ra, by rw [hp]; simp, hc.1, hc.2⟩; omega
  have hnb : ((rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)) = false := by
    cases hc : (rb.address != 0#u128) && decide (rb.since.val + rb.lifetime_ms.val ≤ s.now.val)
    · rfl
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      have := hstr_rtr ⟨rb, by rw [hp]; simp, hc.1, hc.2⟩; omega
  rw [hna] at ha'; rw [hnb] at hb'; simp only [Bool.false_eq_true, ↓reduceIte] at ha' hb'
  exact (Std.Array.eq_iff n'.routers s.nd.routers).mpr (by rw [hp', hp, ha', hb'])

/-- Full rank, quiescence, `SolicitAtInv`, and strict-decrease postcondition for `discovery.Link.timers`. -/
theorem timers_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    s'.now = s.now ∧
    s'.addresses_len = s.addresses_len ∧
    s'.neighbours = s.neighbours ∧
    s'.keep_ms = s.keep_ms ∧
    s'.unheld_since = s.unheld_since ∧
    s'.arp_due = s.arp_due ∧
    s.owed_up_len.val ≤ s'.owed_up_len.val ∧
    s'.due.val = pureNextDue s' ∧
    wakeRank s' ≤ wakeRank s ∧
    (SolicitAtInv s → SolicitAtInv s') ∧
    (∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val = 0 ∨ s'.now.val < o.last.val + s'.nd.retrans_ms.val) ∧
    (∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
      (n.entry.reach = .Reachable → s'.now.val < n.since.val + s'.nd.reachable_ms.val) ∧
      (n.entry.reach = .Delay → s'.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s'.now.val < n.since.val + s'.nd.retrans_ms.val) ∧
      (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
    (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s'.now.val < r.since.val + r.lifetime_ms.val) ∧
    (s'.nd.solicit_at ≠ core.num.U64.MAX → s'.nd.solicitations = 0#u8 →
      s'.nd.solicit_at.val ≤ s'.now.val → s'.now.val < s'.nd.enabled_at.val + 1001) ∧
    ((s.due.val < pureNextDue s ∨
      (∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧
         o.state = .Tentative ∧ o.dad.sent.val = 1 ∧ o.last.val + s.nd.retrans_ms.val ≤ s.now.val) ∨
      (∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧
         ((n.want_ns = .Nothing ∧
           ((n.entry.reach = .Reachable ∧ n.since.val + s.nd.reachable_ms.val ≤ s.now.val) ∨
            (n.entry.reach = .Delay ∧ n.since.val + 5000 ≤ s.now.val) ∨
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧ n.since.val + s.nd.retrans_ms.val ≤ s.now.val))) ∨
          (n.want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s.nd = ok 0#u128))) ∨
      (∃ r ∈ s.nd.routers.val, r.address ≠ 0#u128 ∧ r.since.val + r.lifetime_ms.val ≤ s.now.val) ∨
      (s.nd.solicit_at ≠ core.num.U64.MAX ∧ s.nd.solicit_at.val ≤ s.now.val ∧
       s.nd.solicitations = 0#u8 ∧ s.nd.enabled_at.val + 1001 ≤ s.now.val)) →
      wakeRank s' < wakeRank s) ∧
    (wakeRank s' = wakeRank s →
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
      s'.nd.ns_unheld = s.nd.ns_unheld ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
      s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
      s'.nd.last_rs = s.nd.last_rs) := by
  obtain ⟨s1, -, q1, hl0, -, -, hs1_eq, hup1, hcore1, -, hpost0, hstr0, hown_eq0, inv1⟩ :=
    timers_loop0_rank_post s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, -, q2, hl1, -, -, hs2_eq, hup2, -, hcore2, -, hpost1, hstr1, hrtr_eq1, inv2⟩ :=
    timers_loop1_rank_post 8 inv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue)
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, -, q3, hl2, -, -, hn3_eq, hlive3, hcore3, hstr2, hrtr_eq2, inv3⟩ :=
    timers_loop2_rank_post inv2
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
      (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.enabled_at 1001#u64 = ok (decide (n3.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.solicit_at
  let s4_pre : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
  obtain ⟨d4, hd4, -, -⟩ := LinkLayerNdCore.next_due_spec s4_pre (by change n3.own_len.val ≤ 4; exact inv3.own_len_le)
  have hd4_pure : d4.val = pureNextDue s4_pre := next_due_eq_pureNextDue s4_pre (by change n3.own_len.val ≤ 4; exact inv3.own_len_le) hd4
  let s_out : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s_out := by
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    change (do
      let p ← discovery.Link.timers_loop1 Mem s1 s.now 0#usize
      let n1 ← discovery.Link.timers_loop2 Mem p.2.2.2.2.2.2.1 s.now 0#usize
      let i32 ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
      let b ← elapsed s.now n1.enabled_at i32
      let i33 ← if ((n1.solicit_at ≤ s.now) && (n1.solicitations = 0#u8)) && b then ok core.num.U64.MAX else ok n1.solicit_at
      let i34 ← discovery.Link.next_due Mem {
        medium := p.1, address := p.2.1, addresses := p.2.2.1, addresses_len := p.2.2.2.1,
        neighbours := p.2.2.2.2.1, keep_ms := p.2.2.2.2.2.1, nd := { n1 with solicit_at := i33 },
        owed := p.2.2.2.2.2.2.2.1, owed_start := p.2.2.2.2.2.2.2.2.1, owed_len := p.2.2.2.2.2.2.2.2.2.1,
        owed_up := p.2.2.2.2.2.2.2.2.2.2.1, owed_up_start := p.2.2.2.2.2.2.2.2.2.2.2.1,
        owed_up_len := p.2.2.2.2.2.2.2.2.2.2.2.2.1, now := p.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, unheld_since := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arp_due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
      ok {
        medium := p.1, address := p.2.1, addresses := p.2.2.1, addresses_len := p.2.2.2.1,
        neighbours := p.2.2.2.2.1, keep_ms := p.2.2.2.2.2.1, nd := { n1 with solicit_at := i33 },
        owed := p.2.2.2.2.2.2.2.1, owed_start := p.2.2.2.2.2.2.2.2.1, owed_len := p.2.2.2.2.2.2.2.2.2.1,
        owed_up := p.2.2.2.2.2.2.2.2.2.2.1, owed_up_start := p.2.2.2.2.2.2.2.2.2.2.2.1,
        owed_up_len := p.2.2.2.2.2.2.2.2.2.2.2.2.1, now := p.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        due := i34, unheld_since := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        arp_due := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }) = ok s_out
    rw [← hs1_now, hl1, Std.bind_ok]; dsimp only
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now, h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok, ← hs2_now]
    change (do let i34 ← discovery.Link.next_due Mem s4_pre; ok { s4_pre with due := i34 }) = ok s_out
    rw [hd4, Std.bind_ok]
  rw [ht_exec, ok.injEq] at htm; subst htm
  -- Unchanged fields
  have hnow' : s_out.now = s.now := hs2_now
  have haddr4' : s_out.addresses_len = s.addresses_len := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hnb' : s_out.neighbours = s.neighbours := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hkm' : s_out.keep_ms = s.keep_ms := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hunh' : s_out.unheld_since = s.unheld_since := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have harp' : s_out.arp_due = s.arp_due := by dsimp only [s_out, s4_pre]; rw [hs2_eq, hs1_eq]
  have hup_eq' : s_out.owed_up_len.val = s2.owed_up_len.val := rfl
  have hpure_out : pureNextDue s_out = pureNextDue s4_pre := rfl
  -- Core rank across `sol3`
  have hcore4_le : coreWakeRank s_out ≤ coreWakeRank { s2 with nd := n3 } := by
    have h1 : coreWakeRank s_out =
        (if sol3 == core.num.U64.MAX then 0 else 10) +
        10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
        (n3.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount { s2 with nd := n3 } +
        100 * knownNdCount { s2 with nd := n3 } := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
    rw [h1]; unfold coreWakeRank
    dsimp only [sol3]
    by_cases hc : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hc, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
  have hcore_all : coreWakeRank s_out ≤ coreWakeRank s := by omega
  have hunh_live_eq : unheldZeroLive s_out = unheldZeroLive s := by
    unfold unheldZeroLive; rw [haddr4', hunh', hnow', hkm']
  have harp_pure_eq : pureExactArpDue s_out = pureExactArpDue s := by
    unfold pureExactArpDue; rw [haddr4', hunh', hnow', hkm', hnb']
  have hwake_out : wakeRank s_out = coreWakeRank s_out +
      (if unheldZeroLive s then 4 else 0) +
      (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0) +
      (if s.now.val < U64.max / 2 then 1 else 0) := by
    rw [wakeRank_eq_core, hunh_live_eq, harp_pure_eq, harp', hnow']
    have hd_out : s_out.due.val = pureNextDue s_out := hd4_pure
    rw [hd_out]; simp [Nat.lt_irrefl]
  have hwake_s := wakeRank_eq_core s
  -- Unchanged RS fields up to `n3`
  have hn3_rs : n3.solicit_at = s.nd.solicit_at ∧ n3.solicitations = s.nd.solicitations ∧
      n3.enabled_at = s.nd.enabled_at ∧ n3.rs_delay = s.nd.rs_delay ∧ n3.last_rs = s.nd.last_rs := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hsol_pres : SolicitAtInv s → SolicitAtInv s_out := by
    intro hsol hne
    change sol3 ≠ core.num.U64.MAX at hne
    have hsol3_eq : sol3 = n3.solicit_at := by
      dsimp only [sol3] at hne ⊢
      split_ifs at hne ⊢
      · exact absurd rfl hne
      · rfl
    have hne0 : s.nd.solicit_at ≠ core.num.U64.MAX := by rw [← hn3_rs.1, ← hsol3_eq]; exact hne
    change (n3.solicitations = 0#u8 ∧ sol3.val = activeAt (n3.enabled_at.val + n3.rs_delay.val)) ∨
      (0 < n3.solicitations.val ∧ n3.solicitations.val < 3 ∧
        ∃ l : U64, n3.last_rs = .At l ∧ sol3.val = activeAt (l.val + 4000))
    rw [hsol3_eq, hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2]
    exact hsol hne0
  have hn3_own : n3.own = s1.nd.own ∧ n3.own_len = s.nd.own_len ∧ n3.retrans_ms = s.nd.retrans_ms ∧
      n3.reachable_ms = s.nd.reachable_ms ∧ n3.cache = s2.nd.cache := by
    rw [hn3_eq, hs2_eq, hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hnow', haddr4', hnb', hkm', hunh', harp', by omega, hd4_pure, by omega, hsol_pres, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi o ho hst
    change i < n3.own_len.val at hi
    change n3.own.val[i]? = some o at ho
    rw [hn3_own.1] at ho; rw [hn3_own.2.1] at hi
    have h := hpost0 i (Nat.zero_le _) hi o ho hst
    rw [hnow']; change o.dad.sent.val = 0 ∨ s.now.val < o.last.val + n3.retrans_ms.val
    rw [hn3_own.2.2.1]; exact h
  · intro n hn hnz
    change n ∈ n3.cache.val at hn; rw [hn3_own.2.2.2.2] at hn
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    obtain ⟨p1, p2, p3, p4⟩ := hpost1 j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hnz
    rw [hnow']; change (_ → s.now.val < _ + n3.reachable_ms.val) ∧ (_ → s.now.val < _ + 5000) ∧
      (_ → _ → s.now.val < _ + n3.retrans_ms.val) ∧ _
    have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
    have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
    rw [hn3_own.2.2.2.1, hn3_own.2.2.1]
    refine ⟨by rw [hs1_now, hs1_rch] at p1; exact p1, by rw [hs1_now] at p2; exact p2,
      by rw [hs1_now, hs1_ret] at p3; exact p3, fun hwn' => ?_⟩
    obtain ⟨asrc, hasrc, hne⟩ := p4 hwn'
    refine ⟨asrc, ?_, hne⟩
    have hown_eq : s_out.nd.own = s1.nd.own ∧ s_out.nd.own_len = s1.nd.own_len := by
      change n3.own = _ ∧ n3.own_len = _; rw [hn3_own.1, hn3_own.2.1, hs1_eq]; exact ⟨rfl, rfl⟩
    unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
    rw [hown_eq.1, hown_eq.2]; exact hasrc
  · intro r hr hnz
    rw [hnow', ← hs2_now]; exact hlive3 r hr hnz
  · intro hne hsol0 hle
    change sol3 ≠ core.num.U64.MAX at hne
    change n3.solicitations = 0#u8 at hsol0
    change sol3.val ≤ s_out.now.val at hle
    rw [hnow'] at hle ⊢
    change s.now.val < n3.enabled_at.val + 1001
    by_contra hge
    have hge' : n3.enabled_at.val + 1001 ≤ s.now.val := by omega
    have hle_b : n3.solicit_at ≤ s.now := by
      dsimp only [sol3] at hne hle
      split_ifs at hne hle with hc
      · exact absurd rfl hne
      · exact hle
    have hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true := by
      simp [hle_b, hsol0, hge']
    dsimp only [sol3] at hne
    simp only [hcond, ↓reduceIte] at hne
    exact hne rfl
  · -- Strict decrease
    intro htrig
    rcases htrig with hdue_lt | hdad_t | hcache_t | hrtr_t | hrs_t
    · rw [hwake_out, hwake_s]
      have h1 : (if s.due.val < pureNextDue s then 1 else 0) = 1 := ite_eq_left hdue_lt
      omega
    · obtain ⟨i, hi, o, ho, hst, hs1v, hle⟩ := hdad_t
      have := hstr0 ⟨i, Nat.zero_le _, hi, o, ho, hst, hs1v, hle⟩
      omega
    · obtain ⟨n, hn, hnz, hcond⟩ := hcache_t
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hn1 : s1.nd.cache.val[j]? = some (s.nd.cache.val[j]'hj) := by
        rw [hs1_eq]; exact List.getElem?_eq_getElem hj
      by_cases hcore1_lt : coreWakeRank s1 < coreWakeRank s
      · omega
      · have heq_own : s1.nd.own = s.nd.own := hown_eq0 (by omega)
        have hasrc_eq : nd.Nd.assigned_source Mem s1.nd = nd.Nd.assigned_source Mem s.nd := by
          unfold nd.Nd.assigned_source nd.Nd.owned
          have hlen_eq : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
          rw [heq_own, hlen_eq]
        have hcond1 : ((s.nd.cache.val[j]'hj).want_ns = .Nothing ∧
            (((s.nd.cache.val[j]'hj).entry.reach = .Reachable ∧ (s.nd.cache.val[j]'hj).since.val + s1.nd.reachable_ms.val ≤ s1.now.val) ∨
             ((s.nd.cache.val[j]'hj).entry.reach = .Delay ∧ (s.nd.cache.val[j]'hj).since.val + 5000 ≤ s1.now.val) ∨
             (((s.nd.cache.val[j]'hj).entry.reach = .Incomplete ∨ (s.nd.cache.val[j]'hj).entry.reach = .Probe) ∧
               (s.nd.cache.val[j]'hj).since.val + s1.nd.retrans_ms.val ≤ s1.now.val))) ∨
            ((s.nd.cache.val[j]'hj).want_ns ≠ .Nothing ∧ nd.Nd.assigned_source Mem s1.nd = ok 0#u128) := by
          have hs1_rch : s1.nd.reachable_ms = s.nd.reachable_ms := by rw [hs1_eq]
          have hs1_ret : s1.nd.retrans_ms = s.nd.retrans_ms := by rw [hs1_eq]
          rw [hs1_now, hs1_rch, hs1_ret, hasrc_eq]; exact hcond
        have := hstr1 ⟨j, Nat.zero_le _, hj8, _, hn1, hnz, hcond1⟩
        omega
    · obtain ⟨r, hr, hnz, hle⟩ := hrtr_t
      by_cases hcore12_lt : coreWakeRank s2 < coreWakeRank s
      · omega
      · have hrtr2 : s2.nd.routers = s.nd.routers := by
          have h1 : s2 = s1 := hrtr_eq1 (by omega)
          rw [h1, hs1_eq]
        have := hstr2 ⟨r, by rw [hrtr2]; exact hr, hnz, by rw [hs2_now]; exact hle⟩
        omega
    · obtain ⟨hne, hle, hsol0, hge⟩ := hrs_t
      have hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true := by
        rw [hn3_rs.1, hn3_rs.2.1, hn3_rs.2.2.1]
        have hle_b : s.nd.solicit_at ≤ s.now := hle
        simp [hle_b, hsol0, hge]
      have hcore4_lt : coreWakeRank s_out < coreWakeRank { s2 with nd := n3 } := by
        have h1 : coreWakeRank s_out =
            (if sol3 == core.num.U64.MAX then 0 else 10) +
            10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
            10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
            (n3.cache.val.map cacheSlotWeight).sum +
            40 * unresolvedNoCacheCount { s2 with nd := n3 } +
            100 * knownNdCount { s2 with nd := n3 } := by
          unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
        rw [h1]; unfold coreWakeRank
        have hsol3_max : sol3 = core.num.U64.MAX := by dsimp only [sol3]; rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hbn : (n3.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne (hn3_rs.1 ▸ hne)
        rw [hsol3_max, hbn]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
      omega
  · -- Field preservation when `wakeRank s_out = wakeRank s`
    intro hwk_eq
    have hcore_eq : coreWakeRank s_out = coreWakeRank s := by
      rw [hwake_out, hwake_s] at hwk_eq; omega
    have hown1 : s1.nd.own = s.nd.own := hown_eq0 (by omega)
    have hs2_s1 : s2 = s1 := hrtr_eq1 (by omega)
    have hsol3_eq : sol3 = n3.solicit_at := by
      dsimp only [sol3]
      by_cases hc : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
      · simp only [hc, ↓reduceIte]
        by_cases hm : n3.solicit_at = core.num.U64.MAX
        · exact hm.symm
        · exfalso
          have h1 : coreWakeRank s_out =
              (if sol3 == core.num.U64.MAX then 0 else 10) +
              10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
              (n3.cache.val.map cacheSlotWeight).sum +
              40 * unresolvedNoCacheCount { s2 with nd := n3 } +
              100 * knownNdCount { s2 with nd := n3 } := by
            unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
          have hsol3_m : sol3 = core.num.U64.MAX := by dsimp only [sol3]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          have hbn : (n3.solicit_at == core.num.U64.MAX) = false := beq_false_of_ne hm
          rw [hsol3_m] at h1
          have hlt4 : coreWakeRank s_out < coreWakeRank { s2 with nd := n3 } := by
            rw [h1]; unfold coreWakeRank; rw [hbn]; simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]; omega
          omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hcache_s2 : s2.nd.cache = s.nd.cache ∧ s2.nd.ns_unheld = s.nd.ns_unheld ∧ s2.nd.routers = s.nd.routers := by
      rw [hs2_s1, hs1_eq]; exact ⟨rfl, rfl, rfl⟩
    have hrtr3 : n3.routers = s.nd.routers := (hrtr_eq2 (by omega)).trans hcache_s2.2.2
    refine ⟨by change n3.own = _; rw [hn3_own.1, hown1],
      hn3_own.2.1,
      by change n3.cache = _; rw [hn3_own.2.2.2.2, hcache_s2.1],
      by change n3.routers = _; exact hrtr3,
      by change n3.ns_unheld = _; rw [hn3_eq, hcache_s2.2.1],
      hn3_own.2.2.1, hn3_own.2.2.2.1,
      by change sol3 = _; rw [hsol3_eq, hn3_rs.1],
      hn3_rs.2.1, hn3_rs.2.2.1, hn3_rs.2.2.2.1, hn3_rs.2.2.2.2⟩

/-- `discovery.Link.timers` never increases `wakeRank`. -/
theorem timers_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (timers_rank_post inv hdue htm).2.2.2.2.2.2.2.2.1

/-! ## Section 3: `midRank`, `expire_anycast_owed`, `resolve6_now`, and `prune_owed_rank_le` -/

private def isResolvedReach : nd.Reach → Bool
  | .Incomplete => false
  | _ => true

private theorem isResolvedReach_iff (r : nd.Reach) : isResolvedReach r = true ↔ r ≠ .Incomplete := by
  cases r <;> simp [isResolvedReach]

private def isGoodKnown (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with
    | .Resolve => false
    | .Known => (out.destination == nd.ALL_NODES) ||
        (cache.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach)

private def isBadKnownNoCache (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with
    | .Resolve => false
    | .Known => (out.destination != nd.ALL_NODES) &&
        !(cache.any fun n => n.address != 0#u128 && n.address == out.destination)

private def isUnresNoCache (cache : List nd.Neighbour6) : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with
    | .Resolve => !(cache.any fun n => n.address != 0#u128 && n.address == out.destination)
    | .Known => false

private def isKnownOwed : Owed → Bool
  | .Arp _ => false
  | .Nd out => match out.target_link with | .Known => true | .Resolve => false

private def owedMidWeight (cache : List nd.Neighbour6) (x : Owed) : Nat :=
  (if isUnresNoCache cache x then 40 else 0) +
  (if isGoodKnown cache x then 100 else 0) +
  (if isBadKnownNoCache cache x then 40 else 0)

def goodKnownCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (isGoodKnown s.nd.cache.val)

def badKnownNoCacheCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (isBadKnownNoCache s.nd.cache.val)

def midRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  40 * unresolvedNoCacheCount s +
  100 * goodKnownCount s +
  40 * badKnownNoCacheCount s

private theorem sum_owedMidWeight_eq (cache : List nd.Neighbour6) (l : List Owed) :
    (l.map (owedMidWeight cache)).sum =
      40 * l.countP (isUnresNoCache cache) +
      100 * l.countP (isGoodKnown cache) +
      40 * l.countP (isBadKnownNoCache cache) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, owedMidWeight]
    cases isUnresNoCache cache x <;> cases isGoodKnown cache x <;> cases isBadKnownNoCache cache x <;>
      simp <;> omega

private theorem unresolvedNoCacheCount_eq_countP (s : ArrayLink) :
    unresolvedNoCacheCount s =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP (isUnresNoCache s.nd.cache.val) := by
  unfold unresolvedNoCacheCount
  apply List.countP_congr
  intro x _; cases x with
  | Arp _ => rfl
  | Nd out => cases out.target_link <;> rfl

private theorem knownNdCount_eq_countP (s : ArrayLink) :
    knownNdCount s =
      (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP isKnownOwed := by
  unfold knownNdCount
  apply List.countP_congr
  intro x _; cases x with
  | Arp _ => rfl
  | Nd out => cases out.target_link <;> rfl

theorem midRank_le_coreWakeRank (s : ArrayLink) : midRank s ≤ coreWakeRank s := by
  have hpart : ∀ l : List Owed,
      100 * l.countP (isGoodKnown s.nd.cache.val) + 40 * l.countP (isBadKnownNoCache s.nd.cache.val) ≤
      100 * l.countP isKnownOwed := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.countP_cons]
      cases x with
      | Arp _ => simp [isGoodKnown, isBadKnownNoCache, isKnownOwed]; exact ih
      | Nd out =>
        cases htl : out.target_link with
        | Resolve => simp [isGoodKnown, isBadKnownNoCache, isKnownOwed, htl]; exact ih
        | Known =>
          simp only [isGoodKnown, isBadKnownNoCache, isKnownOwed, htl, ↓reduceIte]
          by_cases hall : out.destination = nd.ALL_NODES
          · simp [hall]; omega
          · have hne_b : (out.destination == nd.ALL_NODES) = false := beq_false_of_ne hall
            have hne_b2 : (out.destination != nd.ALL_NODES) = true := bne_iff_ne.mpr hall
            simp only [hne_b, Bool.false_or, hne_b2, Bool.true_and]
            by_cases hany : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination) = true
            · simp only [hany, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) <;>
                simp <;> omega
            · have hany_f : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination) = false :=
                Bool.eq_false_iff.mpr hany
              have hgood_f : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
                cases h : s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach
                · rfl
                · exfalso; apply hany
                  rw [List.any_eq_true] at h ⊢
                  obtain ⟨nb, hnb, hp⟩ := h
                  simp only [Bool.and_eq_true] at hp
                  exact ⟨nb, hnb, by simp [hp.1]⟩
              simp only [hany_f, hgood_f, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              omega
  unfold midRank coreWakeRank goodKnownCount badKnownNoCacheCount
  rw [knownNdCount_eq_countP]
  have := hpart (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  omega

theorem midRank_eq_coreWakeRank_of_clean (s : ArrayLink)
    (hclean : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Known → out.destination ≠ nd.ALL_NODES →
      ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination ∧ n.entry.reach ≠ .Incomplete) :
    midRank s = coreWakeRank s := by
  have hgood : goodKnownCount s = knownNdCount s := by
    unfold goodKnownCount; rw [knownNdCount_eq_countP]
    apply List.countP_congr
    intro x hx
    cases x with
    | Arp _ => rfl
    | Nd out =>
      cases htl : out.target_link with
      | Resolve => simp [isGoodKnown, isKnownOwed, htl]
      | Known =>
        simp only [isGoodKnown, isKnownOwed, htl, iff_true, Bool.or_eq_true, beq_iff_eq]
        by_cases hall : out.destination = nd.ALL_NODES
        · exact Or.inl hall
        · right
          obtain ⟨n, hn, hnz, hna, hrc⟩ := hclean out hx htl hall
          rw [List.any_eq_true]
          exact ⟨n, hn, by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, isResolvedReach_iff]; exact ⟨⟨hnz, hna⟩, hrc⟩⟩
  have hbad : badKnownNoCacheCount s = 0 := by
    unfold badKnownNoCacheCount
    rw [List.countP_eq_zero]
    intro x hx
    cases x with
    | Arp _ => simp [isBadKnownNoCache]
    | Nd out =>
      cases htl : out.target_link with
      | Resolve => simp [isBadKnownNoCache, htl]
      | Known =>
        simp only [isBadKnownNoCache, htl, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', Bool.eq_false_iff, not_and, not_not]
        intro hne
        obtain ⟨n, hn, hnz, hna, -⟩ := hclean out hx htl hne
        rw [List.any_eq_true]
        exact ⟨n, hn, by simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]; exact ⟨hnz, hna⟩⟩
  unfold midRank coreWakeRank
  rw [hgood, hbad]; omega

private theorem expire_anycast_owed_loop_rank :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val ≤ m →
      ∃ s',
        discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        unresolvedNoCacheCount s' ≤ unresolvedNoCacheCount s ∧
        knownNdCount s' ≤ knownNdCount s := by
  intro m; induction m with
  | zero =>
    intro s k hst hlen hk hm
    have hk_eq : k.val = s.owed_len.val := by omega
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _, le_refl _⟩
    rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]
  | succ m ih =>
    intro s k hst hlen hk hm
    by_cases hlt : k < s.owed_len
    · have hk_lt : k.val < s.owed_len.val := hlt
      have hk8 : k.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hst hk8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
        obtain ⟨s', hloop, hs'_eq, hst', hlen', hunr', hkn'⟩ :=
          ih s k1 hst hlen (by omega) (by omega)
        refine ⟨s', ?_, hs'_eq, hst', hlen', hunr', hkn'⟩
        rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, Bool.false_eq_true, ↓reduceIte, hk1]
        exact hloop
      | Nd out =>
        have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
          rwa [this] at hr
        have hexp_comp : ∃ expired : Bool,
            (match out.anycast_at with
             | .Never => ok false
             | .At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i) = ok expired := by
          cases out.anycast_at with
          | Never => exact ⟨false, rfl⟩
          | At t =>
            have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
              simpa using elapsed_spec s.now t 1001#u64
            exact ⟨decide (t.val + 1001 ≤ s.now.val), by simp only [h1001, Std.bind_ok, hel]⟩
        obtain ⟨expired, hexp_exec⟩ := hexp_comp
        by_cases hexp_t : expired = true
        · obtain ⟨_, s1, hpop, hs1_st, hs1_len, hs1_eq, hpop_split, hpop_ring⟩ :=
            pop_owed_spec s k hst hlen hk_lt
          have hs1_now : s1.now = s.now := by rw [hs1_eq]
          have hs1_nd : s1.nd = s.nd := by rw [hs1_eq]
          have hunr1 : unresolvedNoCacheCount s1 ≤ unresolvedNoCacheCount s := by
            unfold unresolvedNoCacheCount
            rw [hs1_nd, hpop_ring, List.countP_append]
            conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
            omega
          have hkn1 : knownNdCount s1 ≤ knownNdCount s := by
            unfold knownNdCount
            rw [hpop_ring, List.countP_append]
            conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
            omega
          obtain ⟨s', hloop, hs'_eq, hst', hlen', hunr', hkn'⟩ :=
            ih s1 k hs1_st (by omega) (by omega) (by omega)
          refine ⟨s', ?_, by rw [hs'_eq, hs1_eq], hst', by omega, by omega, by omega⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1 ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1) =
              discovery.Link.expire_anycast_owed_loop Mem s1 s.now 8#usize k := by
            rw [hexp_exec, Std.bind_ok, ite_eq_left hexp_t, hpop, Std.bind_ok]; rfl
          exact hstep_b.trans (by rw [← hs1_now]; exact hloop)
        · have hexp_f : expired = false := by cases expired <;> simp at hexp_t ⊢
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          obtain ⟨s', hloop, hs'_eq, hst', hlen', hunr', hkn'⟩ :=
            ih s k1 hst hlen (by omega) (by omega)
          refine ⟨s', ?_, hs'_eq, hst', hlen', hunr', hkn'⟩
          rw [discovery.Link.expire_anycast_owed_loop, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c]
          have hstep_b : (do
              let expired_ ← match out.anycast_at with
                | When.Never => ok false
                | When.At t => do let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64; elapsed s.now t i
              if expired_ = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.expire_anycast_owed_loop Mem self1 s.now 8#usize k
              else do let k1_ ← k + 1#usize; discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1_) =
              discovery.Link.expire_anycast_owed_loop Mem s s.now 8#usize k1 := by
            rw [hexp_exec, Std.bind_ok, hexp_f]; simp only [Bool.false_eq_true, ↓reduceIte, hk1, Std.bind_ok]
          exact hstep_b.trans hloop
    · have hge : ¬ (k < s.owed_len) := hlt
      refine ⟨s, ?_, rfl, hst, le_refl _, le_refl _, le_refl _⟩
      rw [discovery.Link.expire_anycast_owed_loop, ite_eq_right hge]

theorem expire_anycast_owed_rank_post (s : ArrayLink) (hst : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8) {s' : ArrayLink}
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s') :
    s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
    coreWakeRank s' ≤ coreWakeRank s ∧
    wakeRank s' ≤ wakeRank s := by
  have hlen8 : s.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  obtain ⟨s_out, hloop, hs'_eq, -, -, hunr', hkn'⟩ :=
    expire_anycast_owed_loop_rank s.owed_len.val s 0#usize hst hlen (Nat.zero_le _) (by simp)
  have h_exec : discovery.Link.expire_anycast_owed Mem s s.now = ok s_out := by
    unfold discovery.Link.expire_anycast_owed
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8, hloop, uncurry_apply_pair]
  rw [h_exec, ok.injEq] at hexp; subst hexp
  have hcore_le : coreWakeRank s_out ≤ coreWakeRank s := by
    have hnd : s_out.nd = s.nd := by rw [hs'_eq]
    unfold coreWakeRank
    rw [hnd]; omega
  have hwake_le : wakeRank s_out ≤ wakeRank s := by
    have h1 := wakeRank_eq_core s_out
    have h2 := wakeRank_eq_core s
    have hnd : s_out.nd = s.nd := by rw [hs'_eq]
    have hdue : s_out.due = s.due := by rw [hs'_eq]
    have hnow : s_out.now = s.now := by rw [hs'_eq]
    have hunh : unheldZeroLive s_out = unheldZeroLive s := by unfold unheldZeroLive; rw [hs'_eq]
    have hpnd : pureNextDue s_out = pureNextDue s := by unfold pureNextDue; rw [hnd]
    have hpa : pureExactArpDue s_out = pureExactArpDue s := by unfold pureExactArpDue; rw [hs'_eq]
    have harp : s_out.arp_due = s.arp_due := by rw [hs'_eq]
    rw [h1, h2, hunh, hdue, hpnd, harp, hpa, hnow]; omega
  exact ⟨hs'_eq, hcore_le, hwake_le⟩

private theorem sum_map_le_of_forall {l : List Owed} {f g : Owed → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons b ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have hb := hle b List.mem_cons_self
    have hys := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz))
    omega

private theorem sum_owedMidWeight_le_of_step {l : List Owed} {f g : Owed → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x)
    (hstrict : ∃ x ∈ l, f x + 40 ≤ g x) :
    (l.map f).sum + 40 ≤ (l.map g).sum := by
  induction l with
  | nil => obtain ⟨_, hx, _⟩ := hstrict; cases hx
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨x, hx, hfx⟩ := hstrict
    rcases List.mem_cons.mp hx with rfl | hx'
    · have htail := sum_map_le_of_forall (fun z hz => hle z (List.mem_cons_of_mem _ hz))
      omega
    · have ha := hle a List.mem_cons_self
      have htail := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨x, hx', hfx⟩
      omega

/-- Rank drop for `resolve6_now` on a cache miss targeting an owed NA destination. -/
private theorem resolve6_now_miss_midRank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q) (address : U128)
    (hne_all : address ≠ nd.ALL_NODES)
    (hnone : q.nd.cache (ip6Of address) = none)
    (hmem_out : ∃ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 ∧ out.destination = address)
    (hr : discovery.Link.resolve6_now Mem s s.now address = ok s') :
    s' = s ∨
    (midRank s' + 24 ≤ midRank s ∧
     s'.now = s.now ∧
     s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
     s'.owed_up_len = s.owed_up_len ∧
     s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
     s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
     s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
     s'.nd.routers = s.nd.routers ∧
     s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
     s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧ s'.nd.last_rs = s.nd.last_rs ∧
     s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
     s'.due.val ≤ s.due.val ∧
     (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
       nb ∈ s.nd.cache.val ∨
       (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
         ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
     (∀ l, whenReady (whenMax s.nd.ns_unheld l) s.nd.retrans_ms.val ≤
       whenReady (whenMax s'.nd.ns_unheld l) s'.nd.retrans_ms.val)) := by
  have hmcast := (is_multicast_spec address).1
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · simp only [decide_eq_true h, Bool.or_true]
    unfold discovery.Link.resolve6_now at hr
    rw [hmcast, Std.bind_ok] at hr
    simp only [hcond, ↓reduceIte, ok.injEq] at hr
    exact Or.inl hr.symm
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      simp only [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm, Bool.or_self]
    obtain ⟨pl, hpl, hpl_le, -, hpl_lt, hpl_ne⟩ := place_spec s.nd address
    have hpl_not_lt : ¬ (pl < 8#usize) := by
      intro hlt
      have hlt_n : pl.val < 8 := hlt
      have hq := inv.cache_eq (ip6Of address)
      rw [hnone] at hq
      have hcf := cache_find_iff_place s.nd address pl hpl_le (fun h => absurd h haddr_nz) hpl_lt hpl_ne
      rw [ite_eq_left hlt_n] at hcf
      obtain ⟨-, nb_p, hnb_p, -⟩ := hpl_lt hlt_n
      change none = (s.nd.cache.val.find? _).map _ at hq
      rw [hcf, hnb_p] at hq; simp at hq
    have hpl_eq8 : pl = 8#usize := by
      have h8v : (8#usize).val = 8 := rfl
      exact UScalar.eq_of_val_eq (by rw [h8v]; have : ¬ (pl.val < 8) := hpl_not_lt; omega)
    obtain ⟨asrc, hasrc, -, -⟩ := assigned_source_spec s.nd inv.own_len_le (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
    by_cases has0 : asrc = 0#u128
    · unfold discovery.Link.resolve6_now at hr
      rw [hmcast, Std.bind_ok] at hr
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
        hasrc, ite_eq_left has0, Std.bind_ok, ok.injEq] at hr
      exact Or.inl hr.symm
    · obtain ⟨ac, hac, hac_v⟩ := active_count_spec s.nd
      have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact inv.active_count_lt
      obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      by_cases hge : ac1 ≥ 8#usize
      · unfold discovery.Link.resolve6_now at hr
        rw [hmcast, Std.bind_ok] at hr
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
          hasrc, ite_eq_right has0, hac, hac1, ite_eq_left hge, Std.bind_ok, ok.injEq] at hr
        exact Or.inl hr.symm
      · obtain ⟨v, hv_exec, hv_lt8, nb_v, hnbv_get, hnbv_kind⟩ := victim_lt_8_of_stateInv inv
        have hv_ne8 : v ≠ 8#usize := fun h => by rw [h] at hv_lt8; exact absurd hv_lt8 (by decide)
        let b1 : Bool := (q.nd.routers (ip6Of address)).isSome
        have hb1_exec : nd.Nd.is_router Mem s.nd address = ok b1 := is_router_iff inv address
        let router : nd.IsRouter := if b1 then .Yes else .No
        let after1 : Option nd.Entry := some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
        let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
        have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
          dsimp only [after1, acts]; unfold nd.nud_step nd.soliciting
          simp [nd.NO_NEIGHBOUR6, nd.NO_ACTIONS, Std.bind_ok]
        have happly : discovery.Link.apply6 Mem s s.now address after1 acts discovery.Confirmed.No = ok s' := by
          unfold discovery.Link.resolve6_now at hr
          rw [hmcast, Std.bind_ok] at hr
          simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl_not_lt,
            hasrc, ite_eq_right has0, hac, hac1, ite_eq_right hge, hv_exec,
            ite_eq_right_of_eq_false _ _ (eq_false hv_ne8), hb1_exec, Std.bind_ok] at hr
          have hr_bind : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
            dsimp only [router]; cases b1 <;> rfl
          rw [hr_bind, Std.bind_ok, hnud, Std.bind_ok] at hr
          exact hr
        have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
        have hnbv_el : s.nd.cache.val[v.val]'(by omega) = nb_v := by
          have h := List.getElem?_eq_getElem (by omega : v.val < s.nd.cache.val.length)
          rw [hnbv_get] at h; exact Option.some.inj h.symm
        have hidx_v : Slice.index_usize s.nd.cache.to_slice v = ok nb_v := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hnbv_get]
        let s3 : ArrayLink :=
          if nb_v.address != 0#u128 then { s with nd := { s.nd with ns_unheld := whenMax s.nd.ns_unheld nb_v.last_ns } } else s
        have hs3_step : (if nb_v.address != 0#u128 then
            discovery.Link.note_ns_evicted Mem s nb_v.last_ns else ok s) = ok s3 := by
          dsimp only [s3]
          by_cases hnzv : nb_v.address = 0#u128
          · simp [hnzv]
          · simp [bne_iff_ne.mpr hnzv, note_ns_evicted_spec]
        have hs3_eq : s3 = { s with nd := { s.nd with ns_unheld := s3.nd.ns_unheld } } := by
          dsimp only [s3]; split_ifs <;> rfl
        let place : nd.Neighbour6 :=
          { address := address
            entry := { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
            since := s.now
            deadline := core.num.U64.MAX
            sent := 0#u8
            want_ns := .Multicast
            last_ns := .Never }
        have hfin_eq : discovery.Link.finish_apply6 Mem s3 s.now v place = ok s' := by
          unfold discovery.Link.apply6 at happly
          have hact_r : acts.routers = .Keep := by simp [acts, nd.NO_ACTIONS]
          have hact_q : acts.queued = .Keep := by simp [acts, nd.NO_ACTIONS]
          have hact_s : acts.solicit = .Multicast := rfl
          simp only [hact_r, hact_q, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl, hpl_eq8, after1,
            cache_len_eq, hv_exec, ite_eq_right_of_eq_false _ _ (eq_false hv_ne8),
            mem_cache_ref, array_as_ref_eq, hidx_v, decide_true, Bool.true_and] at happly
          rw [hs3_step, Std.bind_ok] at happly
          obtain ⟨sb, hsb⟩ : ∃ sb : Bool, discovery.same_reach nb_v.entry.reach .Incomplete = ok sb := by
            unfold discovery.same_reach; cases nb_v.entry.reach <;> exact ⟨_, rfl⟩
          rw [hsb, Std.bind_ok] at happly
          simp only [↓reduceIte, hact_s, Std.bind_ok, uncurry_apply_pair, Bool.true_or, Bool.false_eq_true] at happly
          exact happly
        have hs3_own : s3.nd.own = s.nd.own ∧ s3.nd.own_len = s.nd.own_len := by rw [hs3_eq]; exact ⟨rfl, rfl⟩
        have hs3_now : s3.now = s.now := by rw [hs3_eq]
        obtain ⟨s_fin, place', asrc', hasrc', hfin_r, -, -, -, hpl_same, -, hsfin_eq, hsfin_cval, -, hsfin_ow, -, hsfin_due, -, hsfin_gt⟩ :=
          finish_apply6_rank s3 v place
            (by rw [hs3_own.2]; exact inv.own_len_le)
            (by rw [hs3_own.1, hs3_own.2]; exact fun i hi o ho => (inv.own_nonzero i hi o ho).1)
            (by rw [hs3_eq]; exact inv.owed_start_lt) (by rw [hs3_eq]; exact inv.owed_len_le)
            hv_lt8 (fun h => absurd rfl h)
        rw [hs3_now, hfin_eq, ok.injEq] at hfin_r; subst hfin_r
        have hasrc_eq : asrc' = asrc := by
          have h1 : nd.Nd.assigned_source Mem s3.nd = nd.Nd.assigned_source Mem s.nd := by
            unfold nd.Nd.assigned_source nd.Nd.owned; rw [hs3_own.1, hs3_own.2]
          rw [h1, hasrc, ok.injEq] at hasrc'; exact hasrc'.symm
        have hpl'_eq : place' = place := hpl_same (Or.inr (hasrc_eq ▸ has0))
        have hcache_s' : s'.nd.cache.val = s.nd.cache.val.set v.val place := by
          rw [hsfin_cval, hpl'_eq]; congr 1; rw [hs3_eq]
        have hs'_ow : s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
          have h1 := hsfin_ow rfl
          rw [hs3_eq] at h1; exact h1
        have hw_place : cacheSlotWeight place = 16 := by
          unfold cacheSlotWeight; simp [place, beq_false_of_ne haddr_nz]
        have hsum_c := list_sum_map_set cacheSlotWeight s.nd.cache.val v.val place (by omega)
        rw [hnbv_el, hw_place] at hsum_c
        have hno_addr_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb ha
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by omega
          exact absurd ha (hpl_ne haddr_nz j (by rw [hpl_eq8]; exact hj8) _ (List.getElem?_eq_getElem hj))
        have hmid_owed :
            ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight (s.nd.cache.val.set v.val place))).sum + 40 ≤
            ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight s.nd.cache.val)).sum := by
          apply sum_owedMidWeight_le_of_step
          · intro x hx
            cases x with
            | Arp _ => simp [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache]
            | Nd out =>
              by_cases hda : out.destination = address
              · have h_no0 : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination) = false := by
                  rw [List.any_eq_false]; intro nb hnb
                  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                  intro _ heq; exact hno_addr_s nb hnb (heq.trans hda)
                have h_no0_g : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
                  rw [List.any_eq_false]; intro nb hnb
                  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                  intro h1 _; exact hno_addr_s nb hnb (h1.2.trans hda)
                have h_yes1 : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination) = true := by
                  rw [List.any_eq_true]
                  refine ⟨place, ?_, by simp [place, haddr_nz, hda]⟩
                  have hm := List.getElem_mem (l := s.nd.cache.val.set v.val place) (n := v.val) (by rw [List.length_set]; omega)
                  rwa [List.getElem_set_self] at hm
                have h_no1_g : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
                  rw [List.any_eq_false]; intro nb hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjv : j = v.val
                  · subst hjv; rw [List.getElem_set_self]; simp [place, isResolvedReach]
                  · rw [List.getElem_set_ne (Ne.symm hjv)]
                    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                    intro h1 _
                    exact hno_addr_s _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) (h1.2.trans hda)
                cases htl : out.target_link with
                | Resolve =>
                  simp [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, htl, h_no0, h_yes1]
                | Known =>
                  rw [hda] at h_no0 h_no0_g h_yes1 h_no1_g
                  simp only [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, htl, hda,
                    h_no0, h_no0_g, h_yes1, h_no1_g,
                    beq_false_of_ne hne_all, bne_iff_ne.mpr hne_all,
                    Bool.false_or, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  omega
              · by_cases hall : out.destination = nd.ALL_NODES
                · have h_all_mc : nd.ALL_NODES.val / 2 ^ 120 = 0xff :=
                    (isMulticast_ip6Of_iff nd.ALL_NODES).mp (by rw [ip6Of_allNodes]; decide)
                  have h_no_all0 : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination) = false := by
                    rw [List.any_eq_false]; intro nb hnb
                    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                    intro hnz heq; have hnm := inv.cache_nonmcast nb hnb hnz
                    rw [heq, hall] at hnm; exact hnm h_all_mc
                  have h_no_all1 : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination) = false := by
                    rw [List.any_eq_false]; intro nb hnb
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                    by_cases hjv : j = v.val
                    · subst hjv; rw [List.getElem_set_self]
                      simp [place, hall, beq_false_of_ne hne_all]
                    · rw [List.getElem_set_ne (Ne.symm hjv)]
                      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                      intro hnz heq; have hnm := inv.cache_nonmcast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hnz
                      rw [heq, hall] at hnm; exact hnm h_all_mc
                  rw [hall] at h_no_all0 h_no_all1
                  cases htl : out.target_link <;>
                    simp [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, htl, hall, h_no_all0, h_no_all1]
                · by_cases hdv : out.destination = nb_v.address ∧ nb_v.address ≠ 0#u128
                  · obtain ⟨hdv_eq, hnbv_nz⟩ := hdv
                    have hnbv_res : nb_v.entry.reach ≠ .Incomplete := by
                      rcases hnbv_kind with hz | ⟨hrc | hrc, -⟩
                      · exact absurd hz hnbv_nz
                      · rw [hrc]; intro h; cases h
                      · rw [hrc]; intro h; cases h
                    have hout_kn : out.target_link = .Known :=
                      resolved_not_resolve_of_stateInv inv hx (List.mem_of_getElem? hnbv_get) hnbv_nz hdv_eq.symm hnbv_res
                    have h_g0 : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = true := by
                      rw [List.any_eq_true]
                      exact ⟨nb_v, List.mem_of_getElem? hnbv_get, by simp [bne_iff_ne.mpr hnbv_nz, hdv_eq, (isResolvedReach_iff _).mpr hnbv_res]⟩
                    have h_n1 : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination) = false := by
                      rw [List.any_eq_false]; intro nb hnb
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                      have hj8 : j < 8 := by rw [List.length_set] at hj; omega
                      by_cases hjv : j = v.val
                      · subst hjv; rw [List.getElem_set_self]
                        simp [place, beq_false_of_ne (Ne.symm hda)]
                      · rw [List.getElem_set_ne (Ne.symm hjv)]
                        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                        intro hnz heq
                        have hne := inv.cache_nodup j v.val hj8 hv_lt8 hjv _ _
                          (List.getElem?_eq_getElem (by omega)) hnbv_get hnz hnbv_nz
                        exact hne (heq.trans hdv_eq)
                    have h_g1 : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
                      rw [List.any_eq_false]; intro nb hnb
                      have h := (List.any_eq_false.mp h_n1) nb hnb
                      cases h1 : (nb.address != 0#u128 && nb.address == out.destination) <;> simp [h1] at h ⊢
                    simp only [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, hout_kn,
                      beq_false_of_ne hall, bne_iff_ne.mpr hall, h_g0, h_n1, h_g1,
                      Bool.false_or, Bool.true_and, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                    omega
                  · have h_eq_any : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination) =
                        (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination) := by
                      apply Bool.eq_iff_iff.mpr
                      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
                      constructor
                      · rintro ⟨nb, hnb, hnbz, hnba⟩
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                        by_cases hjv : j = v.val
                        · subst hjv; rw [List.getElem_set_self] at hnba; exact absurd hnba.symm hda
                        · rw [List.getElem_set_ne (Ne.symm hjv)] at hnbz hnba
                          exact ⟨s.nd.cache.val[j]'(by rw [List.length_set] at hj; exact hj), List.getElem_mem _, hnbz, hnba⟩
                      · rintro ⟨nb, hnb, hnbz, hnba⟩
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                        by_cases hjv : j = v.val
                        · subst hjv; rw [hnbv_el] at hnbz hnba; exact absurd ⟨hnba.symm, hnbz⟩ hdv
                        · refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba⟩
                          have hm := List.getElem_mem (l := s.nd.cache.val.set v.val place) (n := j) (by rw [List.length_set]; exact hj)
                          rwa [List.getElem_set_ne (Ne.symm hjv)] at hm
                    have h_eq_good : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) =
                        (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) := by
                      apply Bool.eq_iff_iff.mpr
                      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
                      constructor
                      · rintro ⟨nb, hnb, ⟨hnbz, hnba⟩, hrc⟩
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                        by_cases hjv : j = v.val
                        · subst hjv; rw [List.getElem_set_self] at hnba; exact absurd hnba.symm hda
                        · rw [List.getElem_set_ne (Ne.symm hjv)] at hnbz hnba hrc
                          exact ⟨s.nd.cache.val[j]'(by rw [List.length_set] at hj; exact hj), List.getElem_mem _, ⟨hnbz, hnba⟩, hrc⟩
                      · rintro ⟨nb, hnb, ⟨hnbz, hnba⟩, hrc⟩
                        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                        by_cases hjv : j = v.val
                        · subst hjv; rw [hnbv_el] at hnbz hnba; exact absurd ⟨hnba.symm, hnbz⟩ hdv
                        · refine ⟨s.nd.cache.val[j]'hj, ?_, ⟨hnbz, hnba⟩, hrc⟩
                          have hm := List.getElem_mem (l := s.nd.cache.val.set v.val place) (n := j) (by rw [List.length_set]; exact hj)
                          rwa [List.getElem_set_ne (Ne.symm hjv)] at hm
                    cases htl : out.target_link <;>
                      simp [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, htl, h_eq_any, h_eq_good]
          · obtain ⟨out, hout_mem, hout_dst⟩ := hmem_out
            refine ⟨Owed.Nd out, hout_mem, ?_⟩
            have h_no0 : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination) = false := by
              rw [List.any_eq_false]; intro nb hnb
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
              intro _ heq; exact hno_addr_s nb hnb (heq.trans hout_dst)
            have h_no0_g : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
              rw [List.any_eq_false]; intro nb hnb
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
              intro h1 _; exact hno_addr_s nb hnb (h1.2.trans hout_dst)
            have h_yes1 : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination) = true := by
              rw [List.any_eq_true]
              refine ⟨place, ?_, by simp [place, haddr_nz, hout_dst]⟩
              have hm := List.getElem_mem (l := s.nd.cache.val.set v.val place) (n := v.val) (by rw [List.length_set]; omega)
              rwa [List.getElem_set_self] at hm
            have h_no1_g : ((s.nd.cache.val.set v.val place).any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
              rw [List.any_eq_false]; intro nb hnb
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              by_cases hjv : j = v.val
              · subst hjv; rw [List.getElem_set_self]; simp [place, isResolvedReach]
              · rw [List.getElem_set_ne (Ne.symm hjv)]
                simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and]
                intro h1 _
                exact hno_addr_s _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) (h1.2.trans hout_dst)
            cases htl : out.target_link with
            | Resolve =>
              simp [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, htl, h_no0, h_yes1]
            | Known =>
              rw [hout_dst] at h_no0 h_no0_g h_yes1 h_no1_g
              simp only [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, htl, hout_dst,
                h_no0, h_no0_g, h_yes1, h_no1_g,
                beq_false_of_ne hne_all, bne_iff_ne.mpr hne_all,
                Bool.false_or, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              omega
        have hmid_drop : midRank s' + 24 ≤ midRank s := by
          have hs'_mid : midRank s' =
              (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
              10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
              ((s.nd.cache.val.set v.val place).map cacheSlotWeight).sum +
              ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight (s.nd.cache.val.set v.val place))).sum := by
            unfold midRank goodKnownCount badKnownNoCacheCount
            rw [unresolvedNoCacheCount_eq_countP, sum_owedMidWeight_eq, hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2, hcache_s']
            have h1 : s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.routers = s.nd.routers ∧
                s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
              rw [hsfin_eq, hs3_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
            rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; omega
          have hs_mid : midRank s =
              (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
              10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
              10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
              (s.nd.cache.val.map cacheSlotWeight).sum +
              ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).map (owedMidWeight s.nd.cache.val)).sum := by
            unfold midRank goodKnownCount badKnownNoCacheCount
            rw [unresolvedNoCacheCount_eq_countP, sum_owedMidWeight_eq]; omega
          rw [hs'_mid, hs_mid]; omega
        have hs'_asrc : nd.Nd.assigned_source Mem s'.nd = ok asrc := by
          have hown_s' : s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
            rw [hsfin_eq, hs3_eq]; exact ⟨rfl, rfl⟩
          unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
          rw [hown_s'.1, hown_s'.2]; exact hasrc
        have hcache_mem' : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
            nb ∈ s.nd.cache.val ∨
            (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
              ∃ asrc0, nd.Nd.assigned_source Mem s'.nd = ok asrc0 ∧ asrc0 ≠ 0#u128) := by
          intro nb hnb _
          rw [hcache_s'] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          by_cases hjv : j = v.val
          · subst hjv; rw [List.getElem_set_self]
            exact Or.inr ⟨rfl, rfl, rfl, asrc, hs'_asrc, has0⟩
          · rw [List.getElem_set_ne (Ne.symm hjv)]
            exact Or.inl (List.getElem_mem (by rw [List.length_set] at hj; exact hj))
        have hns_mono : ∀ l, whenReady (whenMax s.nd.ns_unheld l) s.nd.retrans_ms.val ≤
            whenReady (whenMax s'.nd.ns_unheld l) s'.nd.retrans_ms.val := by
          intro l
          have hret_s' : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hsfin_eq, hs3_eq]
          have hunh_s' : s'.nd.ns_unheld = s3.nd.ns_unheld := by rw [hsfin_eq]
          rw [hret_s', hunh_s']
          dsimp only [s3]
          by_cases hnzv : (nb_v.address != 0#u128) = true
          · simp only [hnzv, ↓reduceIte]
            exact whenReady_mono_whenMax s.nd.ns_unheld (whenMax s.nd.ns_unheld nb_v.last_ns) l
              s.nd.retrans_ms.val (whenMax_ge_left s.nd.ns_unheld nb_v.last_ns)
          · simp only [hnzv, Bool.false_eq_true, ↓reduceIte]; exact le_refl _
        right
        refine ⟨hmid_drop, by rw [hsfin_eq, hs3_eq], hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2,
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq], by rw [hsfin_eq, hs3_eq],
          by rw [hsfin_eq, hs3_eq], by have h := hsfin_due; rw [hs3_eq] at h; exact h,
          hcache_mem', hns_mono⟩

/-- Pass 1 rank postcondition for `discovery.Link.prune_owed_loop0`. -/
private theorem prune_owed_loop0_midRank_post {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
      (k : Usize), k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' q',
        discovery.Link.prune_owed_loop0 Mem s s.now 8#usize k = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        (s' = s ∨ midRank s' + 24 ≤ midRank s) ∧
        s'.now = s.now ∧
        s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
        s'.owed_up_len = s.owed_up_len ∧
        s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
        s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
        s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
        s'.nd.routers = s.nd.routers ∧
        s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
        s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧ s'.nd.last_rs = s.nd.last_rs ∧
        s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
        s'.due.val ≤ s.due.val ∧
        (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
          nb ∈ s.nd.cache.val ∨
          (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
            ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ l, whenReady (whenMax s.nd.ns_unheld l) s.nd.retrans_ms.val ≤
          whenReady (whenMax s'.nd.ns_unheld l) s'.nd.retrans_ms.val) ∧
        StateInv c s' q' := by
  intro m; induction m with
  | zero =>
    intro s q inv k hk hm
    have hge : ¬ (k < s.owed_len) := fun h => by have : k.val < s.owed_len.val := h; omega
    refine ⟨s, q, ?_, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, inv⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_right hge]
  | succ m ih =>
    intro s q inv k hk hm
    have hk_lt : k.val < s.owed_len.val := by omega
    have hlt : k < s.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize inv.owed_start_lt hk8 (by decide)
    have hidx_val : idx.val = (s.owed_start.val + k.val) % 8 := by simpa using hidxv
    have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
    have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + k.val) % 8) NOTHING_OWED := by
      simp only [Array.val_to_slice] at hitemv
      rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
    have hitem_mem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      exact hget ▸ List.getElem_mem (by omega)
    have hstep1 : ∃ s1 q1,
        (match item with
         | Owed.Arp _ => ok s
         | Owed.Nd out => do
             let o ← nd.Nd.entry Mem s.nd out.destination
             if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
               discovery.Link.resolve6_now Mem s s.now out.destination
             else ok s) = ok s1 ∧
        (s1 = s ∨ midRank s1 + 24 ≤ midRank s) ∧
        s1.now = s.now ∧
        s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        s1.owed_up_len = s.owed_up_len ∧
        s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
        s1.unheld_since = s.unheld_since ∧ s1.keep_ms = s.keep_ms ∧ s1.arp_due = s.arp_due ∧
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.routers = s.nd.routers ∧
        s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
        s1.nd.enabled_at = s.nd.enabled_at ∧ s1.nd.rs_delay = s.nd.rs_delay ∧ s1.nd.last_rs = s.nd.last_rs ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.due.val ≤ s.due.val ∧
        (∀ nb ∈ s1.nd.cache.val, nb.address ≠ 0#u128 →
          nb ∈ s.nd.cache.val ∨
          (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
            ∃ asrc, nd.Nd.assigned_source Mem s1.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ l, whenReady (whenMax s.nd.ns_unheld l) s.nd.retrans_ms.val ≤
          whenReady (whenMax s1.nd.ns_unheld l) s1.nd.retrans_ms.val) ∧
        StateInv c s1 q1 := by
      cases hitem_c : item with
      | Arp a =>
        exact ⟨s, q, rfl, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, inv⟩
      | Nd out =>
        obtain ⟨oen, hoen_exec, hoen_eq⟩ := entry_eq_cache inv out.destination
        by_cases hcond : out.destination ≠ nd.ALL_NODES ∧ oen.isNone = true
        · obtain ⟨hne_all, his_none⟩ := hcond
          have hcond_t : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true := by
            rw [bne_iff_ne.mpr hne_all]; simpa [core.option.Option.is_none] using his_none
          have hq_none : q.nd.cache (ip6Of out.destination) = none := by
            cases oen with
            | none => exact hoen_eq.symm
            | some _ => simp at his_none
          obtain ⟨s1, -, q1, hr6, -, -, -, -, -, -, -, -, hinv1⟩ := resolve6_now_spec inv out.destination
          have hmr := resolve6_now_miss_midRank_post inv out.destination hne_all hq_none ⟨out, hitem_c ▸ hitem_mem, rfl⟩ hr6
          rcases hmr with hs1_s | ⟨hdrop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hdue1, hcm1, hnsm1⟩
          · rw [hs1_s] at hr6 hinv1
            refine ⟨s, q1, ?_, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, hinv1⟩
            simp only [hoen_exec, Std.bind_ok, hcond_t, ↓reduceIte]; exact hr6
          · refine ⟨s1, q1, ?_, Or.inr hdrop, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
              hdue1, hcm1, hnsm1, hinv1⟩
            simp only [hoen_exec, Std.bind_ok, hcond_t, ↓reduceIte]; exact hr6
        · have hcond_f : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = false := by
            by_cases h1 : out.destination = nd.ALL_NODES
            · simp [h1]
            · have h2 : oen.isNone = false := by
                cases h : oen.isNone
                · rfl
                · exact absurd ⟨h1, h⟩ hcond
              simp [core.option.Option.is_none, h2]
          refine ⟨s, q, ?_, Or.inl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            le_refl _, fun _ h _ => Or.inl h, fun _ => le_refl _, inv⟩
          simp only [hoen_exec, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s1, q1, hs1_exec, hmr1, hnow1, how1, host1, holen1, hup1, ha1, hnb1, huh1, hkm1, had1,
      hown1, hownl1, hrtr1, hsa1, hsols1, hea1, hrsd1, hlrs1, hret1, hrch1, hdue1, hcm1, hnsm1, hinv1⟩ := hstep1
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
    have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
    obtain ⟨s', q', hloop, hmr2, hnow2, how2, host2, holen2, hup2, ha2, hnb2, huh2, hkm2, had2,
      hown2, hownl2, hrtr2, hsa2, hsols2, hea2, hrsd2, hlrs2, hret2, hrch2, hdue2, hcm2, hnsm2, hinv'⟩ :=
      ih hinv1 k1 (by rw [holen1]; omega) (by rw [holen1]; omega)
    have hmr_all : s' = s ∨ midRank s' + 24 ≤ midRank s := by
      rcases hmr1 with rfl | h1
      · exact hmr2
      · rcases hmr2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (by omega)
    have hcm_all : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
        nb ∈ s.nd.cache.val ∨
        (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
          ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128) := by
      intro nb hnb hnbz
      rcases hcm2 nb hnb hnbz with h1 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
      · rcases hcm1 nb h1 hnbz with h0 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
        · exact Or.inl h0
        · right; refine ⟨hrc, hsn, hwn, asrc, ?_, hne⟩
          unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
          rw [hown2, hownl2]; exact hasrc
      · exact Or.inr ⟨hrc, hsn.trans hnow1, hwn, asrc, hasrc, hne⟩
    have hnsm_all : ∀ l, whenReady (whenMax s.nd.ns_unheld l) s.nd.retrans_ms.val ≤
        whenReady (whenMax s'.nd.ns_unheld l) s'.nd.retrans_ms.val :=
      fun l => Nat.le_trans (hnsm1 l) (hnsm2 l)
    refine ⟨s', q', ?_, hmr_all, hnow2.trans hnow1, how2.trans how1, host2.trans host1, holen2.trans holen1,
      hup2.trans hup1, ha2.trans ha1, hnb2.trans hnb1, huh2.trans huh1, hkm2.trans hkm1, had2.trans had1,
      hown2.trans hown1, hownl2.trans hownl1, hrtr2.trans hrtr1, hsa2.trans hsa1, hsols2.trans hsols1,
      hea2.trans hea1, hrsd2.trans hrsd1, hlrs2.trans hlrs1, hret2.trans hret1, hrch2.trans hrch1,
      Nat.le_trans hdue2 hdue1, hcm_all, hnsm_all, hinv'⟩
    rw [discovery.Link.prune_owed_loop0, ite_eq_left hlt]
    simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem]
    have hstep_b : (do
        let self1 ←
          match item with
          | Owed.Arp _ => ok s
          | Owed.Nd out => do
              let o ← nd.Nd.entry Mem s.nd out.destination
              if (out.destination != nd.ALL_NODES && core.option.Option.is_none o) = true then
                discovery.Link.resolve6_now Mem s s.now out.destination
              else ok s
        let k1_ ← k + 1#usize
        discovery.Link.prune_owed_loop0 Mem self1 s.now 8#usize k1_) =
        discovery.Link.prune_owed_loop0 Mem s1 s.now 8#usize k1 := by
      rw [hs1_exec, Std.bind_ok, hk1, Std.bind_ok]
    exact hstep_b.trans (by rw [← hnow1]; exact hloop)

/-- Pass 2 rank postcondition for `discovery.Link.prune_owed_loop1` (pure in `s.nd`!). -/
private theorem prune_owed_loop1_midRank_post :
    ∀ (m : Nat) (s : ArrayLink) (j : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      j.val ≤ s.owed_len.val → 2 * s.owed_len.val - j.val ≤ m →
      (∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
        out.target_link = .Resolve →
        ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.address = out.destination → n.entry.reach = .Incomplete) →
      (∀ i1 i2, i1 < 8 → i2 < 8 → i1 ≠ i2 → ∀ n1 n2,
        s.nd.cache.val[i1]? = some n1 → s.nd.cache.val[i2]? = some n2 →
        n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address) →
      ∃ s',
        discovery.Link.prune_owed_loop1 Mem s 8#usize j = ok
          (s'.medium, s'.address, s'.addresses, s'.addresses_len,
           s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
           s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
           s'.now, s'.due, s'.unheld_since, s'.arp_due) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        midRank s' ≤ midRank s := by
  intro m; induction m with
  | zero =>
    intro s j hst hlen hj hm _ _
    have hge : ¬ (j < s.owed_len) := fun h => by have : j.val < s.owed_len.val := h; omega
    refine ⟨s, ?_, rfl, le_refl _⟩
    rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]
  | succ m ih =>
    intro s j hst hlen hj hm hnores hnodup
    by_cases hlt : j < s.owed_len
    · have hj_lt : j.val < s.owed_len.val := hlt
      have hj8 : j.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start j 8#usize hst hj8 (by decide)
      have hidx_val : idx.val = (s.owed_start.val + j.val) % 8 := by simpa using hidxv
      have hidx8 : idx.val < 8 := by rw [hidx_val]; omega
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      have hitem_eq : item = s.owed.val.getD ((s.owed_start.val + j.val) % 8) NOTHING_OWED := by
        simp only [Array.val_to_slice] at hitemv
        rw [hitemv, ← hidx_val, LinkStationSend.getD_eq _ _ _ (by rw [howed8]; exact hidx8)]
      have hlen_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
      have hget_r : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[j.val]'(by omega) = item := by
        simp only [ringElems, List.getElem_map, List.getElem_range]; exact hitem_eq.symm
      have hitem_mem : item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
        hget_r ▸ List.getElem_mem (by omega)
      cases hitem_c : item with
      | Arp a =>
        obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
        have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
        obtain ⟨s', hloop, hs'_eq, hmid'⟩ := ih s j1 hst hlen (by omega) (by omega) hnores hnodup
        refine ⟨s', ?_, hs'_eq, hmid'⟩
        rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
        simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, hj1]
        exact hloop
      | Nd out =>
        by_cases hall : out.destination = nd.ALL_NODES
        · obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          obtain ⟨s', hloop, hs'_eq, hmid'⟩ := ih s j1 hst hlen (by omega) (by omega) hnores hnodup
          refine ⟨s', ?_, hs'_eq, hmid'⟩
          rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
          simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, ite_eq_left hall, hj1]
          exact hloop
        · -- Evaluate `nd.Nd.resolved Mem s.nd out.destination` purely using `place_spec`
          have hres_eval : ∃ ores : Option (Std.Array U8 6#usize),
              nd.Nd.resolved Mem s.nd out.destination = ok ores ∧
              (∀ link, ores = some link → ∃ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 ∧ nb.address = out.destination ∧ nb.entry.reach ≠ .Incomplete) ∧
              (ores = none → ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.address = out.destination → nb.entry.reach = .Incomplete) := by
            unfold nd.Nd.resolved nd.Nd.entry
            obtain ⟨pl, hpl, hpl_le, hpl_z, hpl_lt, hpl_ne⟩ := place_spec s.nd out.destination
            have hclen : s.nd.cache.to_slice.len = 8#usize := by
              apply UScalar.eq_of_val_eq
              simp [Slice.len, Slice.length, Array.val_to_slice, cache_len_8]
            simp only [hpl, Std.bind_ok, mem_cache_ref, array_as_ref_eq, hclen]
            by_cases hpl8 : pl < 8#usize
            · have hpl8_n : pl.val < 8 := hpl8
              have hne8 : pl ≠ 8#usize := fun h => by rw [h] at hpl8_n; exact absurd hpl8_n (by decide)
              obtain ⟨hnz_d, nb, hnb_get, hnb_addr⟩ := hpl_lt hpl8_n
              have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
              obtain ⟨nb0, hnb0, hnb0v⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8_n))
              have hnb0_eq : nb0 = nb := by
                have h := List.getElem?_eq_getElem (by omega : pl.val < s.nd.cache.val.length)
                rw [hnb_get] at h; simp only [Array.val_to_slice] at hnb0v; rw [hnb0v]; exact Option.some.inj h.symm
              simp only [ite_eq_right hne8, hnb0_eq ▸ hnb0, Std.bind_ok]
              cases hrc : nb.entry.reach with
              | Incomplete =>
                refine ⟨none, ?_, (fun _ h => by cases h), fun _ nb' hnb' hnb'z hnb'a => ?_⟩
                · simp [hrc, Std.bind_ok]
                · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb'
                  have hi8 : i < 8 := by omega
                  by_cases hip : i = pl.val
                  · subst hip
                    have heq := List.getElem?_eq_getElem (by omega : pl.val < s.nd.cache.val.length)
                    rw [hnb_get, Option.some.injEq] at heq; rw [← heq, hrc]
                  · exfalso
                    have hne := hnodup i pl.val hi8 hpl8_n hip _ _ (List.getElem?_eq_getElem hi) hnb_get hnb'z (hnb_addr ▸ hnz_d)
                    exact hne (hnb'a.trans hnb_addr.symm)
              | Reachable | Stale | Delay | Probe =>
                refine ⟨some nb.entry.link, ?_, (fun _ _ => ⟨nb, List.mem_of_getElem? hnb_get, hnb_addr ▸ hnz_d, hnb_addr, by rw [hrc]; intro h; cases h⟩), (fun h => by cases h)⟩
                simp [hrc, Std.bind_ok]
            · have heq8 : pl = 8#usize := by
                have h8v : (8#usize).val = 8 := rfl
                exact UScalar.eq_of_val_eq (by rw [h8v]; have : ¬ (pl.val < 8) := hpl8; omega)
              simp only [ite_eq_left heq8, Std.bind_ok]
              refine ⟨none, rfl, (fun _ h => by cases h), fun _ nb' hnb' hnb'z hnb'a => ?_⟩
              exfalso
              have hnz_d : out.destination ≠ 0#u128 := hnb'a ▸ hnb'z
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb'
              have hi8 : i < 8 := by rw [cache_len_8] at hi; exact hi
              have hpl8_eq : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; omega
              exact hpl_ne hnz_d i (by omega) _ (List.getElem?_eq_getElem hi) hnb'a
          obtain ⟨ores, hores_exec, hores_some, hores_none⟩ := hres_eval
          cases hores_c : ores with
          | some link =>
            rw [hores_c] at hores_exec
            obtain ⟨nb_c, hnb_c_mem, hnb_c_nz, hnb_c_addr, hnb_c_rc⟩ := hores_some link hores_c
            have hout_kn : out.target_link = .Known := by
              cases htl : out.target_link with
              | Known => rfl
              | Resolve =>
                exact absurd (hnores out (hitem_c ▸ hitem_mem) htl nb_c hnb_c_mem hnb_c_nz hnb_c_addr) hnb_c_rc
            let out_k : ndwire.NdOut := { out with «to» := link, target_link := .Known }
            obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx (Owed.Nd out_k) (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
            let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
            have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out_k) := by
              have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out_k) := by rw [hsl2v, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
            let s1 : ArrayLink := { s with owed := ow_arr }
            have hring1 : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_k) := by
              rw [how_val, hidx_val]
              exact ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 j.val (Owed.Nd out_k) howed8 hst hlen hj_lt
            have hmid1 : midRank s1 = midRank s := by
              have hsum := list_sum_map_set (owedMidWeight s.nd.cache.val) (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) j.val (Owed.Nd out_k) (by omega)
              rw [hget_r, hitem_c] at hsum
              have hw_eq : owedMidWeight s.nd.cache.val (Owed.Nd out_k) = owedMidWeight s.nd.cache.val (Owed.Nd out) := by
                simp [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, out_k, hout_kn]
              rw [hw_eq] at hsum
              unfold midRank goodKnownCount badKnownNoCacheCount
              rw [unresolvedNoCacheCount_eq_countP, unresolvedNoCacheCount_eq_countP]
              dsimp only [s1]
              rw [hring1]
              have h1 := sum_owedMidWeight_eq s.nd.cache.val ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_k))
              have h2 := sum_owedMidWeight_eq s.nd.cache.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
              omega
            have hnores1 : ∀ out', Owed.Nd out' ∈ ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 →
                out'.target_link = .Resolve →
                ∀ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 → n.address = out'.destination → n.entry.reach = .Incomplete := by
              intro out' hout' htl'
              change Owed.Nd out' ∈ ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 at hout'
              rw [hring1] at hout'
              obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hout'
              by_cases hij : i = j.val
              · subst hij; rw [List.getElem_set_self] at heq; cases heq; simp [out_k] at htl'
              · rw [List.getElem_set_ne (Ne.symm hij)] at heq
                exact hnores out' (heq ▸ List.getElem_mem (by rw [List.length_set] at hi; exact hi)) htl'
            obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
            have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
            obtain ⟨s', hloop, hs'_eq, hmid'⟩ :=
              ih s1 j1 hst hlen (by change j1.val ≤ s.owed_len.val; omega) (by change 2 * s.owed_len.val - j1.val ≤ m; omega) hnores1 hnodup
            refine ⟨s', ?_, by rw [hs'_eq], by omega⟩
            rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
            simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c, ite_eq_right hall,
              hores_exec, mem_owed_mut, array_as_mut_eq]
            change Std.bind (s.owed.to_slice.update idx (Owed.Nd out_k)) (fun s2_ =>
              Std.bind (j + 1#usize) (fun j1_ =>
                discovery.Link.prune_owed_loop1 Mem { s with owed := arrayMutBack s.owed s2_ } 8#usize j1_)) = _
            rw [hsl2, Std.bind_ok, hj1, Std.bind_ok]; exact hloop
          | none =>
            rw [hores_c] at hores_exec
            have hnone_c := hores_none hores_c
            cases htl_c : out.target_link with
            | Resolve =>
              obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
                (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
              have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
              obtain ⟨s', hloop, hs'_eq, hmid'⟩ := ih s j1 hst hlen (by omega) (by omega) hnores hnodup
              refine ⟨s', ?_, hs'_eq, hmid'⟩
              rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
              simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c,
                ite_eq_right hall, hores_exec, htl_c, ↓reduceIte, hj1]
              exact hloop
            | Known =>
              let out_r : ndwire.NdOut := { out with target_link := .Resolve }
              obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
                (Slice.update_spec s.owed.to_slice idx (Owed.Nd out_r) (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
              let ow_arr : Std.Array Owed 8#usize := arrayMutBack s.owed sl2
              have how_val : ow_arr.val = s.owed.val.set idx.val (Owed.Nd out_r) := by
                have hb : sl2.val = s.owed.val.set idx.val (Owed.Nd out_r) := by rw [hsl2v, slice_set_val, Array.val_to_slice]
                exact (arrayMutBack_val s.owed sl2 (by rw [hb, List.length_set, howed8]; rfl)).trans hb
              let s_mid : ArrayLink := { s with owed := ow_arr }
              have hring_mid : ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 =
                  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_r) := by
                rw [how_val, hidx_val]
                exact ringElems_set_at s.owed.val s.owed_start.val s.owed_len.val 8 j.val (Owed.Nd out_r) howed8 hst hlen hj_lt
              have h_no_good : (s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination && isResolvedReach n.entry.reach) = false := by
                rw [List.any_eq_false]; intro nb hnb
                simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, isResolvedReach_iff, not_and]
                intro h1 hne; exact hne (hnone_c nb hnb h1.1 h1.2)
              have hmid_eq : midRank s_mid = midRank s := by
                have hsum := list_sum_map_set (owedMidWeight s.nd.cache.val) (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) j.val (Owed.Nd out_r) (by omega)
                rw [hget_r, hitem_c] at hsum
                have hw_eq : owedMidWeight s.nd.cache.val (Owed.Nd out_r) = owedMidWeight s.nd.cache.val (Owed.Nd out) := by
                  simp only [owedMidWeight, isUnresNoCache, isGoodKnown, isBadKnownNoCache, out_r, htl_c,
                    beq_false_of_ne hall, bne_iff_ne.mpr hall, h_no_good, Bool.false_or, Bool.true_and,
                    Bool.false_eq_true, ↓reduceIte]
                  change (if (!(s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination)) = true then 40 else 0) + 0 + 0 =
                    0 + 0 + (if (!(s.nd.cache.val.any fun n => n.address != 0#u128 && n.address == out.destination)) = true then 40 else 0)
                  omega
                rw [hw_eq] at hsum
                unfold midRank goodKnownCount badKnownNoCacheCount
                rw [unresolvedNoCacheCount_eq_countP, unresolvedNoCacheCount_eq_countP]
                dsimp only [s_mid]
                rw [hring_mid]
                have h1 := sum_owedMidWeight_eq s.nd.cache.val ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).set j.val (Owed.Nd out_r))
                have h2 := sum_owedMidWeight_eq s.nd.cache.val (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
                omega
              have hnores_mid : ∀ out', Owed.Nd out' ∈ ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8 →
                  out'.target_link = .Resolve →
                  ∀ n ∈ s_mid.nd.cache.val, n.address ≠ 0#u128 → n.address = out'.destination → n.entry.reach = .Incomplete := by
                intro out' hout' htl'
                change Owed.Nd out' ∈ ringElems ow_arr.val s.owed_start.val s.owed_len.val 8 at hout'
                rw [hring_mid] at hout'
                obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hout'
                by_cases hij : i = j.val
                · subst hij; rw [List.getElem_set_self] at heq; cases heq; exact hnone_c
                · rw [List.getElem_set_ne (Ne.symm hij)] at heq
                  exact hnores out' (heq ▸ List.getElem_mem (by rw [List.length_set] at hi; exact hi)) htl'
              obtain ⟨cnt, hcnt_exec, hcnt_val⟩ := unresolved_owed_count_spec s_mid hst hlen
              by_cases hge8 : cnt ≥ 8#usize
              · have hpos : 0 < unresolvedCount (ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8) := by
                  have : cnt.val ≥ 8 := hge8; rw [← hcnt_val]; omega
                obtain ⟨s2, off, out_d, hdrop_exec, hs2_eq, hs2_st, hs2_len, -, -, hsplit2, hring2, -⟩ :=
                  drop_oldest_unresolved_pure s_mid hst hlen hpos
                have hmid2 : midRank s2 ≤ midRank s_mid := by
                  have hs2_nd : s2.nd = s.nd := by rw [hs2_eq]
                  unfold midRank goodKnownCount badKnownNoCacheCount
                  rw [unresolvedNoCacheCount_eq_countP, unresolvedNoCacheCount_eq_countP, hs2_nd]
                  have hc1 : (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8).countP (isUnresNoCache s.nd.cache.val) ≤
                      (ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8).countP (isUnresNoCache s.nd.cache.val) := by
                    rw [hring2, List.countP_append]
                    conv_rhs => rw [hsplit2, List.countP_append, List.countP_cons]
                    omega
                  have hc2 : (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8).countP (isGoodKnown s.nd.cache.val) ≤
                      (ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8).countP (isGoodKnown s.nd.cache.val) := by
                    rw [hring2, List.countP_append]
                    conv_rhs => rw [hsplit2, List.countP_append, List.countP_cons]
                    omega
                  have hc3 : (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8).countP (isBadKnownNoCache s.nd.cache.val) ≤
                      (ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8).countP (isBadKnownNoCache s.nd.cache.val) := by
                    rw [hring2, List.countP_append]
                    conv_rhs => rw [hsplit2, List.countP_append, List.countP_cons]
                    omega
                  dsimp only [s_mid] at hc1 hc2 hc3 ⊢
                  omega
                have hnores2 : ∀ out', Owed.Nd out' ∈ ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 →
                    out'.target_link = .Resolve →
                    ∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 → n.address = out'.destination → n.entry.reach = .Incomplete := by
                  intro out' hout' htl'
                  have hnd2 : s2.nd = s_mid.nd := by rw [hs2_eq]
                  rw [hnd2]
                  rw [hring2] at hout'
                  have hm' : Owed.Nd out' ∈ ringElems s_mid.owed.val s_mid.owed_start.val s_mid.owed_len.val 8 := by
                    rw [hsplit2]
                    rcases List.mem_append.mp hout' with h1 | h2
                    · exact List.mem_append_left _ h1
                    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
                  exact hnores_mid out' hm' htl'
                have hs2_len' : s2.owed_len.val = s.owed_len.val - 1 := hs2_len
                obtain ⟨s', hloop, hs'_eq, hmid'⟩ :=
                  ih s2 j hs2_st (by omega) (by omega)
                    (by omega) hnores2 (by rw [hs2_eq]; exact hnodup)
                refine ⟨s', ?_, by rw [hs'_eq, hs2_eq], by omega⟩
                rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
                simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c,
                  ite_eq_right hall, hores_exec, htl_c, ↓reduceIte, mem_owed_mut, array_as_mut_eq]
                change Std.bind (s.owed.to_slice.update idx (Owed.Nd out_r)) (fun s2_ =>
                  let s_m := { s with owed := arrayMutBack s.owed s2_ }
                  do let c_ ← discovery.Link.unresolved_owed_count Mem s_m
                     if c_ >= 8#usize then do
                       let s_d ← discovery.Link.drop_oldest_unresolved Mem s_m
                       discovery.Link.prune_owed_loop1 Mem s_d 8#usize j
                     else do
                       let j1_ ← j + 1#usize
                       discovery.Link.prune_owed_loop1 Mem s_m 8#usize j1_) = _
                rw [hsl2, Std.bind_ok]
                change Std.bind (discovery.Link.unresolved_owed_count Mem s_mid) (fun c_ =>
                    if c_ >= 8#usize then
                      Std.bind (discovery.Link.drop_oldest_unresolved Mem s_mid) (fun s_d =>
                        discovery.Link.prune_owed_loop1 Mem s_d 8#usize j)
                    else
                      Std.bind (j + 1#usize) (fun j1_ =>
                        discovery.Link.prune_owed_loop1 Mem s_mid 8#usize j1_)) = _
                rw [hcnt_exec, Std.bind_ok, ite_eq_left hge8, hdrop_exec, Std.bind_ok]; exact hloop
              · obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec
                  (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
                have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
                obtain ⟨s', hloop, hs'_eq, hmid'⟩ :=
                  ih s_mid j1 hst hlen (by change j1.val ≤ s.owed_len.val; omega)
                    (by change 2 * s.owed_len.val - j1.val ≤ m; omega) hnores_mid hnodup
                refine ⟨s', ?_, by rw [hs'_eq], by omega⟩
                rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt]
                simp only [hidx, Std.bind_ok, mem_owed_ref, array_as_ref_eq, hitem, hitem_c,
                  ite_eq_right hall, hores_exec, htl_c, ↓reduceIte, mem_owed_mut, array_as_mut_eq]
                change Std.bind (s.owed.to_slice.update idx (Owed.Nd out_r)) (fun s2_ =>
                  let s_m := { s with owed := arrayMutBack s.owed s2_ }
                  Std.bind (discovery.Link.unresolved_owed_count Mem s_m) (fun c_ =>
                    if c_ >= 8#usize then
                      Std.bind (discovery.Link.drop_oldest_unresolved Mem s_m) (fun s_d =>
                        discovery.Link.prune_owed_loop1 Mem s_d 8#usize j)
                    else
                      Std.bind (j + 1#usize) (fun j1_ =>
                        discovery.Link.prune_owed_loop1 Mem s_m 8#usize j1_))) = _
                rw [hsl2, Std.bind_ok]
                change Std.bind (discovery.Link.unresolved_owed_count Mem s_mid) (fun c_ =>
                    if c_ >= 8#usize then
                      Std.bind (discovery.Link.drop_oldest_unresolved Mem s_mid) (fun s_d =>
                        discovery.Link.prune_owed_loop1 Mem s_d 8#usize j)
                    else
                      Std.bind (j + 1#usize) (fun j1_ =>
                        discovery.Link.prune_owed_loop1 Mem s_mid 8#usize j1_)) = _
                rw [hcnt_exec, Std.bind_ok, ite_eq_right hge8, hj1, Std.bind_ok]; exact hloop
    · have hge : ¬ (j < s.owed_len) := hlt
      refine ⟨s, ?_, rfl, le_refl _⟩
      rw [discovery.Link.prune_owed_loop1, ite_eq_right hge]

/-- Full rank, field-preservation, and quiescence postcondition for `discovery.Link.prune_owed`. -/
theorem prune_owed_rank_post {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    s'.now = s.now ∧
    s'.addresses_len = s.addresses_len ∧
    s'.neighbours = s.neighbours ∧
    s'.keep_ms = s.keep_ms ∧
    s'.unheld_since = s.unheld_since ∧
    s'.arp_due = s.arp_due ∧
    s.owed_up_len.val ≤ s'.owed_up_len.val ∧
    wakeRank s' ≤ wakeRank s ∧
    (SolicitAtInv s → SolicitAtInv s') ∧
    (wakeRank s' = wakeRank s →
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.cache = s.nd.cache ∧ s'.nd.routers = s.nd.routers ∧
      s'.nd.ns_unheld = s.nd.ns_unheld ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
      s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧
      s'.nd.last_rs = s.nd.last_rs ∧
      (s.now.val < s.due.val → s'.due = s.due)) ∧
    (s.now.val < s.due.val →
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.routers = s.nd.routers ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧ s'.nd.reachable_ms = s.nd.reachable_ms ∧
      s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
      s'.nd.enabled_at = s.nd.enabled_at ∧ s'.nd.rs_delay = s.nd.rs_delay ∧ s'.nd.last_rs = s.nd.last_rs ∧
      (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 →
        nb ∈ s.nd.cache.val ∨
        (nb.entry.reach = .Incomplete ∧ nb.since = s.now ∧ nb.want_ns = .Multicast ∧
          ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
      (∀ l, whenReady (whenMax s.nd.ns_unheld l) s.nd.retrans_ms.val ≤
        whenReady (whenMax s'.nd.ns_unheld l) s'.nd.retrans_ms.val)) ∧
    (s.due.val ≤ s.now.val →
      (∀ i < s'.nd.own_len.val, ∀ o, s'.nd.own.val[i]? = some o → o.state = .Tentative →
        o.dad.sent.val = 0 ∨ s'.now.val < o.last.val + s'.nd.retrans_ms.val) ∧
      (∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 →
        (n.entry.reach = .Reachable → s'.now.val < n.since.val + s'.nd.reachable_ms.val) ∧
        (n.entry.reach = .Delay → s'.now.val < n.since.val + 5000) ∧
        ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
          s'.now.val < n.since.val + s'.nd.retrans_ms.val) ∧
        (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s'.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
      (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 → s'.now.val < r.since.val + r.lifetime_ms.val) ∧
      (s'.nd.solicit_at ≠ core.num.U64.MAX → s'.nd.solicitations = 0#u8 →
        s'.nd.solicit_at.val ≤ s'.now.val → s'.now.val < s'.nd.enabled_at.val + 1001)) := by
  -- Stage 0: optional `timers`
  have hst0 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧
      s1.addresses_len = s.addresses_len ∧ s1.neighbours = s.neighbours ∧
      s1.keep_ms = s.keep_ms ∧ s1.unheld_since = s.unheld_since ∧ s1.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s1.owed_up_len.val ∧
      wakeRank s1 ≤ wakeRank s ∧
      (SolicitAtInv s → SolicitAtInv s1) ∧
      (s.now.val < s.due.val → s1 = s) ∧
      (wakeRank s1 = wakeRank s →
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.cache = s.nd.cache ∧ s1.nd.routers = s.nd.routers ∧
        s1.nd.ns_unheld = s.nd.ns_unheld ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.nd.solicit_at = s.nd.solicit_at ∧ s1.nd.solicitations = s.nd.solicitations ∧
        s1.nd.enabled_at = s.nd.enabled_at ∧ s1.nd.rs_delay = s.nd.rs_delay ∧
        s1.nd.last_rs = s.nd.last_rs) ∧
      (s.due.val ≤ s.now.val →
        (∀ i < s1.nd.own_len.val, ∀ o, s1.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s1.now.val < o.last.val + s1.nd.retrans_ms.val) ∧
        (∀ n ∈ s1.nd.cache.val, n.address ≠ 0#u128 →
          (n.entry.reach = .Reachable → s1.now.val < n.since.val + s1.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s1.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s1.now.val < n.since.val + s1.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s1.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s1.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s1.nd.solicit_at ≠ core.num.U64.MAX → s1.nd.solicitations = 0#u8 →
          s1.nd.solicit_at.val ≤ s1.now.val → s1.now.val < s1.nd.enabled_at.val + 1001)) ∧
      StateInv c s1 q1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, -, q1, htm, -, -, -, -, -, hinv1⟩ := timers_spec inv hdue
      obtain ⟨hnow1, ha1, hnb1, hkm1, huh1, had1, hup1, -, hrk1, hsol1, qo1, qc1, qr1, qrs1, -, heq1⟩ :=
        timers_rank_post inv hdue htm
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htm, hnow1, ha1, hnb1, hkm1, huh1, had1, hup1,
        hrk1, hsol1, fun hlt => by have : s.due.val ≤ s.now.val := hdue; omega, heq1, fun _ => ⟨qo1, qc1, qr1, qrs1⟩, hinv1⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, rfl, rfl, rfl, rfl, rfl, le_refl _, le_refl _,
        id, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun hle => by exfalso; exact hdue hle, inv⟩
  obtain ⟨s1, q1, hs1_exec, hnow1, ha1, hnb1, hkm1, huh1, had1, hup1, hrk1, hsol1, hs1_lt, hs1_eq_wk, hs1_quiet, hinv1⟩ := hst0
  -- Stage 1: `expire_anycast_owed`
  obtain ⟨s2, -, q2, hexp, -, -, hs2_eq_s, -, -, hinv2⟩ := expire_anycast_owed_spec hinv1
  obtain ⟨-, hinv2⟩ := hinv2
  obtain ⟨hs2_eq, hcore2_le, hwake2_le⟩ := expire_anycast_owed_rank_post s1 hinv1.owed_start_lt hinv1.owed_len_le hexp
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  have hs2_nd : s2.nd = s1.nd := by rw [hs2_eq]
  have hs2_due : s2.due = s1.due := by rw [hs2_eq]
  -- Stage 2: `prune_owed_loop0`
  obtain ⟨s3, q3, hloop0, hmr3, hnow3, how3, host3, holen3, hup3, ha3, hnb3, huh3, hkm3, had3,
    hown3, hownl3, hrtr3, hsa3, hsols3, hea3, hrsd3, hlrs3, hret3, hrch3, hdue3, hcm3, hnsm3, hinv3⟩ :=
    prune_owed_loop0_midRank_post s2.owed_len.val hinv2 0#usize (Nat.zero_le _) (by simp)
  -- Stage 3: `prune_owed_loop1`
  have hnores3 : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
      out.target_link = .Resolve →
      ∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.address = out.destination → n.entry.reach = .Incomplete := by
    intro out hout htl n hn hnz hna
    by_contra hne
    have hkn := resolved_not_resolve_of_stateInv hinv3 hout hn hnz hna hne
    rw [htl] at hkn; cases hkn
  obtain ⟨s4, hloop1, hs4_eq, hmid4_le⟩ :=
    prune_owed_loop1_midRank_post (2 * s3.owed_len.val) s3 0#usize hinv3.owed_start_lt hinv3.owed_len_le
      (Nat.zero_le _) (by simp) hnores3 hinv3.cache_nodup
  -- Match `s4` with `s'` via `discovery.Link.prune_owed`
  have hlen8 : s2.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
  have hpr_exec : discovery.Link.prune_owed Mem s s.now = ok s4 := by
    unfold discovery.Link.prune_owed
    rw [hs1_exec, Std.bind_ok, ← hnow1, hexp, Std.bind_ok, ← hs2_now]
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
    rw [hloop0, Std.bind_ok]
    simp only [uncurry_apply_pair]
    have hs3_mk : ({
        medium := s3.medium, address := s3.address, addresses := s3.addresses,
        addresses_len := s3.addresses_len, neighbours := s3.neighbours, keep_ms := s3.keep_ms,
        nd := s3.nd, owed := s3.owed, owed_start := s3.owed_start, owed_len := s3.owed_len,
        owed_up := s3.owed_up, owed_up_start := s3.owed_up_start, owed_up_len := s3.owed_up_len,
        now := s3.now, due := s3.due, unheld_since := s3.unheld_since, arp_due := s3.arp_due } : ArrayLink) = s3 := rfl
    rw [hs3_mk, hloop1, Std.bind_ok]; simp only [uncurry_apply_pair]
  rw [hpr_exec, ok.injEq] at hpr; subst hpr
  -- Get post-prune cleanliness (`coreWakeRank s4 = midRank s4`) from `prune_owed_spec`
  obtain ⟨s4', -, q4', hpr_sp, -, -, -, -, hknown4, -, -, hinv4⟩ := prune_owed_spec inv
  rw [hpr_exec, ok.injEq] at hpr_sp; subst hpr_sp
  have hcore4_eq_mid4 : midRank s4 = coreWakeRank s4 := by
    apply midRank_eq_coreWakeRank_of_clean
    intro out hout hkn hne_all
    obtain ⟨_, lv, -, -, hlive⟩ := hinv4.owed_nd_rel
    have hout_nd : out ∈ owedNds (ringElems s4.owed.val s4.owed_start.val s4.owed_len.val 8) :=
      List.mem_filterMap.mpr ⟨Owed.Nd out, hout, rfl⟩
    obtain ⟨sol, -, hrel⟩ := list_forall2_mem_left hlive hout_nd
    have hsrc := ndNaRel_non_allNodes_src hrel hne_all
    have hnm : _root_.Link.Nd.isMulticast (ip6Of out.destination) = false := by
      rw [hsrc.2]; exact hrel.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨en, hq_en, hrc_ne, -⟩ := hknown4 out hout hkn hnm
    rw [hinv4.cache_eq] at hq_en
    cases hfd : s4.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of out.destination)) with
    | none => rw [hfd] at hq_en; simp at hq_en
    | some nb =>
      rw [hfd] at hq_en; simp only [Option.map_some, Option.some.injEq] at hq_en
      have hp := List.find?_some hfd
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      refine ⟨nb, List.mem_of_find?_eq_some hfd, hp.1, ip6Of_inj hp.2, ?_⟩
      intro hinc; rw [← hq_en, readEntry, hinc] at hrc_ne; exact hrc_ne rfl
  -- Compare `wakeRank s4` with `wakeRank s2`
  have hs4_now : s4.now = s2.now := by rw [hs4_eq, hnow3]
  have hs4_nd3 : s4.nd = s3.nd := by rw [hs4_eq]
  have hs4_arp_fields : s4.addresses_len = s2.addresses_len ∧ s4.neighbours = s2.neighbours ∧
      s4.keep_ms = s2.keep_ms ∧ s4.unheld_since = s2.unheld_since ∧ s4.arp_due = s2.arp_due := by
    rw [hs4_eq]; exact ⟨ha3, hnb3, hkm3, huh3, had3⟩
  have hunh_42 : unheldZeroLive s4 = unheldZeroLive s2 := by
    unfold unheldZeroLive; rw [hs4_arp_fields.1, hs4_arp_fields.2.2.2.1, hs4_now, hs4_arp_fields.2.2.1]
  have hpa_42 : pureExactArpDue s4 = pureExactArpDue s2 := by
    unfold pureExactArpDue; rw [hs4_arp_fields.1, hs4_arp_fields.2.1, hs4_arp_fields.2.2.1, hs4_arp_fields.2.2.2.1, hs4_now]
  have hwk4 := wakeRank_eq_core s4
  have hwk2 := wakeRank_eq_core s2
  have hmid2_le := midRank_le_coreWakeRank s2
  have hwk4_le2 : wakeRank s4 ≤ wakeRank s2 ∧ (s3 = s2 ∨ wakeRank s4 < wakeRank s2) := by
    rcases hmr3 with hs3_s2 | hdrop3
    · have hs4_nd2 : s4.nd = s2.nd := by rw [hs4_eq, hs3_s2]
      have hs4_due2 : s4.due = s2.due := by rw [hs4_eq, hs3_s2]
      have hpnd42 : pureNextDue s4 = pureNextDue s2 := by unfold pureNextDue; rw [hs4_nd2]
      have hcore4_le2 : coreWakeRank s4 ≤ coreWakeRank s2 := by rw [← hcore4_eq_mid4]; rw [hs3_s2] at hmid4_le; omega
      rw [hwk4, hwk2, hunh_42, hs4_due2, hpnd42, hs4_arp_fields.2.2.2.2, hpa_42, hs4_now]
      exact ⟨by omega, Or.inl hs3_s2⟩
    · have hcore4_lt2 : coreWakeRank s4 + 24 ≤ coreWakeRank s2 := by rw [← hcore4_eq_mid4]; omega
      rw [hwk4, hwk2, hunh_42, hs4_arp_fields.2.2.2.2, hpa_42, hs4_now]
      have hlag : (if s4.due.val < pureNextDue s4 then 1 else 0) ≤ 1 := by split_ifs <;> omega
      exact ⟨by omega, Or.inr (by omega)⟩
  have hsol_all : SolicitAtInv s → SolicitAtInv s4 := by
    intro hsol hne
    have hsol2 : SolicitAtInv s2 := by
      have hs := hsol1 hsol
      intro h; have h1 := hs (by rw [← hs2_nd]; exact h); rw [hs2_nd]; exact h1
    have hrs4 : s4.nd.solicit_at = s2.nd.solicit_at ∧ s4.nd.solicitations = s2.nd.solicitations ∧
        s4.nd.enabled_at = s2.nd.enabled_at ∧ s4.nd.rs_delay = s2.nd.rs_delay ∧ s4.nd.last_rs = s2.nd.last_rs := by
      rw [hs4_nd3]; exact ⟨hsa3, hsols3, hea3, hrsd3, hlrs3⟩
    rw [hrs4.1, hrs4.2.1, hrs4.2.2.1, hrs4.2.2.2.1, hrs4.2.2.2.2]
    exact hsol2 (hrs4.1 ▸ hne)
  have hu4_eq : s4.owed_up_len = s1.owed_up_len := by
    have hu4 : s4.owed_up_len = s3.owed_up_len := by rw [hs4_eq]
    have hu2 : s2.owed_up_len = s1.owed_up_len := by rw [hs2_eq]
    rw [hu4, hup3, hu2]
  refine ⟨hs4_now.trans (hs2_now.trans hnow1),
    hs4_arp_fields.1.trans (by rw [hs2_eq]; exact ha1),
    hs4_arp_fields.2.1.trans (by rw [hs2_eq]; exact hnb1),
    hs4_arp_fields.2.2.1.trans (by rw [hs2_eq]; exact hkm1),
    hs4_arp_fields.2.2.2.1.trans (by rw [hs2_eq]; exact huh1),
    hs4_arp_fields.2.2.2.2.trans (by rw [hs2_eq]; exact had1),
    by rw [hu4_eq]; exact hup1,
    Nat.le_trans hwk4_le2.1 (Nat.le_trans hwake2_le hrk1),
    hsol_all, ?_, ?_, ?_⟩
  · -- Field preservation when `wakeRank s4 = wakeRank s`
    intro hwk_eq
    rcases hwk4_le2.2 with hs3_s2 | hlt42
    · have hs4_nd1 : s4.nd = s1.nd := by rw [hs4_nd3, hs3_s2, hs2_nd]
      have hs4_due1 : s4.due = s1.due := by rw [hs4_eq, hs3_s2, hs2_due]
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩ := hs1_eq_wk (by omega)
      rw [hs4_nd1]
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, fun hlt => by rw [hs4_due1, hs1_lt hlt]⟩
    · omega
  · -- `s.now < s.due`: `s1 = s`
    intro hlt
    have hs1_s : s1 = s := hs1_lt hlt
    have hs2_nd_s : s2.nd = s.nd := by rw [hs2_nd, hs1_s]
    have hs2_now_s : s2.now = s.now := by rw [hs2_now, hs1_s]
    rw [hs4_nd3]
    refine ⟨by rw [hown3, hs2_nd_s], by rw [hownl3, hs2_nd_s], by rw [hrtr3, hs2_nd_s],
      by rw [hret3, hs2_nd_s], by rw [hrch3, hs2_nd_s],
      by rw [hsa3, hs2_nd_s], by rw [hsols3, hs2_nd_s], by rw [hea3, hs2_nd_s],
      by rw [hrsd3, hs2_nd_s], by rw [hlrs3, hs2_nd_s], ?_, ?_⟩
    · intro nb hnb hnbz
      rw [← hs2_nd_s, ← hs2_now_s]; exact hcm3 nb hnb hnbz
    · intro l; rw [← hs2_nd_s]; exact hnsm3 l
  · -- `s.due ≤ s.now`: post-timers quiescence survives `loop0`
    intro hdue
    obtain ⟨q_own, q_cache, q_rtr, q_rs⟩ := hs1_quiet hdue
    have h4now1 : s4.now = s1.now := hs4_now.trans hs2_now
    have h4own : s4.nd.own = s1.nd.own ∧ s4.nd.own_len = s1.nd.own_len ∧
        s4.nd.retrans_ms = s1.nd.retrans_ms ∧ s4.nd.reachable_ms = s1.nd.reachable_ms ∧
        s4.nd.routers = s1.nd.routers ∧ s4.nd.solicit_at = s1.nd.solicit_at ∧
        s4.nd.solicitations = s1.nd.solicitations ∧ s4.nd.enabled_at = s1.nd.enabled_at := by
      rw [hs4_nd3, hown3, hownl3, hret3, hrch3, hrtr3, hsa3, hsols3, hea3, hs2_nd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi o ho hst
      rw [h4own.2.1] at hi; rw [h4own.1] at ho; rw [h4now1, h4own.2.2.1]
      exact q_own i hi o ho hst
    · intro n hn hnz
      rw [hs4_nd3] at hn
      rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
      · rw [hs2_nd] at hn2
        obtain ⟨c1, c2, c3, c4⟩ := q_cache n hn2 hnz
        rw [h4now1, h4own.2.2.1, h4own.2.2.2.1]
        refine ⟨c1, c2, c3, fun hwn => ?_⟩
        obtain ⟨asrc, hasrc, hne⟩ := c4 hwn
        refine ⟨asrc, ?_, hne⟩
        unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢
        rw [h4own.1, h4own.2.1]; exact hasrc
      · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
          (fun _ h => by rw [hwn] at h; cases h), (fun _ => ⟨asrc, (by rw [hs4_nd3]; exact hasrc), hne⟩)⟩
    · intro r hr hnz
      rw [h4own.2.2.2.2.1] at hr; rw [h4now1]
      exact q_rtr r hr hnz
    · intro hne hsol0 hle
      rw [h4own.2.2.2.2.2.1] at hne hle
      rw [h4own.2.2.2.2.2.2.1] at hsol0
      rw [h4now1] at hle ⊢
      rw [h4own.2.2.2.2.2.2.2]
      exact q_rs hne hsol0 hle

/-- `discovery.Link.prune_owed` never increases `wakeRank`. -/
theorem prune_owed_rank_le {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    wakeRank s' ≤ wakeRank s :=
  (prune_owed_rank_post inv hpr).2.2.2.2.2.2.2.1

/-! ## Section 4: `prepare_none_not_overdue` and quiet/pull/ARP helpers -/

/-- If `pull Mem s now = ok (.Nothing, s')` at `now ≤ s.now`, then `s.owed_up_len = 0#usize`. -/
theorem owed_up_zero_of_pull_nothing {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink}
    (inv : StateInv c s q) (hle : now.val ≤ s.now.val)
    (hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (.Nothing, s')) :
    s.owed_up_len = 0#usize := by
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast; exact hfast.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)] at hpull
    unfold Link.pull_owed at hpull
    rw [advance_spec, Std.bind_ok] at hpull
    have hngt : ¬ (now > s.now) := fun h => by have : s.now.val < now.val := h; omega
    simp only [ite_eq_right hngt] at hpull
    have htm : ∃ s2, (if s.now >= s.due then discovery.Link.timers Mem s s.now else ok s) = ok s2 ∧
        s.owed_up_len.val ≤ s2.owed_up_len.val := by
      by_cases hd : s.due ≤ s.now
      · obtain ⟨s2, -, -, htm, -, -, -, -, hf, -⟩ := timers_spec inv hd
        exact ⟨s2, by rw [ite_eq_left hd]; exact htm, hf.2.2.2.2.2.2.1⟩
      · exact ⟨s, by rw [ite_eq_right hd], le_refl _⟩
    obtain ⟨s2, hs2, hup_le⟩ := htm
    rw [hs2, Std.bind_ok] at hpull
    by_cases h0 : s2.owed_up_len = 0#usize
    · have h0v : s2.owed_up_len.val = 0 := by rw [h0]; rfl
      exact UScalar.eq_of_val_eq (by change s.owed_up_len.val = 0; omega)
    · exfalso
      rw [ite_eq_right h0] at hpull
      have hup_pos : 0 < s2.owed_up_len.val := by
        have : s2.owed_up_len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨p, s_p, -, -, hpo, -, -, hmatch, -⟩ := pull_owed_spec inv now
      unfold Link.pull_owed at hpo
      rw [advance_spec, Std.bind_ok] at hpo
      simp only [ite_eq_right hngt, hs2, Std.bind_ok, ite_eq_right h0] at hpo
      rw [hpo, ok.injEq, Prod.mk.injEq] at hpull
      cases hp : p with
      | Nothing =>
        -- `pull_owed` with `s2.owed_up_len ≠ 0` always pops and returns `.Up`
        rw [hp] at hpo
        have hup16 : s2.owed_up.val.length = 16 := s2.owed_up.property
        have hst_lt : s2.owed_up_start.val < 16 := by
          by_cases hd : s.due ≤ s.now
          · obtain ⟨s2', _, _, htm', -, -, -, -, -, hinv2⟩ := timers_spec inv hd
            rw [ite_eq_left hd, htm', ok.injEq] at hs2; subst hs2; exact hinv2.owed_up_start_lt
          · rw [ite_eq_right hd, ok.injEq] at hs2; subst hs2; exact inv.owed_up_start_lt
        obtain ⟨it, hit, -⟩ := LinkStationSend.ok_of_spec
          (Array.index_usize_spec s2.owed_up s2.owed_up_start (by simp [Array.length, hup16]; exact hst_lt))
        obtain ⟨st1, hst1, -⟩ := after_spec s2.owed_up_start OWED_UP (by simp [OWED_UP]; exact hst_lt) (by simp [OWED_UP]; scalar_tac)
        obtain ⟨len1, hlen1, -⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
        rw [hit, Std.bind_ok, hst1, Std.bind_ok, hlen1, Std.bind_ok] at hpo
        cases it with
        | Address _ | Parameters _ => simp at hpo
        | Unreachable hop =>
          have hsl : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
          simp only [lift, Std.bind_ok, hsl, ok.injEq, Prod.mk.injEq] at hpo
          cases hpo.1
      | Up _ => rw [hp] at hpull; cases hpull.1
      | Taken => rw [hp] at hpull; cases hpull.1

/-- If `s.owed_up_len > 0` and `now ≤ s.now`, then `pull Mem s now` returns `ok (.Up x, s')`. -/
theorem pull_up_of_owed_up_pos {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64}
    (inv : StateInv c s q) (hle : now.val ≤ s.now.val) (hpos : 0 < s.owed_up_len.val) :
    ∃ x s', Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (.Up x, s') := by
  obtain ⟨p, s', _, _, hpull, -, hmatch, -⟩ := pull_spec inv now
  cases hp : p with
  | Up x => exact ⟨x, s', hp ▸ hpull⟩
  | Taken => rw [hp] at hmatch; exact False.elim hmatch
  | Nothing =>
    have h0 := owed_up_zero_of_pull_nothing inv hle (hp ▸ hpull)
    have : s.owed_up_len.val = 0 := by rw [h0]; rfl
    omega

/-- Unclamped quietness implies `¬ q.nd.Overdue c (s.now.val + 1)` at EVERY `s.now : U64`
(even when `s.now ≥ U64.max - 1` and `activeAt` clamps). -/
theorem not_overdue_next_of_raw_quiet {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hown : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
      (o.dad.sent.val = 1 ∧ s.now.val < o.last.val + s.nd.retrans_ms.val) ∨
      (o.dad.sent.val = 0 ∧ s.now.val < ownRetryAt o s.nd.retrans_ms))
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
      (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s.now.val < n.since.val + s.nd.retrans_ms.val))
    (hns : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      match whenMax s.nd.ns_unheld n.last_ns with
      | .Never => False
      | .At t => s.now.val < t.val + s.nd.retrans_ms.val)
    (hrouters : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val)
    (howed : ∀ out, Owed.Nd out ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 →
      out.target_link = .Resolve) :
    ¬ q.nd.Overdue c (s.now.val + 1) := by
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  rintro ⟨-, ⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | ⟨a, d, hrt, hlt⟩⟩
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox; subst hox
        obtain ⟨-, -, -, -, hsent1⟩ := inv.own_dad_inv i hi_len o ho_get hst
        rcases hown i hi_len o ho_get hst with ⟨hs1, hlt_last⟩ | ⟨hs0, hlt_retry⟩
        · obtain ⟨hdt, -, -⟩ := hsent1 hs1
          rcases hcase with ⟨hlt1, -⟩ | ⟨-, hlt2⟩
          · dsimp only at hlt1; omega
          · rw [← haeq, hdt] at hlt2
            simp only [List.getLast?_singleton, Option.getD_some] at hlt2
            rw [hret_eq] at hlt2; omega
        · rcases hcase with ⟨-, hlt2⟩ | ⟨heq1, -⟩
          · rw [← haeq, inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
            omega
          · dsimp only at heq1; omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
      simp only at hox; split at hox <;> cases hox
    | Duplicate => simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      obtain ⟨hsince, -, -, -, -, -, hwn_reach, -, -, -⟩ := inv.cache_fields n hn_mem hnz
      obtain ⟨hc_del, hc_ip⟩ := hcache n hn_mem hnz
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        have hlt_d := hc_del hnr
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← hsince, hdp] at hlt; omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]; exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        · have hlt_r := hc_ip (Or.inl hnr) hwn
          rw [← haeq, ← hsince, hret_eq] at hlt; omega
        · have hlt_r := hc_ip (Or.inr hnr) hwn
          rw [← haeq, ← hsince, hret_eq] at hlt; omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := fun h => by rw [h] at hn_eq; cases hn_eq
      have hns_gt := hns n hn_mem hnz hwn
      have hwr_le : s.now.val < q.nd.lastAnyNs + s.nd.retrans_ms.val := by
        cases hu : s.nd.ns_unheld with
        | Never =>
          cases hl : n.last_ns with
          | Never => rw [hu, hl] at hns_gt; exact False.elim hns_gt
          | At l =>
            have hll := inv.cache_last_ns_le_last n hn_mem hnz l hl
            rw [hu, hl] at hns_gt; dsimp only [whenMax] at hns_gt; omega
        | At u =>
          have hul := inv.ns_unheld_le_last u hu
          cases hl : n.last_ns with
          | Never => rw [hu, hl] at hns_gt; dsimp only [whenMax] at hns_gt; omega
          | At l =>
            have hll := inv.cache_last_ns_le_last n hn_mem hnz l hl
            rw [hu, hl] at hns_gt; simp only [whenMax] at hns_gt
            split_ifs at hns_gt <;> simp only at hns_gt <;> omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.lastAnyNs ≤ max q.nd.lastAnyNs (q.nd.since a) := le_max_left _ _
      have hmax2 : max q.nd.lastAnyNs (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max q.nd.lastAnyNs (q.nd.since a) + s.nd.retrans_ms.val) q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 4: ready anycast owedNa
    obtain ⟨out, hout_mem, hrel⟩ := forall₂_mem_right hlive (hperm.mem_iff.mp hsol)
    have htl_res := howed out (list_mem_owedNds_iff.mp hout_mem)
    obtain ⟨-, -, -, -, htl_rel, -⟩ := hrel
    simp only [htl_res] at htl_rel
    obtain ⟨hnot_mcast, hall_inc⟩ := htl_rel
    have hnot_unspec : isUnspecified sol.ip.src = false := by
      cases hu : isUnspecified sol.ip.src
      · rfl
      · have heq := (isUnspecified_iff_eq _).mp hu
        simp only [naReply, heq, ↓reduceIte, allNodes_props.2.2] at hnot_mcast
        cases hnot_mcast
    have hdst_eq : (naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).destination = sol.ip.src := by
      simp only [naReply]
      have hne : sol.ip.src ≠ unspecified := fun h => by
        rw [(isUnspecified_iff_eq _).mpr h] at hnot_unspec; cases hnot_unspec
      simp [hne]
    rw [hdst_eq] at hall_inc
    rcases hready with hu | hres
    · rw [hnot_unspec] at hu; cases hu
    · cases hc : q.nd.cache sol.ip.src with
      | none => rw [hc] at hres; cases hres
      | some en =>
        rw [hc] at hres hall_inc
        simp only [Option.any_some, Option.all_some, bne_iff_ne, beq_iff_eq] at hres hall_inc
        exact hres hall_inc
  · -- Case 5: a default router, alive at `s.now`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hal := hrouters r hr_mem hp.1
      omega

/-- When `prepare Mem s now = ok (none, s')`, `q'.nd` is not overdue at `s'.now.val + 1`. -/
theorem prepare_none_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {now : U64} {s' : ArrayLink} {q' : _root_.Link.Calls.State}
    (inv : StateInv c s q) (inv' : StateInv c s' q')
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s'))
    (hnm : q'.nd.missedDeadline = false)
    (hno : ¬ q'.nd.Overdue c s'.now.val) :
    ¬ q'.nd.Overdue c (s'.now.val + 1) := by
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := by
    dsimp only [now1]; split_ifs with h
    · have : s.now.val < now.val := h; omega
    · have : ¬ (s.now.val < now.val) := h; omega
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  change (do
    let self2 ← if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 s1.now else ok self2
    let ready ← discovery.Link.ready_owed_offset Mem self3
    if ready = self3.owed_len then
      if s1.now >= self3.due then do
        let len ← discovery.Link.nd_ready_len Mem self3 s1.now
        if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
        else do
          let i ← discovery.Link.next_due Mem self3
          if s1.now < self3.arp_due then ok (none, { self3 with due := i })
          else Link.request_header Mem { self3 with due := i }
      else if s1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
    else do
      let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
      let idx ← ring_at self3.owed_start ready (Slice.len sl)
      let o ← Slice.index_usize sl idx
      let i1 ← Link.owed_len_of Mem o
      ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (none, s') at hprep
  -- Step 1: `timers` on `s1`
  have hs2_ex : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val)) ∧
      StateInv c s2 q2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, htm, -, -, -, -, -, hinv2⟩ := timers_spec inv1 hge
      obtain ⟨hnow2, -, -, -, -, -, hup2, -, -, -, qo2, qc2, qr2, -, -, -⟩ := timers_rank_post inv1 hge htm
      exact ⟨s2, q2, by rw [ite_eq_left hge]; exact htm, hnow2, hup2,
        fun hlt => by have : s1.due.val ≤ s1.now.val := hge; omega,
        fun _ => ⟨qo2, qc2, qr2⟩, hinv2⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hge], rfl, le_refl _, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hs2_lt, hs2_quiet, inv2⟩ := hs2_ex
  rw [hs2_exec, Std.bind_ok] at hprep
  -- Step 2: `prune_owed` on `s2`
  have hs3_ex : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 →
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady (whenMax s3.nd.ns_unheld n.last_ns) s3.nd.retrans_ms.val)) ∧
      (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val)) ∧
      StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, hpr, -, -, -, -, -, -, -, inv3⟩ := prune_owed_spec inv2
      obtain ⟨hnow3, -, -, -, -, -, hup3, -, -, -, hlt3, hge3⟩ := prune_owed_rank_post inv2 hpr
      refine ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, hnow3.trans hs2_now, hup3, ?_, inv3⟩
      by_cases hd2 : s2.due.val ≤ s2.now.val
      · obtain ⟨qo, qc, qr, -⟩ := hge3 hd2
        exact ⟨qo, fun n hn hnz => let ⟨_, c2, c3, c4⟩ := qc n hn hnz; ⟨c2, c3, fun hw => Or.inl (c4 hw)⟩, qr⟩
      · have hlt2 : s2.now.val < s2.due.val := by omega
        obtain ⟨ho3, hol3, hrt3, hret3, -, -, -, -, -, -, hcm3, hnsm3⟩ := hlt3 hlt2
        refine ⟨?_, ?_, ?_⟩
        · intro i hi o ho hst
          rw [hol3] at hi; rw [ho3] at ho; rw [hnow3, hret3]
          obtain ⟨hsle, -, -, -, hs1⟩ := inv2.own_dad_inv i hi o ho hst
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s2.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz
          rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
          · have hcf2 := inv2.cache_fields n hn2 hnz
            have hdb2 := inv2.due_bound.2.2.1 n hn2 hnz
            have hdl2 := hcf2.2.2.2.2.2.2.2.2.1
            rw [hnow3, hret3]
            refine ⟨fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + 5000 := hdl2 ▸ Nat.min_le_left _ _
              omega
            · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl2 <;>
                have : n.deadline.val ≤ n.since.val + s2.nd.retrans_ms.val := hdl2 ▸ Nat.min_le_left _ _ <;> omega
            · right
              have hdb_ns := hdb2.2 hwn
              have hmin : activeAt (whenReady (whenMax s2.nd.ns_unheld n.last_ns) s2.nd.retrans_ms.val) ≤
                  whenReady (whenMax s2.nd.ns_unheld n.last_ns) s2.nd.retrans_ms.val := Nat.min_le_left _ _
              have hmono := hnsm3 n.last_ns
              rw [hret3] at hmono
              omega
          · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun _ h => by rw [hwn] at h; cases h),
              (fun _ => Or.inl ⟨asrc, hasrc, hne⟩)⟩
        · intro r hr hnz
          rw [hrt3] at hr; rw [hnow3]
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hdl := (inv2.routers_fields r hr hnz).2
          rw [hdl] at hdb; unfold activeAt at hdb; omega
    · refine ⟨s2, q2, by rw [ite_eq_right hpos], hs2_now, le_refl _, ?_, inv2⟩
      by_cases hd1 : s1.due.val ≤ s1.now.val
      · obtain ⟨qo, qc, qr⟩ := hs2_quiet hd1
        exact ⟨qo, fun n hn hnz => let ⟨_, c2, c3, c4⟩ := qc n hn hnz; ⟨c2, c3, fun hw => Or.inl (c4 hw)⟩, qr⟩
      · have hs2_s1 : s2 = s1 := hs2_lt (by omega)
        subst hs2_s1
        have hlt1 : s1.now.val < s1.due.val := by omega
        refine ⟨?_, ?_, ?_⟩
        · intro i hi o ho hst
          obtain ⟨hsle, -, -, -, hs1⟩ := inv2.own_dad_inv i hi o ho hst
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz
          have hcf := inv2.cache_fields n hn hnz
          have hdb := inv2.due_bound.2.2.1 n hn hnz
          have hdl := hcf.2.2.2.2.2.2.2.2.1
          refine ⟨fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + 5000 := hdl ▸ Nat.min_le_left _ _
            omega
          · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl <;>
              have : n.deadline.val ≤ n.since.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _ <;> omega
          · right
            have hdb_ns := hdb.2 hwn
            have hmin : activeAt (whenReady (whenMax s1.nd.ns_unheld n.last_ns) s1.nd.retrans_ms.val) ≤
                whenReady (whenMax s1.nd.ns_unheld n.last_ns) s1.nd.retrans_ms.val := Nat.min_le_left _ _
            omega
        · intro r hr hnz
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hdl := (inv2.routers_fields r hr hnz).2
          rw [hdl] at hdb; unfold activeAt at hdb; omega
  obtain ⟨s3, q3, hs3_exec, hs3_now, hs3_up, hs3_quiet, inv3⟩ := hs3_ex
  rw [hs3_exec, Std.bind_ok] at hprep
  -- Step 3: `ready_owed_offset` on `s3`
  obtain ⟨ready, hready, hready_le, hready_res, -⟩ := LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  rw [hready, Std.bind_ok] at hprep
  by_cases hreq_len : ready = s3.owed_len
  · rw [ite_eq_left hreq_len] at hprep
    have howed_s3 : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
        out.target_link = .Resolve := by
      intro out hout
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hout
      have hlen_r : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).length = s3.owed_len.val := by simp [ringElems]
      obtain ⟨out', hout', htl'⟩ := hready_res i (by rw [hreq_len]; omega)
      rw [List.getElem?_eq_getElem hi, hget, Option.some.injEq, Owed.Nd.injEq] at hout'
      rw [hout']; exact htl'
    -- Extract `s' = { s3 with due := s'.due, arp_due := s'.arp_due }` and optional `nd_ready_len = 0`
    have hfin : s' = { s3 with due := s'.due, arp_due := s'.arp_due } ∧
        (s3.now.val < s3.due.val → s'.due = s3.due) ∧
        (s3.due.val ≤ s3.now.val → discovery.Link.nd_ready_len Mem s3 s1.now = ok 0#usize) := by
      have hreq_branch : ∀ (t : ArrayLink) (invt : StateInv c t q3),
          t = { s3 with due := t.due } →
          (if s1.now < s3.arp_due then ok (none, t) else Link.request_header Mem t) = ok (none, s') →
          s' = { s3 with due := t.due, arp_due := s'.arp_due } := by
        intro t invt ht hbr
        by_cases ha : s1.now < s3.arp_due
        · rw [ite_eq_left ha, ok.injEq, Prod.mk.injEq] at hbr
          rw [← hbr.2, ht]
        · rw [ite_eq_right ha] at hbr
          have h1 := (request_header_none_exact invt hbr).1
          rw [h1, ht]
      by_cases hge3 : s1.now >= s3.due
      · rw [ite_eq_left hge3] at hprep
        obtain ⟨len, _, _, _, _, -, -, -, -, hlen_ok, -, -, -, -, -, -⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
        rw [hlen_ok, Std.bind_ok] at hprep
        by_cases hpos_l : len > 0#usize
        · rw [ite_eq_left hpos_l, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
        · rw [ite_eq_right hpos_l] at hprep
          have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
          obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
          rw [hd, Std.bind_ok] at hprep
          have inv3d : StateInv c { s3 with due := d } q3 := { inv3 with due_bound := hdb_d }
          have hs'_d := hreq_branch { s3 with due := d } inv3d rfl hprep
          have hdue_eq : s'.due = d := by rw [hs'_d]
          exact ⟨by rw [← hdue_eq] at hs'_d; exact hs'_d,
            fun hlt => by exfalso; rw [hs3_now] at hlt; have : s3.due.val ≤ s1.now.val := hge3; omega,
            fun _ => hlen0 ▸ hlen_ok⟩
      · rw [ite_eq_right hge3] at hprep
        have hs'_d := hreq_branch s3 inv3 rfl hprep
        have hdue_eq : s'.due = s3.due := by rw [hs'_d]
        exact ⟨by rw [← hdue_eq] at hs'_d; exact hs'_d, fun _ => hdue_eq,
          fun hle => by exfalso; apply hge3; rw [← hs3_now]; exact hle⟩
    obtain ⟨hs'_eq3, hs'_due_lt, hndl0⟩ := hfin
    have hs'_now : s'.now = s1.now := by rw [hs'_eq3, hs3_now]
    have hs'_nd : s'.nd = s3.nd := by rw [hs'_eq3]
    have hs'_ow : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len := by
      rw [hs'_eq3]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨live, hperm, hlive⟩ := clean_owedNa_of_not_overdue inv' hnm hno
    have howed' : ∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve := by
      rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2]; exact howed_s3
    by_cases hlt_d : s3.now.val < s3.due.val
    · have hlt_d' : s'.now.val < s'.due.val := by rw [hs'_due_lt hlt_d, hs'_now, ← hs3_now]; exact hlt_d
      exact LinkLayerProgress.not_overdue_next_of_lt_due inv' hperm hlive hlt_d' howed'
    · have hge_d : s3.due.val ≤ s3.now.val := by omega
      have hnd0 := hndl0 hge_d
      obtain ⟨len, dad, ns, src, rs, hdad, hns, hsrc, hrs, hlen_ok, -, -, -, -, -, hiff0⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      rw [hnd0, ok.injEq] at hlen_ok; subst hlen_ok
      obtain ⟨hdad_eq, hns_eq, -⟩ := hiff0.mp rfl
      obtain ⟨dad', hdad', -, -, hdad_prev⟩ := LinkLayerNdWire.ready_dad_spec s3 s1.now inv3.own_len_le
      rw [hdad, ok.injEq] at hdad'; subst hdad'
      obtain ⟨ns', src', hsrc', hns', -, -, hns_none⟩ := LinkLayerNdWire.ready_ns_spec s3 s1.now inv3.own_len_le
      rw [hns, ok.injEq] at hns'; subst hns'
      rw [hsrc, ok.injEq] at hsrc'; subst hsrc'
      obtain ⟨qo, qc, qr⟩ := hs3_quiet
      refine not_overdue_next_of_raw_quiet inv' hperm hlive ?_ ?_ ?_ ?_ howed'
      · intro i hi o ho hst
        rw [hs'_nd] at hi ho ⊢; rw [hs'_now]
        have hdad_not := hdad_prev i (by omega) o ho
        have htr1 : s3.nd.dad_transmits.val = 1 := by rw [inv3.dad_one]; rfl
        have hsent_le : o.dad.sent.val ≤ 1 := (inv3.own_dad_inv i hi o ho hst).1
        by_cases h0 : o.dad.sent.val = 0
        · right
          refine ⟨h0, ?_⟩
          have hnp : ¬ LinkLayerNdWire.dadRefusedPassed s3.nd.retrans_ms s1.now o :=
            fun hp => hdad_not ⟨hst, by omega, Or.inl h0, hp⟩
          unfold LinkLayerNdWire.dadRefusedPassed at hnp
          push Not at hnp
          obtain ⟨t, ht, hlt⟩ := hnp
          have hn : s3.now.val = s1.now.val := by rw [hs3_now]
          simp only [ownRetryAt, ht]; omega
        · left
          have hs1 : o.dad.sent.val = 1 := by omega
          rcases qo i hi o ho hst with h0' | hlt
          · exact absurd h0' h0
          · exact ⟨hs1, by rw [← hs3_now]; exact hlt⟩
      · intro n hn hnz
        rw [hs'_nd] at hn ⊢; rw [hs'_now, ← hs3_now]
        obtain ⟨c2, c3, -⟩ := qc n hn hnz
        exact ⟨c2, c3⟩
      · intro n hn hnz hwn
        rw [hs'_nd] at hn ⊢; rw [hs'_now]
        obtain ⟨-, -, c4⟩ := qc n hn hnz
        rcases c4 hwn with ⟨asrc, hasrc, hasrc_ne⟩ | hlt_ns
        · rw [hsrc, ok.injEq] at hasrc; subst hasrc
          rcases hns_none hns_eq with h0 | hnone_ns
          · exact absurd h0 hasrc_ne
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            have hnotp := hnone_ns j hj8 _ (List.getElem?_eq_getElem hj)
            unfold LinkLayerNdWire.nsReadyPred at hnotp
            cases hwm : whenMax s3.nd.ns_unheld (s3.nd.cache.val[j]'hj).last_ns with
            | Never => exact hnotp ⟨hnz, hwn, by rw [hwm]; trivial⟩
            | At t =>
              by_contra hle_t
              exact hnotp ⟨hnz, hwn, by rw [hwm]; omega⟩
        · rw [← hs3_now]
          cases hwm : whenMax s3.nd.ns_unheld n.last_ns with
          | Never => rw [hwm] at hlt_ns; simp [whenReady] at hlt_ns
          | At t => rw [hwm] at hlt_ns; simp only [whenReady] at hlt_ns; omega
      · intro r hr hnz
        rw [hs'_nd] at hr; rw [hs'_now, ← hs3_now]
        exact qr r hr hnz
  · -- `ready ≠ s3.owed_len`: `prepare` returns `some _`, contradicting `none`!
    exfalso
    rw [ite_eq_right hreq_len] at hprep
    have hlen8 : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_len (UScalar.eq_of_val_eq e)
      omega
    have hready8 : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt hready8 (by decide)
    have hidx8 : idx.val < 8 := by
      have : idx.val = (s3.owed_start.val + ready.val) % 8 := by simpa using hidxv
      omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
    cases hprep.1

private theorem foldl_arp_due_ge (l : List Neighbour) (uh : When) (km k : Nat)
    (hk_max : k ≤ U64.max)
    (hall : ∀ n ∈ l, n.kept = .Unresolved → n.want = .Yes →
      k ≤ activeAt (max (whenReady n.asked 1000) (whenReady uh km))) :
    k ≤ l.foldl (fun acc n =>
      match n.kept, n.want with
      | .Unresolved, .Yes => min acc (activeAt (max (whenReady n.asked 1000) (whenReady uh km)))
      | _, _ => acc) U64.max := by
  have hgen : ∀ (xs : List Neighbour) (acc : Nat), k ≤ acc →
      (∀ n ∈ xs, n.kept = .Unresolved → n.want = .Yes →
        k ≤ activeAt (max (whenReady n.asked 1000) (whenReady uh km))) →
      k ≤ xs.foldl (fun acc n =>
        match n.kept, n.want with
        | .Unresolved, .Yes => min acc (activeAt (max (whenReady n.asked 1000) (whenReady uh km)))
        | _, _ => acc) acc := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hxall
      simp only [List.foldl_cons]
      have hrest : ∀ n ∈ xs, n.kept = .Unresolved → n.want = .Yes →
          k ≤ activeAt (max (whenReady n.asked 1000) (whenReady uh km)) :=
        fun n hn => hxall n (List.mem_cons_of_mem _ hn)
      cases hk : x.kept <;> cases hw : x.want
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
      · have hx := hxall x (List.mem_cons_self ..) hk hw
        exact ih _ (Nat.le_min.mpr ⟨hacc, hx⟩) hrest
      · exact ih _ hacc hrest
      · exact ih _ hacc hrest
  exact hgen l U64.max hk_max hall

/-- Whenever `Link.request_header Mem s = ok (none, s')` at `s.arp_due ≤ s.now < U64.max / 2`,
`s.now.val < pureExactArpDue s`. -/
theorem lt_pureExactArpDue_of_request_header_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {s' : ArrayLink}
    (inv : StateInv c s q)
    (hreq : fictionet_layer_link.Link.request_header Mem s = ok (none, s'))
    (hge : s.arp_due.val ≤ s.now.val)
    (hhalf : s.now.val < U64.max / 2) :
    s.now.val < pureExactArpDue s := by
  have hmax_nat := u64_max_nat
  have hlt_m1 : s.now.val < U64.max - 1 := by omega
  unfold fictionet_layer_link.Link.request_header at hreq
  have hnot_lt : ¬ (s.now < s.arp_due) := fun h => by have : s.now.val < s.arp_due.val := h; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt)] at hreq
  obtain ⟨idx, hidx, hidx_le, -, hidx8⟩ := wanted_spec s s.now
  rw [hidx, Std.bind_ok, neighbours_len_eq, Std.bind_ok] at hreq
  by_cases h8 : idx = 8#usize
  · have h8v : idx.val = 8 := by rw [h8]; rfl
    have hzero_case : s.addresses_len.val = 0 → s.now.val < pureExactArpDue s := by
      intro h0
      simp only [pureExactArpDue, h0, ↓reduceIte]
      cases hu : s.unheld_since with
      | Never => dsimp only; omega
      | At u =>
        dsimp only
        split_ifs with hlu
        · unfold activeAt; omega
        · omega
    rcases hidx8 h8v with h0 | ⟨u, hu, hlt_u⟩ | hnb
    · exact hzero_case h0
    · by_cases h0 : s.addresses_len.val = 0
      · exact hzero_case h0
      · simp only [pureExactArpDue, h0, ↓reduceIte]
        have hle := foldl_arp_due_ge s.neighbours.val s.unheld_since s.keep_ms.val (s.now.val + 1) (by omega)
          (fun n _ _ _ => by simp only [hu, whenReady, activeAt]; omega)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
    · by_cases h0 : s.addresses_len.val = 0
      · exact hzero_case h0
      · simp only [pureExactArpDue, h0, ↓reduceIte]
        have hle := foldl_arp_due_ge s.neighbours.val s.unheld_since s.keep_ms.val (s.now.val + 1) (by omega)
          (fun n hn hk hw => by
            obtain ⟨t, ht, hlt_t⟩ := hnb n hn hk hw
            simp only [ht, whenReady, activeAt]; omega)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h8), ok.injEq, Prod.mk.injEq] at hreq
    cases hreq.1

/-! ## Section 5: `wakeRank_next_due_le` and `wake_step_progress` -/

/-- Setting `due` to `discovery.Link.next_due Mem s` never increases `wakeRank`. -/
theorem wakeRank_next_due_le {s : ArrayLink} {d : U64}
    (hown : s.nd.own_len.val ≤ 4) (hd : discovery.Link.next_due Mem s = ok d) :
    wakeRank { s with due := d } ≤ wakeRank s := by
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s hown hd
  rw [wakeRank_eq_core, wakeRank_eq_core]
  have hcore : coreWakeRank { s with due := d } = coreWakeRank s := rfl
  have huz : unheldZeroLive { s with due := d } = unheldZeroLive s := rfl
  have hnd : pureNextDue { s with due := d } = pureNextDue s := rfl
  have harp : pureExactArpDue { s with due := d } = pureExactArpDue s := rfl
  rw [hcore, huz, hnd, harp]
  dsimp only
  rw [hd_eq]
  have h0 : (if pureNextDue s < pureNextDue s then 1 else 0) = 0 := by simp
  rw [h0]; omega

/-- Under `StateInv`, `s.due.val ≤ pureNextDue s`. -/
theorem due_le_pureNextDue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    s.due.val ≤ pureNextDue s := by
  obtain ⟨d, hd, -, hwit⟩ := next_due_spec s inv.own_len_le
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s inv.own_len_le hd
  rw [← hd_eq]
  rcases hwit with rfl | ⟨i, hi, o, ho, hst, rfl⟩ | ⟨n, hn, hnz, rfl | ⟨hwn, hdv⟩⟩ | ⟨r, hr, hnz, rfl⟩
  · exact inv.due_bound.1
  · exact inv.due_bound.2.1 i hi o ho hst
  · exact (inv.due_bound.2.2.1 n hn hnz).1
  · rw [hdv]; exact (inv.due_bound.2.2.1 n hn hnz).2 hwn
  · exact inv.due_bound.2.2.2 r hr hnz

/-- When `s` is post-timers quiet at `s.now < U64.max / 2` and `nd_ready_len Mem s s.now = ok 0#usize`,
`s.now.val < pureNextDue s`. -/
theorem lt_pureNextDue_of_quiet_and_zero_ready {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hhalf : s.now.val < U64.max / 2)
    (hnd0 : discovery.Link.nd_ready_len Mem s s.now = ok 0#usize)
    (hown : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val = 0 ∨ s.now.val < o.last.val + s.nd.retrans_ms.val)
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 →
      (n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
      (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s.now.val < n.since.val + s.nd.retrans_ms.val) ∧
      (n.want_ns ≠ .Nothing →
        (∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
        s.now.val < whenReady (whenMax s.nd.ns_unheld n.last_ns) s.nd.retrans_ms.val))
    (hrtr : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 →
      s.now.val < r.since.val + r.lifetime_ms.val)
    (hrs : s.nd.solicit_at ≠ core.num.U64.MAX → s.nd.solicitations = 0#u8 →
      s.nd.solicit_at.val ≤ s.now.val → s.now.val < s.nd.enabled_at.val + 1001) :
    s.now.val < pureNextDue s := by
  have hmax_nat := u64_max_nat
  have hlt_m1 : s.now.val < U64.max - 1 := by omega
  obtain ⟨len, dad, ns, src, rs, hdad, hns, hsrc, hrs_ok, hlen_ok, -, -, -, -, -, hiff0⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  rw [hnd0, ok.injEq] at hlen_ok; subst hlen_ok
  obtain ⟨hdad_eq, hns_eq, hrs_eq⟩ := hiff0.mp rfl
  obtain ⟨dad', hdad', -, -, hdad_prev⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  rw [hdad, ok.injEq] at hdad'; subst hdad'
  obtain ⟨ns', src', hsrc', hns', -, -, hns_none⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
  rw [hns, ok.injEq] at hns'; subst hns'
  rw [hsrc, ok.injEq] at hsrc'; subst hsrc'
  obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
  rw [hrs_ok, ok.injEq] at hrs'; subst hrs'
  obtain ⟨d, hd, -, hwit⟩ := next_due_spec s inv.own_len_le
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s inv.own_len_le hd
  rw [← hd_eq]
  rcases hwit with rfl | ⟨i, hi, o, ho, hst, rfl⟩ | ⟨n, hn, hnz, rfl | ⟨hwn, hdv⟩⟩ | ⟨r, hr, hnz, rfl⟩
  · -- Witness 1: `d = s.nd.solicit_at`
    by_cases hmax : s.nd.solicit_at = core.num.U64.MAX
    · have : s.nd.solicit_at.val = U64.max := by rw [hmax]; exact u64_max_val
      omega
    · by_contra hle
      have hle' : s.nd.solicit_at.val ≤ s.now.val := by omega
      have hpred : LinkLayerNdWire.rsReadyPred s s.now := by
        rcases hsol hmax with ⟨hs0, hsa⟩ | ⟨hpos, hlt3, l, hl, hsa⟩
        · have hs0_val : s.nd.solicitations.val = 0 := by rw [hs0]; rfl
          have hlt1001 := hrs hmax hs0 hle'
          unfold activeAt at hsa
          exact ⟨hmax, by omega, Or.inl ⟨hs0, by omega, by omega⟩⟩
        · have hsne : s.nd.solicitations ≠ 0#u8 := fun h0 => by
            have : s.nd.solicitations.val = 0 := by rw [h0]; rfl
            omega
          unfold activeAt at hsa
          exact ⟨hmax, hlt3, Or.inr ⟨hsne, by rw [hl]; omega⟩⟩
      have htrue := hrs_iff.mpr hpred
      rw [hrs_eq] at htrue; cases htrue
  · -- Witness 2: tentative own address `o.deadline`
    have hdad_not := hdad_prev i (by rw [hdad_eq]; exact hi) o ho
    have htr1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
    obtain ⟨hsent_le, -, -, hsent0, hsent1⟩ := inv.own_dad_inv i hi o ho hst
    by_cases h0 : o.dad.sent.val = 0
    · have hnp : ¬ LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o :=
        fun hp => hdad_not ⟨hst, by omega, Or.inl h0, hp⟩
      unfold LinkLayerNdWire.dadRefusedPassed at hnp
      push Not at hnp
      obtain ⟨t, ht, hlt⟩ := hnp
      obtain ⟨-, hdl⟩ := hsent0 h0
      rw [hdl]; simp only [activeAt, ownRetryAt, ht]; omega
    · have hs1 : o.dad.sent.val = 1 := by omega
      obtain ⟨-, -, hdl⟩ := hsent1 hs1
      rcases hown i hi o ho hst with h0' | hlt
      · exact absurd h0' h0
      · rw [hdl]; unfold activeAt; omega
  · -- Witness 3a: cache entry `n.deadline`
    have hdl := (inv.cache_fields n hn hnz).2.2.2.2.2.2.2.2.1
    obtain ⟨c1, c2, c3, -⟩ := hcache n hn hnz
    rw [hdl]
    cases hrc : n.entry.reach with
    | Stale => simp only [cacheDeadline, hrc]; omega
    | Reachable =>
      simp only [cacheDeadline, hrc]; unfold activeAt
      have := c1 hrc; omega
    | Delay =>
      simp only [cacheDeadline, hrc]; unfold activeAt
      have := c2 hrc; omega
    | Incomplete =>
      cases hwn : n.want_ns with
      | Nothing =>
        simp only [cacheDeadline, hrc, hwn]; unfold activeAt
        have := c3 (Or.inl hrc) hwn; omega
      | Multicast | Unicast => simp only [cacheDeadline, hrc, hwn]; omega
    | Probe =>
      cases hwn : n.want_ns with
      | Nothing =>
        simp only [cacheDeadline, hrc, hwn]; unfold activeAt
        have := c3 (Or.inr hrc) hwn; omega
      | Multicast | Unicast => simp only [cacheDeadline, hrc, hwn]; omega
  · -- Witness 3b: NS pacing deadline for `n` with `n.want_ns ≠ .Nothing`
    rw [hdv]; unfold activeAt
    obtain ⟨-, -, -, c4⟩ := hcache n hn hnz
    rcases c4 hwn with ⟨asrc, hasrc, hasrc_ne⟩ | hlt_ns
    · rw [hsrc, ok.injEq] at hasrc; subst hasrc
      rcases hns_none hns_eq with h0 | hnone_ns
      · exact absurd h0 hasrc_ne
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hnotp := hnone_ns j hj8 _ (List.getElem?_eq_getElem hj)
        unfold LinkLayerNdWire.nsReadyPred at hnotp
        cases hwm : whenMax s.nd.ns_unheld (s.nd.cache.val[j]'hj).last_ns with
        | Never => exfalso; exact hnotp ⟨hnz, hwn, by rw [hwm]; trivial⟩
        | At t =>
          simp only [whenReady]
          by_contra hle_t
          exact hnotp ⟨hnz, hwn, by rw [hwm]; omega⟩
    · omega
  · -- Witness 4: router `r.until`
    have hrf := (inv.routers_fields r hr hnz).2
    have hlt_r := hrtr r hr hnz
    rw [hrf]; unfold activeAt; omega

/-- `prepare Mem s now` always succeeds from a `StateInv` state. -/
theorem prepare_exec_exists {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (now : U64) :
    ∃ o s', Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (o, s') := by
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hle1 : s.now.val ≤ now1.val := by
    dsimp only [now1]; split_ifs with h
    · have : s.now.val < now.val := h; omega
    · exact le_refl _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance_spec, Std.bind_ok]
  change ∃ o s', (do
    let self2 ← if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 s1.now else ok self2
    let ready ← discovery.Link.ready_owed_offset Mem self3
    if ready = self3.owed_len then
      if s1.now >= self3.due then do
        let len ← discovery.Link.nd_ready_len Mem self3 s1.now
        if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
        else do
          let i ← discovery.Link.next_due Mem self3
          if s1.now < self3.arp_due then ok (none, { self3 with due := i })
          else Link.request_header Mem { self3 with due := i }
      else if s1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
    else do
      let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
      let idx ← ring_at self3.owed_start ready (Slice.len sl)
      let o ← Slice.index_usize sl idx
      let i1 ← Link.owed_len_of Mem o
      ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (o, s')
  have hs2 : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      s2.now = s1.now ∧ StateInv c s2 q2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, htm, -, -, hnow2, -, -, hinv2⟩ := timers_spec inv1 hge
      exact ⟨s2, q2, by rw [ite_eq_left hge]; exact htm, hnow2, hinv2⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hge], rfl, inv1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, inv2⟩ := hs2
  rw [hs2_exec, Std.bind_ok]
  have hs3 : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, hpr, -, -, -, -, -, -, -, inv3⟩ := prune_owed_spec inv2
      exact ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, inv3⟩
    · exact ⟨s2, q2, by rw [ite_eq_right hpos], inv2⟩
  obtain ⟨s3, q3, hs3_exec, inv3⟩ := hs3
  rw [hs3_exec, Std.bind_ok]
  obtain ⟨ready, hready, hready_le, -, -⟩ := LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  rw [hready, Std.bind_ok]
  by_cases hreq_len : ready = s3.owed_len
  · rw [ite_eq_left hreq_len]
    by_cases hge3 : s1.now >= s3.due
    · rw [ite_eq_left hge3]
      obtain ⟨len, _, _, _, _, -, -, -, -, hlen_ok, -, -, -, -, -, -⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      rw [hlen_ok, Std.bind_ok]
      by_cases hpos_l : len > 0#usize
      · rw [ite_eq_left hpos_l]; exact ⟨_, _, rfl⟩
      · rw [ite_eq_right hpos_l]
        obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, Std.bind_ok]
        by_cases ha : s1.now < s3.arp_due
        · rw [ite_eq_left ha]; exact ⟨_, _, rfl⟩
        · rw [ite_eq_right ha]
          have inv3d : StateInv c { s3 with due := d } q3 := { inv3 with due_bound := hdb_d }
          obtain ⟨o, s', hreq, -, -, -, -⟩ := request_header_spec inv3d
          exact ⟨o, s', hreq⟩
    · rw [ite_eq_right hge3]
      by_cases ha : s1.now < s3.arp_due
      · rw [ite_eq_left ha]; exact ⟨_, _, rfl⟩
      · rw [ite_eq_right ha]
        obtain ⟨o, s', hreq, -, -, -, -⟩ := request_header_spec inv3
        exact ⟨o, s', hreq⟩
  · rw [ite_eq_right hreq_len]
    have hlen8 : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_len (UScalar.eq_of_val_eq e)
      omega
    have hready8 : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt hready8 (by decide)
    have hidx8 : idx.val < 8 := by
      have : idx.val = (s3.owed_start.val + ready.val) % 8 := by simpa using hidxv
      omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok]
    exact ⟨_, _, rfl⟩

/-- `pureNextDue` is unchanged when all `nd` fields that contribute to `next_due` are equal. -/
private theorem pureNextDue_eq_of_nd_fields {s1 s2 : ArrayLink}
    (h1 : s1.nd.own = s2.nd.own) (h2 : s1.nd.own_len = s2.nd.own_len)
    (h3 : s1.nd.cache = s2.nd.cache) (h4 : s1.nd.routers = s2.nd.routers)
    (h5 : s1.nd.ns_unheld = s2.nd.ns_unheld) (h6 : s1.nd.retrans_ms = s2.nd.retrans_ms)
    (h7 : s1.nd.solicit_at = s2.nd.solicit_at) :
    pureNextDue s1 = pureNextDue s2 := by
  unfold pureNextDue
  rw [h1, h2, h3, h4, h5, h6, h7]

/-- Progress across a finite wake step: after `prepare Mem s now = ok (none, s')` and
`pull Mem s' now = ok (.Nothing, s'')` with `wake Mem s' = ok w`, `w.val ≠ U64.max`, and
`max s.now.val now.val < U64.max / 2`, we have `max s.now.val now.val < w.val` and stepping
`prepare Mem s' w = ok (o'', s3)` either produces a header, queues an up-event, or strictly
decreases `wakeRank`. -/
theorem wake_step_progress {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (now : U64) (s' s'' : ArrayLink) (w : U64)
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = ok (none, s'))
    (hpull : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s' now = ok (.Nothing, s''))
    (hwake : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hhalf : max s.now.val now.val < U64.max / 2) :
    max s.now.val now.val < w.val ∧
      ∃ o'' s3, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨
          (∃ x s4, Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s3 = ok w'' ∧
            w''.val = U64.max ∧
            Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s3 w = ok (.Nothing, s4)) ∨
          wakeRank s3 < wakeRank s') := by
  -- Phase A: Analyze `prepare Mem s now = ok (none, s')` to get `StateInv c s' q'`, `SolicitAtInv s'`,
  -- `s'.now.val = max s.now.val now.val`, `s'.now.val < s'.due.val`, `s'.now.val < s'.arp_due.val`,
  -- `s'.owed_up_len = 0#usize`, and `ready_owed_offset s' = ok s'.owed_len`.
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val now.val := by
    dsimp only [now1]; split_ifs with h
    · have : s.now.val < now.val := h; omega
    · have : ¬ (s.now.val < now.val) := h; omega
  have hle1 : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle1
  have hsol1 : SolicitAtInv s1 := hsol
  have hhalf1 : s1.now.val < U64.max / 2 := by change now1.val < _; rw [hnow1_val]; exact hhalf
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep
  rw [advance_spec, Std.bind_ok] at hprep
  change (do
    let self2 ← if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1
    let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 s1.now else ok self2
    let ready ← discovery.Link.ready_owed_offset Mem self3
    if ready = self3.owed_len then
      if s1.now >= self3.due then do
        let len ← discovery.Link.nd_ready_len Mem self3 s1.now
        if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
        else do
          let i ← discovery.Link.next_due Mem self3
          if s1.now < self3.arp_due then ok (none, { self3 with due := i })
          else Link.request_header Mem { self3 with due := i }
      else if s1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
    else do
      let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
      let idx ← ring_at self3.owed_start ready (Slice.len sl)
      let o ← Slice.index_usize sl idx
      let i1 ← Link.owed_len_of Mem o
      ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (none, s') at hprep
  -- Step A1: `timers` on `s1`
  have hs2_ex : ∃ s2 q2,
      (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
      s2.now = s1.now ∧ s1.owed_up_len.val ≤ s2.owed_up_len.val ∧
      SolicitAtInv s2 ∧
      (s1.now.val < s1.due.val → s2 = s1) ∧
      (s1.due.val ≤ s1.now.val →
        (∀ i < s2.nd.own_len.val, ∀ o, s2.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s2.now.val < o.last.val + s2.nd.retrans_ms.val) ∧
        (∀ n ∈ s2.nd.cache.val, n.address ≠ 0#u128 →
          (n.entry.reach = .Reachable → s2.now.val < n.since.val + s2.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s2.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s2.now.val < n.since.val + s2.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem s2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
        (∀ r ∈ s2.nd.routers.val, r.address ≠ 0#u128 → s2.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s2.nd.solicit_at ≠ core.num.U64.MAX → s2.nd.solicitations = 0#u8 →
          s2.nd.solicit_at.val ≤ s2.now.val → s2.now.val < s2.nd.enabled_at.val + 1001)) ∧
      StateInv c s2 q2 := by
    by_cases hge : s1.due ≤ s1.now
    · obtain ⟨s2, _, q2, htm, -, -, -, -, -, hinv2⟩ := timers_spec inv1 hge
      obtain ⟨hnow2, -, -, -, -, -, hup2, -, -, hsol2, qo2, qc2, qr2, qrs2, -, -⟩ := timers_rank_post inv1 hge htm
      exact ⟨s2, q2, by rw [ite_eq_left hge]; exact htm, hnow2, hup2, hsol2 hsol1,
        fun hlt => by have : s1.due.val ≤ s1.now.val := hge; omega, fun _ => ⟨qo2, qc2, qr2, qrs2⟩, hinv2⟩
    · exact ⟨s1, q.at now1.val, by rw [ite_eq_right hge], rfl, le_refl _, hsol1, fun _ => rfl,
        fun hle => by exfalso; exact hge hle, inv1⟩
  obtain ⟨s2, q2, hs2_exec, hs2_now, hs2_up, hsol2, hs2_lt, hs2_quiet, inv2⟩ := hs2_ex
  rw [hs2_exec, Std.bind_ok] at hprep
  -- Step A2: `prune_owed` on `s2`
  have hs3_ex : ∃ s3 q3,
      (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
      s3.now = s1.now ∧ s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
      SolicitAtInv s3 ∧
      ((∀ i < s3.nd.own_len.val, ∀ o, s3.nd.own.val[i]? = some o → o.state = .Tentative →
          o.dad.sent.val = 0 ∨ s3.now.val < o.last.val + s3.nd.retrans_ms.val) ∧
        (∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 →
          (n.entry.reach = .Reachable → s3.now.val < n.since.val + s3.nd.reachable_ms.val) ∧
          (n.entry.reach = .Delay → s3.now.val < n.since.val + 5000) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
            s3.now.val < n.since.val + s3.nd.retrans_ms.val) ∧
          (n.want_ns ≠ .Nothing →
            (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
            s3.now.val < whenReady (whenMax s3.nd.ns_unheld n.last_ns) s3.nd.retrans_ms.val)) ∧
        (∀ r ∈ s3.nd.routers.val, r.address ≠ 0#u128 → s3.now.val < r.since.val + r.lifetime_ms.val) ∧
        (s3.nd.solicit_at ≠ core.num.U64.MAX → s3.nd.solicitations = 0#u8 →
          s3.nd.solicit_at.val ≤ s3.now.val → s3.now.val < s3.nd.enabled_at.val + 1001)) ∧
      StateInv c s3 q3 := by
    by_cases hpos : s2.owed_len > 0#usize
    · obtain ⟨s3, _, q3, hpr, -, -, -, -, -, -, -, inv3⟩ := prune_owed_spec inv2
      obtain ⟨hnow3, -, -, -, -, -, hup3, -, hsol3, -, hlt3, hge3⟩ := prune_owed_rank_post inv2 hpr
      refine ⟨s3, q3, by rw [ite_eq_left hpos, ← hs2_now]; exact hpr, hnow3.trans hs2_now, hup3, hsol3 hsol2, ?_, inv3⟩
      by_cases hd2 : s2.due.val ≤ s2.now.val
      · obtain ⟨qo, qc, qr, qrs⟩ := hge3 hd2
        exact ⟨qo, fun n hn hnz => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩, qr, qrs⟩
      · have hlt2 : s2.now.val < s2.due.val := by omega
        obtain ⟨ho3, hol3, hrtr3, hret3, hrch3, hsa3, hsols3, hea3, -, -, hcm3, hnsm3⟩ := hlt3 hlt2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi o ho hst
          rw [hol3] at hi; rw [ho3] at ho; rw [hnow3, hret3]
          obtain ⟨hsle, -, -, -, hs1⟩ := inv2.own_dad_inv i hi o ho hst
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s2.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz
          rcases hcm3 n hn hnz with hn2 | ⟨hrc, hsn, hwn, asrc, hasrc, hne⟩
          · have hcf2 := inv2.cache_fields n hn2 hnz
            have hdb2 := inv2.due_bound.2.2.1 n hn2 hnz
            have hdl2 := hcf2.2.2.2.2.2.2.2.2.1
            rw [hnow3, hret3, hrch3]
            refine ⟨fun hr => ?_, fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + s2.nd.reachable_ms.val := hdl2 ▸ Nat.min_le_left _ _
              omega
            · simp only [cacheDeadline, hr] at hdl2
              have : n.deadline.val ≤ n.since.val + 5000 := hdl2 ▸ Nat.min_le_left _ _
              omega
            · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl2 <;>
                have : n.deadline.val ≤ n.since.val + s2.nd.retrans_ms.val := hdl2 ▸ Nat.min_le_left _ _ <;> omega
            · right
              have hdb_ns := hdb2.2 hwn
              have hmin : activeAt (whenReady (whenMax s2.nd.ns_unheld n.last_ns) s2.nd.retrans_ms.val) ≤
                  whenReady (whenMax s2.nd.ns_unheld n.last_ns) s2.nd.retrans_ms.val := Nat.min_le_left _ _
              have hmono := hnsm3 n.last_ns
              rw [hret3] at hmono
              omega
          · refine ⟨(fun h => by rw [hrc] at h; cases h), (fun h => by rw [hrc] at h; cases h),
              (fun _ h => by rw [hwn] at h; cases h), (fun _ => Or.inl ⟨asrc, hasrc, hne⟩)⟩
        · intro r hr hnz
          rw [hrtr3] at hr; rw [hnow3]
          have hrf := (inv2.routers_fields r hr hnz).2
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hmin : r.until.val ≤ r.since.val + r.lifetime_ms.val := hrf ▸ Nat.min_le_left _ _
          omega
        · intro _ _ hle
          rw [hsa3, hnow3] at hle
          have hdb := inv2.due_bound.1
          omega
    · refine ⟨s2, q2, by rw [ite_eq_right hpos], hs2_now, le_refl _, hsol2, ?_, inv2⟩
      by_cases hd1 : s1.due.val ≤ s1.now.val
      · obtain ⟨qo, qc, qr, qrs⟩ := hs2_quiet hd1
        exact ⟨qo, fun n hn hnz => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩, qr, qrs⟩
      · have hs2_s1 : s2 = s1 := hs2_lt (by omega)
        subst hs2_s1
        have hlt1 : s1.now.val < s1.due.val := by omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i hi o ho hst
          obtain ⟨hsle, -, -, -, hs1⟩ := inv2.own_dad_inv i hi o ho hst
          by_cases h0 : o.dad.sent.val = 0
          · exact Or.inl h0
          · right
            have h1 : o.dad.sent.val = 1 := by omega
            obtain ⟨-, -, hdl⟩ := hs1 h1
            have hdb := inv2.due_bound.2.1 i hi o ho hst
            have hmin : o.deadline.val ≤ o.last.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
        · intro n hn hnz
          have hcf := inv2.cache_fields n hn hnz
          have hdb := inv2.due_bound.2.2.1 n hn hnz
          have hdl := hcf.2.2.2.2.2.2.2.2.1
          refine ⟨fun hr => ?_, fun hr => ?_, fun hr hwn => ?_, fun hwn => ?_⟩
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + s1.nd.reachable_ms.val := hdl ▸ Nat.min_le_left _ _
            omega
          · simp only [cacheDeadline, hr] at hdl
            have : n.deadline.val ≤ n.since.val + 5000 := hdl ▸ Nat.min_le_left _ _
            omega
          · rcases hr with hr | hr <;> simp only [cacheDeadline, hr, hwn] at hdl <;>
              have : n.deadline.val ≤ n.since.val + s1.nd.retrans_ms.val := hdl ▸ Nat.min_le_left _ _ <;> omega
          · right
            have hdb_ns := hdb.2 hwn
            have hmin : activeAt (whenReady (whenMax s1.nd.ns_unheld n.last_ns) s1.nd.retrans_ms.val) ≤
                whenReady (whenMax s1.nd.ns_unheld n.last_ns) s1.nd.retrans_ms.val := Nat.min_le_left _ _
            omega
        · intro r hr hnz
          have hrf := (inv2.routers_fields r hr hnz).2
          have hdb := inv2.due_bound.2.2.2 r hr hnz
          have hmin : r.until.val ≤ r.since.val + r.lifetime_ms.val := hrf ▸ Nat.min_le_left _ _
          omega
        · intro _ _ hle
          have hdb := inv2.due_bound.1; omega
  obtain ⟨s3, q3, hs3_exec, hs3_now, hs3_up, hsol3, hs3_quiet, inv3⟩ := hs3_ex
  rw [hs3_exec, Std.bind_ok] at hprep
  -- Step A3: `ready_owed_offset` on `s3`
  obtain ⟨ready, hready, hready_le, -, -⟩ := LinkLayerNdCore.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  rw [hready, Std.bind_ok] at hprep
  have hreq_len : ready = s3.owed_len := by
    by_contra hne
    rw [ite_eq_right hne] at hprep
    have hlen8 : s3.owed.to_slice.len = 8#usize := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
      omega
    have hready8 : ready.val < 8 := by have := inv3.owed_len_le; omega
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize inv3.owed_start_lt hready8 (by decide)
    have hidx8 : idx.val < 8 := by
      have : idx.val = (s3.owed_start.val + ready.val) % 8 := by simpa using hidxv
      omega
    obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
    obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
    simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep
    cases hprep.1
  rw [ite_eq_left hreq_len] at hprep
  -- Step A4: Finish `prepare Mem s now` to get `inv'`, `hsol'`, `s'.now < s'.arp_due`, `s'.now < s'.due`
  have hfin_a : StateInv c s' q3 ∧ s' = { s3 with due := s'.due, arp_due := s'.arp_due } ∧
      s'.now.val < s'.arp_due.val ∧
      (s3.now.val < s3.due.val → s'.due = s3.due) ∧
      (s3.due.val ≤ s3.now.val → discovery.Link.nd_ready_len Mem s3 s1.now = ok 0#usize ∧ s'.due.val = pureNextDue s3) := by
    have hreq_branch : ∀ (t : ArrayLink) (invt : StateInv c t q3),
        t = { s3 with due := t.due } →
        (if s1.now < s3.arp_due then ok (none, t) else Link.request_header Mem t) = ok (none, s') →
        StateInv c s' q3 ∧ s' = { s3 with due := t.due, arp_due := s'.arp_due } ∧ s'.now.val < s'.arp_due.val := by
      intro t invt ht hbr
      have ht_now : t.now = s1.now := by rw [ht, hs3_now]
      by_cases ha : s1.now < s3.arp_due
      · rw [ite_eq_left ha, ok.injEq, Prod.mk.injEq] at hbr
        have hs'_t : s' = t := hbr.2.symm
        subst hs'_t
        refine ⟨invt, by rw [ht], ?_⟩
        rw [ht_now]
        have : s'.arp_due = s3.arp_due := by rw [ht]
        rw [this]; exact ha
      · rw [ite_eq_right ha] at hbr
        obtain ⟨o, s_r, hreq_sp, hs_r_eq, inv_r, -, hnone_r⟩ := request_header_spec invt
        rw [hreq_sp, ok.injEq, Prod.mk.injEq] at hbr
        obtain ⟨ho_eq, hs'_r⟩ := hbr
        subst hs'_r
        have hlt_a := (hnone_r ho_eq).1 (by rw [ht_now]; exact hhalf1)
        refine ⟨inv_r, by rw [hs_r_eq, ht], by rw [hs_r_eq]; exact hlt_a⟩
    by_cases hge3 : s1.now >= s3.due
    · rw [ite_eq_left hge3] at hprep
      obtain ⟨len, _, _, _, _, -, -, -, -, hlen_ok, -, -, -, -, -, -⟩ := LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      rw [hlen_ok, Std.bind_ok] at hprep
      by_cases hpos_l : len > 0#usize
      · rw [ite_eq_left hpos_l, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
      · rw [ite_eq_right hpos_l] at hprep
        have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
        obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec s3 inv3.own_len_le
        rw [hd, Std.bind_ok] at hprep
        have inv3d : StateInv c { s3 with due := d } q3 := { inv3 with due_bound := hdb_d }
        obtain ⟨inv', hs'_eq, hlt_a⟩ := hreq_branch { s3 with due := d } inv3d rfl hprep
        have hdue_d : s'.due = d := by rw [hs'_eq]
        refine ⟨inv', by rw [← hdue_d] at hs'_eq; exact hs'_eq, hlt_a,
          fun hlt => by exfalso; rw [hs3_now] at hlt; have : s3.due.val ≤ s1.now.val := hge3; omega,
          fun _ => ⟨hlen0 ▸ hlen_ok, by rw [hdue_d]; exact next_due_eq_pureNextDue s3 inv3.own_len_le hd⟩⟩
    · rw [ite_eq_right hge3] at hprep
      obtain ⟨inv', hs'_eq, hlt_a⟩ := hreq_branch s3 inv3 rfl hprep
      have hdue_3 : s'.due = s3.due := by rw [hs'_eq]
      exact ⟨inv', by rw [← hdue_3] at hs'_eq; exact hs'_eq, hlt_a, fun _ => hdue_3,
        fun hle => by exfalso; apply hge3; rw [← hs3_now]; exact hle⟩
  obtain ⟨inv', hs'_eq3, hs'_lt_arp, hs'_due_lt, hs'_due_ge⟩ := hfin_a
  have hs'_now : s'.now = s1.now := by rw [hs'_eq3, hs3_now]
  have hs'_now_val : s'.now.val = max s.now.val now.val := by rw [hs'_now]; exact hnow1_val
  have hsol' : SolicitAtInv s' := by unfold SolicitAtInv; rw [hs'_eq3]; exact hsol3
  have hnow_le' : now.val ≤ s'.now.val := by rw [hs'_now_val]; exact le_max_right _ _
  have hup0' : s'.owed_up_len = 0#usize := owed_up_zero_of_pull_nothing inv' hnow_le' hpull
  have hs'_lt_due : s'.now.val < s'.due.val := by
    by_cases hlt3 : s3.now.val < s3.due.val
    · rw [hs'_due_lt hlt3, hs'_now, ← hs3_now]; exact hlt3
    · obtain ⟨hnd0, hdue_eq⟩ := hs'_due_ge (by omega)
      obtain ⟨qo, qc, qr, qrs⟩ := hs3_quiet
      rw [hdue_eq, hs'_now, ← hs3_now]
      exact lt_pureNextDue_of_quiet_and_zero_ready inv3 hsol3 (by rw [hs3_now]; exact hhalf1)
        (by rw [hs3_now]; exact hnd0) qo qc qr qrs
  -- Evaluate `wake Mem s' = ok w`
  obtain ⟨off', w', hoff', hwake', -, hw'_eq, -⟩ := wake_eval s' inv'.owed_start_lt inv'.owed_len_le
  change linkLayer.wake s' = ok w at hwake
  rw [hwake, ok.injEq] at hwake'; subst hwake'
  have hoff'_eq : off' = s'.owed_len := by
    have hsame : discovery.Link.ready_owed_offset Mem s' = discovery.Link.ready_owed_offset Mem s3 := by
      unfold discovery.Link.ready_owed_offset
      have h1 : s'.owed = s3.owed := by rw [hs'_eq3]
      have h2 : s'.owed_start = s3.owed_start := by rw [hs'_eq3]
      have h3 : s'.owed_len = s3.owed_len := by rw [hs'_eq3]
      rw [h1, h2, h3]
    rw [hsame, hready, ok.injEq] at hoff'
    have h3 : s'.owed_len = s3.owed_len := by rw [hs'_eq3]
    rw [h3, ← hoff', hreq_len]
  have hw_min : w = (if s'.arp_due < s'.due then s'.arp_due else s'.due) := by
    rw [hw'_eq, hoff'_eq, hup0']
    have hf1 : ¬ (s'.owed_len < s'.owed_len) := fun h => by have : s'.owed_len.val < s'.owed_len.val := h; omega
    have hf2 : ¬ (0#usize > 0#usize) := fun h => by have : 0 < 0 := h; omega
    simp [hf1, hf2]
  have hlt_w : max s.now.val now.val < w.val := by
    rw [← hs'_now_val, hw_min]
    split_ifs <;> assumption
  refine ⟨hlt_w, ?_⟩
  -- Phase B: Run `prepare Mem s' w = ok (o'', s_fin)`
  obtain ⟨o'', s_fin, hprep_w⟩ := prepare_exec_exists inv' w
  refine ⟨o'', s_fin, hprep_w, ?_⟩
  cases ho'' : o'' with
  | some _ => exact Or.inl rfl
  | none =>
    rw [ho''] at hprep_w
    -- Analyze `prepare Mem s' w = ok (none, s_fin)` step by step
    let t1 : ArrayLink := { s' with now := w }
    have hlt_s'_w : s'.now.val < w.val := by rw [hs'_now_val]; exact hlt_w
    have hgt_w : w > s'.now := hlt_s'_w
    have inv_t1 : StateInv c t1 (q3.at w.val) := inv'.tick w (le_of_lt hlt_s'_w)
    have hsol_t1 : SolicitAtInv t1 := hsol'
    have hrk_t1 : wakeRank t1 ≤ wakeRank s' := wakeRank_advance_le s' w (le_of_lt hlt_s'_w)
    have hprep_w' := hprep_w
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at hprep_w'
    rw [advance_spec, Std.bind_ok, ite_eq_left hgt_w] at hprep_w'
    change (do
      let self2 ← if t1.now >= t1.due then discovery.Link.timers Mem t1 t1.now else ok t1
      let self3 ← if self2.owed_len > 0#usize then discovery.Link.prune_owed Mem self2 t1.now else ok self2
      let ready ← discovery.Link.ready_owed_offset Mem self3
      if ready = self3.owed_len then
        if t1.now >= self3.due then do
          let len ← discovery.Link.nd_ready_len Mem self3 t1.now
          if len > 0#usize then ok (some ({ len, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)
          else do
            let i ← discovery.Link.next_due Mem self3
            if t1.now < self3.arp_due then ok (none, { self3 with due := i })
            else Link.request_header Mem { self3 with due := i }
        else if t1.now < self3.arp_due then ok (none, self3) else Link.request_header Mem self3
      else do
        let sl ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref self3.owed
        let idx ← ring_at self3.owed_start ready (Slice.len sl)
        let o ← Slice.index_usize sl idx
        let i1 ← Link.owed_len_of Mem o
        ok (some ({ len := i1, requested := (), least := 0#usize } : fictionet_core.layer.Header fictionet_interface_frames.Device), self3)) = ok (none, s_fin) at hprep_w'
    -- Step B1: `timers` on `t1`
    have ht2_ex : ∃ t2 qt2,
        (if t1.now >= t1.due then discovery.Link.timers Mem t1 t1.now else ok t1) = ok t2 ∧
        t2.now = w ∧ wakeRank t2 ≤ wakeRank t1 ∧ SolicitAtInv t2 ∧
        t2.addresses_len = t1.addresses_len ∧ t2.neighbours = t1.neighbours ∧
        t2.keep_ms = t1.keep_ms ∧ t2.unheld_since = t1.unheld_since ∧
        t2.arp_due = t1.arp_due ∧
        (t1.due.val ≤ w.val → t2.due.val = pureNextDue t2) ∧
        (t1.due.val ≤ w.val → t1.due.val < pureNextDue t1 → wakeRank t2 < wakeRank t1) ∧
        (t1.due.val ≤ w.val → wakeRank t2 = wakeRank t1 →
          t2.nd.own = t1.nd.own ∧ t2.nd.own_len = t1.nd.own_len ∧
          t2.nd.cache = t1.nd.cache ∧ t2.nd.routers = t1.nd.routers ∧
          t2.nd.ns_unheld = t1.nd.ns_unheld ∧ t2.nd.retrans_ms = t1.nd.retrans_ms ∧
          t2.nd.solicit_at = t1.nd.solicit_at) ∧
        (t1.due.val ≤ w.val →
          (∀ i < t2.nd.own_len.val, ∀ o, t2.nd.own.val[i]? = some o → o.state = .Tentative →
            o.dad.sent.val = 0 ∨ t2.now.val < o.last.val + t2.nd.retrans_ms.val) ∧
          (∀ n ∈ t2.nd.cache.val, n.address ≠ 0#u128 →
            (n.entry.reach = .Reachable → t2.now.val < n.since.val + t2.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → t2.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
              t2.now.val < n.since.val + t2.nd.retrans_ms.val) ∧
            (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem t2.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
          (∀ r ∈ t2.nd.routers.val, r.address ≠ 0#u128 → t2.now.val < r.since.val + r.lifetime_ms.val) ∧
          (t2.nd.solicit_at ≠ core.num.U64.MAX → t2.nd.solicitations = 0#u8 →
            t2.nd.solicit_at.val ≤ t2.now.val → t2.now.val < t2.nd.enabled_at.val + 1001)) ∧
        StateInv c t2 qt2 := by
      by_cases hge : t1.due ≤ t1.now
      · obtain ⟨t2, _, qt2, htm, -, -, -, -, -, inv_t2⟩ := timers_spec inv_t1 hge
        obtain ⟨hnow2, ha2, hnb2, hkm2, huh2, had2, -, hdue2, hrk2, hsol2, qo2, qc2, qr2, qrs2, hstr2, heq2⟩ :=
          timers_rank_post inv_t1 hge htm
        refine ⟨t2, qt2, by rw [ite_eq_left hge]; exact htm, hnow2, hrk2, hsol2 hsol_t1,
          ha2, hnb2, hkm2, huh2, had2, fun _ => hdue2, fun _ hlt => hstr2 (Or.inl hlt),
          fun _ hwk => let ⟨f1, f2, f3, f4, f5, f6, _, f8, _, _, _, _⟩ := heq2 hwk; ⟨f1, f2, f3, f4, f5, f6, f8⟩,
          fun _ => ⟨qo2, qc2, qr2, qrs2⟩, inv_t2⟩
      · exact ⟨t1, q3.at w.val, by rw [ite_eq_right hge], rfl, le_refl _, hsol_t1,
          rfl, rfl, rfl, rfl, rfl,
          fun hle => by exfalso; exact hge hle,
          fun hle => by exfalso; exact hge hle,
          fun hle => by exfalso; exact hge hle,
          fun hle => by exfalso; exact hge hle, inv_t1⟩
    obtain ⟨t2, qt2, ht2_exec, ht2_now, hrk_t2, hsol_t2, ha_t2, hnb_t2, hkm_t2, huh_t2, had_t2,
      hdue_t2, hstr_t2, heq_t2, hq_t2, inv_t2⟩ := ht2_ex
    rw [ht2_exec, Std.bind_ok] at hprep_w'
    -- Step B2: `prune_owed` on `t2`
    have ht3_ex : ∃ t3 qt3,
        (if t2.owed_len > 0#usize then discovery.Link.prune_owed Mem t2 t1.now else ok t2) = ok t3 ∧
        t3.now = w ∧ wakeRank t3 ≤ wakeRank t2 ∧ SolicitAtInv t3 ∧
        t3.addresses_len = t2.addresses_len ∧ t3.neighbours = t2.neighbours ∧
        t3.keep_ms = t2.keep_ms ∧ t3.unheld_since = t2.unheld_since ∧
        t3.arp_due = t2.arp_due ∧
        (wakeRank t3 = wakeRank t2 →
          t3.nd.own = t2.nd.own ∧ t3.nd.own_len = t2.nd.own_len ∧
          t3.nd.cache = t2.nd.cache ∧ t3.nd.routers = t2.nd.routers ∧
          t3.nd.ns_unheld = t2.nd.ns_unheld ∧ t3.nd.retrans_ms = t2.nd.retrans_ms ∧
          t3.nd.solicit_at = t2.nd.solicit_at) ∧
        (t2.due.val ≤ w.val →
          (∀ i < t3.nd.own_len.val, ∀ o, t3.nd.own.val[i]? = some o → o.state = .Tentative →
            o.dad.sent.val = 0 ∨ t3.now.val < o.last.val + t3.nd.retrans_ms.val) ∧
          (∀ n ∈ t3.nd.cache.val, n.address ≠ 0#u128 →
            (n.entry.reach = .Reachable → t3.now.val < n.since.val + t3.nd.reachable_ms.val) ∧
            (n.entry.reach = .Delay → t3.now.val < n.since.val + 5000) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
              t3.now.val < n.since.val + t3.nd.retrans_ms.val) ∧
            (n.want_ns ≠ .Nothing → ∃ asrc, nd.Nd.assigned_source Mem t3.nd = ok asrc ∧ asrc ≠ 0#u128)) ∧
          (∀ r ∈ t3.nd.routers.val, r.address ≠ 0#u128 → t3.now.val < r.since.val + r.lifetime_ms.val) ∧
          (t3.nd.solicit_at ≠ core.num.U64.MAX → t3.nd.solicitations = 0#u8 →
            t3.nd.solicit_at.val ≤ t3.now.val → t3.now.val < t3.nd.enabled_at.val + 1001)) ∧
        StateInv c t3 qt3 := by
      by_cases hpos : t2.owed_len > 0#usize
      · obtain ⟨t3, _, qt3, hpr, -, -, -, -, -, -, -, inv_t3⟩ := prune_owed_spec inv_t2
        obtain ⟨hnow3, ha3, hnb3, hkm3, huh3, had3, -, hrk3, hsol3, heq3, -, hq3⟩ :=
          prune_owed_rank_post inv_t2 hpr
        refine ⟨t3, qt3, by rw [ite_eq_left hpos]; change discovery.Link.prune_owed Mem t2 w = _; rw [← ht2_now]; exact hpr,
          hnow3.trans ht2_now, hrk3, hsol3 hsol_t2, ha3, hnb3, hkm3, huh3, had3,
          fun hwk => let ⟨f1, f2, f3, f4, f5, f6, _, f8, _, _, _, _, _⟩ := heq3 hwk; ⟨f1, f2, f3, f4, f5, f6, f8⟩,
          fun hle => hq3 (by rw [ht2_now]; exact hle), inv_t3⟩
      · exact ⟨t2, qt2, by rw [ite_eq_right hpos], ht2_now, le_refl _, hsol_t2,
          rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          fun hle2 => by
            by_cases hle1 : t1.due.val ≤ w.val
            · exact hq_t2 hle1
            · exfalso
              have ht2_t1 : t2 = t1 := by
                have hng : ¬ (t1.now >= t1.due) := fun h => hle1 h
                rw [ite_eq_right hng, ok.injEq] at ht2_exec; exact ht2_exec.symm
              rw [ht2_t1] at hle2
              omega, inv_t2⟩
    obtain ⟨t3, qt3, ht3_exec, ht3_now, hrk_t3, hsol_t3, ha_t3, hnb_t3, hkm_t3, huh_t3, had_t3,
      heq_t3, hq_t3, inv_t3⟩ := ht3_ex
    rw [ht3_exec, Std.bind_ok] at hprep_w'
    -- Step B3: `ready_owed_offset` on `t3`
    obtain ⟨rdy3, hrdy3, hrdy3_le, -, -⟩ := LinkLayerNdCore.ready_owed_offset_spec t3 inv_t3.owed_start_lt inv_t3.owed_len_le
    rw [hrdy3, Std.bind_ok] at hprep_w'
    have hrdy3_eq : rdy3 = t3.owed_len := by
      by_contra hne
      rw [ite_eq_right hne] at hprep_w'
      have hlen8 : t3.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8]
      have hready_lt : rdy3.val < t3.owed_len.val := by
        have : rdy3.val ≠ t3.owed_len.val := fun e => hne (UScalar.eq_of_val_eq e)
        omega
      have hready8 : rdy3.val < 8 := by have := inv_t3.owed_len_le; omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec t3.owed_start rdy3 8#usize inv_t3.owed_start_lt hready8 (by decide)
      have hidx8 : idx.val < 8 := by
        have : idx.val = (t3.owed_start.val + rdy3.val) % 8 := by simpa using hidxv
        omega
      obtain ⟨o, ho, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec t3.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, owed_len_8]; exact hidx8))
      obtain ⟨olen, holen, -⟩ := LinkLayerNdWire.owed_len_of_spec o
      simp only [mem_owed_ref, array_as_ref_eq, hlen8, hidx, ho, holen, Std.bind_ok, ok.injEq, Prod.mk.injEq] at hprep_w'
      cases hprep_w'.1
    rw [ite_eq_left hrdy3_eq] at hprep_w'
    -- Step B4: Finish `prepare Mem s' w` -> `t3'` (optional `next_due`) and `s_fin` (optional `request_header`)
    have hfin_b : ∃ t3',
        t3' = { t3 with due := t3'.due } ∧
        StateInv c t3' qt3 ∧
        wakeRank t3' ≤ wakeRank t3 ∧
        (t3.due.val ≤ w.val → discovery.Link.nd_ready_len Mem t3 w = ok 0#usize) ∧
        StateInv c s_fin qt3 ∧
        s_fin = { t3' with arp_due := s_fin.arp_due } ∧
        wakeRank s_fin ≤ wakeRank t3' ∧
        (t3'.arp_due.val ≤ w.val → Link.request_header Mem t3' = ok (none, s_fin)) := by
      have hreq_b : ∀ (u : ArrayLink) (invu : StateInv c u qt3),
          u = { t3 with due := u.due } →
          (if t1.now < t3.arp_due then ok (none, u) else Link.request_header Mem u) = ok (none, s_fin) →
          StateInv c s_fin qt3 ∧ s_fin = { u with arp_due := s_fin.arp_due } ∧
            wakeRank s_fin ≤ wakeRank u ∧
            (u.arp_due.val ≤ w.val → Link.request_header Mem u = ok (none, s_fin)) := by
        intro u invu hu hbr
        have hu_arp : u.arp_due = t3.arp_due := by rw [hu]
        by_cases ha : t1.now < t3.arp_due
        · rw [ite_eq_left ha, ok.injEq, Prod.mk.injEq] at hbr
          have hs_u : s_fin = u := hbr.2.symm
          subst hs_u
          refine ⟨invu, rfl, le_refl _, fun hle => ?_⟩
          exfalso; have : w.val < t3.arp_due.val := ha; rw [hu_arp] at hle; omega
        · rw [ite_eq_right ha] at hbr
          obtain ⟨o, s_r, hreq_sp, hs_r_eq, inv_r, -, -⟩ := request_header_spec invu
          rw [hreq_sp, ok.injEq, Prod.mk.injEq] at hbr
          have hs_r : s_fin = s_r := hbr.2.symm
          subst hs_r
          exact ⟨inv_r, hs_r_eq, wakeRank_request_header_none_le invu (hbr.1 ▸ hreq_sp), fun _ => hbr.1 ▸ hreq_sp⟩
      by_cases hge3 : t1.now >= t3.due
      · rw [ite_eq_left hge3] at hprep_w'
        obtain ⟨len, _, _, _, _, -, -, -, -, hlen_ok, -, -, -, -, -, -⟩ := LinkLayerNdWire.nd_ready_len_spec t3 t1.now inv_t3.own_len_le
        rw [hlen_ok, Std.bind_ok] at hprep_w'
        by_cases hpos_l : len > 0#usize
        · rw [ite_eq_left hpos_l, ok.injEq, Prod.mk.injEq] at hprep_w'; cases hprep_w'.1
        · rw [ite_eq_right hpos_l] at hprep_w'
          have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ (len.val > 0) := hpos_l; change len.val = 0; omega)
          obtain ⟨d, hd, hdb_d, -⟩ := next_due_spec t3 inv_t3.own_len_le
          rw [hd, Std.bind_ok] at hprep_w'
          have inv_t3d : StateInv c { t3 with due := d } qt3 := { inv_t3 with due_bound := hdb_d }
          obtain ⟨inv_fin, hfin_eq, hrk_fin, hreq_fin⟩ := hreq_b { t3 with due := d } inv_t3d rfl hprep_w'
          exact ⟨{ t3 with due := d }, rfl, inv_t3d, wakeRank_next_due_le inv_t3.own_len_le hd,
            fun _ => hlen0 ▸ hlen_ok, inv_fin, hfin_eq, hrk_fin, hreq_fin⟩
      · rw [ite_eq_right hge3] at hprep_w'
        obtain ⟨inv_fin, hfin_eq, hrk_fin, hreq_fin⟩ := hreq_b t3 inv_t3 rfl hprep_w'
        exact ⟨t3, rfl, inv_t3, le_refl _, fun hle => by exfalso; exact hge3 hle,
          inv_fin, hfin_eq, hrk_fin, hreq_fin⟩
    obtain ⟨t3', ht3'_eq, inv_t3', hrk_t3', hnd0_t3, inv_fin, hfin_eq, hrk_fin, hreq_fin⟩ := hfin_b
    have hfin_now : s_fin.now = w := by rw [hfin_eq, ht3'_eq, ht3_now]
    -- Check if `s_fin.owed_up_len > 0` → `pull` returns `.Up`!
    by_cases hup_pos : 0 < s_fin.owed_up_len.val
    · exact Or.inr (Or.inl (pull_up_of_owed_up_pos inv_fin (by rw [hfin_now]) hup_pos))
    · -- Otherwise `s_fin.owed_up_len = 0`, prove `wakeRank s_fin < wakeRank s'`!
      right; right; right
      have hup_fin0 : s_fin.owed_up_len.val = 0 := by omega
      have hup_t3_lt : t3.owed_up_len.val < 16 := by
        have h : t3.owed_up_len = s_fin.owed_up_len := by rw [hfin_eq, ht3'_eq]
        rw [h]; omega
      -- Case 1: `U64.max / 2 ≤ w.val` -> `wakeRank t1 < wakeRank s'` immediately!
      by_cases hhalf_w : w.val < U64.max / 2
      · -- Case 2: `w.val < U64.max / 2`
        by_cases harpd : s'.arp_due < s'.due
        · -- Subcase 2a: `w = s'.arp_due`
          have hw_arp : w = s'.arp_due := by rw [hw_min, ite_eq_left harpd]
          have ht3'_now : t3'.now = w := by rw [ht3'_eq, ht3_now]
          have ht3'_arp : t3'.arp_due = w := by rw [ht3'_eq, had_t3, had_t2]; exact hw_arp.symm
          have hreq_ok := hreq_fin (by rw [ht3'_arp])
          have hlt_pa := lt_pureExactArpDue_of_request_header_none inv_t3' hreq_ok
            (by rw [ht3'_arp, ht3'_now]) (by rw [ht3'_now]; exact hhalf_w)
          have hstr_a := (wakeRank_request_header_none_strict inv_t3' hreq_ok
            (by rw [ht3'_now]; exact hhalf_w) (by rw [ht3'_arp, ht3'_now])).2 hlt_pa
          omega
        · -- Subcase 2b: `w = s'.due`
          have hw_due : w = s'.due := by rw [hw_min, ite_eq_right harpd]
          have ht1_due : t1.due = w := hw_due.symm
          by_contra hnot_lt
          have hrk_eq_t2 : wakeRank t2 = wakeRank t1 := by omega
          have hrk_eq_t3 : wakeRank t3 = wakeRank t2 := by omega
          have ht1_due_eq : t1.due.val = pureNextDue t1 := by
            have hle_nd := due_le_pureNextDue inv_t1
            by_contra hne
            have hstr := hstr_t2 (by rw [ht1_due]) (by omega)
            omega
          obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := heq_t2 (by rw [ht1_due]) hrk_eq_t2
          obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := heq_t3 hrk_eq_t3
          have hpnd2 : pureNextDue t2 = w.val := by
            rw [pureNextDue_eq_of_nd_fields f1 f2 f3 f4 f5 f6 f7, ← ht1_due_eq, ht1_due]
          have hpnd3 : pureNextDue t3 = w.val := by
            rw [pureNextDue_eq_of_nd_fields g1 g2 g3 g4 g5 g6 g7, hpnd2]
          have ht2_due_le : t2.due.val ≤ w.val := by rw [hdue_t2 (by rw [ht1_due]), hpnd2]
          have ht3_due_le : t3.due.val ≤ w.val := by
            have := due_le_pureNextDue inv_t3; omega
          have hnd0 := hnd0_t3 ht3_due_le
          obtain ⟨qo, qc, qr, qrs⟩ := hq_t3 ht2_due_le
          have hlt_nd3 := lt_pureNextDue_of_quiet_and_zero_ready inv_t3 hsol_t3
            (by rw [ht3_now]; exact hhalf_w) (by rw [ht3_now]; exact hnd0)
            qo (fun n hn hnz => let ⟨c1, c2, c3, c4⟩ := qc n hn hnz; ⟨c1, c2, c3, fun hw => Or.inl (c4 hw)⟩)
            qr qrs
          rw [ht3_now, hpnd3] at hlt_nd3
          omega
      · have hstr_half : wakeRank t1 < wakeRank s' := wakeRank_advance_strict_half s' w
          (by rw [hs'_now_val]; exact hhalf) (by omega)
        omega

/-! ## Section 6: Per-instant burst termination measure (`linkBurst`) -/

/-- Number of tentative own IPv6 addresses whose first DAD NS has not yet been sent. -/
def dadUnsentCount (s : ArrayLink) : Nat :=
  (s.nd.own.val.take s.nd.own_len.val).countP fun o =>
    match o.state with | .Tentative => o.dad.sent == 0#u32 | _ => false

/-- Remaining Router Solicitations permitted before `solicit_at` clears to `U64.MAX`. -/
def rsBurst (s : ArrayLink) : Nat :=
  if s.nd.solicit_at == core.num.U64.MAX then 0 else 3 - s.nd.solicitations.val

/-- Number of unresolved ARP slots currently requesting an ARP request. -/
def arpBurst (s : ArrayLink) : Nat :=
  s.neighbours.val.countP fun n =>
    match n.kept, n.want with | .Unresolved, .Yes => true | _, _ => false

/-- Well-founded burst measure for `MeetsRfc.progress` (`emit` and `unsent`).
Non-increasing across `advance`, `timers`, `prune_owed`, `next_due`, and `request_header`;
strictly decreasing on every `emit` / `unsent` branch (`owed`, DAD NS, cache NS, RS, ARP request). -/
def linkBurst (s : ArrayLink) : Nat :=
  coreWakeRank s + s.owed_len.val + dadUnsentCount s + rsBurst s + arpBurst s

theorem linkBurst_advance_eq (s : ArrayLink) (now' : U64) :
    linkBurst { s with now := now' } = linkBurst s := rfl

theorem linkBurst_with_due_eq (s : ArrayLink) (d : U64) :
    linkBurst { s with due := d } = linkBurst s := rfl

theorem linkBurst_with_arp_due_eq (s : ArrayLink) (d : U64) :
    linkBurst { s with arp_due := d } = linkBurst s := rfl

private theorem dadUnsent_dad_timer_le {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative)
    (hdad : discovery.Link.dad_timer Mem s s.now at' = ok s') :
    dadUnsentCount s' ≤ dadUnsentCount s := by
  obtain ⟨s1, -, -, hdad1, -, -, hs1_eq, -, hcore1, hother, -, -, hceq1, -⟩ :=
    dad_timer_rank_post inv at' hat o ho hst
  rw [hdad1, ok.injEq] at hdad; subst hdad
  by_cases hceq : coreWakeRank s1 = coreWakeRank s
  · have hown := hceq1 hceq
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    unfold dadUnsentCount; rw [hown, hownl]
  · -- `dad_timer` transitioned slot `at'` to `.Assigned` (hence not tentative) and left all other slots unchanged!
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown4' : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlen_le := inv.own_len_le
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4]; omega
    have htake_len' : (s1.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4']; omega
    obtain ⟨o', ho'⟩ : ∃ o', s1.nd.own.val[at'.val]? = some o' :=
      ⟨s1.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have htake_set : s1.nd.own.val.take s.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
      apply List.ext_getElem (by simp [htake_len, htake_len'])
      intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja; rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1; rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
    have ho'_not_tent : o'.state ≠ .Tentative := by
      intro ht
      have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
      have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hat, ho] at h; exact Option.some.inj h.symm
      rw [ho_take] at hcnt
      simp [isTentative, hst, ht] at hcnt
      apply hceq
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount
      conv_lhs => rw [hs1_eq]
      rw [htake_set, hcnt]
    have hcnt_u := countP_set (fun x : nd.Own => match x.state with | .Tentative => x.dad.sent == 0#u32 | _ => false)
      (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    unfold dadUnsentCount; rw [hownl, htake_set]
    cases hs' : o'.state with
    | Tentative => exact absurd hs' ho'_not_tent
    | Assigned | Duplicate =>
      simp only [hs', Bool.false_eq_true, ↓reduceIte] at hcnt_u
      omega

private theorem dadUnsent_timers_loop0_le {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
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
      dadUnsentCount s' ≤ dadUnsentCount s := by
  intro k; induction k with
  | zero =>
    intro s s' q _ at' hle hdiff hlp
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hlp
    cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
    cases s' with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, hown, hownl, _⟩
    unfold dadUnsentCount; rw [hown, hownl]
  | succ k ih =>
    intro s s' q inv at' hle hdiff hlp
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0, ite_eq_left hlt, mem_own_ref, Std.bind_ok, ho, Std.bind_ok] at hlp
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, Bool.true_and] at hlp
      by_cases hdl : o.deadline ≤ s.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hlp
        obtain ⟨s1, -, q1, hdad, -, -, hs1_eq, -, -, -, -, -, -, inv1⟩ :=
          dad_timer_rank_post inv at' hlt_nat o ho_get hst
        have hdu1 := dadUnsent_dad_timer_le inv at' hlt_nat o ho_get hst hdad
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        rw [hdad, Std.bind_ok, hat1, Std.bind_ok] at hlp
        have hdu2 := ih inv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega) (hs1_now ▸ hlp)
        omega
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hlp
        exact ih inv at1 (by omega) (by omega) hlp
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hlp
      exact ih inv at1 (by omega) (by omega) hlp

/-- What a tentative address with no solicitation sent weighs in the burst
measure: less after each refusal of its solicitation, later refusals weighing
less (a refusal at `t` leaves `2^64 - 1 - t`, `t` a 64-bit time). -/
def dadRetryWeight (o : nd.Own) : Nat :=
  match o.state with
  | .Tentative =>
    if o.dad.sent = 0#u32 then
      (match o.refused with
       | .Never => 2 ^ 64
       | .At t => 2 ^ 64 - 1 - t.val)
    else 0
  | _ => 0

/-- The tentative addresses' weights, summed. -/
def dadRetryRank (s : ArrayLink) : Nat :=
  ((s.nd.own.val.take s.nd.own_len.val).map dadRetryWeight).sum

theorem dadRetryWeight_le (o : nd.Own) : dadRetryWeight o ≤ 2 ^ 64 := by
  unfold dadRetryWeight
  split
  · split
    · split <;> omega
    · omega
  · omega

theorem dadRetryRank_lt (s : ArrayLink) : dadRetryRank s < 2 ^ 67 := by
  unfold dadRetryRank
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have h4 : (s.nd.own.val.take s.nd.own_len.val).length ≤ 4 := by
    rw [List.length_take, hown4]; omega
  have hle : ((s.nd.own.val.take s.nd.own_len.val).map dadRetryWeight).sum ≤
      (s.nd.own.val.take s.nd.own_len.val).length * 2 ^ 64 := by
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := dadRetryWeight_le x
      rw [Nat.succ_mul]; omega
  have : (s.nd.own.val.take s.nd.own_len.val).length * 2 ^ 64 ≤ 4 * 2 ^ 64 :=
    Nat.mul_le_mul_right _ h4
  omega

theorem sum_map_set_add {α : Type} (f : α → Nat) (l : List α) (i : Nat) (x : α)
    (hi : i < l.length) :
    ((l.set i x).map f).sum + f (l[i]'hi) = (l.map f).sum + f x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => simp; omega
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih k (by simp at hi; omega)
      omega

private theorem dadRetry_dad_timer_le {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative)
    (hdad : discovery.Link.dad_timer Mem s s.now at' = ok s') :
    dadRetryRank s' ≤ dadRetryRank s := by
  obtain ⟨s1, -, -, hdad1, -, -, hs1_eq, -, hcore1, hother, -, -, hceq1, -⟩ :=
    dad_timer_rank_post inv at' hat o ho hst
  rw [hdad1, ok.injEq] at hdad; subst hdad
  by_cases hceq : coreWakeRank s1 = coreWakeRank s
  · have hown := hceq1 hceq
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    unfold dadRetryRank; rw [hown, hownl]
  · -- `dad_timer` transitioned slot `at'` to `.Assigned` (hence not tentative) and left all other slots unchanged!
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown4' : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlen_le := inv.own_len_le
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4]; omega
    have htake_len' : (s1.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4']; omega
    obtain ⟨o', ho'⟩ : ∃ o', s1.nd.own.val[at'.val]? = some o' :=
      ⟨s1.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have htake_set : s1.nd.own.val.take s.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
      apply List.ext_getElem (by simp [htake_len, htake_len'])
      intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja; rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1; rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
    have ho'_not_tent : o'.state ≠ .Tentative := by
      intro ht
      have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
      have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hat, ho] at h; exact Option.some.inj h.symm
      rw [ho_take] at hcnt
      simp [isTentative, hst, ht] at hcnt
      apply hceq
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount
      conv_lhs => rw [hs1_eq]
      rw [htake_set, hcnt]
    have hsum := sum_map_set_add dadRetryWeight
      (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    have hw0 : dadRetryWeight o' = 0 := by
      unfold dadRetryWeight
      cases hs' : o'.state with
      | Tentative => exact absurd hs' ho'_not_tent
      | Assigned | Duplicate => rfl
    unfold dadRetryRank; rw [hownl, htake_set]
    omega

private theorem dadRetry_timers_loop0_le {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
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
      dadRetryRank s' ≤ dadRetryRank s := by
  intro k; induction k with
  | zero =>
    intro s s' q _ at' hle hdiff hlp
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hlp
    cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
    cases s' with | mk _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ =>
    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, hown, hownl, _⟩
    unfold dadRetryRank; rw [hown, hownl]
  | succ k ih =>
    intro s s' q inv at' hle hdiff hlp
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0, ite_eq_left hlt, mem_own_ref, Std.bind_ok, ho, Std.bind_ok] at hlp
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, Bool.true_and] at hlp
      by_cases hdl : o.deadline ≤ s.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hlp
        obtain ⟨s1, -, q1, hdad, -, -, hs1_eq, -, -, -, -, -, -, inv1⟩ :=
          dad_timer_rank_post inv at' hlt_nat o ho_get hst
        have hdu1 := dadRetry_dad_timer_le inv at' hlt_nat o ho_get hst hdad
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        rw [hdad, Std.bind_ok, hat1, Std.bind_ok] at hlp
        have hdu2 := ih inv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega) (hs1_now ▸ hlp)
        omega
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hlp
        exact ih inv at1 (by omega) (by omega) hlp
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hlp
      exact ih inv at1 (by omega) (by omega) hlp

private theorem wp_bind_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y :=
  LinkLayerReceive.bind_eq_ok_iff h

private theorem owed_len_resolve_owed_na_loop_le :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (dst : U128) (link : Std.Array U8 6#usize)
      (size k : Usize),
      x.owed_start.val < 8 → x.owed_len.val ≤ 8 →
      k.val ≤ x.owed_len.val → 2 * x.owed_len.val - k.val ≤ m →
      discovery.Link.resolve_owed_na_loop Mem x now dst link size k = ok
        (y.medium, y.address, y.addresses, y.addresses_len,
         y.neighbours, y.keep_ms, y.nd, y.owed, y.owed_start,
         y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
         y.now, y.due, y.unheld_since, y.arp_due) →
      y.owed_len.val ≤ x.owed_len.val := by
  intro m; induction m with
  | zero =>
    intro x y now dst link size k _ _ hk hm hlp
    have hge : ¬ (k < x.owed_len) := fun h => by have : k.val < x.owed_len.val := h; omega
    rw [discovery.Link.resolve_owed_na_loop, ite_eq_right hge, ok.injEq] at hlp
    cases x; cases y; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, hol, _⟩; rw [hol]
  | succ m ih =>
    intro x y now dst link size k hst hlen hk hm hlp
    by_cases hlt : k < x.owed_len
    · have hk_lt : k.val < x.owed_len.val := hlt
      rw [discovery.Link.resolve_owed_na_loop, ite_eq_left hlt] at hlp
      obtain ⟨idx, -, hlp⟩ := wp_bind_ok hlp
      obtain ⟨_, -, hlp⟩ := wp_bind_ok hlp
      obtain ⟨item, -, hlp⟩ := wp_bind_ok hlp
      cases item with
      | Arp _ =>
        obtain ⟨k1, hk1, hlp⟩ := wp_bind_ok hlp
        obtain ⟨k1', hk1', hk1v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
        rw [hk1, ok.injEq] at hk1'; subst hk1'
        have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
        exact ih x y now dst link size k1 hst hlen (by omega) (by omega) hlp
      | Nd out =>
        dsimp only at hlp
        by_cases hdst : out.destination = dst
        · rw [ite_eq_left hdst] at hlp
          obtain ⟨⟨w, exp⟩, -, hlp⟩ := wp_bind_ok hlp
          simp only [uncurry_apply_pair] at hlp
          by_cases hexp : exp = true
          · rw [ite_eq_left hexp] at hlp
            obtain ⟨⟨_, x1⟩, hpop, hlp⟩ := wp_bind_ok hlp
            obtain ⟨_, x1', hpop', hst1, hlen1, -, -, -⟩ := pop_owed_spec x k hst hlen hk_lt
            rw [hpop, ok.injEq, Prod.mk.injEq] at hpop'; obtain ⟨-, rfl⟩ := hpop'
            have := ih x1 y now dst link size k hst1 (by omega) (by omega) (by omega) hlp
            omega
          · rw [ite_eq_right hexp] at hlp
            obtain ⟨⟨_, ab⟩, -, hlp⟩ := wp_bind_ok hlp
            obtain ⟨s2, -, hlp⟩ := wp_bind_ok hlp
            obtain ⟨k1, hk1, hlp⟩ := wp_bind_ok hlp
            obtain ⟨k1', hk1', hk1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
            rw [hk1, ok.injEq] at hk1'; subst hk1'
            have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
            let x_u : ArrayLink := { x with owed := ab s2 }
            have hx_u_ol : x_u.owed_len.val = x.owed_len.val := rfl
            have := ih x_u y now dst link size k1 hst (by omega) (by omega) (by omega) hlp
            omega
        · rw [ite_eq_right hdst] at hlp
          obtain ⟨k1, hk1, hlp⟩ := wp_bind_ok hlp
          obtain ⟨k1', hk1', hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          rw [hk1, ok.injEq] at hk1'; subst hk1'
          have hk1_val : k1.val = k.val + 1 := by simpa using hk1v
          exact ih x y now dst link size k1 hst hlen (by omega) (by omega) hlp
    · rw [discovery.Link.resolve_owed_na_loop, ite_eq_right hlt, ok.injEq] at hlp
      cases x; cases y; simp only [Prod.mk.injEq] at hlp
      rcases hlp with ⟨_, _, _, _, _, _, _, _, _, hol, _⟩; rw [hol]

private theorem owed_len_neighbour_timer_le {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (place : Usize) (hpl : place.val < 8) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hwn : n.want_ns = .Nothing)
    (hnt : discovery.Link.neighbour_timer Mem s s.now n = ok s') :
    s'.owed_len.val ≤ s.owed_len.val := by
  have hresolve_len : ∀ (x y : ArrayLink) (now : U64) (dst : U128) (en : nd.Entry),
      x.owed_start.val < 8 → x.owed_len.val ≤ 8 →
      discovery.Link.resolve_owed_na Mem x now dst en = ok y → y.owed_len.val ≤ x.owed_len.val := by
    intro x y now dst en hst hlen hr
    unfold discovery.Link.resolve_owed_na at hr
    obtain ⟨b, -, hr⟩ := wp_bind_ok hr
    split_ifs at hr
    · rw [ok.injEq] at hr; subst hr; exact le_refl _
    · obtain ⟨sl, -, hr⟩ := wp_bind_ok hr
      obtain ⟨⟨m, a, t0, i0, t1, i1, n0, t2, i2, i3, a1, i4, i5, i6, i7, w, i8⟩, ht, hr⟩ := wp_bind_ok hr
      simp only [uncurry_apply_pair, ok.injEq] at hr; subst hr
      exact owed_len_resolve_owed_na_loop_le (2 * x.owed_len.val) x _ now dst en.link (Slice.len sl)
        0#usize hst hlen (Nat.zero_le _) (by simp) ht
  have hfin_len' : ∀ (x y : ArrayLink) (now : U64) (pl : Usize) (p : nd.Neighbour6),
      x.owed_start.val < 8 → x.owed_len.val ≤ 8 →
      discovery.Link.finish_apply6 Mem x now pl p = ok y → y.owed_len.val ≤ x.owed_len.val := by
    intro x y now pl p hst hlen hfin
    unfold discovery.Link.finish_apply6 at hfin
    obtain ⟨⟨_, _⟩, -, hfin⟩ := wp_bind_ok hfin
    obtain ⟨_, -, hfin⟩ := wp_bind_ok hfin
    obtain ⟨⟨_, _, _, _, _, _⟩, -, hfin⟩ := wp_bind_ok hfin
    obtain ⟨⟨_, _⟩, -, hfin⟩ := wp_bind_ok hfin
    obtain ⟨_, -, hfin⟩ := wp_bind_ok hfin
    obtain ⟨s1, hs1, hfin⟩ := wp_bind_ok hfin
    rw [schedule_spec, ok.injEq] at hs1
    obtain ⟨_, -, hfin⟩ := wp_bind_ok hfin
    obtain ⟨s2, hs2, hfin⟩ := wp_bind_ok hfin
    have hs2_ow : s2.owed_start = x.owed_start ∧ s2.owed_len = x.owed_len := by
      split_ifs at hs2
      · rw [ok.injEq] at hs2; rw [← hs2, ← hs1]; exact ⟨rfl, rfl⟩
      · obtain ⟨_, -, hs2⟩ := wp_bind_ok hs2
        obtain ⟨_, -, hs2⟩ := wp_bind_ok hs2
        rw [schedule_spec, ok.injEq] at hs2
        rw [← hs2, ← hs1]; exact ⟨rfl, rfl⟩
    have := hresolve_len s2 y now p.address _ (hs2_ow.1 ▸ hst) (hs2_ow.2 ▸ hlen) hfin
    rw [hs2_ow.2] at this; exact this
  have hsome_finish : ∀ (s1 : ArrayLink) (addr : U128) (en : nd.Entry) (acts : nd.Actions)
      (now : U64) (pl0 cl pl : Usize) (last_ns_f : nd.Neighbour6 → Result When),
      s1.owed_start.val < 8 → s1.owed_len.val ≤ 8 →
      (do
        let sl ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s1.nd.cache
        let before ← Slice.index_usize sl pl
        let self3 ← if (pl0 = cl) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem s1 before.last_ns else ok s1
        let b2 ← discovery.same_reach before.entry.reach en.reach
        let last_ns ← last_ns_f before
        let (want_ns, b3) ← match acts.solicit with | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true) | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false) | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
        let want_ns1 ← if b3 then if (pl0 = cl) || (¬ b2) then ok nd.Solicit.Nothing else ok before.want_ns else ok want_ns
        let b4 ← match discovery.Confirmed.No with | discovery.Confirmed.No => ok false | discovery.Confirmed.Yes => ok true
        let (r, b5) ← match en.reach with | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false) | nd.Reach.Reachable => ok (nd.Reach.Reachable, true) | nd.Reach.Stale => ok (nd.Reach.Stale, false) | nd.Reach.Delay => ok (nd.Reach.Delay, false) | nd.Reach.Probe => ok (nd.Reach.Probe, false)
        let b6 ← match want_ns with | nd.Solicit.Nothing => ok true | nd.Solicit.Multicast => ok false | nd.Solicit.Unicast => ok false
        let (self4, i1, i2, i3) ←
          if (((pl0 = cl) || (¬ b2)) || (b4 && b5)) || ((¬ ((pl0 = cl) || (¬ b2))) && (¬ b6)) then do
            let i4 ← if (pl0 = cl) || (¬ b2) then ok 0#u8 else ok before.sent
            let (l, i5) ← match r with
              | nd.Reach.Incomplete => ok (self3, core.num.U64.MAX)
              | nd.Reach.Reachable => do let i6 ← lift (core.num.U64.saturating_add now self3.nd.reachable_ms); let i7 ← discovery.active_at i6; ok (self3, i7)
              | nd.Reach.Stale => ok (self3, core.num.U64.MAX)
              | nd.Reach.Delay => do let i6 ← lift (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS); let i7 ← discovery.active_at i6; ok (self3, i7)
              | nd.Reach.Probe => ok (self3, core.num.U64.MAX)
            ok (l, now, i5, i4)
          else ok (self3, before.since, before.deadline, before.sent)
        discovery.Link.finish_apply6 Mem self4 now pl
          { address := addr, entry := en, since := i1, deadline := i2, sent := i3, want_ns := want_ns1, last_ns }) = ok s' →
      s'.owed_len.val ≤ s1.owed_len.val := by
    intro s1 addr en acts now pl0 cl pl last_ns_f hs1_st hs1_le ha
    obtain ⟨_, -, ha⟩ := wp_bind_ok ha
    obtain ⟨bef, -, ha⟩ := wp_bind_ok ha
    obtain ⟨s2, hs2, ha⟩ := wp_bind_ok ha
    have hs2_ow : s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len := by
      split_ifs at hs2
      · rw [note_ns_evicted_spec, ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl⟩
      · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl⟩
    obtain ⟨b2, -, ha⟩ := wp_bind_ok ha
    obtain ⟨_, -, ha⟩ := wp_bind_ok ha
    obtain ⟨⟨_, _⟩, -, ha⟩ := wp_bind_ok ha
    obtain ⟨_, -, ha⟩ := wp_bind_ok ha
    obtain ⟨b4, -, ha⟩ := wp_bind_ok ha
    obtain ⟨⟨r, b5⟩, -, ha⟩ := wp_bind_ok ha
    obtain ⟨b6, -, ha⟩ := wp_bind_ok ha
    obtain ⟨⟨s4, _, _, _⟩, hs4, ha⟩ := wp_bind_ok ha
    have hs4_ow : s4.owed_start = s2.owed_start ∧ s4.owed_len = s2.owed_len := by
      split_ifs at hs4
      all_goals
        first
        | (rw [ok.injEq, Prod.mk.injEq] at hs4; rw [← hs4.1]; exact ⟨rfl, rfl⟩)
        | (obtain ⟨_, -, hs4⟩ := wp_bind_ok hs4
           obtain ⟨⟨s3, _⟩, hs3, hs4⟩ := wp_bind_ok hs4
           simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hs4
           have hs3_eq : s3 = s2 := by
             cases r
             · rw [ok.injEq, Prod.mk.injEq] at hs3; exact hs3.1.symm
             · obtain ⟨_, -, hs3⟩ := wp_bind_ok hs3; obtain ⟨_, -, hs3⟩ := wp_bind_ok hs3
               rw [ok.injEq, Prod.mk.injEq] at hs3; exact hs3.1.symm
             · rw [ok.injEq, Prod.mk.injEq] at hs3; exact hs3.1.symm
             · obtain ⟨_, -, hs3⟩ := wp_bind_ok hs3; obtain ⟨_, -, hs3⟩ := wp_bind_ok hs3
               rw [ok.injEq, Prod.mk.injEq] at hs3; exact hs3.1.symm
             · rw [ok.injEq, Prod.mk.injEq] at hs3; exact hs3.1.symm
           rw [← hs4.1, hs3_eq]; exact ⟨rfl, rfl⟩)
    have hfl := hfin_len' s4 s' now pl _ (by rw [hs4_ow.1, hs2_ow.1]; exact hs1_st)
      (by rw [hs4_ow.2, hs2_ow.2]; exact hs1_le) ha
    rw [hs4_ow.2, hs2_ow.2] at hfl; exact hfl
  have happly_len : ∀ (addr : U128) (after : Option nd.Entry) (acts : nd.Actions),
      acts.routers = .Keep →
      discovery.Link.apply6 Mem s s.now addr after acts .No = ok s' → s'.owed_len.val ≤ s.owed_len.val := by
    intro addr after acts hrr ha
    unfold discovery.Link.apply6 at ha
    obtain ⟨b0, hb0, ha⟩ := wp_bind_ok ha
    rw [hrr, ok.injEq] at hb0; subst hb0
    obtain ⟨s0, hs0, ha⟩ := wp_bind_ok ha
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs0; subst hs0
    obtain ⟨b1, hb1, ha⟩ := wp_bind_ok ha
    obtain ⟨s1, hs1, ha⟩ := wp_bind_ok ha
    have hs1_ow : s1.owed_start.val < 8 ∧ s1.owed_len.val ≤ s.owed_len.val := by
      cases hqq : acts.queued with
      | Keep | Send =>
        rw [hqq, ok.injEq] at hb1; subst hb1
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1
        exact ⟨inv.owed_start_lt, le_refl _⟩
      | Unreachable =>
        rw [hqq, ok.injEq] at hb1; subst hb1
        simp only [↓reduceIte] at hs1
        obtain ⟨_, sa, hsa, -, -, -, hsa_eq, -⟩ :=
          owe_up_any_spec s (OwedUp.Unreachable addr) inv.owed_up_start_lt inv.owed_up_len_le
        obtain ⟨sb, hsb, -, hsb_st, hsb_len, -⟩ :=
          drop_owed_na_to_spec sa addr (by rw [hsa_eq]; exact inv.owed_start_lt) (by rw [hsa_eq]; exact inv.owed_len_le)
        simp only [hsa, Std.bind_ok, uncurry_apply_pair, hsb, ok.injEq] at hs1; subst hs1
        have hsa_ol : sa.owed_len = s.owed_len := by rw [hsa_eq]
        exact ⟨hsb_st, by rw [hsa_ol] at hsb_len; exact hsb_len⟩
    have hs1_le8 : s1.owed_len.val ≤ 8 := le_trans hs1_ow.2 inv.owed_len_le
    obtain ⟨pl0, -, ha⟩ := wp_bind_ok ha
    cases after with
    | none =>
      obtain ⟨cl, -, ha⟩ := wp_bind_ok ha
      split_ifs at ha
      · obtain ⟨_, -, ha⟩ := wp_bind_ok ha
        obtain ⟨_, -, ha⟩ := wp_bind_ok ha
        obtain ⟨s2, hs2, ha⟩ := wp_bind_ok ha
        rw [note_ns_evicted_spec, ok.injEq] at hs2
        obtain ⟨⟨_, _⟩, -, ha⟩ := wp_bind_ok ha
        obtain ⟨_, -, ha⟩ := wp_bind_ok ha
        rw [ok.injEq] at ha; subst ha; rw [← hs2]; exact hs1_ow.2
      · rw [ok.injEq] at ha; subst ha; exact hs1_ow.2
    | some en =>
      obtain ⟨cl, -, ha⟩ := wp_bind_ok ha
      split_ifs at ha
      · obtain ⟨at1, -, ha⟩ := wp_bind_ok ha
        split_ifs at ha
        · rw [ok.injEq] at ha; subst ha; exact hs1_ow.2
        · exact le_trans (hsome_finish s1 addr en acts s.now pl0 cl at1 (fun _ => ok When.Never) hs1_ow.1 hs1_le8 ha) hs1_ow.2
      · exact le_trans (hsome_finish s1 addr en acts s.now pl0 cl pl0 (fun bef => ok bef.last_ns) hs1_ow.1 hs1_le8 ha) hs1_ow.2
  unfold discovery.Link.neighbour_timer at hnt
  cases hrc : n.entry.reach with
  | Stale => rw [hrc, ok.injEq] at hnt; subst hnt; exact le_refl _
  | Reachable =>
    rw [hrc] at hnt; obtain ⟨b, -, hnt⟩ := wp_bind_ok hnt
    split_ifs at hnt
    · obtain ⟨⟨af, ac⟩, hnud, hnt⟩ := wp_bind_ok hnt
      have hrr : ac.routers = .Keep := by
        unfold nd.nud_step nd.in_state at hnud; cases he : n.entry; rw [he] at hrc hnud; subst hrc
        simp [nd.NO_ACTIONS, Std.bind_ok] at hnud; rw [← hnud.2]
      exact happly_len n.address af ac hrr hnt
    · rw [ok.injEq] at hnt; subst hnt; exact le_refl _
  | Delay =>
    rw [hrc] at hnt; obtain ⟨b, -, hnt⟩ := wp_bind_ok hnt
    split_ifs at hnt
    · obtain ⟨⟨af, ac⟩, hnud, hnt⟩ := wp_bind_ok hnt
      have hrr : ac.routers = .Keep := by
        unfold nd.nud_step nd.in_state nd.soliciting at hnud; cases he : n.entry; rw [he] at hrc hnud; subst hrc
        simp [nd.NO_ACTIONS, Std.bind_ok] at hnud; rw [← hnud.2]
      exact happly_len n.address af ac hrr hnt
    · rw [ok.injEq] at hnt; subst hnt; exact le_refl _
  | Incomplete | Probe =>
    rw [hrc] at hnt; obtain ⟨b, -, hnt⟩ := wp_bind_ok hnt
    split_ifs at hnt
    · obtain ⟨⟨af, ac⟩, hnud, hnt⟩ := wp_bind_ok hnt
      have hrr : ac.routers = .Keep := by
        unfold nd.nud_step nd.retrans_timeout nd.soliciting at hnud; cases he : n.entry; rw [he] at hrc hnud; subst hrc
        simp [nd.NO_ACTIONS, Std.bind_ok] at hnud
        split_ifs at hnud <;> (try simp at hnud) <;> rw [← hnud.2]
      exact happly_len n.address af ac hrr hnt
    · rw [ok.injEq] at hnt; subst hnt; exact le_refl _

private theorem owed_len_timers_loop1_le {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize),
      place.val ≤ 8 → 8 - place.val = k → s.due.val ≤ s.now.val →
      discovery.Link.timers_loop1 Mem s s.now place = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      s'.owed_len.val ≤ s.owed_len.val := by
  intro k; induction k with
  | zero =>
    intro s s' _ _ place hpl hdiff _ hlp
    have hge : ¬ (place < 8#usize) := fun h => by have : place.val < 8 := h; omega
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hlp
    cases s; cases s'; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, hol, _⟩; rw [hol]
  | succ k ih =>
    intro s s' q inv place hpl hdiff hdue hlp
    have hpl8 : place.val < 8 := by omega
    have hlt : place < 8#usize := hpl8
    have hcache8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
    have hn_get : s.nd.cache.val[place.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := place) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1_val : pl1.val = place.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1, cache_len_eq, Std.bind_ok, ite_eq_left hlt, mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hlp
    obtain ⟨s1, hs1, hlp⟩ := wp_bind_ok hlp
    rw [hpl1, Std.bind_ok] at hlp
    by_cases hnz : n.address = 0#u128
    · simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1
      exact ih inv pl1 (by omega) (by omega) hdue hlp
    · have hnz_b : (n.address != 0#u128) = true := bne_iff_ne.mpr hnz
      rw [ite_eq_left_of_eq_true _ _ (eq_true hnz_b)] at hs1
      obtain ⟨⟨s1_, b⟩, hwb, hs1⟩ := wp_bind_ok hs1
      simp only [uncurry_apply_pair] at hs1
      obtain ⟨asrc, hasrc, -, hasrc_z⟩ := assigned_source_spec s.nd inv.own_len_le
        (fun i hi o ho => (inv.own_nonzero i hi o ho).1)
      rw [hasrc, Std.bind_ok] at hs1
      cases hwn : n.want_ns with
      | Nothing =>
        rw [hwn, ok.injEq, Prod.mk.injEq] at hwb; rcases hwb with ⟨rfl, rfl⟩
        have hrec_n : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp at hwn; subst hwn; rfl
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nT : decide (¬ True) = false := by decide
        simp only [hd_nt, hd_nT, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.true_and, hrec_n] at hs1
        by_cases hdl : n.deadline ≤ s.now
        · simp only [decide_eq_true hdl, ↓reduceIte] at hs1
          have hol1 := owed_len_neighbour_timer_le inv place hpl8 n hn_get hnz hwn hs1
          obtain ⟨s1', -, q1, hnt', -, -, hs1'_eq, hdue1, inv1⟩ := neighbour_timer_spec inv place hpl8 n hn_get hnz hwn
          rw [hs1, ok.injEq] at hnt'; subst hnt'
          have hs1_now : s1.now = s.now := by rw [hs1'_eq]
          have hol2 := ih inv1 pl1 (by omega) (by omega) (by rw [hs1_now]; omega) (hs1_now ▸ hlp)
          omega
        · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs1; subst hs1
          exact ih inv pl1 (by omega) (by omega) hdue hlp
      | Multicast | Unicast =>
        rw [hwn, ok.injEq, Prod.mk.injEq] at hwb; rcases hwb with ⟨rfl, rfl⟩
        have hd_nf : decide (¬ false = true) = true := by decide
        have hd_nF : decide (¬ False) = true := by decide
        by_cases ha0 : asrc = 0#u128
        · have hwn_nz : n.want_ns ≠ .Nothing := by simp [hwn]
          have hno_ass : ¬ ∃ a, q.nd.assigned a = true := by
            rintro ⟨a, ha⟩; unfold _root_.Link.Calls.NdState.assigned at ha
            rw [inv.own_eq, List.any_eq_true] at ha; obtain ⟨x, hx, hxp⟩ := ha
            obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
            cases hst : o.state <;> simp [hst] at hfm
            · subst hfm; simp at hxp
            · exact hasrc_z ha0 o ho hst
          obtain ⟨dl1, s1', -, q1, hdl1, hs1'_def, -, -, inv1⟩ :=
            timers_loop1_ns_unsendable inv hdue place hpl8 n hn_get hnz hwn_nz hno_ass
          have hcf := inv.cache_fields n (List.mem_of_getElem? hn_get) hnz
          have hreach_ip := (hcf.2.2.2.2.2.2.1 hwn_nz).2
          obtain ⟨⟨en0, hb0⟩, hm0, hen0v, hb0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, Array.val_to_slice, hcache8]; exact hpl8))
          have hen0_eq : en0 = n := by
            have h := List.getElem?_eq_getElem (by rw [hcache8]; exact hpl8 : place.val < s.nd.cache.val.length)
            rw [hn_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
          have hd_as0 : decide (asrc = 0#u128) = true := decide_eq_true ha0
          simp only [hd_nf, hd_nF, hd_as0, Bool.true_and, ↓reduceIte, mem_cache_mut, array_as_mut_eq, Std.bind_ok, uncurry_apply_pair, hm0, lift] at hs1
          have hs1_eq' : s1 = s1' := by
            rcases hreach_ip with hrc | hrc <;>
              (simp only [hrc, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1, ok.injEq] at hs1; rw [← hs1, hs1'_def, hen0_eq, hb0v])
          have hs1_now : s1.now = s.now := by rw [hs1_eq', hs1'_def]
          have hs1_due : s1.due = s.due := by rw [hs1_eq', hs1'_def]
          have hs1_ol : s1.owed_len = s.owed_len := by rw [hs1_eq', hs1'_def]
          rw [← hs1_ol]
          exact ih (hs1_eq' ▸ inv1) pl1 (by omega) (by omega) (by rw [hs1_now, hs1_due]; exact hdue) (hs1_now ▸ hlp)
        · have hd_as0 : decide (asrc = 0#u128) = false := decide_eq_false ha0
          simp only [hd_nf, hd_nF, hd_as0, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Bool.false_and, ok.injEq] at hs1
          subst hs1
          exact ih inv pl1 (by omega) (by omega) hdue hlp

/-- `discovery.Link.timers` never increases `linkBurst`. -/
theorem linkBurst_timers_le {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    linkBurst s' ≤ linkBurst s ∧ coreWakeRank s' ≤ coreWakeRank s ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      dadRetryRank s' ≤ dadRetryRank s := by
  obtain ⟨s1, -, q1, hl0, -, -, hs1_eq, -, hcore1, -, -, -, -, inv1⟩ :=
    timers_loop0_rank_post s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hdu1 := dadUnsent_timers_loop0_le s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0
  have hdr1 := dadRetry_timers_loop0_le s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, -, q2, hl1, -, -, hs2_eq, -, -, hcore2, -, -, -, -, inv2⟩ :=
    timers_loop1_rank_post 8 inv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue)
  have hol2 := owed_len_timers_loop1_le 8 inv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue) hl1
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, -, q3, hl2, -, -, hn3_eq, -, hcore3, -, -, inv3⟩ := timers_loop2_rank_post inv2
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.enabled_at 1001#u64 = ok (decide (n3.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.solicit_at
  let s4_pre : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
  obtain ⟨d4, hd4, -, -⟩ := LinkLayerNdCore.next_due_spec s4_pre (by change n3.own_len.val ≤ 4; exact inv3.own_len_le)
  let s_out : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s_out := by
    have hs1_re : ({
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
        dest_next := s1.nd.dest_next },
      owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
      owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
      now := s1.now, due := s1.due, unheld_since := s1.unheld_since, arp_due := s1.arp_due } : ArrayLink) = s1 := by
      cases s1 with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    rw [hs1_re, ← hs1_now, hl1, Std.bind_ok]; simp only [uncurry_apply_pair]
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now, h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok, ← hs2_now]
    have hs4_re : ({
      medium := s2.medium, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, neighbours := s2.neighbours, keep_ms := s2.keep_ms,
      nd := { n3 with solicit_at := sol3 }, owed := s2.owed, owed_start := s2.owed_start,
      owed_len := s2.owed_len, owed_up := s2.owed_up, owed_up_start := s2.owed_up_start,
      owed_up_len := s2.owed_up_len, now := s2.now, due := s2.due,
      unheld_since := s2.unheld_since, arp_due := s2.arp_due } : ArrayLink) = s4_pre := by
      cases s2; rfl
    rw [hs4_re, hd4, Std.bind_ok]
  rw [ht_exec, ok.injEq] at htm; subst htm
  have hcore4_le : coreWakeRank s_out ≤ coreWakeRank { s2 with nd := n3 } := by
    have h1 : coreWakeRank s_out =
        (if sol3 == core.num.U64.MAX then 0 else 10) +
        10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
        (n3.cache.val.map cacheSlotWeight).sum +
        40 * unresolvedNoCacheCount { s2 with nd := n3 } +
        100 * knownNdCount { s2 with nd := n3 } := by
      unfold coreWakeRank unresolvedNoCacheCount knownNdCount; rfl
    rw [h1]; unfold coreWakeRank; dsimp only [sol3]
    by_cases hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hcond, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hcond, ↓reduceIte]; exact le_refl _
  have hol_all : s_out.owed_len.val ≤ s.owed_len.val := by
    change s2.owed_len.val ≤ s.owed_len.val
    have h1 : s1.owed_len.val = s.owed_len.val := by rw [hs1_eq]
    omega
  have hdu_all : dadUnsentCount s_out ≤ dadUnsentCount s := by
    have h1 : dadUnsentCount s_out = dadUnsentCount s1 := by
      unfold dadUnsentCount; change ((n3.own.val.take n3.own_len.val).countP _) = _
      rw [hn3_eq, hs2_eq]
    omega
  have hrs_all : rsBurst s_out ≤ rsBurst s := by
    unfold rsBurst; change (if sol3 == core.num.U64.MAX then 0 else 3 - n3.solicitations.val) ≤ _
    have h1 : n3.solicit_at = s.nd.solicit_at := by rw [hn3_eq, hs2_eq, hs1_eq]
    have h2 : n3.solicitations = s.nd.solicitations := by rw [hn3_eq, hs2_eq, hs1_eq]
    dsimp only [sol3]
    by_cases hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hcond, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rw [h1, h2]
  have harp_all : arpBurst s_out = arpBurst s := by
    unfold arpBurst; change (s2.neighbours.val.countP _) = _; rw [hs2_eq, hs1_eq]
  have hdr_all : dadRetryRank s_out ≤ dadRetryRank s := by
    have h1 : dadRetryRank s_out = dadRetryRank s1 := by
      unfold dadRetryRank; change ((n3.own.val.take n3.own_len.val).map _).sum = _
      rw [hn3_eq, hs2_eq]
    omega
  exact ⟨by unfold linkBurst; omega, by omega, hol_all, hdr_all⟩

private theorem owed_len_prune_owed_loop1_le :
    ∀ (m : Nat) (s s' : ArrayLink) (j : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      j.val ≤ s.owed_len.val → 2 * s.owed_len.val - j.val ≤ m →
      discovery.Link.prune_owed_loop1 Mem s 8#usize j = ok
        (s'.medium, s'.address, s'.addresses, s'.addresses_len,
         s'.neighbours, s'.keep_ms, s'.nd, s'.owed, s'.owed_start,
         s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
         s'.now, s'.due, s'.unheld_since, s'.arp_due) →
      s'.owed_len.val ≤ s.owed_len.val := by
  intro m; induction m with
  | zero =>
    intro s s' j _ _ hj hm hlp
    have hge : ¬ (j < s.owed_len) := fun h => by have : j.val < s.owed_len.val := h; omega
    rw [discovery.Link.prune_owed_loop1, ite_eq_right hge, ok.injEq] at hlp
    cases s; cases s'; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, hol, _⟩; rw [hol]
  | succ m ih =>
    intro s s' j hst hlen hj hm hlp
    by_cases hlt : j < s.owed_len
    · have hj_lt : j.val < s.owed_len.val := hlt
      have hj8 : j.val < 8 := by omega
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start j 8#usize hst hj8 (by decide)
      have hidx8 : idx.val < 8 := by rw [hidxv]; exact Nat.mod_lt _ (by decide)
      have howed8 : s.owed.val.length = 8 := owed_len_8 s
      obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; exact hidx8))
      rw [discovery.Link.prune_owed_loop1, ite_eq_left hlt, hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok] at hlp
      cases item with
      | Arp _ =>
        obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
        have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
        rw [hj1, Std.bind_ok] at hlp
        exact ih s s' j1 hst hlen (by omega) (by omega) hlp
      | Nd out =>
        dsimp only at hlp
        by_cases hall : out.destination = nd.ALL_NODES
        · obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
          have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
          rw [ite_eq_left hall, hj1, Std.bind_ok] at hlp
          exact ih s s' j1 hst hlen (by omega) (by omega) hlp
        · rw [ite_eq_right hall] at hlp
          obtain ⟨ores, hres, hlp⟩ := wp_bind_ok hlp
          cases ores with
          | some link =>
            dsimp only at hlp
            obtain ⟨⟨_, ab⟩, -, hlp⟩ := wp_bind_ok hlp
            obtain ⟨s2, -, hlp⟩ := wp_bind_ok hlp
            obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
            have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
            rw [hj1, Std.bind_ok] at hlp
            let s_u : ArrayLink := { s with owed := ab s2 }
            have hs_u_ol : s_u.owed_len.val = s.owed_len.val := rfl
            have := ih s_u s' j1 hst (by omega) (by omega) (by omega) hlp
            omega
          | none =>
            dsimp only at hlp
            cases htl : out.target_link with
            | Resolve =>
              rw [htl, Std.bind_ok] at hlp
              simp only [↓reduceIte] at hlp
              obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
              have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
              rw [hj1, Std.bind_ok] at hlp
              exact ih s s' j1 hst hlen (by omega) (by omega) hlp
            | Known =>
              rw [htl, Std.bind_ok] at hlp
              simp only [Bool.false_eq_true, ↓reduceIte] at hlp
              obtain ⟨⟨_, ab⟩, -, hlp⟩ := wp_bind_ok hlp
              obtain ⟨s2, -, hlp⟩ := wp_bind_ok hlp
              let s_u : ArrayLink := { s with owed := ab s2 }
              have hs_u_ol : s_u.owed_len.val = s.owed_len.val := rfl
              obtain ⟨cnt, hcnt_exec, hcnt_val⟩ := unresolved_owed_count_spec s_u hst hlen
              rw [hcnt_exec, Std.bind_ok] at hlp
              by_cases hge8 : cnt ≥ 8#usize
              · rw [ite_eq_left hge8] at hlp
                have hpos : 0 < unresolvedCount (ringElems s_u.owed.val s_u.owed_start.val s_u.owed_len.val 8) := by
                  have : cnt.val ≥ 8 := hge8; rw [← hcnt_val]; omega
                obtain ⟨s1, _, _, hdrop_exec, -, hs1_st, hs1_len, -⟩ :=
                  drop_oldest_unresolved_pure s_u hst hlen hpos
                rw [hdrop_exec, Std.bind_ok] at hlp
                have := ih s1 s' j hs1_st (by omega) (by omega) (by omega) hlp
                omega
              · rw [ite_eq_right hge8] at hlp
                obtain ⟨j1, hj1, hj1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (usize_add1_bound (by omega)))
                have hj1_val : j1.val = j.val + 1 := by simpa using hj1v
                rw [hj1, Std.bind_ok] at hlp
                have := ih s_u s' j1 hst (by omega) (by omega) (by omega) hlp
                omega
    · rw [discovery.Link.prune_owed_loop1, ite_eq_right hlt, ok.injEq] at hlp
      cases s; cases s'; simp only [Prod.mk.injEq] at hlp
      rcases hlp with ⟨_, _, _, _, _, _, _, _, _, hol, _⟩; rw [hol]

/-- `discovery.Link.prune_owed` never increases `linkBurst`. -/
theorem linkBurst_prune_owed_le {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    linkBurst s' ≤ linkBurst s ∧ dadRetryRank s' ≤ dadRetryRank s := by
  have hst0 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ linkBurst s1 ≤ linkBurst s ∧ dadRetryRank s1 ≤ dadRetryRank s ∧
      StateInv c s1 q1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, -, q1, htm, -, -, hnow1, -, -, inv1⟩ := timers_spec inv hdue
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htm, hnow1, (linkBurst_timers_le inv hdue htm).1,
        (linkBurst_timers_le inv hdue htm).2.2.2, inv1⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl, le_refl _, le_refl _, inv⟩
  obtain ⟨s1, q1, hs1_exec, hnow1, hb1, hdr1, inv1⟩ := hst0
  obtain ⟨s2, -, q2, hexp, -, -, hs2_eq, hs2_ol, -, -, inv2⟩ := expire_anycast_owed_spec inv1
  obtain ⟨-, hcore2_le, -⟩ := expire_anycast_owed_rank_post s1 inv1.owed_start_lt inv1.owed_len_le hexp
  have hb2 : linkBurst s2 ≤ linkBurst s1 := by
    have hdu : dadUnsentCount s2 = dadUnsentCount s1 := by unfold dadUnsentCount; rw [hs2_eq]
    have hrs : rsBurst s2 = rsBurst s1 := by unfold rsBurst; rw [hs2_eq]
    have harp : arpBurst s2 = arpBurst s1 := by unfold arpBurst; rw [hs2_eq]
    unfold linkBurst; omega
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  obtain ⟨s3, q3, hloop0, hmr3, hnow3, -, -, holen3, -, -, hnb3, -, -, -,
    hown3, hownl3, -, hsa3, hsols3, -, -, -, -, -, -, -, -, inv3⟩ :=
    prune_owed_loop0_midRank_post s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hnores3 : ∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
      out.target_link = .Resolve →
      ∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.address = out.destination → n.entry.reach = .Incomplete := by
    intro out hout htl n hn hnz hna
    by_contra hne
    have hkn := resolved_not_resolve_of_stateInv inv3 hout hn hnz hna hne
    rw [htl] at hkn; cases hkn
  obtain ⟨s4, hloop1, hs4_eq, hmid4_le⟩ :=
    prune_owed_loop1_midRank_post (2 * s3.owed_len.val) s3 0#usize inv3.owed_start_lt inv3.owed_len_le
      (Nat.zero_le _) (by simp) hnores3 inv3.cache_nodup
  have hol4 := owed_len_prune_owed_loop1_le (2 * s3.owed_len.val) s3 s4 0#usize inv3.owed_start_lt inv3.owed_len_le
    (Nat.zero_le _) (by simp) hloop1
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, owed_len_8])
  have hpr_exec : discovery.Link.prune_owed Mem s s.now = ok s4 := by
    unfold discovery.Link.prune_owed
    rw [hs1_exec, Std.bind_ok, ← hnow1, hexp, Std.bind_ok, ← hs2_now]
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok, hlen8]
    rw [hloop0, Std.bind_ok]; simp only [uncurry_apply_pair]
    have hs3_mk : ({
        medium := s3.medium, address := s3.address, addresses := s3.addresses,
        addresses_len := s3.addresses_len, neighbours := s3.neighbours, keep_ms := s3.keep_ms,
        nd := s3.nd, owed := s3.owed, owed_start := s3.owed_start, owed_len := s3.owed_len,
        owed_up := s3.owed_up, owed_up_start := s3.owed_up_start, owed_up_len := s3.owed_up_len,
        now := s3.now, due := s3.due, unheld_since := s3.unheld_since, arp_due := s3.arp_due } : ArrayLink) = s3 := rfl
    rw [hs3_mk, hloop1, Std.bind_ok]; simp only [uncurry_apply_pair]
  rw [hpr_exec, ok.injEq] at hpr; subst hpr
  obtain ⟨s4', -, q4', hpr_sp, -, -, -, -, hknown4, -, -, inv4⟩ := prune_owed_spec inv
  rw [hpr_exec, ok.injEq] at hpr_sp; subst hpr_sp
  have hcore4_eq_mid4 : midRank s4 = coreWakeRank s4 := by
    apply midRank_eq_coreWakeRank_of_clean
    intro out hout hkn hne_all
    obtain ⟨_, lv, -, -, hlive⟩ := inv4.owed_nd_rel
    have hout_nd : out ∈ owedNds (ringElems s4.owed.val s4.owed_start.val s4.owed_len.val 8) :=
      List.mem_filterMap.mpr ⟨Owed.Nd out, hout, rfl⟩
    obtain ⟨sol, -, hrel⟩ := list_forall2_mem_left hlive hout_nd
    have hsrc := ndNaRel_non_allNodes_src hrel hne_all
    have hnm : _root_.Link.Nd.isMulticast (ip6Of out.destination) = false := by
      rw [hsrc.2]; exact hrel.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨en, hq_en, hrc_ne, -⟩ := hknown4 out hout hkn hnm
    rw [inv4.cache_eq] at hq_en
    cases hfd : s4.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of out.destination)) with
    | none => rw [hfd] at hq_en; simp at hq_en
    | some nb =>
      rw [hfd] at hq_en; simp only [Option.map_some, Option.some.injEq] at hq_en
      have hp := List.find?_some hfd
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      refine ⟨nb, List.mem_of_find?_eq_some hfd, hp.1, ip6Of_inj hp.2, ?_⟩
      intro hinc; rw [← hq_en, readEntry, hinc] at hrc_ne; exact hrc_ne rfl
  have hcore4_le2 : coreWakeRank s4 ≤ coreWakeRank s2 := by
    have hmid2_le := midRank_le_coreWakeRank s2
    rcases hmr3 with hs3_s2 | hdrop3
    · rw [← hcore4_eq_mid4]; rw [hs3_s2] at hmid4_le; omega
    · rw [← hcore4_eq_mid4]; omega
  have hdu4 : dadUnsentCount s4 = dadUnsentCount s2 := by
    unfold dadUnsentCount; rw [hs4_eq, hown3, hownl3]
  have hrs4 : rsBurst s4 = rsBurst s2 := by
    unfold rsBurst; rw [hs4_eq, hsa3, hsols3]
  have harp4 : arpBurst s4 = arpBurst s2 := by
    unfold arpBurst; rw [hs4_eq, hnb3]
  have holen3_val : s3.owed_len.val = s2.owed_len.val := congrArg UScalar.val holen3
  have hb42 : linkBurst s4 ≤ linkBurst s2 := by unfold linkBurst; omega
  have hdr42 : dadRetryRank s4 = dadRetryRank s2 := by
    unfold dadRetryRank; rw [hs4_eq, hown3, hownl3]
  have hdr21 : dadRetryRank s2 = dadRetryRank s1 := by
    unfold dadRetryRank; rw [hs2_eq]
  exact ⟨by omega, by omega⟩

end LinkLayerWakeProgress
