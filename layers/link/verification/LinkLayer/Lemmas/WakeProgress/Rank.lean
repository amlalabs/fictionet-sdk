import LinkLayer.Lemmas.Arp.ResolveOwed
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Constants

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

Provides the progress and quiescence bridge for `LinkLayerTop`:
1. `wakeRank` (`LinkLayerProgress.linkRank + 100 * knownNdCount`), `SolicitAtInv`,
   and monotonicity across `advance` and `request_header = none`.
2. `timers_rank_post` & `timers_rank_le` (plus strict decrease and post-timers quiescence).
3. `prune_owed_rank_post` & `prune_owed_rank_le`.
4. Raw quiescence and empty-pull readbacks.
5. `wake_step_progress` (Clause 4 of `MeetsRfc.progress`).

This file: `knownNdCount`, `wakeRank`, `isTentative`, `coreWakeRank`, `wakeRank_eq_core`, `SolicitAtInv`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-! ## Section 1: `knownNdCount`, `wakeRank`, `SolicitAtInv`, and pure helpers -/

/-- Number of `Owed.Nd` entries in `s.owed`. -/
def knownNdCount (s : ArrayLink) : Nat :=
  (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).countP fun
    | .Arp _ => false
    | .Nd _ => true

theorem knownNdCount_congr {s s' : ArrayLink} (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    knownNdCount s' = knownNdCount s := by
  unfold knownNdCount; rw [owed, start, len]

/-- True monotonic progress rank for `ArrayLink` (extends `LinkLayerProgress.linkRank`
with `100 * knownNdCount s` so expiring anycast NAs strictly decreases the rank,
plus `(if s.now.val < U64.max / 2 then 1 else 0)` so any wake advance crossing
`U64.max / 2` strictly decreases the rank). -/
noncomputable def wakeRank (s : ArrayLink) : Nat :=
  LinkLayerProgress.linkRank s + 100 * knownNdCount s +
    (if s.now.val < U64.max / 2 then 1 else 0)

def isTentative (o : nd.Own) : Bool :=
  match o.state with | .Tentative => true | _ => false

/-- Core rank terms before `due < pureNextDue`, `arp_due < pureExactArpDue`,
and `now < U64.max / 2`. -/
def coreWakeRank (s : ArrayLink) : Nat :=
  (if s.nd.solicit_at == core.num.U64.MAX then 0 else 10) +
  10 * (s.nd.routers.val.countP fun r => r.address != 0#u128) +
  10 * ((s.nd.own.val.take s.nd.own_len.val).countP isTentative) +
  (s.nd.cache.val.map cacheSlotWeight).sum +
  100 * knownNdCount s

theorem wakeRank_eq_core (s : ArrayLink) :
    wakeRank s = coreWakeRank s +
      (if s.due.val < pureNextDue s then 1 else 0) +
      (if s.arp_due.val < pureExactArpDue s ∧ s.now.val < U64.max / 2 then 1 else 0) +
      (if s.now.val < U64.max / 2 then 1 else 0) := by
  have htent : ∀ (p : nd.Own → Bool), (∀ o, p o = isTentative o) → ∀ l : List nd.Own,
      l.countP p = l.countP isTentative :=
    fun p hp l => List.countP_congr fun o _ => by rw [hp o]
  unfold wakeRank coreWakeRank LinkLayerProgress.linkRank
  rw [htent _ (fun o => by cases h : o.state <;> simp [isTentative, h])]
  omega

/-- The next deadline reads only these fields. -/
theorem pureNextDue_congr {s1 s2 : ArrayLink} (own : s1.nd.own = s2.nd.own) (len : s1.nd.own_len = s2.nd.own_len)
    (cache : s1.nd.cache = s2.nd.cache) (routers : s1.nd.routers = s2.nd.routers)
    (retrans : s1.nd.retrans_ms = s2.nd.retrans_ms) (asks : s1.nd.solicit_at = s2.nd.solicit_at) :
    pureNextDue s1 = pureNextDue s2 := by
  unfold pureNextDue
  simp only [nsDueAt_congr own len retrans, own, len, cache, routers, asks]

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
  have hs'_eq := (request_header_none_exact inv hreq).fields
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
    (hge : s.arp_due.val ≤ s.now.val)
    (hqueue : s'.owed_up_len.val = 0) :
    s'.arp_due.val = pureExactArpDue s ∧
    (s.now.val < pureExactArpDue s → wakeRank s' < wakeRank s) := by
  have hs'_eq := (request_header_none_exact inv hreq).fields
  obtain ⟨hval, hstrict⟩ := linkRank_request_header_none_strict inv hreq hhalf hge hqueue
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
    | zero => simp [List.set, Nat.add_comm, Nat.add_left_comm]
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
      | _ => min n.deadline.val (nsDueAt s.nd n.ns_spaced_from)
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
          | _ => min acc1 (nsDueAt s.nd n.ns_spaced_from)) →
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
    rw [hstep_own (fun acc o => by cases h : o.state <;> simp) _ _ h0]
    have h1 : (s.nd.own.val.take s.nd.own_len.val).foldl (fun acc o => min acc (fOwn o)) s.nd.solicit_at.val ≤ U64.max :=
      Nat.le_trans (foldl_min_le_init _ _ _) h0
    rw [hstep_cache (fun acc n => by
        by_cases hz : (n.address == 0#u128) = true
        · simp [hz]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]; cases h : n.want_ns <;> simp)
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
            | _ => min n.deadline.val (nsDueAt s.nd n.ns_spaced_from)) ≤
            nsDueAt s.nd n.ns_spaced_from := by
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

/-! ## Section 2: `resolve_owed_na`, `finish_apply6`, and `timers` rank & quiescence -/

/-- What `resolve_owed_na_rank` gives about `s'`. -/
structure ResolveOwedNaRankPost (s : ArrayLink) (dst : U128) (en : nd.Entry) (s' : ArrayLink) : Prop where
  run : discovery.Link.resolve_owed_na Mem s s.now dst en = ok s'
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  known_le : knownNdCount s' ≤ knownNdCount s
  incomplete_eq : (en.reach = .Incomplete → s' = s)

theorem resolve_owed_na_rank (s : ArrayLink) (dst : U128) (en : nd.Entry)
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8) :
    ∃ s', ResolveOwedNaRankPost s dst en s' := by
  obtain ⟨s', run⟩ := resolve_owed_na_total s s.now dst en hst hlen
  obtain ⟨start, len, known⟩ := resolve_owed_na_count (fun | .Arp _ => false | .Nd _ => true)
    (fun _ _ => rfl) run hst hlen
  refine ⟨s', run, LinkEffect.resolve_owed_na_frame Mem run, start, len, known, fun unknown => ?_⟩
  exact Library.ok_inj (run.symm.trans (LinkEffect.resolve_owed_na_skip Mem _ (.inl unknown)))

end LinkLayerWakeProgress
