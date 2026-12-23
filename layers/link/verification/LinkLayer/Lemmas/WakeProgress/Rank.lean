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

/-- True monotonic progress rank for `ArrayLink` (extends `LinkLayerProgress.linkRank`
with `100 * knownNdCount s` so expiring anycast NAs strictly decreases the rank,
plus `(if s.now.val < U64.max / 2 then 1 else 0)` so any wake advance crossing
`U64.max / 2` strictly decreases the rank). -/
def wakeRank (s : ArrayLink) : Nat :=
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
      | _ => min n.deadline.val (activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))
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
          | _ => min acc1 (activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) →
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
            | _ => min n.deadline.val (activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val))) ≤
            activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) := by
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

/-- What `resolve_owed_na_loop_rank` gives about `s'`. -/
structure ResolveOwedNaLoopRankPost (dst : U128) (link : Std.Array U8 6#usize) (s : ArrayLink) (k : Usize) (s' : ArrayLink) : Prop where
  run : discovery.Link.resolve_owed_na_loop Mem s s.now dst link 8#usize k =
      ok (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len,
        s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
        s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
        s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
        s'.upward_notices,
        s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral)
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  known_le : knownNdCount s' ≤ knownNdCount s

/-- `resolve_owed_na_loop` never increases `knownNdCount`. -/
theorem resolve_owed_na_loop_rank (dst : U128) (link : Std.Array U8 6#usize) :
    ∀ (m : Nat) (s : ArrayLink) (k : Usize),
      s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      k.val ≤ s.owed_len.val → s.owed_len.val - k.val = m →
      ∃ s' : ArrayLink, ResolveOwedNaLoopRankPost dst link s k s' := by
  intro m
  induction m with
  | zero =>
    intro s k hst hlen hk hm
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    exact ⟨s,
        { run := by
            rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)],
          frame := rfl,
          owed_start_lt := hst,
          owed_len_le := le_refl _,
          known_le := le_refl _ }⟩
  | succ m ih =>
    intro s k hst hlen hk hm
    have hlt : k < s.owed_len := by scalar_tac
    have hk_lt : k.val < s.owed_len.val := hlt
    have h8v : (8#usize).val = 8 := rfl
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hst (by omega) (by decide)
    rw [h8v] at hidxv
    have hidx8 : idx.val < 8 := by rw [hidxv]; omega
    have howed8 : s.owed.val.length = 8 := owed_len_8 s
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice, howed8]; omega))
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      have hlt_o : idx.val < s.owed.val.length := by rw [howed8]; omega
      rw [← hidxv, LinkStationSend.getD_eq _ _ _ hlt_o]
      simpa [Array.val_to_slice] using hitemv.symm
    cases hitem_c : item with
    | Arp a =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      obtain ⟨s', ih_post⟩ := ih s k1 hst hlen (by omega) (by omega)
      exact ⟨s',
          { run := by
              rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hidx,
              Std.bind_ok, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c]
              simp only [hk1, Std.bind_ok, ih_post.run],
            frame := ih_post.frame,
            owed_start_lt := ih_post.owed_start_lt,
            owed_len_le := ih_post.owed_len_le,
            known_le := ih_post.known_le }⟩
    | Nd out =>
      by_cases hdeq : out.destination = dst
      · have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
          have hsp := U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; omega)
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
          have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [LinkEffect.max_rtr_solicitation_delay_ms_eq])
          rwa [this] at hr
        have hstep_res : ∀ (w : When) (expired : Bool),
            (∀ r, (if expired = true then do
                  let (_, self1) ← Link.pop_owed Mem s k
                  discovery.Link.resolve_owed_na_loop Mem self1 s.now dst link 8#usize k
                else do
                  let (s1, as_mut_back) ← Mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed
                  let s2 ← s1.update idx (Owed.Nd { out with «to» := link, anycast_at := w })
                  let k1 ← k + 1#usize
                  discovery.Link.resolve_owed_na_loop Mem { s with owed := as_mut_back s2 } s.now dst link 8#usize k1) =
                ok r →
              discovery.Link.resolve_owed_na_loop Mem s s.now dst link 8#usize k = ok r) →
            ∃ s' : ArrayLink, ResolveOwedNaLoopRankPost dst link s k s' := by
          intro w expired hpre
          by_cases hex : expired = true
          · obtain ⟨popped, s1, pop_owed_spec_post⟩ :=
              pop_owed_spec s k hst hlen hk_lt
            have hpop := pop_owed_spec_post.run
            have hs1_st := pop_owed_spec_post.owed_start_lt
            have hs1_len := pop_owed_spec_post.owed_len_dec
            have hs1_eq := pop_owed_spec_post.frame
            have hpop_split := pop_owed_spec_post.split
            have hpop_ring := pop_owed_spec_post.ring
            have hs1_now : s1.now = s.now := by rw [hs1_eq]
            have hkn1 : knownNdCount s1 ≤ knownNdCount s := by
              unfold knownNdCount
              rw [hpop_ring, List.countP_append]
              conv_rhs => rw [hpop_split, List.countP_append, List.countP_cons]
              omega
            obtain ⟨s', ih_post⟩ := ih s1 k hs1_st (by omega) (by omega) (by omega)
            refine ⟨s',
                { run := ?_,
                  frame := by rw [ih_post.frame, hs1_eq],
                  owed_start_lt := ih_post.owed_start_lt,
                  owed_len_le := by have := ih_post.owed_len_le; omega,
                  known_le := Nat.le_trans ih_post.known_le hkn1 }⟩
            apply hpre
            simp only [hex, ↓reduceIte]
            rw [hpop, Std.bind_ok, ← hs1_now]; exact ih_post.run
          · let out_k : ndwire.NdOut := { out with «to» := link, anycast_at := w }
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
              have changed := countP_set (fun | .Arp _ => false | .Nd _ => true)
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) k.val (.Nd out_k) (by omega)
              rw [hitem_eq, hitem_c] at changed
              exact Nat.add_right_cancel changed
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
            obtain ⟨s', ih_post⟩ := ih s1 k1 hst hlen (by rw [hs1_len]; omega) (by rw [hs1_len]; omega)
            refine ⟨s',
                { run := ?_,
                  frame := by rw [ih_post.frame],
                  owed_start_lt := ih_post.owed_start_lt,
                  owed_len_le := ih_post.owed_len_le,
                  known_le := by have := ih_post.known_le; omega }⟩
            apply hpre
            simp only [eq_false hex, ↓reduceIte]
            simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair]
            rw [show Owed.Nd { out with «to» := link, anycast_at := w } = Owed.Nd out_k from rfl,
              hsl2, Std.bind_ok, hk1, Std.bind_ok]
            exact ih_post.run
        cases hat : out.anycast_at with
        | Never =>
          refine hstep_res When.Never false (fun r hs' => ?_)
          rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hidx,
          Std.bind_ok, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c]
          simp only [hdeq, ↓reduceIte, hat]
          simpa only [Std.bind_ok, uncurry_apply_pair, ← hdeq, mem_owed_mut] using hs'
        | At t =>
          have hel : elapsed s.now t 1001#u64 = ok (decide (t.val + 1001 ≤ s.now.val)) := by
            simpa using elapsed_spec s.now t 1001#u64
          refine hstep_res (When.At t)
            (decide (t.val + 1001 ≤ s.now.val) && !LinkEffect.deferredBefore s s.now) (fun r hs' => ?_)
          rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hidx,
          Std.bind_ok, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c]
          simp only [hdeq, ↓reduceIte, hat]
          by_cases hle : t.val + 1001 ≤ s.now.val
          · simp only [hle, decide_true, Bool.true_and] at hs'
            simpa [h1001, hel, hle, LinkEffect.deferred_before_eq, ← hdeq, mem_owed_mut] using hs'
          · simp only [hle, decide_false, Bool.false_and] at hs'
            simpa only [h1001, Std.bind_ok, hel, hle, decide_false, Bool.false_eq_true, ↓reduceIte,
              uncurry_apply_pair, ← hdeq, mem_owed_mut] using hs'
      · obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
        obtain ⟨s', ih_post⟩ := ih s k1 hst hlen (by omega) (by omega)
        exact ⟨s',
            { run := by
                rw [discovery.Link.resolve_owed_na_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt), hidx,
                Std.bind_ok, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c]
                simp only [hdeq, ↓reduceIte]
                simp only [hk1, Std.bind_ok, ih_post.run],
              frame := ih_post.frame,
              owed_start_lt := ih_post.owed_start_lt,
              owed_len_le := ih_post.owed_len_le,
              known_le := ih_post.known_le }⟩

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
  by_cases hinc : en.reach = .Incomplete
  · refine ⟨s,
        { run := by unfold discovery.Link.resolve_owed_na; simp [hinc],
          frame := rfl,
          owed_start_lt := hst,
          owed_len_le := le_refl _,
          known_le := le_refl _,
          incomplete_eq := fun _ => rfl }⟩
  · have hmatch : (match en.reach with
        | nd.Reach.Incomplete => ok true | nd.Reach.Reachable => ok false | nd.Reach.Stale => ok false
        | nd.Reach.Delay => ok false | nd.Reach.Probe => ok false) = ok false := by
      cases h : en.reach <;> simp [h] at hinc ⊢
    by_cases hskip : s.owed_len = 0#usize ∨ dst = nd.ALL_NODES
    · refine ⟨s,
          { run := ?_,
            frame := rfl,
            owed_start_lt := hst,
            owed_len_le := le_refl _,
            known_le := le_refl _,
            incomplete_eq := fun h => absurd h hinc }⟩
      unfold discovery.Link.resolve_owed_na
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      rcases hskip with h0 | hall0
      · simp [h0]
      · simp [hall0]
    · have hne1 : s.owed_len ≠ 0#usize := fun h => hskip (Or.inl h)
      have hne2 : dst ≠ nd.ALL_NODES := fun h => hskip (Or.inr h)
      obtain ⟨s', resolve_owed_na_loop_rank_post⟩ :=
        resolve_owed_na_loop_rank dst en.link s.owed_len.val s 0#usize hst hlen (Nat.zero_le _) (by simp)
      refine ⟨s',
          { run := ?_,
            frame := resolve_owed_na_loop_rank_post.frame,
            owed_start_lt := resolve_owed_na_loop_rank_post.owed_start_lt,
            owed_len_le := resolve_owed_na_loop_rank_post.owed_len_le,
            known_le := resolve_owed_na_loop_rank_post.known_le,
            incomplete_eq := fun h => absurd h hinc }⟩
      unfold discovery.Link.resolve_owed_na
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      have hlen8 : s.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
      simp [hne1, hne2, array_as_ref_eq, hlen8, resolve_owed_na_loop_rank_post.run]

end LinkLayerWakeProgress
