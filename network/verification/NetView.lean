module

public import NetModel

@[expose] public section

/-! # What a machine shows

`view` reads the translated machine's own fields: its configuration, its
clock, the rows of its link heaps and of its held pairs, and its counters.
It only converts. `view_represents` says a machine that stands for a model
state (`Inv`) shows that state: the same configuration (gateways as a set),
clock and counters, and the same rows with multiplicity.

The rows: each model row with a due time is in the heap of its port's link,
each row without one is in the rows of the pair between its ports, and no
row is in two places.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetSetup NetLookupBuild NetTimelineBuild NetTimeline NetTimeFacts NetModel
open NetReach (Reach)

namespace NetView

/-- The translated configuration, read back as the spec's. -/
def specConfig (cfg : fictionet_network.setup.Config) : NetworkSpec.Config :=
  ⟨cfg.links.val.map specLink, cfg.routing.added.val.map specRoute,
    (List.range cfg.gateways.val.length).filter (fun p => (cfg.gateways.val[p]?).getD false),
    cfg.windows.added.val.map specWindow⟩

/-- The port a pair's packets go to. -/
def targetOf (cfg : fictionet_network.setup.Config) (pair : Nat) : Nat :=
  ((cfg.windows.pairs.val[pair]?).map (fun p => p.to.val)).getD 0

/-- The packets in a link's heap: bytes, port and due time. -/
def laneRows (port : Nat) (l : fictionet_network.Lane Packet) : List (NetworkSpec.Bytes × Nat × Option Nat) :=
  ((l.rows.val.take l.scheduled.val).filterMap id).map
    (fun d => (bytesOf d.packet, port, some d.deadline.val))

/-- The packets a pair holds, with no due time. -/
def holdRows (cfg : fictionet_network.setup.Config) (pair : Nat) (h : fictionet_network.Hold Packet) :
    List (NetworkSpec.Bytes × Nat × Option Nat) :=
  (((h.rows.val.take h.len.val).drop h.next.val).filterMap id).map
    (fun w => (bytesOf w.packet, targetOf cfg pair, none))

/-- `f i x ++ f (i + 1) y ++ ...` over a list. -/
def flatIdx {α β : Type} (f : Nat → α → List β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x ++ flatIdx f (i + 1) xs

/-- What the machine shows: its own configuration, clock, rows and counters. -/
def view (n : fictionet_network.Network Packet) : NetworkSpec.VisibleState :=
  ⟨specConfig n.config, tval n.now,
    flatIdx laneRows 0 n.lanes.val ++ flatIdx (holdRows n.config) 0 n.holds.val,
    n.taken.val, n.delivered.val, countsOf n.drops⟩

/-! ## The configuration -/

theorem specConfig_same (cfg : fictionet_network.setup.Config) (c : NetworkSpec.Config) (h : CInv cfg c) :
    (specConfig cfg).Same c := by
  refine ⟨h.links, h.routes, h.windows.added, fun p => ?_⟩
  rw [h.gateways p]
  simp only [specConfig, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hg⟩
    refine ⟨hp, ?_⟩
    rw [List.getElem?_eq_getElem hp] at hg
    simpa using hg
  · rintro ⟨hp, hg⟩
    refine ⟨hp, ?_⟩
    rw [List.getElem?_eq_getElem hp]
    simpa using hg

/-! ## Lists sorted into buckets -/

/-- Two tests no item passes both of split a list. -/
theorem filter_split {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, ¬ (p x = true ∧ q x = true)) →
      (l.filter p ++ l.filter q).Perm (l.filter (fun x => p x || q x)) := by
  intro l
  induction l with
  | nil => intro _; exact List.Perm.refl _
  | cons x xs ih =>
    intro hd
    have ih' := ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    have hx := hd x List.mem_cons_self
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.true_or, ↓reduceIte, List.cons_append]
      have hq : q x = false := by
        cases hq : q x with
        | false => rfl
        | true => exact absurd ⟨hp, hq⟩ hx
      rw [hq]
      exact List.Perm.cons x ih'
    | false =>
      cases hq : q x with
      | true =>
        simp only [List.filter_cons, hp, hq, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
        exact List.perm_middle.trans (List.Perm.cons x ih')
      | false =>
        simp only [List.filter_cons, hp, hq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact ih'

/-- The buckets of distinct keys, one after another, are the items whose key
is one of them. -/
theorem buckets_filter {α κ : Type} [DecidableEq κ] (key : α → κ) (l : List α) :
    ∀ ids : List κ, ids.Nodup →
      (ids.flatMap (fun i => l.filter (fun x => decide (key x = i)))).Perm
        (l.filter (fun x => decide (key x ∈ ids))) := by
  intro ids
  induction ids with
  | nil => intro _; simp
  | cons i ids ih =>
    intro nd
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons]
    refine ((List.Perm.refl _).append (ih nd.2)).trans ?_
    refine (filter_split _ _ l (fun x _ hx => ?_)).trans ?_
    · obtain ⟨h1, h2⟩ := hx
      simp only [decide_eq_true_eq] at h1 h2
      exact nd.1 (h1 ▸ h2)
    · apply List.Perm.of_eq
      apply List.filter_congr
      intro x _
      simp [List.mem_cons]

/-- The buckets of distinct keys that cover a list are the list. -/
theorem buckets {α κ : Type} [DecidableEq κ] (key : α → κ) (l : List α) (ids : List κ)
    (nd : ids.Nodup) (cover : ∀ x ∈ l, key x ∈ ids) :
    (ids.flatMap (fun i => l.filter (fun x => decide (key x = i)))).Perm l := by
  refine (buckets_filter key l ids nd).trans (List.Perm.of_eq ?_)
  rw [List.filter_eq_self]
  intro x hx
  simpa using cover x hx

/-- `flatIdx` over a list is the parts of its indexes, one after another. -/
theorem flatIdx_perm {α β : Type} (f : Nat → α → List β) (g : Nat → List β) :
    ∀ (l : List α) (i : Nat), (∀ j (hj : j < l.length), (f (i + j) l[j]).Perm (g (i + j))) →
      (flatIdx f i l).Perm ((List.range' i l.length).flatMap g) := by
  intro l
  induction l with
  | nil => intro i _; exact List.Perm.refl _
  | cons x xs ih =>
    intro i h
    simp only [flatIdx, List.length_cons, List.range'_succ, List.flatMap_cons]
    refine List.Perm.append (h 0 (by simp)) (ih (i + 1) (fun j hj => ?_))
    have := h (j + 1) (by simp only [List.length_cons]; omega)
    rw [show i + 1 + j = i + (j + 1) by omega]
    simpa using this

/-- Reading a list of optional rows after mapping them is mapping what is read. -/
theorem filterMap_map_some {α β : Type} (f : α → β) (l : List (Option α)) :
    (l.map (Option.map f)).filterMap id = (l.filterMap id).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simpa using ih
    | some a => simpa using ih

/-! ## The rows -/

/-- A model row as shown. -/
def shownRow (h : NetworkSpec.Held) : NetworkSpec.Bytes × Nat × Option Nat :=
  (h.packet.bytes, h.target, h.due)

/-- The ports a row without a due time is held between. -/
def ends (h : NetworkSpec.Held) : Nat × Nat := (h.packet.source, h.target)

/-- A link's rows are the model's rows due at its port. -/
theorem lane_rows {s : NetworkSpec.State} {t : Nat} {l : fictionet_network.Lane Packet} {first : Option U128}
    (h : LaneInv s t l first) : (laneRows t l).Perm ((dueOf s t).map shownRow) := by
  have hp := h.rows.map (fun r : Nat × NetworkSpec.Bytes × Nat × Nat => (r.2.1, t, some r.2.2.1))
  rw [List.map_map, List.map_map] at hp
  refine hp.trans (List.Perm.of_eq (List.map_congr_left (fun x hx => ?_)))
  simp only [dueOf, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨_, ht, hd⟩ := hx
  obtain ⟨d, hd'⟩ := Option.isSome_iff_exists.mp hd
  simp [dueModel, shownRow, ht, hd']

/-- A pair's rows are the model's rows held between its ports. -/
theorem hold_rows {c : NetworkSpec.Config} {s : NetworkSpec.State} {k : fictionet_network.timeline.Key}
    {x : fictionet_network.Hold Packet} {edge : Option U128} (cfg : fictionet_network.setup.Config) (pair : Nat)
    (target : targetOf cfg pair = k.to.val) (h : HoldInv c s k x edge) :
    holdRows cfg pair x = (heldOf s k.from.val k.to.val).map shownRow := by
  have hr := congrArg (List.filterMap id) h.rows
  rw [filterMap_map_some] at hr
  have hsome : ((heldOf s k.from.val k.to.val).map (fun x => some (waitModel x))).filterMap id =
      (heldOf s k.from.val k.to.val).map waitModel := by
    rw [List.filterMap_map]
    simp
  rw [hsome] at hr
  have hp := congrArg (List.map
    (fun r : Nat × NetworkSpec.Bytes × Nat × Nat => (r.2.1, k.to.val, (none : Option Nat)))) hr
  rw [List.map_map, List.map_map] at hp
  unfold holdRows
  rw [h.next, List.drop_zero, target]
  refine hp.trans (List.map_congr_left (fun y hy => ?_))
  simp only [heldOf, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hy
  obtain ⟨_, ⟨hd, _⟩, ht⟩ := hy
  simp [waitModel, shownRow, ht, Option.isNone_iff_eq_none.mp hd]

/-- The links' rows are the model's rows with a due time. -/
theorem lanes_rows (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : Reach c s) :
    (flatIdx laneRows 0 m.lanes.val).Perm
      ((s.held.filter (fun h => h.due.isSome)).map shownRow) := by
  have hcfg : s.config = c := (NetReach.good r).config
  have hb := (NetReach.bounded r).1
  rw [hcfg] at hb
  refine (flatIdx_perm laneRows (fun t => (dueOf s t).map shownRow) m.lanes.val 0
    (fun j hj => ?_)).trans ?_
  · rw [Nat.zero_add]
    exact lane_rows (inv.lanes j hj)
  rw [← List.range_eq_range', inv.lanes_len]
  have hbucket : ∀ t, dueOf s t =
      (s.held.filter (fun h => h.due.isSome)).filter (fun h => decide (h.target = t)) := by
    intro t
    rw [List.filter_filter]
    apply List.filter_congr
    intro h _
    simp [Bool.beq_eq_decide_eq]
  simp only [hbucket]
  rw [← List.map_flatMap]
  apply List.Perm.map
  apply buckets (fun h : NetworkSpec.Held => h.target) _ _ List.nodup_range
  intro h hh
  rw [List.mem_range]
  exact hb h (List.mem_of_mem_filter hh)

/-- A row without a due time is between the ports of a key. -/
theorem held_key (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : Reach c s) (h : NetworkSpec.Held) (hh : h ∈ s.held)
    (hd : h.due = none) :
    ∃ k ∈ m.config.windows.keys.val, k.from.val = h.packet.source ∧ k.to.val = h.target := by
  have hc := NetReach.settled r h hh hd
  rw [condition_pair] at hc
  cases hw : pairOf c.windows h.packet.source h.target with
  | nil => rw [hw] at hc; simp at hc
  | cons w ws =>
    have hmem : w ∈ pairOf c.windows h.packet.source h.target := by rw [hw]; exact List.mem_cons_self
    simp only [pairOf, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hmem
    obtain ⟨hwc, hf, ht⟩ := hmem
    obtain ⟨k, hk, kf, kt⟩ := inv.config.windows.keys.complete w hwc
    exact ⟨k, hk, by rw [kf, hf], by rw [kt, ht]⟩

/-- The pairs' rows are the model's rows without a due time. -/
theorem holds_rows (c : NetworkSpec.Config) (m : fictionet_network.Network Packet) (s : NetworkSpec.State)
    (inv : Inv c m s) (r : Reach c s) :
    (flatIdx (holdRows m.config) 0 m.holds.val).Perm
      ((s.held.filter (fun h => h.due.isNone)).map shownRow) := by
  have keys := inv.config.windows.keys
  -- A pair's rows, by its number.
  let part : Nat → List (NetworkSpec.Bytes × Nat × Option Nat) := fun p =>
    if hp : p < m.holds.val.length then holdRows m.config p m.holds.val[p] else []
  refine (flatIdx_perm (holdRows m.config) part m.holds.val 0 (fun j hj => ?_)).trans ?_
  · rw [Nat.zero_add]
    simp only [part, hj, ↓reduceDIte]
    exact List.Perm.refl _
  rw [← List.range_eq_range']
  -- The pairs' numbers are the keys' pairs.
  have hpairs : (List.range m.holds.val.length).Perm
      (m.config.windows.keys.val.map (fun k => k.pair.val)) := by
    rw [List.perm_ext_iff_of_nodup List.nodup_range]
    · intro p
      rw [List.mem_range, List.mem_map, inv.holds_len]
      constructor
      · intro hp
        obtain ⟨k, hk, e⟩ := keys.surj p hp
        exact ⟨k, hk, e⟩
      · rintro ⟨k, hk, e⟩
        obtain ⟨hp, _⟩ := keys.answer k hk
        rw [← e]; exact hp
    · rw [List.Nodup, List.pairwise_iff_getElem]
      intro i j hi hj hij e
      rw [List.length_map] at hi hj
      simp only [List.getElem_map] at e
      have := keys.inj i j hi hj (by scalar_tac)
      omega
  refine (List.Perm.flatMap_right part hpairs).trans ?_
  rw [List.flatMap_map]
  -- Each key's pair holds the rows between the key's ports.
  have hpart : ∀ k ∈ m.config.windows.keys.val,
      part k.pair.val = ((s.held.filter (fun h => h.due.isNone)).filter
        (fun h => decide (ends h = (k.from.val, k.to.val)))).map shownRow := by
    intro k hk
    obtain ⟨hp, hto, _⟩ := keys.answer k hk
    have hp' : k.pair.val < m.holds.val.length := by rw [inv.holds_len]; exact hp
    have target : targetOf m.config k.pair.val = k.to.val := by
      simp only [targetOf, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some, hto]
    simp only [part, hp', ↓reduceDIte]
    rw [hold_rows m.config k.pair.val target (inv.holds k hk hp')]
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro h _
    simp only [ends, Prod.mk.injEq, Bool.beq_eq_decide_eq, Bool.decide_and]
    cases h.due.isNone <;> simp
  refine (List.Perm.of_eq (List.flatMap_congr hpart)).trans ?_
  rw [← List.map_flatMap]
  apply List.Perm.map
  -- The keys' ports are distinct and cover the rows held.
  have hnd : (m.config.windows.keys.val.map (fun k => (k.from.val, k.to.val))).Nodup := by
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij e
    rw [List.length_map] at hi hj
    simp only [List.getElem_map, Prod.mk.injEq] at e
    have := keys.sorted i j hi hj hij
    unfold keyLt at this
    omega
  have hb := buckets ends (s.held.filter (fun h => h.due.isNone)) _ hnd (fun h hh => by
    rw [List.mem_filter] at hh
    obtain ⟨k, hk, kf, kt⟩ := held_key c m s inv r h hh.1 (Option.isNone_iff_eq_none.mp hh.2)
    exact List.mem_map.mpr ⟨k, hk, by simp [ends, kf, kt]⟩)
  rw [List.flatMap_map] at hb
  exact hb

/-- What the machine shows is the model state: the same configuration (gateways as a set), clock
and counters, and the same rows with multiplicity. -/
theorem view_represents (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : Reach c s) :
    (view m).config.Same s.config ∧ (view m).now = s.now ∧
    (view m).held.Perm (s.held.map (fun h => (h.packet.bytes, h.target, h.due))) ∧
    (view m).taken = s.taken ∧ (view m).delivered = s.delivered ∧ (view m).drops = s.drops := by
  refine ⟨?_, inv.now, ?_, inv.taken, inv.delivered, inv.drops⟩
  · rw [(NetReach.good r).config]
    exact specConfig_same m.config c inv.config
  · show (flatIdx laneRows 0 m.lanes.val ++ flatIdx (holdRows m.config) 0 m.holds.val).Perm
      (s.held.map shownRow)
    refine ((lanes_rows c m s inv r).append (holds_rows c m s inv r)).trans ?_
    rw [← List.map_append]
    apply List.Perm.map
    have hsplit := List.filter_append_perm (fun h : NetworkSpec.Held => h.due.isSome) s.held
    refine (List.Perm.of_eq ?_).trans hsplit
    congr 1
    apply List.filter_congr
    intro h _
    cases h.due <;> rfl

/-! ## The accessors -/

/-- `config` answers the machine's configuration, the one it shows. -/
theorem config_spec (m : fictionet_network.Network Packet) :
    fictionet_network.Network.impl.config m ⦃ cfg => cfg = m.config ∧ specConfig cfg = (view m).config ⦄ := by
  unfold fictionet_network.Network.impl.config
  simp only [spec_ok, true_and]
  rfl

/-- `now` answers the machine's clock, the one it shows. -/
theorem now_spec (m : fictionet_network.Network Packet) :
    fictionet_network.Network.impl.now m ⦃ t => t = m.now ∧ tval t = (view m).now ⦄ := by
  unfold fictionet_network.Network.impl.now
  simp only [spec_ok, true_and]
  rfl

/-- `taken` answers the machine's count of packets taken, the one it shows. -/
theorem taken_spec (m : fictionet_network.Network Packet) :
    fictionet_network.Network.impl.taken m ⦃ n => n = m.taken ∧ n.val = (view m).taken ⦄ := by
  unfold fictionet_network.Network.impl.taken
  simp only [spec_ok, true_and]
  rfl

/-- `delivered` answers the machine's count of packets delivered, the one it shows. -/
theorem delivered_spec (m : fictionet_network.Network Packet) :
    fictionet_network.Network.impl.delivered m ⦃ n => n = m.delivered ∧ n.val = (view m).delivered ⦄ := by
  unfold fictionet_network.Network.impl.delivered
  simp only [spec_ok, true_and]
  rfl

/-- `drops` answers the machine's drop counts, the ones it shows. -/
theorem drops_spec (m : fictionet_network.Network Packet) :
    fictionet_network.Network.impl.drops m ⦃ d => d = m.drops ∧ countsOf d = (view m).drops ⦄ := by
  unfold fictionet_network.Network.impl.drops
  simp only [spec_ok, true_and]
  rfl

/-- `held` answers the machine's count of packets held. On a machine that
stands for a reachable model state, that is the number of rows it shows, and
taken is delivered plus dropped plus held. -/
theorem held_spec (m : fictionet_network.Network Packet) :
    fictionet_network.Network.impl.held m ⦃ h => h = m.held ∧
      ∀ (c : NetworkSpec.Config) (s : NetworkSpec.State), Inv c m s → Reach c s →
        h.val = (view m).held.length ∧
        (view m).taken = (view m).delivered + (view m).drops.total + h.val ⦄ := by
  unfold fictionet_network.Network.impl.held
  simp only [spec_ok, true_and]
  intro c s inv r
  obtain ⟨_, _, hperm, htaken, hdel, hdrops⟩ := view_represents c m s inv r
  have hlen : m.held.val = (view m).held.length := by
    rw [hperm.length_eq, List.length_map]
    exact inv.held
  have hcount : NetworkSpec.Accounted s := (NetReach.good r).counted
  unfold NetworkSpec.Accounted at hcount
  refine ⟨hlen, ?_⟩
  rw [htaken, hdel, hdrops, inv.held]
  exact hcount

#print axioms view_represents
#print axioms config_spec
#print axioms now_spec
#print axioms taken_spec
#print axioms delivered_spec
#print axioms drops_spec
#print axioms held_spec

end NetView
