module

public import WireProofs.Effect.Network.Accessors

@[expose] public section

/-! # What a machine shows

`view` reads the translated machine's own fields: its configuration, its
clock, the rows of its link heaps, and its counters. `view_represents` says a
machine that stands for a model state (`Inv`) shows that state
(`ViewRepresents`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetSetup NetLookupBuild NetModel NetBasics
open NetReach (Reach)

namespace NetView

/-- The translated configuration, read back as the spec's. -/
def specConfig (cfg : NetSetup.Config) : NetworkSpec.Config :=
  { links := (cfg.links.val.take cfg.ports.val).map specLink
    routes := (addedOf cfg.routing).map specRoute
    gateways := (List.range cfg.ports.val).filter (fun p => cfg.gateways.val[p]? == some true) }

/-- The packets in a link's heap: bytes, port and due time. -/
def laneRows (port : Nat) (l : Lane) : List (NetworkSpec.Bytes × Nat × Nat) :=
  ((l.rows.val.take l.scheduled.val).filterMap id).map
    (fun d => (bytesOf d.packet, port, d.deadline.val))

/-- `f i x ++ f (i + 1) y ++ ...` over a list. -/
def flatIdx {α β : Type} (f : Nat → α → List β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x ++ flatIdx f (i + 1) xs

/-- What the machine shows: its own configuration, clock, rows and counters. -/
def view (n : Net) : NetworkSpec.VisibleState :=
  { config := specConfig n.config
    now := tval n.now
    held := flatIdx laneRows 0 n.lanes.val
    taken := n.taken.val
    delivered := n.delivered.val
    drops := countsOf n.drops }

/-- A visible state shows a model state: the same configuration (gateways as a
set), clock, held rows with multiplicity, and counters. -/
structure ViewRepresents (v : NetworkSpec.VisibleState) (s : NetworkSpec.State) : Prop where
  config_same : v.config.Same s.config
  now_eq : v.now = s.now
  held_perm : v.held.Perm (s.held.map (fun h => (h.packet.bytes, h.target, h.due)))
  taken_eq : v.taken = s.taken
  delivered_eq : v.delivered = s.delivered
  drops_eq : v.drops = s.drops

/-- Bridge from `ViewRepresents` to the spec's `NetworkSpec.Represents`. -/
theorem ViewRepresents.toRepresents {i : NetworkSpec.Implementation} {m : i.Machine}
    {s : NetworkSpec.State} (h : ViewRepresents (i.view m) s) :
    NetworkSpec.Represents i m s := by
  constructor; · exact h.config_same
  constructor; · exact h.now_eq
  constructor; · exact h.held_perm
  constructor; · exact h.taken_eq
  constructor; · exact h.delivered_eq
  exact h.drops_eq

/-! ## The configuration -/

theorem specConfig_same (cfg : NetSetup.Config) (c : NetworkSpec.Config) (h : CInv cfg c) :
    (specConfig cfg).Same c := by
  refine ⟨by simp only [specConfig, h.ports]; exact h.links, h.routes, fun p => ?_⟩
  rw [h.gateways p]
  simp [specConfig, h.ports]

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

/-! ## The rows -/

/-- A model row as shown. -/
def shownRow (h : NetworkSpec.Held) : NetworkSpec.Bytes × Nat × Nat :=
  (h.packet.bytes, h.target, h.due)

/-- A link's rows are the model's rows at its port. -/
theorem lane_rows {s : NetworkSpec.State} {t : Nat} {l : Lane} {first : Option U128}
    (h : LaneInv s t l first) : (laneRows t l).Perm ((dueOf s t).map shownRow) := by
  have hp := h.rows.map (fun r : Nat × NetworkSpec.Bytes × Nat × Nat => (r.2.1, t, r.2.2.1))
  rw [List.map_map, List.map_map] at hp
  refine hp.trans (List.Perm.of_eq (List.map_congr_left (fun x hx => ?_)))
  simp only [dueOf, List.mem_filter, beq_iff_eq] at hx
  simp [dueModel, shownRow, hx.2]

/-- The links' rows are the model's rows. -/
theorem lanes_rows (c : NetworkSpec.Config) (m : Net) (s : NetworkSpec.State) (inv : Inv c m s)
    (r : Reach c s) : (flatIdx laneRows 0 m.lanes.val).Perm (s.held.map shownRow) := by
  have hcfg : s.config = c := (NetReach.good r).config
  have hb := (NetReach.bounded r).1
  rw [hcfg] at hb
  refine (flatIdx_perm laneRows (fun t => (dueOf s t).map shownRow) m.lanes.val 0
    (fun j hj => ?_)).trans ?_
  · rw [Nat.zero_add]
    exact lane_rows (inv.lanes j hj)
  rw [← List.range_eq_range', inv.lanes_len]
  have hbucket : ∀ t, dueOf s t = s.held.filter (fun h => decide (h.target = t)) := by
    intro t
    apply List.filter_congr
    intro h _
    simp [Bool.beq_eq_decide_eq]
  simp only [hbucket]
  rw [← List.map_flatMap]
  apply List.Perm.map
  apply buckets (fun h : NetworkSpec.Held => h.target) _ _ List.nodup_range
  intro h hh
  rw [List.mem_range]
  exact hb h hh

/-- What the machine shows is the model state: the same configuration (gateways as a set), clock
and counters, and the same rows with multiplicity. -/
theorem view_represents (c : NetworkSpec.Config) (m : Net)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : Reach c s) :
    ViewRepresents (view m) s :=
  { config_same := by
      rw [(NetReach.good r).config]
      exact specConfig_same m.config c inv.config
    now_eq := inv.now
    held_perm := lanes_rows c m s inv r
    taken_eq := inv.taken
    delivered_eq := inv.delivered
    drops_eq := inv.drops }

/-! ## The accessors -/

/-- `config` answers the machine's configuration, the one it shows. -/
theorem config_spec (m : Net) :
    fictionet_network.Network.impl.config mem m ⦃ cfg => cfg = m.config ∧ specConfig cfg = (view m).config ⦄ := by
  rw [config_eq]
  exact (spec_ok _).2 ⟨rfl, rfl⟩

/-- `now` answers the machine's clock, the one it shows. -/
theorem now_spec (m : Net) :
    fictionet_network.Network.impl.now mem m ⦃ t => t = m.now ∧ tval t = (view m).now ⦄ := by
  rw [now_eq]
  exact (spec_ok _).2 ⟨rfl, rfl⟩

/-- `taken` answers the machine's count of packets taken, the one it shows. -/
theorem taken_spec (m : Net) :
    fictionet_network.Network.impl.taken mem m ⦃ n => n = m.taken ∧ n.val = (view m).taken ⦄ := by
  rw [taken_eq]
  exact (spec_ok _).2 ⟨rfl, rfl⟩

/-- `delivered` answers the machine's count of packets delivered, the one it shows. -/
theorem delivered_spec (m : Net) :
    fictionet_network.Network.impl.delivered mem m ⦃ n => n = m.delivered ∧ n.val = (view m).delivered ⦄ := by
  rw [delivered_eq]
  exact (spec_ok _).2 ⟨rfl, rfl⟩

/-- `drops` answers the machine's drop counts, the ones it shows. -/
theorem drops_spec (m : Net) :
    fictionet_network.Network.impl.drops mem m ⦃ d => d = m.drops ∧ countsOf d = (view m).drops ⦄ := by
  rw [drops_eq]
  exact (spec_ok _).2 ⟨rfl, rfl⟩

/-- `held` answers the machine's count of packets held. On a machine that
stands for a reachable model state, that is the number of rows it shows, and
taken is delivered plus dropped plus held. -/
theorem held_spec (m : Net) :
    fictionet_network.Network.impl.held mem m ⦃ h => h = m.held ∧
      ∀ (c : NetworkSpec.Config) (s : NetworkSpec.State), Inv c m s → Reach c s →
        h.val = (view m).held.length ∧
        (view m).taken = (view m).delivered + (view m).drops.total + h.val ⦄ := by
  rw [held_eq]
  refine (spec_ok _).2 ⟨rfl, fun c s inv r => ?_⟩
  have hrep := view_represents c m s inv r
  have hlen : m.held.val = (view m).held.length := by
    rw [hrep.held_perm.length_eq, List.length_map]
    exact inv.held
  have hcount : NetworkSpec.Accounted s := (NetReach.good r).counted
  unfold NetworkSpec.Accounted at hcount
  refine ⟨hlen, ?_⟩
  rw [hrep.taken_eq, hrep.delivered_eq, hrep.drops_eq, inv.held]
  exact hcount

#print axioms view_represents
#print axioms config_spec
#print axioms now_spec
#print axioms taken_spec
#print axioms delivered_spec
#print axioms drops_spec
#print axioms held_spec

end NetView
