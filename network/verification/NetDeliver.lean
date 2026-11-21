module

public import NetBasics

@[expose] public section

/-! # The pull

`Network::deliver` and the network's `Source::next` refine the spec's `next`:
on a machine that stands for a reachable model state, a pull at a port hands
over the bytes of the row the spec chooses and leaves a machine that stands
for the spec's next state.

The spec chooses the least ready row at the port, by due time and then by
the order taken. The link's heap keeps the port's due rows with the least of
them all at its root. If the root is not due, no row at the port is ready;
if it is due, it is the least ready row. Ordinals of held rows are distinct,
so the row popped is the row chosen.

The first part is about the spec alone.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetTimeline NetHeap NetRanked NetModel

namespace NetDeliver

/-! ## The spec's choice (spec only) -/

section Spec

open NetworkSpec

theorem lex_trans (x y z p q r : Nat) (h1 : x < y ∨ x = y ∧ p < q) (h2 : y < z ∨ y = z ∧ q < r) :
    x < z ∨ x = z ∧ p < r := by omega

theorem lex_ntrans (x y z p q r : Nat) (h1 : ¬(x < y ∨ x = y ∧ p < q))
    (h2 : ¬(y < z ∨ y = z ∧ q < r)) : ¬(x < z ∨ x = z ∧ p < r) := by omega

theorem lex_tie (x y p q : Nat) (h1 : ¬(x < y ∨ x = y ∧ p < q)) (h2 : ¬(y < x ∨ y = x ∧ q < p)) :
    p = q := by omega

theorem earlier_trans {a b c : Held} (ha : a.due.isSome) (hb : b.due.isSome) (hc : c.due.isSome)
    (h1 : earlier a b = true) (h2 : earlier b c = true) : earlier a c = true := by
  obtain ⟨da, ea⟩ : ∃ d : Nat, a.due = some d := Option.isSome_iff_exists.1 ha
  obtain ⟨db, eb⟩ : ∃ d : Nat, b.due = some d := Option.isSome_iff_exists.1 hb
  obtain ⟨dc, ec⟩ : ∃ d : Nat, c.due = some d := Option.isSome_iff_exists.1 hc
  simp only [earlier, ea, eb, ec, Option.getD_some, Option.some.injEq, decide_eq_true_eq] at h1 h2 ⊢
  exact lex_trans _ _ _ _ _ _ h1 h2

theorem earlier_ntrans {a b c : Held} (ha : a.due.isSome) (hb : b.due.isSome) (hc : c.due.isSome)
    (h1 : earlier a b = false) (h2 : earlier b c = false) : earlier a c = false := by
  obtain ⟨da, ea⟩ : ∃ d : Nat, a.due = some d := Option.isSome_iff_exists.1 ha
  obtain ⟨db, eb⟩ : ∃ d : Nat, b.due = some d := Option.isSome_iff_exists.1 hb
  obtain ⟨dc, ec⟩ : ∃ d : Nat, c.due = some d := Option.isSome_iff_exists.1 hc
  simp only [earlier, ea, eb, ec, Option.getD_some, Option.some.injEq, decide_eq_false_iff_not] at h1 h2 ⊢
  exact lex_ntrans _ _ _ _ _ _ h1 h2

theorem earlier_irrefl (a : Held) : earlier a a = false := by
  simp [earlier]

/-- Two rows with a due time, neither earlier than the other, are due at the
same time and were taken at the same place in the order. -/
theorem earlier_tie {a b : Held} (ha : a.due.isSome) (hb : b.due.isSome)
    (h1 : earlier a b = false) (h2 : earlier b a = false) :
    a.packet.ordinal = b.packet.ordinal := by
  obtain ⟨da, ea⟩ : ∃ d : Nat, a.due = some d := Option.isSome_iff_exists.1 ha
  obtain ⟨db, eb⟩ : ∃ d : Nat, b.due = some d := Option.isSome_iff_exists.1 hb
  simp only [earlier, ea, eb, Option.getD_some, Option.some.injEq, decide_eq_false_iff_not] at h1 h2
  exact lex_tie _ _ _ _ h1 h2

/-- The fold `chosen` runs. -/
def pick (best : Option Held) (h : Held) : Option Held :=
  match best with
  | none => some h
  | some old => if earlier h old then some h else best

/-- The fold answers nothing only from nothing, and otherwise a row no row
it saw is earlier than. -/
theorem pick_least : ∀ (l : List Held) (init : Option Held),
    (∀ g ∈ l, g.due.isSome) → (∀ o, init = some o → o.due.isSome) →
    (l.foldl pick init = none ∧ init = none ∧ l = []) ∨
    ∃ r, l.foldl pick init = some r ∧ (init = some r ∨ r ∈ l) ∧
      (∀ o, init = some o → earlier o r = false) ∧ ∀ g ∈ l, earlier g r = false := by
  intro l
  induction l with
  | nil =>
    intro init _ _
    cases init with
    | none => exact .inl ⟨rfl, rfl, rfl⟩
    | some o =>
      refine .inr ⟨o, rfl, .inl rfl, ?_, by simp⟩
      intro o' e; cases e; exact earlier_irrefl o
  | cons h t ih =>
    intro init hl hi
    have hh : h.due.isSome := hl h (by simp)
    have ht : ∀ g ∈ t, g.due.isSome := fun g m => hl g (by simp [m])
    rw [List.foldl_cons]
    cases init with
    | none =>
      rcases ih (some h) ht (by intro o e; cases e; exact hh) with ⟨_, e, _⟩ | ⟨r, e, m, lo, lt⟩
      · cases e
      · refine .inr ⟨r, e, .inr ?_, by simp, ?_⟩
        · rcases m with m | m
          · cases m; simp
          · simp [m]
        · intro g mg
          rcases List.mem_cons.1 mg with q | q
          · subst q; exact lo g rfl
          · exact lt g q
    | some old =>
      have ho : old.due.isSome := hi old rfl
      by_cases c : earlier h old = true
      · have e0 : pick (some old) h = some h := by simp [pick, c]
        rw [e0]
        rcases ih (some h) ht (by intro o e; cases e; exact hh) with ⟨_, e, _⟩ | ⟨r, e, m, lo, lt⟩
        · cases e
        · have hr : r.due.isSome := by
            rcases m with m | m
            · cases m; exact hh
            · exact ht r m
          have hhr := lo h rfl
          refine .inr ⟨r, e, .inr ?_, ?_, ?_⟩
          · rcases m with m | m
            · cases m; simp
            · simp [m]
          · intro o eo; cases eo
            cases q : earlier old r with
            | false => rfl
            | true => rw [earlier_trans hh ho hr c q] at hhr; cases hhr
          · intro g mg
            rcases List.mem_cons.1 mg with q | q
            · subst q; exact hhr
            · exact lt g q
      · have c' : earlier h old = false := by simpa using c
        have e0 : pick (some old) h = some old := by simp [pick, c']
        rw [e0]
        rcases ih (some old) ht (by intro o e; cases e; exact ho) with ⟨_, e, _⟩ | ⟨r, e, m, lo, lt⟩
        · cases e
        · have hr : r.due.isSome := by
            rcases m with m | m
            · cases m; exact ho
            · exact ht r m
          have hor := lo old rfl
          refine .inr ⟨r, e, ?_, ?_, ?_⟩
          · rcases m with m | m
            · exact .inl m
            · exact .inr (by simp [m])
          · intro o eo; cases eo; exact hor
          · intro g mg
            rcases List.mem_cons.1 mg with q | q
            · subst q; exact earlier_ntrans hh ho hr c' hor
            · exact lt g q

theorem chosen_eq (s : State) (port : Port) :
    chosen s port = (s.held.filter (ready s port)).foldl pick none := rfl

/-- A ready row is for the port and due by now. -/
theorem ready_iff (s : State) (port : Port) (h : Held) :
    ready s port h = true ↔ h.target = port ∧ ∃ d : Nat, h.due = some d ∧ d ≤ s.now := by
  unfold ready
  cases h.due <;> simp

/-- With no ready row at the port, nothing is chosen. -/
theorem chosen_none {s : State} {port : Port} (no : ∀ h ∈ s.held, ready s port h = false) :
    chosen s port = none := by
  have : s.held.filter (ready s port) = [] := by
    rw [List.filter_eq_nil_iff]
    intro h m; simp [no h m]
  rw [chosen_eq, this]; rfl

/-- Two held rows with one ordinal are one row. -/
theorem same_row {l : List Held} (d : (l.map (fun h => h.packet.ordinal)).Nodup) {a b : Held}
    (ma : a ∈ l) (mb : b ∈ l) (e : a.packet.ordinal = b.packet.ordinal) : a = b :=
  List.inj_on_of_nodup_map d ma mb e

/-- A ready row no ready row is earlier than is the row chosen. -/
theorem chosen_least {s : State} {port : Port} {h : Held}
    (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) (m : h ∈ s.held) (rd : ready s port h = true)
    (least : ∀ g ∈ s.held, ready s port g = true → earlier g h = false) :
    chosen s port = some h := by
  have some_due : ∀ g ∈ s.held.filter (ready s port), g.due.isSome := by
    intro g mg
    obtain ⟨_, d, e, _⟩ := (ready_iff s port g).1 (List.mem_filter.1 mg).2
    simp [e]
  have mh : h ∈ s.held.filter (ready s port) := List.mem_filter.2 ⟨m, rd⟩
  rw [chosen_eq]
  rcases pick_least _ none some_due (by intro o e; cases e) with ⟨_, _, e⟩ | ⟨r, e, mr, _, lt⟩
  · rw [e] at mh; simp at mh
  · rcases mr with mr | mr
    · cases mr
    · obtain ⟨mr', rr⟩ := List.mem_filter.1 mr
      have tie := earlier_tie (some_due h mh) (some_due r mr) (lt h mh) (least r mr' rr)
      rw [e, same_row d m mr' tie]

/-- The model after `h` is pulled. -/
def pulled (s : State) (h : Held) : State :=
  { s with
    held := s.held.filter (fun x => x.packet.ordinal != h.packet.ordinal)
    delivered := s.delivered + 1 }

theorem next_some {s : State} {port : Port} {h : Held} (hp : port < s.config.links.length)
    (hc : chosen s port = some h) : next s port = (pulled s h, some ⟨port, h.packet⟩) := by
  simp [next, hp, hc, pulled]

theorem next_none {s : State} {port : Port}
    (hc : port < s.config.links.length → chosen s port = none) : next s port = (s, none) := by
  unfold next
  split
  · rename_i hp; rw [hc hp]
  · rfl

/-- Taking a row out of rows with distinct ordinals leaves the others. -/
theorem without_perm (l : List Held) (h : Held) (m : h ∈ l)
    (d : (l.map (fun h => h.packet.ordinal)).Nodup) :
    l.Perm (h :: l.filter (fun x => x.packet.ordinal != h.packet.ordinal)) := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons] at d
    by_cases e : x.packet.ordinal = h.packet.ordinal
    · have xh : x = h := by
        rcases List.mem_cons.1 m with q | q
        · exact q.symm
        · exact absurd (List.mem_map.2 ⟨h, q, by simp [e]⟩) d.1
      subst xh
      have keep : l.filter (fun y => y.packet.ordinal != x.packet.ordinal) = l := by
        rw [List.filter_eq_self]
        intro y my
        have : y.packet.ordinal ≠ x.packet.ordinal := by
          intro q
          exact d.1 (List.mem_map.2 ⟨y, my, by simp [q]⟩)
        simp [this]
      simp [keep]
    · have m' : h ∈ l := by
        rcases List.mem_cons.1 m with q | q
        · subst q; exact absurd rfl e
        · exact q
      have : (x :: l).filter (fun y => y.packet.ordinal != h.packet.ordinal) =
          x :: l.filter (fun y => y.packet.ordinal != h.packet.ordinal) := by
        simp [e]
      rw [this]
      exact ((ih m' d.2).cons x).trans (List.Perm.swap h x _)

/-- Rows that do not have the ordinal all stay. -/
theorem without_keep (l : List Held) (h : Held)
    (no : ∀ x ∈ l, x.packet.ordinal ≠ h.packet.ordinal) :
    l.filter (fun x => x.packet.ordinal != h.packet.ordinal) = l := by
  rw [List.filter_eq_self]
  intro x mx
  simp [no x mx]

/-- A part of the held rows after `h` is pulled: the part, without `h`. -/
theorem part_pulled (s : State) (h : Held) (p : Held → Bool) :
    (pulled s h).held.filter p =
      (s.held.filter p).filter (fun x => x.packet.ordinal != h.packet.ordinal) := by
  simp only [pulled, List.filter_filter]
  congr 1
  funext x
  exact Bool.and_comm _ _

theorem part_distinct {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup)
    (p : Held → Bool) : ((s.held.filter p).map (fun h => h.packet.ordinal)).Nodup :=
  d.sublist (List.Sublist.map _ List.filter_sublist)

/-- A part `h` is in loses `h`. -/
theorem part_with {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (p : Held → Bool) (m : h ∈ s.held.filter p) :
    (s.held.filter p).Perm (h :: (pulled s h).held.filter p) := by
  rw [part_pulled]
  exact without_perm _ h m (part_distinct d p)

/-- A part `h` is not in stays. -/
theorem part_without {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) (p : Held → Bool) (no : p h = false) :
    (pulled s h).held.filter p = s.held.filter p := by
  rw [part_pulled]
  apply without_keep
  intro x mx e
  obtain ⟨mx', px⟩ := List.mem_filter.1 mx
  rw [same_row d mx' mh e, no] at px
  cases px

theorem dueOf_with {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held} {t : Nat}
    (m : h ∈ dueOf s t) :
    ((dueOf s t).map dueModel).Perm (dueModel h :: (dueOf (pulled s h) t).map dueModel) :=
  (part_with d _ m).map dueModel

theorem dueOf_without {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    {t : Nat} (mh : h ∈ s.held) (ne : h.target ≠ t) : dueOf (pulled s h) t = dueOf s t :=
  part_without d mh _ (by simp [ne])

theorem heldOf_pulled {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) (due : h.due.isSome) (f t : Nat) : heldOf (pulled s h) f t = heldOf s f t :=
  part_without d mh _ (by
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 due
    simp [e])

theorem occupancy_with {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) : occupancy (pulled s h) h.target + 1 = occupancy s h.target := by
  have := (part_with d (fun x => x.target == h.target) (List.mem_filter.2 ⟨mh, by simp⟩)).length_eq
  unfold occupancy
  rw [this, List.length_cons]

theorem occupancy_without {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    {t : Nat} (mh : h ∈ s.held) (ne : h.target ≠ t) : occupancy (pulled s h) t = occupancy s t := by
  unfold occupancy
  rw [part_without d mh _ (by simp [ne])]

theorem length_pulled {s : State} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) {h : Held}
    (mh : h ∈ s.held) : (pulled s h).held.length + 1 = s.held.length :=
  NetReach.filter_one s.held h mh d

end Spec

/-! ## A link's heap and the model's rows -/

theorem mem_dueOf {s : NetworkSpec.State} {t : Nat} {h : NetworkSpec.Held} :
    h ∈ dueOf s t ↔ h ∈ s.held ∧ h.target = t ∧ h.due.isSome := by
  simp [dueOf]

/-- Each item of the link's heap is a due row of the model at the port. -/
theorem lane_row {s : NetworkSpec.State} {t : Nat} {l : fictionet_network.Lane Packet} {first : Option U128}
    (li : LaneInv s t l first) {y : fictionet_network.Due Packet}
    (my : y ∈ contents l.rows.val l.scheduled.val) : ∃ h ∈ dueOf s t, dueModel h = dueRow y := by
  have : dueRow y ∈ (dueOf s t).map dueModel := li.rows.mem_iff.1 (List.mem_map_of_mem my)
  obtain ⟨h, mh, e⟩ := List.mem_map.1 this
  exact ⟨h, mh, e⟩

/-- Each due row of the model at the port is an item of the link's fictionet_network.heap. -/
theorem row_lane {s : NetworkSpec.State} {t : Nat} {l : fictionet_network.Lane Packet} {first : Option U128}
    (li : LaneInv s t l first) {h : NetworkSpec.Held} (mh : h ∈ dueOf s t) :
    ∃ y ∈ contents l.rows.val l.scheduled.val, dueRow y = dueModel h := by
  have : dueModel h ∈ (contents l.rows.val l.scheduled.val).map dueRow :=
    li.rows.mem_iff.2 (List.mem_map_of_mem mh)
  obtain ⟨y, my, e⟩ := List.mem_map.1 this
  exact ⟨y, my, e⟩

/-- When every item of the link's heap is due later than now, the spec
chooses nothing at the port. -/
theorem none_ready {s : NetworkSpec.State} {t : Nat} {l : fictionet_network.Lane Packet} {first : Option U128}
    (li : LaneInv s t l first)
    (late : ∀ y ∈ contents l.rows.val l.scheduled.val, ¬ y.deadline.val ≤ s.now) :
    NetworkSpec.chosen s t = none := by
  apply chosen_none
  intro h mh
  cases rd : NetworkSpec.ready s t h with
  | false => rfl
  | true =>
    obtain ⟨tg, dh, e, le⟩ := (ready_iff s t h).1 rd
    obtain ⟨y, my, ey⟩ := row_lane li (mem_dueOf.2 ⟨mh, tg, by simp [e]⟩)
    simp only [dueModel, dueRow, Prod.mk.injEq, e, Option.getD_some] at ey
    exact absurd (show y.deadline.val ≤ s.now by rw [ey.2.2.1]; exact le) (late y my)

/-- An item of the link's heap that is due and that no item comes before is
the row the spec chooses at the port. -/
theorem root_chosen {s : NetworkSpec.State} {t : Nat} {l : fictionet_network.Lane Packet} {first : Option U128}
    (li : LaneInv s t l first) (d : (s.held.map (fun h => h.packet.ordinal)).Nodup)
    {x : fictionet_network.Due Packet} (mx : x ∈ contents l.rows.val l.scheduled.val)
    (least : ∀ y ∈ contents l.rows.val l.scheduled.val, dueLt y x = false)
    (due : x.deadline.val ≤ s.now) :
    ∃ h, NetworkSpec.chosen s t = some h ∧ h ∈ dueOf s t ∧ dueModel h = dueRow x := by
  obtain ⟨h, mh, e⟩ := lane_row li mx
  obtain ⟨mh', tg, hd⟩ := mem_dueOf.1 mh
  obtain ⟨dh, edh⟩ : ∃ d : Nat, h.due = some d := Option.isSome_iff_exists.1 hd
  have e' := e
  simp only [dueModel, dueRow, Prod.mk.injEq, edh, Option.getD_some] at e'
  obtain ⟨e1, _, e3, _⟩ := e'
  refine ⟨h, chosen_least d mh' ((ready_iff s t h).2 ⟨tg, dh, edh, by omega⟩) ?_, mh, e⟩
  intro g mg rg
  obtain ⟨tgg, dg, eg, _⟩ := (ready_iff s t g).1 rg
  obtain ⟨y, my, ey⟩ := row_lane li (mem_dueOf.2 ⟨mg, tgg, by simp [eg]⟩)
  have ly := least y my
  simp only [dueModel, dueRow, Prod.mk.injEq, eg, Option.getD_some] at ey
  obtain ⟨y1, _, y3, _⟩ := ey
  simp only [dueLt, decide_eq_false_iff_not] at ly
  simp only [NetworkSpec.earlier, eg, edh, Option.getD_some, Option.some.injEq,
    decide_eq_false_iff_not]
  rw [e1, e3, ← y1, ← y3]
  exact ly

/-- A link the pulled row is not for stands as before. -/
theorem lane_off {s : NetworkSpec.State} {h : NetworkSpec.Held} {t : Nat} {l : fictionet_network.Lane Packet}
    {first : Option U128} (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) (mh : h ∈ s.held)
    (ne : h.target ≠ t) (li : LaneInv s t l first) : LaneInv (pulled s h) t l first :=
  ⟨li.heap, by rw [dueOf_without d mh ne]; exact li.rows,
    by rw [occupancy_without d mh ne]; exact li.held, li.first⟩

/-- A pair's held rows stand as before: the pulled row had a due time. -/
theorem hold_same {c : NetworkSpec.Config} {s : NetworkSpec.State} {h : NetworkSpec.Held}
    {k : fictionet_network.timeline.Key} {hold : fictionet_network.Hold Packet} {edge : Option U128}
    (d : (s.held.map (fun h => h.packet.ordinal)).Nodup) (mh : h ∈ s.held) (due : h.due.isSome)
    (hi : HoldInv c s k hold edge) : HoldInv c (pulled s h) k hold edge :=
  ⟨hi.le, hi.next, by rw [heldOf_pulled d mh due]; exact hi.rows,
    by rw [heldOf_pulled d mh due]; exact hi.edge⟩

/-! ## The pull -/

theorem deliver_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) (port : Usize) :
    fictionet_network.Network.deliver m port ⦃ x =>
      Inv c x.2 (NetworkSpec.next s port.val).1 ∧
      x.1.map deliveryOf = (NetworkSpec.next s port.val).2.map NetworkSpec.Delivery.erase ∧
      x.2.config = m.config ∧ x.2.«at» = m.«at» ⦄ := by
  have g := NetReach.good r
  have d := NetReach.distinct r
  have hcfg := g.config
  have hll := inv.lanes_len
  unfold fictionet_network.Network.deliver
  simp only [alloc.vec.Vec.len]
  split
  · rename_i hge
    rw [spec_ok]
    have e : NetworkSpec.next s port.val = (s, none) :=
      next_none (fun hp => absurd hp (by rw [hcfg, ← hll]; scalar_tac))
    rw [e]; exact ⟨inv, rfl, rfl, rfl⟩
  · rename_i hlt
    have hp : port.val < m.lanes.val.length := by scalar_tac
    step as ⟨now, hnow⟩
    step as ⟨lane, back, hlane, hback⟩
    have li := inv.lanes port.val hp
    rw [← hlane] at li
    have hsame : back lane = m.lanes := by
      rw [hback, hlane]
      apply alloc.vec.Vec.ext
      simp
    have hnowv : now.val = s.now := by
      rw [hnow, ← inv.now, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have := m.now.hBounds
      simp_all
      omega
    have idle : NetworkSpec.chosen s port.val = none →
        Inv c m (NetworkSpec.next s port.val).1 ∧
        (none : Option (fictionet_network.Delivery Packet)).map deliveryOf =
          (NetworkSpec.next s port.val).2.map NetworkSpec.Delivery.erase ∧
        m.config = m.config ∧ m.«at» = m.«at» := by
      intro hc
      rw [next_none (fun _ => hc)]
      exact ⟨inv, rfl, rfl, rfl⟩
    have hle := li.heap.le
    split
    · rename_i hz
      rw [hsame, spec_ok]
      refine idle (none_ready li ?_)
      intro y my
      rw [hz] at my
      simp [contents] at my
    · rename_i hnz
      have hpos : 0 < lane.scheduled.val := by
        have : lane.scheduled.val ≠ 0 := fun h => hnz (by scalar_tac)
        omega
      step as ⟨o, ho⟩
      have hg0 : get lane.rows.val 0 = o := by rw [get_eq _ _ (by omega), ho]
      split
      · rename_i hnone
        have := li.heap.full 0 hpos
        rw [hg0] at this
        cases this
      · rename_i first
        have root := heap_root NetBasics.due_order li.heap
        split
        · rename_i hlate
          rw [hsame, spec_ok]
          refine idle (none_ready li ?_)
          intro y my
          obtain ⟨i, hi, hg⟩ := (mem_contents _ _ y).1 my
          have := root i hi y first hg hg0
          simp only [dueLt, decide_eq_false_iff_not] at this
          have : now.val < first.deadline.val := by scalar_tac
          omega
        · rename_i hdue
          have hdue' : first.deadline.val ≤ s.now := by scalar_tac
          simp only [lift, alloc.vec.Vec.deref_mut, bind_ok]
          step with pop_spec (fictionet_network.Due.Insts.Fictionet_networkHeapBefore Packet) dueLt
            NetBasics.due_order NetBasics.due_pure _ lane.scheduled li.heap as ⟨o1, s1, hzero, hsome⟩
          obtain ⟨x, hx, heap1, perm1, least1, len1⟩ := hsome hpos
          subst hx
          have rows_val : lane.rows.slice.val = lane.rows.val := rfl
          rw [rows_val] at perm1 least1 len1
          have mx : x ∈ contents lane.rows.val lane.scheduled.val := perm1.mem_iff.2 (by simp)
          have hxdue : x.deadline.val ≤ s.now := by
            have := least1 first ((mem_contents _ _ first).2 ⟨0, hpos, hg0⟩)
            simp only [dueLt, decide_eq_false_iff_not] at this
            omega
          obtain ⟨h, hc, mh, eh⟩ := root_chosen li d mx least1 hxdue
          obtain ⟨mh', tg, hdu⟩ := mem_dueOf.1 mh
          have hpc : port.val < c.links.length := by rw [← hll]; exact hp
          have enext := next_some (by rw [hcfg]; exact hpc) hc
          have hocc := occupancy_with d mh'
          rw [tg] at hocc
          have hlen := length_pulled d mh'
          have hheld := li.held
          have hmheld := inv.held
          have hdel := inv.delivered
          have htaken := NetReach.taken_lt r
          have hcount : s.taken = s.delivered + s.drops.total + s.held.length := g.counted
          have hlimit : NetworkSpec.Limit = 2 ^ 64 := rfl
          simp only []
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          refine WP.spec_bind (Pₘ := fun p => p.1 = ({ slice := s1 } : alloc.vec.Vec _) ∧
            p.2.map (·.val) = (get s1.val 0).map (fun d => d.deadline.val)) ?_ ?_
          · split
            · rename_i hz
              rw [spec_ok]
              refine ⟨rfl, ?_⟩
              rw [heap1.vacant 0 (by scalar_tac)]
              rfl
            · rename_i hnz2
              have := heap1.le
              have hs1 : 0 < s1.val.length := by
                have : i2.val ≠ 0 := fun h => hnz2 (by scalar_tac)
                omega
              step as ⟨o2, ho2⟩
              case hbound => exact hs1
              have hg : get s1.val 0 = o2 := by rw [get_eq _ _ hs1, ho2]; rfl
              rw [hg]
              split <;> simp only [bind_ok, spec_ok] <;> exact ⟨trivial, rfl⟩
          · intro p hq
            obtain ⟨v, first1⟩ := p
            obtain ⟨hv, hf⟩ := hq
            simp only at hv hf
            subst hv
            refine WP.spec_bind (Pₘ := fun r' => RInv u128Lt r' c.links.length ∧
              ∀ j, keyOf r' j = if j = port.val then first1 else keyOf m.firsts j) ?_ ?_
            · cases first1 with
              | none =>
                exact clear_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt
                  u128_order u128_pure m.firsts _ inv.firsts port hpc
              | some due =>
                exact set_spec core.marker.CopyU128 fictionet_network.U128.Insts.Fictionet_networkHeapBefore u128Lt
                  u128_order u128_pure m.firsts _ inv.firsts port due hpc
            · intro r' hr'
              obtain ⟨hr, hk⟩ := hr'
              step as ⟨i4, hi4⟩
              step as ⟨i5, hi5⟩
              rw [enext]
              have e' := eh
              simp only [dueModel, dueRow, Prod.mk.injEq] at e'
              refine ⟨⟨inv.config, inv.room, ?_, inv.holds_len, hr, inv.edges, inv.now, inv.taken, ?_,
                inv.drops, ?_, ?_, ?_, inv.marked, ?_, inv.hold_cap, inv.marked_cap⟩, ?_⟩
              · show (back _).val.length = c.links.length
                rw [hback, alloc.vec.Vec.set_val_eq, List.length_set]
                exact hll
              · show i5.val = s.delivered + 1
                rw [hi5, hdel]
              · show i4.val = (pulled s h).held.length
                omega
              · intro t ht
                have ht' : t < m.lanes.val.length := by
                  rw [hback, alloc.vec.Vec.set_val_eq, List.length_set] at ht
                  exact ht
                show LaneInv (pulled s h) t ((back _).val[t]) (keyOf r' t)
                rw [hk]
                by_cases et : t = port.val
                · subst et
                  have el : (back { rows := { slice := s1 }, scheduled := i2, held := i3 }).val[port.val] =
                      ({ rows := { slice := s1 }, scheduled := i2, held := i3 } : fictionet_network.Lane Packet) := by
                    simp [hback]
                  rw [el, iteT rfl]
                  have p3 := dueOf_with d mh
                  rw [eh] at p3
                  refine ⟨?_, ?_, ?_, hf⟩
                  · show Heap dueLt s1.val i2.val
                    rw [hi2]; exact heap1
                  · show ((contents s1.val i2.val).map dueRow).Perm _
                    rw [hi2]
                    exact ((perm1.map dueRow).symm.trans (li.rows.trans p3)).cons_inv
                  · show i3.val = NetworkSpec.occupancy (pulled s h) port.val
                    omega
                · have el : (back { rows := { slice := s1 }, scheduled := i2, held := i3 }).val[t] =
                      m.lanes.val[t] := by
                    simp [hback, Ne.symm et]
                  rw [el, iteF et]
                  exact lane_off d mh' (by rw [tg]; exact Ne.symm et) (inv.lanes t ht')
              · intro k mk hpk
                exact hold_same d mh' hdu (inv.holds k mk hpk)
              · intro t ht
                have ht' : t < m.lanes.val.length := by
                  rw [hback, alloc.vec.Vec.set_val_eq, List.length_set] at ht
                  exact ht
                have cap := inv.lane_cap t ht'
                show ((back _).val[t]).rows.val.length ≤ roomOf c t
                by_cases et : t = port.val
                · subst et
                  have el : (back { rows := { slice := s1 }, scheduled := i2, held := i3 }).val[port.val] =
                      ({ rows := { slice := s1 }, scheduled := i2, held := i3 } : fictionet_network.Lane Packet) := by
                    simp [hback]
                  rw [el]
                  show s1.val.length ≤ _
                  rw [len1, hlane]
                  exact cap
                · have el : (back { rows := { slice := s1 }, scheduled := i2, held := i3 }).val[t] =
                      m.lanes.val[t] := by
                    simp [hback, Ne.symm et]
                  rw [el]
                  exact cap
              · show some ⟨x.source.val, x.ordinal.val, bytesOf x.packet⟩ =
                  some (NetworkSpec.Delivery.erase ⟨port.val, h.packet⟩)
                simp [NetworkSpec.Delivery.erase, e'.1, e'.2.1, e'.2.2.2]

/-- The network's `Source::next` pulls at the port the machine is set to. -/
theorem next_spec (c : NetworkSpec.Config) (m : fictionet_network.Network Packet)
    (s : NetworkSpec.State) (inv : Inv c m s) (r : NetReach.Reach c s) :
    (fictionet_network.Network.Insts.Fictionet_coreSourceDelivery Packet).next m ⦃ x =>
      Inv c x.2 (NetworkSpec.next s m.«at».val).1 ∧
      x.1.map deliveryOf = (NetworkSpec.next s m.«at».val).2.map NetworkSpec.Delivery.erase ∧
      x.2.config = m.config ∧ x.2.«at» = m.«at» ⦄ :=
  deliver_spec c m s inv r m.«at»

#print axioms deliver_spec
#print axioms next_spec

end NetDeliver
