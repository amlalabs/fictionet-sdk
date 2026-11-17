module

public import NetReach
public import NetBasic

@[expose] public section

/-! # The spec's `advance`, pair by pair

Spec-only facts, importing no translation.

`advance` folds `release` over the held rows. Its closed form
(`advance_closed`): the rows `release` keeps, in order, and one note for each
row it drops, in order, with the `condition` count raised by their number.

The translated network does not walk the rows. It looks again at one pair of
ports at a time. `heldU c t D` is the held list after the pairs in `D` have
been looked at, at time `t`, and `pendU c t D` the rows dropped so far. One
more pair leaves the list alone when its windows hold (`step_hold`), gives
its rows their due time when they are open (`step_open`), and takes its rows
out when they drop (`step_drop`). When every row outside `D` is one `release`
keeps unchanged, the two are the closed form (`done_all`).
-/

namespace NetAdvanceModel

open NetworkSpec NetTimeFacts NetBasic

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.filterMap_cons, h x (by simp),
      filterMap_congr' (l := l) (fun y hy => h y (by simp [hy]))]

theorem ite_tt {α : Type} (a b : α) : (if true = true then a else b) = a := rfl

theorem ite_ft {α : Type} (a b : α) : (if false = true then a else b) = b := rfl

/-! ## `release` on one row -/

theorem release_due {c : Config} {t : Time} {h : Held} (e : h.due.isSome) :
    release c t h = .keep h := by
  unfold release
  cases hd : h.due with
  | none => rw [hd] at e; cases e
  | some d => rfl

theorem release_hold {c : Config} {t : Time} {h : Held} (e : h.due = none)
    (hc : condition c t h.packet.source h.target = .hold) : release c t h = .keep h := by
  unfold release
  rw [e]
  simp only
  rw [hc]

theorem release_open {c : Config} {t : Time} {h : Held} {extra : Time} (e : h.due = none)
    (hc : condition c t h.packet.source h.target = .open extra) :
    release c t h = .keep { h with due := some (max h.baseDue t + extra) } := by
  unfold release
  rw [e]
  simp only
  rw [hc]

theorem release_drop {c : Config} {t : Time} {h : Held} (e : h.due = none)
    (hc : condition c t h.packet.source h.target = .drop) : release c t h = .drop .condition := by
  unfold release
  rw [e]
  simp only
  rw [hc]

/-- `release` drops only for a window, and only a row with no due time. -/
theorem release_dropped {c : Config} {t : Time} {h : Held} {reason : DropReason}
    (e : release c t h = .drop reason) :
    reason = .condition ∧ h.due = none ∧ condition c t h.packet.source h.target = .drop := by
  unfold release at e
  cases hd : h.due with
  | some d => rw [hd] at e; cases e
  | none =>
    rw [hd] at e
    simp only at e
    cases hc : condition c t h.packet.source h.target with
    | «open» x => rw [hc] at e; cases e
    | hold => rw [hc] at e; cases e
    | drop => rw [hc] at e; cases e; exact ⟨rfl, rfl, rfl⟩

/-- A kept row keeps its packet, its port and its time by the links. -/
theorem release_kept {c : Config} {t : Time} {h h' : Held} (e : release c t h = .keep h') :
    h'.packet = h.packet ∧ h'.target = h.target ∧ h'.baseDue = h.baseDue := by
  unfold release at e
  cases hd : h.due with
  | some d => rw [hd] at e; cases e; exact ⟨rfl, rfl, rfl⟩
  | none =>
    rw [hd] at e
    simp only at e
    cases hc : condition c t h.packet.source h.target with
    | «open» x => rw [hc] at e; cases e; exact ⟨rfl, rfl, rfl⟩
    | hold => rw [hc] at e; cases e; exact ⟨rfl, rfl, rfl⟩
    | drop => rw [hc] at e; cases e

/-- The row `release` keeps, if it keeps one. -/
def keepOf (c : Config) (t : Time) (h : Held) : Option Held :=
  match release c t h with
  | .keep h' => some h'
  | .drop _ => none

/-- Whether `release` drops the row. -/
def dropsNow (c : Config) (t : Time) (h : Held) : Bool :=
  match release c t h with
  | .keep _ => false
  | .drop _ => true

theorem keepOf_keep {c : Config} {t : Time} {h h' : Held} (e : release c t h = .keep h') :
    keepOf c t h = some h' ∧ dropsNow c t h = false := by
  simp [keepOf, dropsNow, e]

theorem keepOf_drop {c : Config} {t : Time} {h : Held} {reason : DropReason}
    (e : release c t h = .drop reason) : keepOf c t h = none ∧ dropsNow c t h = true := by
  simp [keepOf, dropsNow, e]

theorem keepOf_some {c : Config} {t : Time} {h h' : Held} (e : keepOf c t h = some h') :
    release c t h = .keep h' := by
  unfold keepOf at e
  cases hr : release c t h with
  | keep x => rw [hr] at e; cases e; rfl
  | drop x => rw [hr] at e; cases e

theorem dropsNow_true {c : Config} {t : Time} {h : Held} (e : dropsNow c t h = true) :
    h.due = none ∧ condition c t h.packet.source h.target = .drop := by
  unfold dropsNow at e
  cases hr : release c t h with
  | keep x => rw [hr] at e; cases e
  | drop x => exact (release_dropped hr).2

/-! ## The closed form of `advance` -/

/-- The note for a row a window drops. -/
def noteFor (h : Held) : DropNote := ⟨h.packet, .condition⟩

theorem advance_fold (c : Config) (t : Time) :
    ∀ (l : List Held) (init : State × List DropNote),
      l.foldl (fun (acc : State × List DropNote) h =>
        match release c t h with
        | .keep h => ({ acc.1 with held := acc.1.held ++ [h] }, acc.2)
        | .drop reason =>
            ({ acc.1 with drops := acc.1.drops.add reason }, acc.2 ++ [⟨h.packet, reason⟩])) init =
      ({ init.1 with
          held := init.1.held ++ l.filterMap (keepOf c t)
          drops := { init.1.drops with
            condition := init.1.drops.condition + (l.filter (dropsNow c t)).length } },
        init.2 ++ (l.filter (dropsNow c t)).map noteFor) := by
  intro l
  induction l with
  | nil =>
    intro init
    obtain ⟨st, notes⟩ := init
    simp
  | cons h l ih =>
    intro init
    obtain ⟨st, notes⟩ := init
    rw [List.foldl_cons]
    cases hr : release c t h with
    | keep h' =>
      obtain ⟨k1, k2⟩ := keepOf_keep hr
      simp only
      rw [ih]
      simp [k1, k2]
    | drop reason =>
      obtain ⟨k1, k2⟩ := keepOf_drop hr
      have hreason := (release_dropped hr).1
      subst hreason
      simp only
      rw [ih]
      simp [k1, k2, Counts.add, noteFor, Nat.add_assoc, Nat.add_comm 1]

/-- `advance` keeps the rows `release` keeps and notes the rows it drops. -/
theorem advance_closed (s : State) (now : Time) :
    advance s now =
      ({ s with
          now := max s.now now
          held := s.held.filterMap (keepOf s.config (max s.now now))
          drops := { s.drops with
            condition := s.drops.condition +
              (s.held.filter (dropsNow s.config (max s.now now))).length } },
        (s.held.filter (dropsNow s.config (max s.now now))).map noteFor) := by
  unfold advance
  refine (advance_fold s.config (max s.now now) s.held _).trans ?_
  simp

/-- `advance` reads the time asked only through the later of it and the clock. -/
theorem advance_same (s : State) (a b : Time) (h : max s.now a = max s.now b) :
    advance s a = advance s b := by
  rw [advance_closed, advance_closed, h]

/-! ## Rows by port and by pair of ports -/

/-- The rows a window holds from `f` to `t`. -/
def heldAt (held : List Held) (f t : Port) : List Held :=
  held.filter (fun h => h.due.isNone && h.packet.source == f && h.target == t)

/-- The rows for port `t` that have a due time. -/
def dueAt (held : List Held) (t : Port) : List Held :=
  held.filter (fun h => h.target == t && h.due.isSome)

/-- The rows for port `t`. -/
def occ (held : List Held) (t : Port) : Nat := (held.filter (fun h => h.target == t)).length

/-- The dropped rows that came from `f` for `t`. -/
def pendAt (pend : List Held) (f t : Port) : List Held :=
  pend.filter (fun h => h.packet.source == f && h.target == t)

/-- The dropped rows for port `t`. -/
def pendFor (pend : List Held) (t : Port) : Nat := (pend.filter (fun h => h.target == t)).length

/-- Whether a window holds the row from `f` to `t`. -/
def onPair (f t : Port) (h : Held) : Bool :=
  h.due.isNone && h.packet.source == f && h.target == t

theorem heldAt_eq (held : List Held) (f t : Port) : heldAt held f t = held.filter (onPair f t) := rfl

theorem mem_heldAt {held : List Held} {f t : Port} {h : Held} :
    h ∈ heldAt held f t ↔ h ∈ held ∧ h.due = none ∧ h.packet.source = f ∧ h.target = t := by
  simp [heldAt, and_assoc]

theorem onPair_iff {f t : Port} {h : Held} :
    onPair f t h = true ↔ h.due = none ∧ h.packet.source = f ∧ h.target = t := by
  simp [onPair, and_assoc]

/-- A row between other ports is not the pair's. -/
theorem onPair_other {f t : Port} {h : Held} (hne : ¬ (h.packet.source = f ∧ h.target = t)) :
    onPair f t h = false := by
  cases hb : onPair f t h with
  | false => rfl
  | true => obtain ⟨_, e1, e2⟩ := onPair_iff.1 hb; exact absurd ⟨e1, e2⟩ hne

/-- A port's due rows and one pair's held rows for it are among its rows. -/
theorem due_held_le (held : List Held) (f t : Port) :
    (dueAt held t).length + (heldAt held f t).length ≤ occ held t := by
  unfold dueAt heldAt occ
  induction held with
  | nil => simp
  | cons h l ih =>
    simp only [List.filter_cons]
    by_cases h1 : h.target = t <;> cases hd : h.due <;> by_cases h2 : h.packet.source = f <;>
      simp [h1, h2] <;> omega

/-! ## The pairs looked at so far -/

/-- The held rows after the pairs in `D` have been looked at, at time `t`. -/
def heldU (c : Config) (t : Time) (D : Port → Port → Bool) (held : List Held) : List Held :=
  held.filterMap (fun h => if D h.packet.source h.target then keepOf c t h else some h)

/-- The rows dropped when the pairs in `D` were looked at, at time `t`. -/
def pendU (c : Config) (t : Time) (D : Port → Port → Bool) (held : List Held) : List Held :=
  held.filter (fun h => D h.packet.source h.target && dropsNow c t h)

/-- The model state after the pairs in `D` have been looked at, at time `t`. -/
def stateU (c : Config) (t : Time) (D : Port → Port → Bool) (s : State) : State :=
  { s with
    now := t
    held := heldU c t D s.held
    drops := { s.drops with condition := s.drops.condition + (pendU c t D s.held).length } }

/-- No pair. -/
def nonePair : Port → Port → Bool := fun _ _ => false

/-- One more pair. -/
def addPair (D : Port → Port → Bool) (f t : Port) : Port → Port → Bool :=
  fun a b => D a b || (a == f && b == t)

theorem addPair_on {D : Port → Port → Bool} {f t a b : Port} (e : a = f ∧ b = t) :
    addPair D f t a b = true := by
  simp [addPair, e.1, e.2]

theorem addPair_off {D : Port → Port → Bool} {f t a b : Port} (e : ¬ (a = f ∧ b = t)) :
    addPair D f t a b = D a b := by
  have : (a == f && b == t) = false := by
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    by_cases x : a = f
    · exact .inr (fun y => e ⟨x, y⟩)
    · exact .inl x
  unfold addPair
  rw [this, Bool.or_false]

theorem addPair_mono {D : Port → Port → Bool} {f t a b : Port} (e : D a b = true) :
    addPair D f t a b = true := by
  simp [addPair, e]

theorem heldU_none (c : Config) (t : Time) (held : List Held) : heldU c t nonePair held = held := by
  simp [heldU, nonePair]

theorem pendU_none (c : Config) (t : Time) (held : List Held) : pendU c t nonePair held = [] := by
  simp [pendU, nonePair]

theorem pendU_sub (c : Config) (t : Time) (D : Port → Port → Bool) (held : List Held) :
    (pendU c t D held).Sublist held := List.filter_sublist

theorem pendU_due {c : Config} {t : Time} {D : Port → Port → Bool} {held : List Held} {h : Held}
    (m : h ∈ pendU c t D held) : h ∈ held ∧ h.due = none ∧ D h.packet.source h.target = true := by
  obtain ⟨m1, m2⟩ := List.mem_filter.1 m
  simp only [Bool.and_eq_true] at m2
  exact ⟨m1, (dropsNow_true m2.2).1, m2.1⟩

/-- A row of a pair looked at is not a row of a pair that was not. -/
theorem off_of_done {D : Port → Port → Bool} {f to : Port} (hD : D f to = false) {h : Held}
    (hd : D h.packet.source h.target = true) : ¬ (h.packet.source = f ∧ h.target = to) := by
  rintro ⟨e1, e2⟩; rw [e1, e2, hD] at hd; cases hd

theorem onPair_kept {c : Config} {t : Time} {f to : Port} {h h' : Held}
    (e : release c t h = .keep h') (hne : ¬ (h.packet.source = f ∧ h.target = to)) :
    onPair f to h' = false := by
  obtain ⟨p1, p2, _⟩ := release_kept e
  apply onPair_other
  rw [p1, p2]; exact hne

/-- A pair not yet looked at has the rows it had. -/
theorem heldAt_heldU (c : Config) (t : Time) (D : Port → Port → Bool) (f to : Port)
    (hD : D f to = false) (held : List Held) :
    heldAt (heldU c t D held) f to = heldAt held f to := by
  rw [heldAt_eq, heldAt_eq]
  unfold heldU
  induction held with
  | nil => rfl
  | cons h l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases hd : D h.packet.source h.target with
    | true =>
      have hne := off_of_done hD hd
      rw [ite_tt, onPair_other hne, ite_ft]
      cases hk : keepOf c t h with
      | none => exact ih
      | some h' =>
        simp only [List.filter_cons]
        rw [onPair_kept (keepOf_some hk) hne, ite_ft]
        exact ih
    | false =>
      rw [ite_ft]
      simp only [List.filter_cons]
      rw [ih]

/-- Looking at one pair leaves the rows of every other pair. -/
theorem heldAt_addPair_other (c : Config) (t : Time) (D : Port → Port → Bool) (f to a b : Port)
    (hne : ¬ (a = f ∧ b = to)) (held : List Held) :
    heldAt (heldU c t (addPair D f to) held) a b = heldAt (heldU c t D held) a b := by
  rw [heldAt_eq, heldAt_eq]
  unfold heldU
  induction held with
  | nil => rfl
  | cons h l ih =>
    simp only [List.filterMap_cons]
    by_cases hp : h.packet.source = f ∧ h.target = to
    · have hab : ¬ (h.packet.source = a ∧ h.target = b) := by
        rintro ⟨x1, x2⟩; exact hne ⟨x1.symm.trans hp.1, x2.symm.trans hp.2⟩
      have offh : onPair a b h = false := onPair_other hab
      rw [addPair_on hp, ite_tt]
      cases hk : keepOf c t h with
      | none =>
        cases hd : D h.packet.source h.target with
        | true => rw [ite_tt]; exact ih
        | false =>
          rw [ite_ft]
          simp only [List.filter_cons]
          rw [offh, ite_ft]; exact ih
      | some h' =>
        have offk : onPair a b h' = false := onPair_kept (keepOf_some hk) hab
        cases hd : D h.packet.source h.target with
        | true =>
          rw [ite_tt]
          simp only [List.filter_cons]
          rw [offk, ite_ft]; exact ih
        | false =>
          rw [ite_ft]
          simp only [List.filter_cons]
          rw [offk, offh, ite_ft, ite_ft]; exact ih
    · rw [addPair_off hp]
      generalize (if D h.packet.source h.target = true then keepOf c t h else some h) = o
      cases o with
      | none => exact ih
      | some x =>
        simp only [List.filter_cons]
        rw [ih]

/-- The rows for a port never grow as pairs are looked at. -/
theorem occ_heldU_le (c : Config) (t : Time) (D : Port → Port → Bool) (tg : Port)
    (held : List Held) : occ (heldU c t D held) tg ≤ occ held tg := by
  unfold occ heldU
  induction held with
  | nil => simp
  | cons h l ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    cases hd : D h.packet.source h.target with
    | true =>
      rw [ite_tt]
      cases hk : keepOf c t h with
      | none =>
        simp only
        cases ht : (h.target == tg) with
        | true => rw [ite_tt, List.length_cons]; omega
        | false => rw [ite_ft]; exact ih
      | some h' =>
        obtain ⟨_, p2, _⟩ := release_kept (keepOf_some hk)
        simp only [List.filter_cons, p2]
        cases ht : (h.target == tg) with
        | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons]; omega
        | false => rw [ite_ft, ite_ft]; exact ih
    | false =>
      rw [ite_ft]
      simp only [List.filter_cons]
      cases ht : (h.target == tg) with
      | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons]; omega
      | false => rw [ite_ft, ite_ft]; exact ih

/-- A pair whose windows hold: nothing changes. -/
theorem step_hold (c : Config) (t : Time) (D : Port → Port → Bool) (f to : Port)
    (hc : condition c t f to = .hold) (held : List Held) :
    heldU c t (addPair D f to) held = heldU c t D held ∧
      pendU c t (addPair D f to) held = pendU c t D held := by
  have key : ∀ h : Held, h.packet.source = f → h.target = to → release c t h = .keep h := by
    intro h e1 e2
    cases hd : h.due with
    | some d => exact release_due (by rw [hd]; rfl)
    | none => exact release_hold hd (by rw [e1, e2]; exact hc)
  constructor
  · unfold heldU
    apply filterMap_congr'
    intro h _
    cases hd : D h.packet.source h.target with
    | true => rw [addPair_mono hd]
    | false =>
      by_cases hp : h.packet.source = f ∧ h.target = to
      · rw [addPair_on hp, ite_tt, ite_ft]
        exact (keepOf_keep (key h hp.1 hp.2)).1
      · rw [addPair_off hp, hd]
  · unfold pendU
    apply List.filter_congr
    intro h _
    cases hd : D h.packet.source h.target with
    | true => rw [addPair_mono hd]
    | false =>
      by_cases hp : h.packet.source = f ∧ h.target = to
      · rw [addPair_on hp, (keepOf_keep (key h hp.1 hp.2)).2]; rfl
      · rw [addPair_off hp, hd]

/-- A held row of the pair, let go at `t` with `extra` more delay. -/
def letGo (t extra : Time) (f to : Port) (h : Held) : Held :=
  if onPair f to h then { h with due := some (max h.baseDue t + extra) } else h

theorem letGo_target (t extra : Time) (f to : Port) (h : Held) :
    (letGo t extra f to h).target = h.target := by
  unfold letGo; split <;> rfl

theorem letGo_off {t extra : Time} {f to : Port} {h : Held} (e : onPair f to h = false) :
    letGo t extra f to h = h := by
  unfold letGo; rw [e]; rfl

theorem letGo_on {t extra : Time} {f to : Port} {h : Held} (e : onPair f to h = true) :
    letGo t extra f to h = { h with due := some (max h.baseDue t + extra) } := by
  unfold letGo; rw [e]; rfl

/-- A pair whose windows are open: its held rows get their due time, in place. -/
theorem step_open (c : Config) (t : Time) (D : Port → Port → Bool) (f to : Port) (extra : Time)
    (hD : D f to = false) (hc : condition c t f to = .open extra) (held : List Held) :
    heldU c t (addPair D f to) held = (heldU c t D held).map (letGo t extra f to) ∧
      pendU c t (addPair D f to) held = pendU c t D held := by
  have key : ∀ h : Held, h.packet.source = f → h.target = to →
      release c t h = .keep (letGo t extra f to h) := by
    intro h e1 e2
    cases hd : h.due with
    | some d =>
      rw [letGo_off (by simp [onPair, hd])]
      exact release_due (by rw [hd]; rfl)
    | none =>
      rw [letGo_on (by simp [onPair, hd, e1, e2])]
      exact release_open hd (by rw [e1, e2]; exact hc)
  constructor
  · unfold heldU
    rw [List.map_filterMap]
    apply filterMap_congr'
    intro h _
    cases hd : D h.packet.source h.target with
    | true =>
      have hne := off_of_done hD hd
      rw [addPair_mono hd, ite_tt]
      cases hk : keepOf c t h with
      | none => rfl
      | some h' =>
        show some h' = some (letGo t extra f to h')
        rw [letGo_off (onPair_kept (keepOf_some hk) hne)]
    | false =>
      by_cases hp : h.packet.source = f ∧ h.target = to
      · rw [addPair_on hp, ite_tt, ite_ft, (keepOf_keep (key h hp.1 hp.2)).1]; rfl
      · rw [addPair_off hp, hd, ite_ft]
        show some h = some (letGo t extra f to h)
        rw [letGo_off (onPair_other hp)]
  · unfold pendU
    apply List.filter_congr
    intro h _
    cases hd : D h.packet.source h.target with
    | true => rw [addPair_mono hd]
    | false =>
      by_cases hp : h.packet.source = f ∧ h.target = to
      · rw [addPair_on hp, (keepOf_keep (key h hp.1 hp.2)).2]; rfl
      · rw [addPair_off hp, hd]

/-- A pair whose windows drop: its held rows leave the list and are dropped. -/
theorem step_drop (c : Config) (t : Time) (D : Port → Port → Bool) (f to : Port)
    (hD : D f to = false) (hc : condition c t f to = .drop) (held : List Held) :
    heldU c t (addPair D f to) held = (heldU c t D held).filter (fun h => !onPair f to h) ∧
      pendU c t (addPair D f to) held =
        held.filter (fun h => (D h.packet.source h.target && dropsNow c t h) || onPair f to h) := by
  have key : ∀ h : Held, h.packet.source = f → h.target = to →
      (onPair f to h = false ∧ release c t h = .keep h) ∨
      (onPair f to h = true ∧ release c t h = .drop .condition) := by
    intro h e1 e2
    cases hd : h.due with
    | some d => exact .inl ⟨by simp [onPair, hd], release_due (by rw [hd]; rfl)⟩
    | none => exact .inr ⟨by simp [onPair, hd, e1, e2], release_drop hd (by rw [e1, e2]; exact hc)⟩
  constructor
  · unfold heldU
    rw [List.filter_filterMap]
    apply filterMap_congr'
    intro h _
    cases hd : D h.packet.source h.target with
    | true =>
      have hne := off_of_done hD hd
      rw [addPair_mono hd, ite_tt]
      cases hk : keepOf c t h with
      | none => rfl
      | some h' => simp [Option.filter, onPair_kept (keepOf_some hk) hne]
    | false =>
      by_cases hp : h.packet.source = f ∧ h.target = to
      · rw [addPair_on hp, ite_tt, ite_ft]
        rcases key h hp.1 hp.2 with ⟨o, r⟩ | ⟨o, r⟩
        · rw [(keepOf_keep r).1]; simp [Option.filter, o]
        · rw [(keepOf_drop r).1]; simp [Option.filter, o]
      · rw [addPair_off hp, hd, ite_ft]
        simp [Option.filter, onPair_other hp]
  · unfold pendU
    apply List.filter_congr
    intro h _
    cases hd : D h.packet.source h.target with
    | true =>
      rw [addPair_mono hd, onPair_other (off_of_done hD hd), Bool.or_false]
    | false =>
      by_cases hp : h.packet.source = f ∧ h.target = to
      · rw [addPair_on hp]
        rcases key h hp.1 hp.2 with ⟨o, r⟩ | ⟨o, r⟩
        · rw [(keepOf_keep r).2, o]; rfl
        · rw [(keepOf_drop r).2, o]; rfl
      · rw [addPair_off hp, hd, onPair_other hp]; rfl

/-- When `release` keeps every row outside `D` as it is, every pair has been
looked at. -/
theorem done_all (c : Config) (t : Time) (D : Port → Port → Bool) (held : List Held)
    (rest : ∀ h ∈ held, D h.packet.source h.target = false → release c t h = .keep h) :
    heldU c t D held = held.filterMap (keepOf c t) ∧
      pendU c t D held = held.filter (dropsNow c t) := by
  constructor
  · unfold heldU
    apply filterMap_congr'
    intro h m
    cases hd : D h.packet.source h.target with
    | true => rfl
    | false => rw [ite_ft, (keepOf_keep (rest h m hd)).1]
  · unfold pendU
    apply List.filter_congr
    intro h m
    cases hd : D h.packet.source h.target with
    | true => rfl
    | false => rw [(keepOf_keep (rest h m hd)).2]; rfl

/-! ## Lists after one pair is let go -/

section LetGo

variable (t extra : Time) (f to : Port)

theorem occ_letGo (held : List Held) (tg : Port) :
    occ (held.map (letGo t extra f to)) tg = occ held tg := by
  unfold occ
  induction held with
  | nil => rfl
  | cons h l ih =>
    simp only [List.map_cons, List.filter_cons, letGo_target]
    cases ht : (h.target == tg) with
    | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons, ih]
    | false => rw [ite_ft, ite_ft]; exact ih

theorem heldAt_letGo (held : List Held) (a b : Port) :
    heldAt (held.map (letGo t extra f to)) a b =
      if a = f ∧ b = to then [] else heldAt held a b := by
  rw [heldAt_eq, heldAt_eq]
  induction held with
  | nil => simp
  | cons h l ih =>
    simp only [List.map_cons, List.filter_cons, ih]
    cases hb : onPair f to h with
    | true =>
      obtain ⟨e0, e1, e2⟩ := onPair_iff.1 hb
      have hoff : onPair a b (letGo t extra f to h) = false := by
        rw [letGo_on hb]; simp [onPair]
      rw [hoff, ite_ft]
      by_cases hab : a = f ∧ b = to
      · simp only [iteT hab]
      · have : onPair a b h = false := by
          apply onPair_other
          rintro ⟨x1, x2⟩; exact hab ⟨x1.symm.trans e1, x2.symm.trans e2⟩
        rw [this, ite_ft]
    | false =>
      rw [letGo_off hb]
      by_cases hab : a = f ∧ b = to
      · have : onPair a b h = false := by rw [hab.1, hab.2]; exact hb
        rw [this, ite_ft, ite_ft]
      · simp only [iteF hab]

theorem dueAt_letGo_other (held : List Held) (tg : Port) (hne : tg ≠ to) :
    dueAt (held.map (letGo t extra f to)) tg = dueAt held tg := by
  unfold dueAt
  induction held with
  | nil => rfl
  | cons h l ih =>
    simp only [List.map_cons, List.filter_cons, ih, letGo_target]
    cases hb : onPair f to h with
    | true =>
      obtain ⟨e0, e1, e2⟩ := onPair_iff.1 hb
      have : (h.target == tg) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro x; exact hne (x.symm.trans e2)
      simp only [this, Bool.false_and, ite_ft]
    | false => rw [letGo_off hb]

theorem dueAt_letGo (held : List Held) :
    (dueAt (held.map (letGo t extra f to)) to).Perm
      (dueAt held to ++ (heldAt held f to).map (letGo t extra f to)) := by
  rw [heldAt_eq]
  unfold dueAt
  induction held with
  | nil => simp
  | cons h l ih =>
    simp only [List.map_cons, List.filter_cons, letGo_target]
    cases hb : onPair f to h with
    | true =>
      obtain ⟨e0, e1, e2⟩ := onPair_iff.1 hb
      have h1 : (h.target == to && (letGo t extra f to h).due.isSome) = true := by
        rw [letGo_on hb]; simp [e2]
      have h2 : (h.target == to && h.due.isSome) = false := by simp [e0]
      simp only [h1, h2, ite_ft]
      exact (List.Perm.cons _ ih).trans List.perm_middle.symm
    | false =>
      rw [letGo_off hb]
      cases hq : (h.target == to && h.due.isSome) with
      | true =>
        simp only [ite_ft]

        exact List.Perm.cons _ ih
      | false => simp only [ite_ft]; exact ih

end LetGo

/-! ## Lists after one pair is dropped -/

section Dropped

variable (f to : Port)

theorem length_off (held : List Held) :
    (held.filter (fun h => !onPair f to h)).length + (heldAt held f to).length = held.length := by
  rw [heldAt_eq]
  induction held with
  | nil => rfl
  | cons h l ih =>
    simp only [List.filter_cons]
    cases hb : onPair f to h with
    | true =>
      rw [show (!true) = false from rfl, ite_ft, ite_tt, List.length_cons, List.length_cons]; omega
    | false =>
      rw [show (!false) = true from rfl, ite_tt, ite_ft, List.length_cons, List.length_cons]; omega

theorem occ_off (held : List Held) (tg : Port) :
    occ (held.filter (fun h => !onPair f to h)) tg + pendFor (heldAt held f to) tg = occ held tg := by
  rw [heldAt_eq]
  unfold occ pendFor
  induction held with
  | nil => rfl
  | cons h l ih =>
    simp only [List.filter_cons]
    cases hb : onPair f to h with
    | true =>
      rw [show (!true) = false from rfl, ite_ft, ite_tt]
      simp only [List.filter_cons]
      cases ht : (h.target == tg) with
      | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons]; omega
      | false => rw [ite_ft, ite_ft]; exact ih
    | false =>
      rw [show (!false) = true from rfl, ite_tt, ite_ft]
      simp only [List.filter_cons]
      cases ht : (h.target == tg) with
      | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons]; omega
      | false => rw [ite_ft, ite_ft]; exact ih

theorem heldAt_off (held : List Held) (a b : Port) :
    heldAt (held.filter (fun h => !onPair f to h)) a b =
      if a = f ∧ b = to then [] else heldAt held a b := by
  rw [heldAt_eq, heldAt_eq, List.filter_filter]
  by_cases hab : a = f ∧ b = to
  · rw [iteT hab, List.filter_eq_nil_iff]
    intro h _
    rw [hab.1, hab.2]
    cases onPair f to h <;> simp
  · rw [iteF hab]
    apply List.filter_congr
    intro h _
    cases hb : onPair f to h with
    | false => simp
    | true =>
      obtain ⟨e0, e1, e2⟩ := onPair_iff.1 hb
      have : onPair a b h = false := by
        apply onPair_other
        rintro ⟨x1, x2⟩; exact hab ⟨x1.symm.trans e1, x2.symm.trans e2⟩
      rw [this]; rfl

theorem dueAt_off (held : List Held) (tg : Port) :
    dueAt (held.filter (fun h => !onPair f to h)) tg = dueAt held tg := by
  unfold dueAt
  rw [List.filter_filter]
  apply List.filter_congr
  intro h _
  cases hd : h.due <;> simp [onPair, hd]

variable (q : Held → Bool)

/-- The rows dropped before, with the pair's rows. -/
def withPair (held : List Held) : List Held := held.filter (fun h => q h || onPair f to h)

theorem withPair_sub (held : List Held) : (withPair f to q held).Sublist held := List.filter_sublist

theorem withPair_length (held : List Held) (r : Held → Bool)
    (apart : ∀ h ∈ held, q h = true → onPair f to h = false) :
    ((withPair f to q held).filter r).length =
      ((held.filter q).filter r).length + ((heldAt held f to).filter r).length := by
  unfold withPair
  rw [heldAt_eq]
  induction held with
  | nil => rfl
  | cons h l ih =>
    have ih' := ih (fun x m => apart x (by simp [m]))
    have ap := apart h (by simp)
    simp only [List.filter_cons]
    cases hq : q h with
    | true =>
      rw [ap hq, Bool.or_false, ite_tt, ite_tt, ite_ft]
      simp only [List.filter_cons]
      cases hr : r h with
      | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons]; omega
      | false => rw [ite_ft, ite_ft]; exact ih'
    | false =>
      rw [Bool.false_or, ite_ft]
      cases hb : onPair f to h with
      | true =>
        rw [ite_tt, ite_tt]
        simp only [List.filter_cons]
        cases hr : r h with
        | true => rw [ite_tt, ite_tt, List.length_cons, List.length_cons]; omega
        | false => rw [ite_ft, ite_ft]; exact ih'
      | false => rw [ite_ft, ite_ft]; exact ih'

theorem withPair_count (held : List Held)
    (apart : ∀ h ∈ held, q h = true → onPair f to h = false) :
    (withPair f to q held).length = (held.filter q).length + (heldAt held f to).length := by
  have all : ∀ l : List Held, l.filter (fun _ => true) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.filter_cons, ite_tt, ih]
  have := withPair_length f to q held (fun _ => true) apart
  simp only [all] at this
  exact this

theorem withPair_for (held : List Held) (tg : Port)
    (apart : ∀ h ∈ held, q h = true → onPair f to h = false) :
    pendFor (withPair f to q held) tg =
      pendFor (held.filter q) tg + pendFor (heldAt held f to) tg :=
  withPair_length f to q held (fun h => h.target == tg) apart

theorem withPair_at (held : List Held) (a b : Port)
    (apart : ∀ h ∈ held, q h = true → ¬ (h.packet.source = f ∧ h.target = to)) :
    pendAt (withPair f to q held) a b =
      if a = f ∧ b = to then heldAt held f to else pendAt (held.filter q) a b := by
  rw [heldAt_eq]
  unfold pendAt withPair
  rw [List.filter_filter, List.filter_filter]
  by_cases hab : a = f ∧ b = to
  · rw [iteT hab, hab.1, hab.2]
    apply List.filter_congr
    intro h m
    cases hq : q h with
    | true =>
      have hne := apart h m hq
      have h1 : (h.packet.source == f && h.target == to) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_cases x : h.packet.source = f
        · exact .inr (fun y => hne ⟨x, y⟩)
        · exact .inl x
      rw [h1, onPair_other hne]; rfl
    | false =>
      rw [Bool.false_or]
      cases hb : onPair f to h with
      | true =>
        obtain ⟨_, e1, e2⟩ := onPair_iff.1 hb
        simp [e1, e2]
      | false => exact Bool.and_false _

  · rw [iteF hab]
    apply List.filter_congr
    intro h _
    cases hb : onPair f to h with
    | false => simp
    | true =>
      obtain ⟨e0, e1, e2⟩ := onPair_iff.1 hb
      have h1 : (h.packet.source == a && h.target == b) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        by_cases x : h.packet.source = a
        · exact .inr (fun y => hab ⟨x.symm.trans e1, y.symm.trans e2⟩)
        · exact .inl x
      rw [h1]; rfl

end Dropped

/-! ## A pair no window boundary reaches -/

/-- A pair that holds has a window. -/
theorem hold_window {c : Config} {now : Time} {f to : Port} (h : condition c now f to = .hold) :
    ∃ w ∈ c.windows, w.fromPort = f ∧ w.toPort = to := by
  unfold condition at h
  cases hf : c.windows.find? (fun w => w.applies now f to) with
  | none => rw [hf] at h; cases h
  | some w =>
    have ha := List.find?_some hf
    refine ⟨w, List.mem_of_find?_eq_some hf, ?_⟩
    simp only [Window.applies, Bool.and_eq_true, beq_iff_eq] at ha
    exact ⟨ha.1.1.1, ha.1.1.2⟩

/-- The next start or stop of a window is after the time asked. -/
theorem nextBoundary_after {ws : List Window} {t b : Nat} (e : nextBoundary ws t = some b) :
    t < b := by
  have := isNext_fold t (bounds ws)
  rw [← nextBoundary_flat, e] at this
  exact this.2.1

/-- Windows that held a pair at `t0` hold it at `t` when none of them starts
or stops in between, and their next start or stop is the same. -/
theorem still_held (c : Config) (f to : Port) (t0 t : Nat) (le : t0 ≤ t)
    (hold : condition c t0 f to = .hold)
    (clear : ∀ b, nextBoundary (pairOf c.windows f to) t0 = some b → t < b) :
    condition c t f to = .hold ∧
      nextBoundary (pairOf c.windows f to) t = nextBoundary (pairOf c.windows f to) t0 := by
  obtain ⟨same, next⟩ := NetReach.steady (pairOf c.windows f to) t0 t le clear
  refine ⟨?_, next⟩
  rw [condition_pair] at hold ⊢
  rw [NetRouteFacts.find?_congr' _ _ _ same]
  exact hold

#print axioms advance_closed
#print axioms step_hold
#print axioms step_open
#print axioms step_drop
#print axioms done_all
#print axioms still_held

end NetAdvanceModel
