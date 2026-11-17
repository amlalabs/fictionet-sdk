module

public import TimersSpec.Obligations

@[expose] public section

/-!
# Every obligation can hold at once

Plain Lean models that meet `RequiredRefinement` at every capacity and
`RequiredRowRefinement` for every row count, capacity and machine index range.
They read no translation. The state is the spec's own table, so each operation
is the spec's operation; what the models add is the machine view of indices
and times (`Fin inputLimit`, `Fin tickLimit`) and an invariant that keeps every
pending timer inside them.

The runs at the end show that the obligations are not met vacuously: a timer
is armed and fires, a rearm succeeds in a full table, a valid row is refused
as full, a row past the end is refused as out of range, and a timer that is
not yet due stays put.
-/

namespace TimersSpec.Satisfiable

open TimerTable

theorem tickLimit_pos : 0 < tickLimit := Nat.two_pow_pos 64

/-- A tick count as a `u64` time. Counts past the range read as 0; no valid
state of the models holds one. -/
def toTick (n : Nat) : Fin tickLimit :=
  if h : n < tickLimit then ⟨n, h⟩ else ⟨0, tickLimit_pos⟩

theorem toTick_val {n : Nat} (h : n < tickLimit) : (toTick n).val = n := by
  simp [toTick, h]

section Facts

variable {K : Type} [DecidableEq K] {cmp : K → K → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

set_option linter.unusedSectionVars false

theorem mem_arm {t : TimerTable K} {k : K} {d : Nat} {x : Timer K}
    (h : x ∈ (arm cmp t k d).1.timers) : x = ⟨k, d⟩ ∨ x ∈ t.timers := by
  unfold arm at h
  split at h
  · rcases mem_orderedInsert.mp h with h | h
    · exact .inl h
    · exact .inr (mem_withoutKey.mp h).1
  · exact .inr h

theorem arm_capacity (t : TimerTable K) (k : K) (d : Nat) :
    (arm cmp t k d).1.capacity = t.capacity := by
  unfold arm; split <;> rfl

theorem popDue_sub (t : TimerTable K) (now : Nat) :
    (popDue t now).1.capacity = t.capacity ∧ ∀ x ∈ (popDue t now).1.timers, x ∈ t.timers := by
  unfold popDue
  split
  · rename_i a rest hl
    split
    · exact ⟨rfl, fun x hx => by rw [hl]; exact List.mem_cons_of_mem _ hx⟩
    · exact ⟨rfl, fun x hx => hx⟩
  · exact ⟨rfl, fun x hx => hx⟩

theorem mem_of_popDue_some {t : TimerTable K} {now : Nat} {e : Timer K}
    (h : (popDue t now).2 = some e) : e ∈ t.timers := by
  have hp : popDue t now = ((popDue t now).1, some e) := Prod.ext rfl h
  rw [(popDue_some hp).1]
  exact List.mem_cons_self

theorem mem_of_nextDeadline_some {t : TimerTable K} {m : Nat} (h : nextDeadline t = some m) :
    ∃ e ∈ t.timers, e.deadline = m := by
  unfold nextDeadline at h
  cases hl : t.timers with
  | nil => rw [hl] at h; cases h
  | cons a as =>
    rw [hl] at h
    exact ⟨a, List.mem_cons_self, Option.some.inj h⟩

end Facts

/-! ## The generic key API -/

section Generic

variable {K : Type} [DecidableEq K] (cmp : K → K → Ordering) [Std.TransCmp cmp]
  [Std.LawfulEqCmp cmp]

/-- What the generic model keeps true: a valid table of the caller's
capacity whose deadlines are `u64` tick counts. -/
def Inv (capacity : Nat) (t : TimerTable K) : Prop :=
  t.Valid cmp ∧ t.capacity = capacity ∧ ∀ e ∈ t.timers, e.deadline < tickLimit

/-- The generic model at one capacity. -/
def model (capacity : Nat) : Implementation K where
  State := TimerTable K
  Time := Fin tickLimit
  ticks := Fin.val
  new := some (empty capacity)
  arm := fun s k d => some (arm cmp s k d.val)
  cancel := fun s k => some (cancel s k)
  len := fun s => some (len s)
  deadline := fun s k => some ((deadline s k).map toTick)
  nextDeadline := fun s => some ((nextDeadline s).map toTick)
  popDue := fun s now =>
    some ((popDue s now.val).1, (popDue s now.val).2.map fun e => (e.key, toTick e.deadline))
  view := fun s => s
  Inv := Inv cmp capacity

theorem model_refines (capacity : Nat) : RequiredRefinement cmp capacity (model cmp capacity) where
  ticks_injective := fun a b h => Fin.ext h
  ticks_range := fun n => ⟨fun h => ⟨⟨n, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  new_refines := ⟨empty capacity, rfl, ⟨empty_valid capacity, rfl, by simp [empty]⟩, rfl⟩
  view_valid := fun _ hi => ⟨hi.1, hi.2.1⟩
  arm_refines := fun s k d hi => by
    refine ⟨(arm cmp s k d.val).1, (arm cmp s k d.val).2, rfl,
      ⟨arm_valid hi.1 k d.val, (arm_capacity s k d.val).trans hi.2.1, fun e he => ?_⟩, rfl⟩
    rcases mem_arm he with h | h
    · rw [h]; exact d.isLt
    · exact hi.2.2 e h
  cancel_refines := fun s k hi =>
    ⟨cancel s k, rfl, ⟨cancel_valid hi.1 k, hi.2.1,
      fun e he => hi.2.2 e (mem_withoutKey.mp he).1⟩, rfl⟩
  len_refines := fun _ _ => rfl
  deadline_refines := fun s k hi => by
    refine ⟨_, rfl, ?_⟩
    show ((deadline s k).map toTick).map Fin.val = deadline s k
    cases h : deadline s k with
    | none => rfl
    | some x =>
      have hx := hi.2.2 _ ((deadline_eq_some_iff hi.1 k x).mp h)
      simp [toTick_val hx]
  nextDeadline_refines := fun s hi => by
    refine ⟨_, rfl, ?_⟩
    show ((nextDeadline s).map toTick).map Fin.val = nextDeadline s
    cases h : nextDeadline s with
    | none => rfl
    | some m =>
      obtain ⟨e, he, hem⟩ := mem_of_nextDeadline_some h
      have hm := hi.2.2 e he
      rw [hem] at hm
      simp [toTick_val hm]
  popDue_refines := fun s now hi => by
    refine ⟨_, _, rfl, ⟨popDue_valid hi.1 now.val, (popDue_sub s now.val).1.trans hi.2.1,
      fun e he => hi.2.2 e ((popDue_sub s now.val).2 e he)⟩, rfl, ?_⟩
    show ((popDue s now.val).2.map fun e => (e.key, toTick e.deadline)).map
        (fun e => Timer.mk e.1 e.2.val) = (popDue s now.val).2
    cases h : (popDue s now.val).2 with
    | none => rfl
    | some e =>
      have hd := hi.2.2 e (mem_of_popDue_some h)
      simp [toTick_val hd]

/-- The generic obligations hold at every capacity, for any key type and
lawful order. -/
theorem generic_satisfiable : RequiredRefinementAtEveryCapacity cmp (model cmp) :=
  fun capacity _ => model_refines cmp capacity

end Generic

/-! ## The public row API -/

/-- What the row model keeps true: a valid table of the caller's capacity
whose timers are for rows below `rows`, named by machine indices, at `u64`
tick counts. -/
def RowInv (rows capacity inputLimit : Nat) (t : TimerTable Nat) : Prop :=
  t.Valid compare ∧ t.capacity = capacity ∧
    ∀ e ∈ t.timers, e.key < rows ∧ e.key < inputLimit ∧ e.deadline < tickLimit

/-- The row model: `rows` rows, room for `capacity` timers, machine indices
`0..inputLimit`. -/
def rowModel (rows capacity inputLimit : Nat) : RowImplementation where
  State := TimerTable Nat
  Index := Fin inputLimit
  index := Fin.val
  Time := Fin tickLimit
  ticks := Fin.val
  new := some (empty capacity)
  default := some (empty capacity)
  arm := fun s k d => some (rowArm rows s k.val d.val)
  cancel := fun s k => some (cancel s k.val)
  len := fun s => some (len s)
  isEmpty := fun s => some (decide (len s = 0))
  deadline := fun s k => some ((deadline s k.val).map toTick)
  nextDeadline := fun s => some ((nextDeadline s).map toTick)
  popDue := fun s now =>
    some ((popDue s now.val).1, (popDue s now.val).2.bind fun e =>
      if h : e.key < inputLimit then some (⟨e.key, h⟩, toTick e.deadline) else none)
  view := fun s => s
  Inv := RowInv rows capacity inputLimit

theorem rowArm_fst (rows : Nat) (t : TimerTable Nat) (row d : Nat) :
    (rowArm rows t row d).1 = if row < rows then (arm compare t row d).1 else t := by
  unfold rowArm; split <;> rfl

theorem rowInv_rowArm {rows capacity inputLimit : Nat} {t : TimerTable Nat}
    (hi : RowInv rows capacity inputLimit t) (k : Fin inputLimit) (d : Fin tickLimit) :
    RowInv rows capacity inputLimit (rowArm rows t k.val d.val).1 := by
  rw [rowArm_fst]
  split
  · rename_i hr
    refine ⟨arm_valid hi.1 k.val d.val, (arm_capacity t k.val d.val).trans hi.2.1,
      fun e he => ?_⟩
    rcases mem_arm he with h | h
    · rw [h]; exact ⟨hr, k.isLt, d.isLt⟩
    · exact hi.2.2 e h
  · exact hi

theorem row_satisfiable (rows capacity inputLimit : Nat) :
    RequiredRowRefinement rows capacity inputLimit (rowModel rows capacity inputLimit) where
  index_injective := fun a b h => Fin.ext h
  index_range := fun n => ⟨fun h => ⟨⟨n, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
  ticks_injective := fun a b h => Fin.ext h
  ticks_range := fun n => ⟨fun h => ⟨⟨n, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  new_refines := ⟨empty capacity, rfl, ⟨empty_valid capacity, rfl, by simp [empty]⟩, rfl⟩
  default_refines := ⟨empty capacity, rfl, ⟨empty_valid capacity, rfl, by simp [empty]⟩, rfl⟩
  view_valid := fun _ hi => ⟨hi.1, hi.2.1, fun e he => (hi.2.2 e he).1⟩
  arm_refines := fun s k d hi =>
    ⟨(rowArm rows s k.val d.val).1, (rowArm rows s k.val d.val).2, rfl, rowInv_rowArm hi k d, rfl⟩
  cancel_refines := fun s k hi =>
    ⟨cancel s k.val, rfl, ⟨cancel_valid hi.1 k.val, hi.2.1,
      fun e he => hi.2.2 e (mem_withoutKey.mp he).1⟩, rfl⟩
  len_refines := fun _ _ => rfl
  isEmpty_refines := fun _ _ => rfl
  deadline_refines := fun s k hi => by
    refine ⟨_, rfl, ?_⟩
    show ((deadline s k.val).map toTick).map Fin.val = deadline s k.val
    cases h : deadline s k.val with
    | none => rfl
    | some x =>
      have hx := (hi.2.2 _ ((deadline_eq_some_iff hi.1 k.val x).mp h)).2.2
      simp [toTick_val hx]
  nextDeadline_refines := fun s hi => by
    refine ⟨_, rfl, ?_⟩
    show ((nextDeadline s).map toTick).map Fin.val = nextDeadline s
    cases h : nextDeadline s with
    | none => rfl
    | some m =>
      obtain ⟨e, he, hem⟩ := mem_of_nextDeadline_some h
      have hm := (hi.2.2 e he).2.2
      rw [hem] at hm
      simp [toTick_val hm]
  popDue_refines := fun s now hi => by
    refine ⟨_, _, rfl, ⟨popDue_valid hi.1 now.val, (popDue_sub s now.val).1.trans hi.2.1,
      fun e he => hi.2.2 e ((popDue_sub s now.val).2 e he)⟩, rfl, ?_⟩
    show ((popDue s now.val).2.bind fun e =>
        if h : e.key < inputLimit then some ((⟨e.key, h⟩ : Fin inputLimit), toTick e.deadline) else none).map
        (fun e : Fin inputLimit × Fin tickLimit => Timer.mk e.1.val e.2.val) = (popDue s now.val).2
    cases h : (popDue s now.val).2 with
    | none => rfl
    | some e =>
      have he := hi.2.2 e (mem_of_popDue_some h)
      simp [he.2.1, toTick_val he.2.2]

/-! ## The models do the work: concrete runs

Two rows, one timer slot, machine indices `0..4`. -/

/-- A time of `n` ticks. -/
def tick (n : Nat) : Fin tickLimit := toTick n

/-- The row model with two rows, one slot and four machine indices. -/
abbrev small : RowImplementation := rowModel 2 1 4

/-- Row 0 armed at tick 10 in the empty table. -/
def armed0 : TimerTable Nat := ⟨1, [⟨0, 10⟩]⟩

/-- A valid row is armed. -/
example : small.arm (empty 1 : TimerTable Nat) (1 : Fin 4) (tick 10) =
    some (⟨1, [⟨1, 10⟩]⟩, .armed) := rfl
example : small.arm (empty 1 : TimerTable Nat) (0 : Fin 4) (tick 10) = some (armed0, .armed) := by
  rfl
/-- A second valid row is refused as full and changes nothing. -/
example : small.arm armed0 (1 : Fin 4) (tick 5) = some (armed0, .full 1) := rfl
/-- A row past the end is refused as out of range and changes nothing. -/
example : small.arm armed0 (3 : Fin 4) (tick 5) = some (armed0, .outOfRange 3) := rfl
/-- Rearming the pending row succeeds in the full table. -/
example : small.arm armed0 (0 : Fin 4) (tick 20) = some (⟨1, [⟨0, 20⟩]⟩, .armed) := rfl
/-- The deadline and the earliest deadline are readable. -/
example : small.deadline armed0 (0 : Fin 4) = some (some (tick 10)) := rfl
example : small.nextDeadline armed0 = some (some (tick 10)) := rfl
/-- Not yet due: nothing fires and the table stays. -/
example : small.popDue armed0 (tick 9) = some (armed0, none) := rfl
/-- Due: row 0 fires at tick 10 and the table empties. -/
example : small.popDue armed0 (tick 10) = some (empty 1, some ((0 : Fin 4), tick 10)) := rfl
/-- Cancelling frees the slot for the other row. -/
example : small.cancel armed0 (0 : Fin 4) = some (empty 1) := rfl

/-- The generic model with capacity 1: a second key is refused as full. -/
example : (model (compare : Nat → Nat → Ordering) 1).arm armed0 1 (tick 5) =
    some (armed0, .full) := rfl

#print axioms generic_satisfiable
#print axioms row_satisfiable

end TimersSpec.Satisfiable
