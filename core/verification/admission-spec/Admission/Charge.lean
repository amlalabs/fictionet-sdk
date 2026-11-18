module

@[expose] public section

/-!
# Charged ownership

What a list of retained items owns, each item charged by a weight. Engines
choose the weight: a descriptor slot plus its octets, a reserved number of
future outputs, or only the items a filter selects. The weight is the
protocol's; these facts are about the list operations alone.

A charge is a bound on what the list owns only when the weight covers every
item. With a weight of at least one per item it also bounds the item count,
so a queue of empty frames still consumes the budget.
-/

namespace Admission

/-- What the items of `xs` own together, each charged by `w`. -/
def charge {α : Type} (w : α → Nat) (xs : List α) : Nat := (xs.map w).sum

section

variable {α : Type} (w : α → Nat)

@[simp] theorem charge_nil : charge w [] = 0 := rfl

@[simp] theorem charge_cons (x : α) (xs : List α) :
    charge w (x :: xs) = w x + charge w xs := by
  simp [charge]

theorem charge_singleton (x : α) : charge w [x] = w x := by simp

/-- The charge of an append: appending items adds exactly their charge. -/
theorem charge_append (xs ys : List α) :
    charge w (xs ++ ys) = charge w xs + charge w ys := by
  simp [charge, List.sum_append]

/-- The charge of the items a filter keeps from an append. -/
theorem charge_filter_append (p : α → Bool) (xs ys : List α) :
    charge w ((xs ++ ys).filter p) = charge w (xs.filter p) + charge w (ys.filter p) := by
  rw [List.filter_append, charge_append]

/-- Keeping a sublist never increases the charge. Draining a prefix,
filtering and erasing are all sublists. -/
theorem charge_sublist_le {xs ys : List α} (h : xs.Sublist ys) : charge w xs ≤ charge w ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons y _ ih => simp only [charge_cons]; omega
  | cons_cons y _ ih => simp only [charge_cons]; omega

/-- Draining a prefix of a queue never increases its charge. -/
theorem charge_drop_le (n : Nat) (xs : List α) : charge w (xs.drop n) ≤ charge w xs :=
  charge_sublist_le w (List.drop_sublist n xs)

theorem charge_tail_le (xs : List α) : charge w xs.tail ≤ charge w xs :=
  charge_sublist_le w (List.tail_sublist xs)

/-- Filtering never increases the charge. -/
theorem charge_filter_le (p : α → Bool) (xs : List α) : charge w (xs.filter p) ≤ charge w xs :=
  charge_sublist_le w (List.filter_sublist)

/-- A drained prefix and the remaining queue split the charge. -/
theorem charge_take_add_drop (n : Nat) (xs : List α) :
    charge w (xs.take n) + charge w (xs.drop n) = charge w xs := by
  rw [← charge_append, List.take_append_drop]

/-- One retained item's charge is part of the list's charge. -/
theorem le_charge_of_mem {xs : List α} {x : α} (member : x ∈ xs) : w x ≤ charge w xs := by
  induction xs with
  | nil => cases member
  | cons y rest ih =>
    simp only [charge_cons]
    rcases List.mem_cons.mp member with same | later
    · subst same; omega
    · have := ih later; omega

/-- A charge of at least one per item bounds the item count. -/
theorem length_le_charge {xs : List α} (each : ∀ x ∈ xs, 1 ≤ w x) : xs.length ≤ charge w xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    have head := each x (List.mem_cons_self ..)
    have tail := ih (fun y member => each y (List.mem_cons_of_mem x member))
    simp only [charge_cons, List.length_cons]
    omega

/-- A heavier weight charges at least as much. -/
theorem charge_le_charge {v : α → Nat} {xs : List α} (le : ∀ x ∈ xs, v x ≤ w x) :
    charge v xs ≤ charge w xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    have head := le x (List.mem_cons_self ..)
    have tail := ih (fun y member => le y (List.mem_cons_of_mem x member))
    simp only [charge_cons]
    omega

/-- Weights that agree on the items charge the same. -/
theorem charge_congr {v : α → Nat} {xs : List α} (same : ∀ x ∈ xs, v x = w x) :
    charge v xs = charge w xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [charge_cons, same x (List.mem_cons_self ..),
      ih (fun y member => same y (List.mem_cons_of_mem x member))]

/-- Charging mapped items is charging the originals by the composed weight. -/
theorem charge_map {β : Type} (f : β → α) (xs : List β) :
    charge w (xs.map f) = charge (fun x => w (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, charge_cons, ih]

/-- A filter and its complement split the charge. -/
theorem charge_filter_add_filter_not (p : α → Bool) (xs : List α) :
    charge w (xs.filter p) + charge w (xs.filter fun x => !p x) = charge w xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : p x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, charge_cons] <;> omega

end

/-! ## Reserving before a step commits

A step takes the first `taken` items of a retained queue and appends
`added`. Reserving computes the successor's charge from the retained queue
and the additions before the step commits, so readiness is decided by the
actual successor alone. An item moved from a deferred account to the queue
is in `added` once and released from its account once: it is not charged
twice. -/

section

variable {α : Type} (w : α → Nat)

/-- The charge a queue will own after taking `taken` items and appending
`added`. -/
def reserved (retained : List α) (taken : Nat) (added : List α) : Nat :=
  charge w (retained.drop taken) + charge w added

/-- Reservation equals successor ownership. -/
theorem reserved_eq {retained after : List α} {taken : Nat} {added : List α}
    (realizes : after = retained.drop taken ++ added) :
    charge w after = reserved w retained taken added := by
  rw [realizes, charge_append, reserved]

/-- A reservation fits exactly when the successor fits. -/
theorem reserved_le_iff {retained after : List α} {taken : Nat} {added : List α} {budget : Nat}
    (realizes : after = retained.drop taken ++ added) :
    reserved w retained taken added ≤ budget ↔ charge w after ≤ budget := by
  rw [reserved_eq w realizes]

end

end Admission
