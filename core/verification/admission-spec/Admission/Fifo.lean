module

public import Admission.Charge

@[expose] public section

/-!
# Weighted FIFO trimming

A queue whose items are charged by a weight, trimmed to a budget by removing
its oldest items first. HPACK and QPACK dynamic tables evict this way (RFC
7541 sections 4.3 and 4.4; RFC 9204 section 3.2.2): the items are table
entries and the weight is an entry's size.

`keepNewest` reads the queue newest first and keeps the longest prefix whose
charge fits. `trimOldest` reads it oldest first and drops items from the
front until the rest fits; it is `keepNewest` on the reversed queue. These
facts are about the queue alone: what an oversized insertion does, and
which items may be evicted at all, stay with each protocol.
-/

namespace Admission

section

variable {α : Type} (w : α → Nat)

/-- Newest first: the longest prefix of the queue whose charge is within
`budget`. The items after it are the oldest ones, which leave first. -/
def keepNewest : Nat → List α → List α
  | _, [] => []
  | budget, x :: xs => if w x ≤ budget then x :: keepNewest (budget - w x) xs else []

/-- Oldest first: drop items from the front until the charge is within
`budget`. -/
def trimOldest (budget : Nat) (xs : List α) : List α :=
  (keepNewest w budget xs.reverse).reverse

@[simp] theorem keepNewest_nil (budget : Nat) : keepNewest w budget [] = [] := rfl

theorem keepNewest_cons (budget : Nat) (x : α) (xs : List α) :
    keepNewest w budget (x :: xs) =
      if w x ≤ budget then x :: keepNewest w (budget - w x) xs else [] := rfl

/-- What is kept is a prefix: the order is preserved and only the oldest
items leave. -/
theorem keepNewest_prefix (budget : Nat) (xs : List α) : keepNewest w budget xs <+: xs := by
  induction xs generalizing budget with
  | nil => exact List.prefix_refl _
  | cons x rest ih =>
    rw [keepNewest_cons]
    split
    · exact List.cons_prefix_cons.mpr ⟨rfl, ih _⟩
    · exact List.nil_prefix

/-- What is kept fits the budget. -/
theorem charge_keepNewest_le (budget : Nat) (xs : List α) :
    charge w (keepNewest w budget xs) ≤ budget := by
  induction xs generalizing budget with
  | nil => simp
  | cons x rest ih =>
    rw [keepNewest_cons]
    split
    · have := ih (budget - w x)
      simp only [charge_cons]
      omega
    · simp

/-- A queue that already fits keeps every item. -/
theorem keepNewest_of_charge_le {budget : Nat} {xs : List α} (fits : charge w xs ≤ budget) :
    keepNewest w budget xs = xs := by
  induction xs generalizing budget with
  | nil => rfl
  | cons x rest ih =>
    simp only [charge_cons] at fits
    have head : w x ≤ budget := by omega
    rw [keepNewest_cons, ih (budget := budget - w x) (by omega)]
    simp only [head, ↓reduceIte]

/-- Nothing more could be kept: the first item left out would overflow the
budget. -/
theorem keepNewest_maximal {budget : Nat} {xs rest : List α} {x : α}
    (split : xs = keepNewest w budget xs ++ x :: rest) :
    budget < charge w (keepNewest w budget xs) + w x := by
  induction xs generalizing budget with
  | nil => simp at split
  | cons y ys ih =>
    rw [keepNewest_cons] at split ⊢
    by_cases fits : w y ≤ budget
    · simp only [fits, ↓reduceIte, List.cons_append, List.cons.injEq] at split ⊢
      have := ih split.2
      simp only [charge_cons]
      omega
    · simp only [fits, ↓reduceIte, List.nil_append, List.cons.injEq] at split ⊢
      obtain ⟨same, -⟩ := split
      subst same
      simp only [charge_nil]
      omega

/-- While the queue is over budget, removing its oldest item does not change
what is kept. -/
theorem keepNewest_dropLast {budget : Nat} {xs : List α} (over : budget < charge w xs) :
    keepNewest w budget xs.dropLast = keepNewest w budget xs := by
  induction xs generalizing budget with
  | nil => simp at over
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [charge_cons, charge_nil] at over
      simp [keepNewest_cons, show ¬ w x ≤ budget by omega]
    | cons y ys =>
      rw [List.dropLast_cons_cons, keepNewest_cons, keepNewest_cons]
      split
      · rename_i fits
        rw [ih (by simp only [charge_cons] at over ⊢; omega)]
      · rfl

/-- Items whose weight is read through a map are kept as their originals
would be under the composed weight. -/
theorem keepNewest_map {β : Type} (f : β → α) (budget : Nat) (xs : List β) :
    keepNewest w budget (xs.map f) = (keepNewest (fun x => w (f x)) budget xs).map f := by
  induction xs generalizing budget with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, keepNewest_cons]
    split <;> simp [ih]

/-- Weights that agree on the items keep the same items. -/
theorem keepNewest_congr {v : α → Nat} {budget : Nat} {xs : List α}
    (same : ∀ x ∈ xs, v x = w x) : keepNewest v budget xs = keepNewest w budget xs := by
  induction xs generalizing budget with
  | nil => rfl
  | cons x rest ih =>
    rw [keepNewest_cons, keepNewest_cons, same x (List.mem_cons_self ..),
      ih (fun y member => same y (List.mem_cons_of_mem x member))]

/-- What is kept is a suffix: the order is preserved and only the oldest
items, at the front, leave. -/
theorem trimOldest_suffix (budget : Nat) (xs : List α) : trimOldest w budget xs <:+ xs := by
  have kept := (keepNewest_prefix w budget xs.reverse).reverse
  rwa [List.reverse_reverse] at kept

/-- What is kept fits the budget. -/
theorem charge_trimOldest_le (budget : Nat) (xs : List α) :
    charge w (trimOldest w budget xs) ≤ budget := by
  have := charge_keepNewest_le w budget xs.reverse
  simpa only [trimOldest, charge, List.map_reverse, List.sum_reverse] using this

theorem charge_reverse (xs : List α) : charge w xs.reverse = charge w xs := by
  simp only [charge, List.map_reverse, List.sum_reverse]

/-- A queue that already fits keeps every item. -/
theorem trimOldest_of_charge_le {budget : Nat} {xs : List α} (fits : charge w xs ≤ budget) :
    trimOldest w budget xs = xs := by
  rw [trimOldest, keepNewest_of_charge_le w (by rwa [charge_reverse]), List.reverse_reverse]

@[simp] theorem trimOldest_nil (budget : Nat) : trimOldest w budget [] = [] := rfl

/-- Trimming from the front, one item at a time: a queue that fits is kept,
otherwise its oldest item leaves first. -/
theorem trimOldest_cons (budget : Nat) (x : α) (xs : List α) :
    trimOldest w budget (x :: xs) =
      if charge w (x :: xs) ≤ budget then x :: xs else trimOldest w budget xs := by
  split
  · exact trimOldest_of_charge_le w ‹_›
  · rename_i over
    have over : budget < charge w (xs.reverse ++ [x]) := by
      rw [← List.reverse_cons, charge_reverse]
      omega
    simp only [trimOldest, List.reverse_cons]
    rw [← keepNewest_dropLast w over, List.dropLast_concat]

/-- Adding a newest item that fits the budget evicts exactly what trimming
the older items to the remaining budget evicts. -/
theorem trimOldest_append_of_le {budget : Nat} (xs : List α) {x : α} (fits : w x ≤ budget) :
    trimOldest w budget (xs ++ [x]) = trimOldest w (budget - w x) xs ++ [x] := by
  simp only [trimOldest, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, keepNewest_cons, fits, ↓reduceIte]

/-- Items whose weight is read through a map are kept as their originals
would be under the composed weight. -/
theorem trimOldest_map {β : Type} (f : β → α) (budget : Nat) (xs : List β) :
    trimOldest w budget (xs.map f) = (trimOldest (fun x => w (f x)) budget xs).map f := by
  simp only [trimOldest, ← List.map_reverse, keepNewest_map]

/-- Weights that agree on the items keep the same items. -/
theorem trimOldest_congr {v : α → Nat} {budget : Nat} {xs : List α}
    (same : ∀ x ∈ xs, v x = w x) : trimOldest v budget xs = trimOldest w budget xs := by
  simp only [trimOldest]
  rw [keepNewest_congr w (fun x member => same x (List.mem_reverse.mp member))]

/-- The kept items are the queue without its first, oldest, items. -/
theorem trimOldest_eq_drop (budget : Nat) (xs : List α) :
    trimOldest w budget xs = xs.drop (xs.length - (trimOldest w budget xs).length) :=
  List.suffix_iff_eq_drop.mp (trimOldest_suffix w budget xs)

/-- A charge of at least `k` per item bounds the item count by the charge
over `k`. With HPACK's and QPACK's 32-octet entry overhead, a table's size
bounds its entry count. -/
theorem mul_length_le_charge (k : Nat) {xs : List α} (each : ∀ x ∈ xs, k ≤ w x) :
    k * xs.length ≤ charge w xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have head := each x (List.mem_cons_self ..)
    have tail := ih (fun y member => each y (List.mem_cons_of_mem x member))
    simp only [charge_cons, List.length_cons, Nat.mul_succ]
    omega

end

end Admission
