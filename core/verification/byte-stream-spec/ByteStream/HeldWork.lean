module

public import ByteStream.Held

@[expose] public section

set_option autoImplicit false

/-!
# Work of the held-entry operations

Each operation here returns the result of the `Held` operation it counts
together with the work spent on it: one unit per list cell visited, one for
the final empty-list inspection, and one per cell copied by an append. A key
comparison is one unit; the key type's own comparison cost is its own.

`has` and `lookup` stop at the first entry with the key, `retain` scans for
the key and copies the list when it appends, and `remove` visits every
entry. The `_result` theorems prove each counted operation computes exactly
the operation it counts, so a protocol that charges these counts charges the
operation it actually runs. The `_work` theorems bound each count by the
length of the held list: storing or finding one byte costs at most linear
work in what is held, never more. The held list itself is bounded by each
protocol's own admission rule (its receive window or buffer).
-/

namespace ByteStream.Held.Work

variable {β κ : Type} [BEq κ]

/-- `Held.Has` with its work: it stops at the first entry with key `k`. -/
def has (key : β → κ) (k : κ) : List β → Bool × Nat
  | [] => (false, 1)
  | e :: rest =>
    if key e == k then (true, 1)
    else
      let r := has key k rest
      (r.1, r.2 + 1)

theorem has_result (key : β → κ) (k : κ) (held : List β) :
    (has key k held).1 = Has key held k := by
  induction held with
  | nil => rfl
  | cons e rest ih =>
    unfold has Has
    cases same : key e == k
    · simp only [Bool.false_eq_true, ite_false, List.any_cons, same, Bool.false_or]
      exact ih
    · simp [same]

theorem has_work (key : β → κ) (k : κ) (held : List β) :
    (has key k held).2 ≤ held.length + 1 := by
  induction held with
  | nil => simp [has]
  | cons e rest ih =>
    unfold has
    split
    · simp
    · simp only [List.length_cons]
      omega

/-- `Held.lookup` with its work: it stops at the first entry with key `k`. -/
def lookup (key : β → κ) (k : κ) : List β → Option β × Nat
  | [] => (none, 1)
  | e :: rest =>
    if key e == k then (some e, 1)
    else
      let r := lookup key k rest
      (r.1, r.2 + 1)

theorem lookup_result (key : β → κ) (k : κ) (held : List β) :
    (lookup key k held).1 = Held.lookup key held k := by
  induction held with
  | nil => rfl
  | cons e rest ih =>
    unfold lookup Held.lookup
    cases same : key e == k
    · simp only [Bool.false_eq_true, ite_false, List.find?_cons, same]
      exact ih
    · simp [same]

theorem lookup_work (key : β → κ) (k : κ) (held : List β) :
    (lookup key k held).2 ≤ held.length + 1 := by
  induction held with
  | nil => simp [lookup]
  | cons e rest ih =>
    unfold lookup
    split
    · simp
    · simp only [List.length_cons]
      omega

/-- Remove every entry with key `k`, with its work: every entry is visited. -/
def remove (key : β → κ) (k : κ) : List β → List β × Nat
  | [] => ([], 1)
  | e :: rest =>
    let r := remove key k rest
    (if key e != k then e :: r.1 else r.1, r.2 + 1)

theorem remove_result (key : β → κ) (k : κ) (held : List β) :
    (remove key k held).1 = held.filter (fun e => key e != k) := by
  induction held with
  | nil => rfl
  | cons e rest ih =>
    unfold remove
    simp only [List.filter_cons, ih]

theorem remove_work (key : β → κ) (k : κ) (held : List β) :
    (remove key k held).2 = held.length + 1 := by
  induction held with
  | nil => rfl
  | cons e rest ih =>
    unfold remove
    simp only [List.length_cons, ih]

/-- `Held.retain` with its work: the scan for `x`'s key, then, if the key is
not held, a copy of the held list to append `x`. -/
def retain (key : β → κ) (held : List β) (x : β) : List β × Nat :=
  let found := has key (key x) held
  if found.1 then (held, found.2) else (held ++ [x], found.2 + held.length + 1)

theorem retain_result (key : β → κ) (held : List β) (x : β) :
    (retain key held x).1 = Held.retain key held x := by
  unfold retain Held.retain
  dsimp only
  rw [has_result]
  split <;> rfl

theorem retain_work (key : β → κ) (held : List β) (x : β) :
    (retain key held x).2 ≤ 2 * held.length + 2 := by
  have scan := has_work key (key x) held
  unfold retain
  dsimp only
  split <;> dsimp only <;> omega

#print axioms has_result
#print axioms lookup_result
#print axioms remove_result
#print axioms retain_result
#print axioms retain_work

end ByteStream.Held.Work
