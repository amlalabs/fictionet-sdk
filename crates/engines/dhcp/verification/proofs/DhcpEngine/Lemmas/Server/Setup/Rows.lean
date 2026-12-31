import DhcpEngine.Effect.Server.Setup.Keep

/-! # Reading the lists of the settings through the rows kept of them

A search, a test or a count of the rows answers as it does of the settings' own lists, when
each row passes as its setting does. -/

set_option autoImplicit false

namespace DhcpServerSetup

variable {T K X : Type} {R : T → K → Prop} {list : List T} {rows : List K}

theorem rows_find (kept : List.Forall₂ R list rows) {p : T → Bool} {q : K → Bool}
    (same : ∀ t r, R t r → p t = q r) : Option.Rel R (list.find? p) (rows.find? q) := by
  induction kept with
  | nil => exact .none
  | @cons t r _ _ row _ ih =>
    rw [List.find?_cons, List.find?_cons, ← same t r row]
    cases p t
    · exact ih
    · exact .some row

theorem rel_map {a : Option T} {b : Option K} (rel : Option.Rel R a b) {f : T → X} {g : K → X}
    (same : ∀ t r, R t r → f t = g r) : a.map f = b.map g := by
  cases rel with
  | none => rfl
  | some row => exact congrArg some (same _ _ row)

theorem rows_at (kept : List.Forall₂ R list rows) (i : Nat) : Option.Rel R list[i]? rows[i]? := by
  induction kept generalizing i with
  | nil => exact .none
  | cons row _ ih =>
    cases i with
    | zero => exact .some row
    | succ i => simpa using ih i

theorem rows_any (kept : List.Forall₂ R list rows) {p : T → Bool} {q : K → Bool}
    (same : ∀ t r, R t r → p t = q r) : list.any p = rows.any q := by
  induction kept with
  | nil => rfl
  | cons row _ ih => rw [List.any_cons, List.any_cons, same _ _ row, ih]

theorem rows_exists (kept : List.Forall₂ R list rows) {p : T → Prop} {q : K → Prop}
    (same : ∀ t r, R t r → (p t ↔ q r)) : (∃ t ∈ list, p t) ↔ ∃ r ∈ rows, q r := by
  induction kept with
  | nil => simp
  | cons row _ ih => simp only [List.exists_mem_cons_iff, same _ _ row, ih]

end DhcpServerSetup
