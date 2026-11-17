import Http2EngineSpec.Records

namespace Http2Spec.Records.Work

/-- A short-circuit predicate walk counts the inspected row and its test.
    The weight is the charge of one finite-map lookup plus its predicate.
    No uninspected suffix is evaluated after the first failing test. -/
def scan (test : Nat → Bool) (weight : Nat) : List Nat → Bool × Nat
  | [] => (true, 1)
  | id :: ids =>
    if test id then
      let rest := scan test weight ids
      (rest.1, weight + rest.2)
    else (false, weight)

theorem scan_result (test : Nat → Bool) (weight : Nat) (ids : List Nat) :
    (scan test weight ids).1 = ids.all test := by
  induction ids with
  | nil => rfl
  | cons id ids ih =>
    cases found : test id with
    | false => simp only [scan, List.all_cons, found, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    | true => simp only [scan, List.all_cons, found, ↓reduceIte, Bool.true_and, ih]

theorem scan_work (test : Nat → Bool) (weight : Nat) (ids : List Nat) :
    (scan test weight ids).2 ≤ weight * ids.length + 1 := by
  induction ids with
  | nil => simp [scan]
  | cons id ids ih =>
    simp only [scan]
    split <;> simp only [List.length_cons, Nat.mul_succ] <;> omega

/-- Finite checks charge one key-generation walk and a complete possible
    table probe for each predicate call. This overcharges balanced-tree
    lookup by a full row scan; it never uses the historical identifier value.
    Scalar comparisons are unit operations in this specification model. -/
def finite (rows : Std.ExtTreeMap Nat V) [Inhabited V] (test : Nat → V → Bool) : Bool × Nat :=
  let checked := scan (fun id => test id (rows.getD id default)) (rows.size + 2) rows.keys
  (checked.1, rows.size + checked.2)

theorem finite_result (rows : Std.ExtTreeMap Nat V) [Inhabited V] (test : Nat → V → Bool) :
    (finite rows test).1 = (Records.finite rows).every test := by
  simp only [finite, scan_result, every]

theorem finite_work (rows : Std.ExtTreeMap Nat V) [Inhabited V] (test : Nat → V → Bool) :
    (finite rows test).2 ≤ rows.size + (rows.size + 2) * rows.size + 1 := by
  have walked := scan_work (fun id => test id (rows.getD id default)) (rows.size + 2) rows.keys
  rw [rows.length_keys] at walked
  simpa only [finite, Nat.add_assoc] using Nat.add_le_add_left walked rows.size

#print axioms scan_result
#print axioms scan_work
#print axioms finite_result
#print axioms finite_work

end Http2Spec.Records.Work
