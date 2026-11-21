module

public import AAuth.Model

@[expose] public section

namespace AAuth

/- States no RFC rule: work bound of the model. -/
/-- Interpreters can record a bound for each list traversal reached by a request.
    A thunk keeps bookkeeping out of the ordinary transition. -/
class Scan (m : Type → Type) where
  visits : (Unit → Nat) → m Unit
  fromExcept : {α : Type} → Except Error α → m α

instance : Scan (Except Error) where
  visits := fun _ => .ok ()
  fromExcept := id

/- States no RFC rule: work bound of the model. -/
/-- Charges survive a rejected request, including charges before a failing check. -/
structure Charged (α : Type) where
  result : Except Error α
  visits : Nat

/- States no RFC rule: work bound of the model. -/
protected def Charged.pure (value : α) : Charged α := ⟨.ok value, 0⟩

/- States no RFC rule: work bound of the model. -/
protected def Charged.bind (first : Charged α) (thenDo : α → Charged β) : Charged β :=
  match first.result with
  | .error err => ⟨.error err, first.visits⟩
  | .ok value =>
    let next := thenDo value
    ⟨next.result, first.visits + next.visits⟩

instance : Monad Charged where
  pure := Charged.pure
  bind := Charged.bind

instance : MonadExceptOf Error Charged where
  throw err := ⟨.error err, 0⟩
  tryCatch first handle :=
    match first.result with
    | .ok _ => first
    | .error err =>
      let next := handle err
      ⟨next.result, first.visits + next.visits⟩

instance : Scan Charged where
  visits cost := ⟨.ok (), cost ()⟩
  fromExcept value := ⟨value, 0⟩

export Scan (fromExcept)

@[simp] theorem unmetered_visits (work : Unit → Nat) :
    (Scan.visits work : Except Error Unit) = .ok () := rfl

@[simp] theorem unmetered_visit_then (work : Unit → Nat) (next : Unit → Except Error α) :
    (Scan.visits work >>= next) = next () := rfl

@[simp] theorem unmetered_except (value : Except Error α) :
    (Scan.fromExcept value : Except Error α) = value := rfl

/- States no RFC rule: work bound of the model. -/
def httpListWorkBound (cap : Nat) : Nat :=
  2 * (cap + 1) + (cap + 6) * (cap + 1) + cap

/- States no RFC rule: work bound of the model. -/
def httpRequestVisitBound (cap : Nat) : Nat := httpListWorkBound cap + (cap + 4)

/- States no RFC rule: work bound of the model. -/
def narrowingVisitBound (cap : Nat) : Nat := cap * (cap + 1)

@[simp] theorem Charged.result_bind (first : Charged α) (next : α → Charged β) :
    (first >>= next).result = first.result.bind fun value => (next value).result := by
  cases first
  rename_i result _
  cases result <;> rfl

@[simp] theorem Charged.result_visit (work : Unit → Nat) :
    (Scan.visits work : Charged Unit).result = .ok () := rfl

@[simp] theorem Charged.result_except (value : Except Error α) :
    (Scan.fromExcept value : Charged α).result = value := rfl

@[simp] theorem Charged.result_pure (value : α) : (pure value : Charged α).result = .ok value := rfl

@[simp] theorem Charged.result_throw (reason : Error) :
    (throw reason : Charged α).result = .error reason := rfl

@[simp] theorem Charged.result_map (first : Charged α) (mapValue : α → β) :
    (mapValue <$> first).result = first.result.map mapValue := by
  cases first
  rename_i result _
  cases result <;> rfl

@[simp] theorem Charged.result_ite (condition : Prop) [Decidable condition] (yes no : Charged α) :
    (if condition then yes else no).result = if condition then yes.result else no.result := by
  split <;> rfl

@[simp] theorem Charged.visits_pure (value : α) : (pure value : Charged α).visits = 0 := rfl

@[simp] theorem Charged.visits_throw (reason : Error) : (throw reason : Charged α).visits = 0 := rfl

@[simp] theorem Charged.visits_except (value : Except Error α) :
    (Scan.fromExcept value : Charged α).visits = 0 := rfl

@[simp] theorem Charged.visits_charge (work : Unit → Nat) :
    (Scan.visits work : Charged Unit).visits = work () := rfl

@[simp] theorem Charged.visits_map (first : Charged α) (mapValue : α → β) :
    (mapValue <$> first).visits = first.visits := by
  cases first
  rename_i result _
  cases result <;> simp [Functor.map, Charged.bind, Charged.pure]

@[simp] theorem Charged.visits_ite (condition : Prop) [Decidable condition] (yes no : Charged α) :
    (if condition then yes else no).visits = if condition then yes.visits else no.visits := by
  split <;> rfl

theorem Charged.visits_bind (first : Charged α) (next : α → Charged β) :
    (first >>= next).visits = first.visits + (match first.result with
      | .error _ => 0
      | .ok value => (next value).visits) := by
  cases first
  rename_i result _
  cases result <;> rfl

end AAuth
