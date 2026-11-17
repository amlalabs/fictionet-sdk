import SshEngineSpec

namespace SshSpec.Memory

/-- Successful authentication credit cannot exceed the configured
requirements. Each retained method spends at least one remaining slot.
Repeated methods in a plan continue to spend separate slots. -/
def AuthBudget (c : Config) (a : Authentication) : Prop :=
  a.completed.length +
    ((c.plans a.user a.service).map (fun p => remaining p a.completed)).flatten.length ≤
      (c.plans a.user a.service).flatten.length

theorem remaining_append (plan completed : List Bytes) (method : Bytes) :
    remaining plan (completed ++ [method]) = (remaining plan completed).erase method := by
  simp [remaining, List.foldl_append]

/-- Skipping an already exhausted method leaves every future
authentication decision and advertised continuation unchanged. -/
theorem remaining_unneeded (plan completed : List Bytes) (method : Bytes)
    (unused : method ∉ remaining plan completed) :
    remaining plan (completed ++ [method]) = remaining plan completed := by
  rw [remaining_append, List.erase_of_not_mem unused]

theorem erase_plans_le (plans : List (List Bytes)) (method : Bytes) :
    (plans.map (fun p => p.erase method)).flatten.length ≤ plans.flatten.length := by
  induction plans with
  | nil => simp
  | cons p ps ih =>
    have := List.length_erase_le (a := method) (l := p)
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    omega

theorem erase_plans_lt (plans : List (List Bytes)) (method : Bytes)
    (needed : plans.any (fun p => method ∈ p) = true) :
    (plans.map (fun p => p.erase method)).flatten.length < plans.flatten.length := by
  induction plans with
  | nil => simp at needed
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at needed
    have le := erase_plans_le ps method
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases needed with hp | hps
    · have := List.length_erase_add_one hp
      omega
    · have := ih hps
      have := List.length_erase_le (a := method) (l := p)
      omega

theorem authBudget_initial (c : Config) (a : Authentication) (empty : a.completed = []) :
    AuthBudget c a := by
  simp [AuthBudget, empty, remaining]

theorem authBudget_record {c : Config} {a : Authentication} (budget : AuthBudget c a)
    (method : Bytes) (needed : methodNeeded c a method = true) :
    AuthBudget c { a with completed := a.completed ++ [method] } := by
  have less := erase_plans_lt
    ((c.plans a.user a.service).map (fun p => remaining p a.completed)) method
    (by simpa [methodNeeded, List.any_map] using needed)
  simp only [List.map_map, Function.comp_def] at less
  simp only [AuthBudget, List.length_append, List.length_cons, List.length_nil,
    remaining_append] at budget ⊢
  omega

/-- Repeating a successful but exhausted method does not grow retained
authentication history. No retry cap or new rejection is introduced. -/
theorem authResult_budget {c : Config} {s : State} (budget : AuthBudget c s.auth)
    (method : Bytes) (ok : Bool) : AuthBudget c (authResult c s method ok).auth := by
  unfold authResult
  split
  · rename_i recorded
    have needed : methodNeeded c s.auth method = true := by
      simp only [Bool.and_eq_true] at recorded
      exact recorded.2
    have h := authBudget_record budget method needed
    dsimp only
    split <;> exact h
  · dsimp only
    split <;> exact budget

theorem authResult_completed_bound {c : Config} {s : State} (budget : AuthBudget c s.auth)
    (method : Bytes) (ok : Bool) :
    (authResult c s method ok).auth.completed.length ≤
      (c.plans s.auth.user s.auth.service).flatten.length := by
  have h := authResult_budget budget method ok
  have user : (authResult c s method ok).auth.user = s.auth.user := by
    unfold authResult
    split <;> dsimp only <;> split <;> rfl
  have service : (authResult c s method ok).auth.service = s.auth.service := by
    unfold authResult
    split <;> dsimp only <;> split <;> rfl
  unfold AuthBudget at h
  rw [user, service] at h
  omega

/-- Changing user or service resets the budget, as RFC 4252 section 5
requires. All authentication methods preserve it, including password
changes and successful partial authentication. -/
theorem authenticate_budget {c : Config} {s : State} (budget : AuthBudget c s.auth)
    (user service : Bytes) (method : AuthMethod) :
    AuthBudget c (authenticate c s user service method).auth := by
  unfold authenticate
  repeat' (split <;> try dsimp only)
  all_goals try apply authResult_budget
  all_goals first
    | exact budget
    | exact authBudget_initial _ _ rfl

#print axioms remaining_unneeded
#print axioms authResult_budget
#print axioms authResult_completed_bound
#print axioms authenticate_budget

end SshSpec.Memory
