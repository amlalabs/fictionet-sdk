import SshWork.Receive

/-! # Check 5: user authentication (RFC 4252 sections 5-9)

The iterating parts are mirrored: removing completed methods from a plan
(`eraseW`, `remainingW`), the plan scans (`authCompleteW`, `methodNeededW`)
and the continuation list with its duplicate removal (`canContinueW`).

A transition that branches without iterating (`authResult`, `authenticate`)
is charged every counted walk any of its branches performs, on the same
arguments, plus a constant for its record updates and appends: an
over-approximation of the branch taken. Its result is the engine's own
function.

The bounds are in the configured plans of the requested user and service
(`planNames`, configuration), the completed methods (which the reachable
`AuthBudget` bounds by the same plans), the bytes of the request's own
fields, the configured public-key algorithm list and the requested account's
stored keys and password (account storage). -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace SshSpec.Counted

open Ssh SshSpec

theorem bytesEqW_beq (a b : Bytes) : (bytesEqW a b).1 = (a == b) := by
  rw [bytesEqW_value]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-! ## Plans -/

/-- Counted `List.erase` of a method name. -/
def eraseW (m : Bytes) : List Bytes → List Bytes × Nat
  | [] => ([], 1)
  | x :: xs =>
    if (bytesEqW x m).1 then (xs, (bytesEqW x m).2 + 1)
    else (x :: (eraseW m xs).1, (bytesEqW x m).2 + 1 + (eraseW m xs).2)

theorem eraseW_value (m : Bytes) (l : List Bytes) : (eraseW m l).1 = l.erase m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [eraseW, List.erase_cons, bytesEqW_beq]
    split <;> simp [ih]

theorem eraseW_work (m : Bytes) (l : List Bytes) : (eraseW m l).2 ≤ 2 * names l + 1 := by
  induction l with
  | nil => simp [eraseW]
  | cons x xs ih =>
    have := bytesEqW_le x m
    simp only [eraseW, names, List.map_cons, List.sum_cons] at ih ⊢
    split <;> omega

theorem names_erase_le (m : Bytes) (l : List Bytes) : names (l.erase m) ≤ names l := by
  induction l with
  | nil => simp [names]
  | cons x xs ih =>
    simp only [List.erase_cons]
    split <;> simp only [names, List.map_cons, List.sum_cons] at ih ⊢ <;> omega

/-- RFC 4252 section 5.1: completed methods removed from a plan, one erase
per completed method. -/
def remainingW (plan completed : List Bytes) : List Bytes × Nat :=
  completed.foldl (fun acc m => ((eraseW m acc.1).1, acc.2 + (eraseW m acc.1).2)) (plan, 1)

theorem remainingW_fold (completed : List Bytes) (acc : List Bytes × Nat) :
    (completed.foldl (fun acc m => ((eraseW m acc.1).1, acc.2 + (eraseW m acc.1).2)) acc).1 =
      completed.foldl (fun rest m => rest.erase m) acc.1 ∧
    names (completed.foldl (fun acc m => ((eraseW m acc.1).1, acc.2 + (eraseW m acc.1).2)) acc).1
      ≤ names acc.1 ∧
    (completed.foldl (fun acc m => ((eraseW m acc.1).1, acc.2 + (eraseW m acc.1).2)) acc).2 ≤
      acc.2 + completed.length * (2 * names acc.1 + 1) := by
  induction completed generalizing acc with
  | nil => simp
  | cons m ms ih =>
    obtain ⟨value, shrink, work⟩ := ih ((eraseW m acc.1).1, acc.2 + (eraseW m acc.1).2)
    simp only [List.foldl_cons, eraseW_value] at value shrink work ⊢
    have le := names_erase_le m acc.1
    have one := eraseW_work m acc.1
    refine ⟨value, shrink.trans le, ?_⟩
    have mono : ms.length * (2 * names (acc.1.erase m) + 1) ≤ ms.length * (2 * names acc.1 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem remainingW_value (plan completed : List Bytes) :
    (remainingW plan completed).1 = remaining plan completed :=
  (remainingW_fold completed (plan, 1)).1

theorem remainingW_names (plan completed : List Bytes) :
    names (remainingW plan completed).1 ≤ names plan :=
  (remainingW_fold completed (plan, 1)).2.1

theorem remainingW_work (plan completed : List Bytes) :
    (remainingW plan completed).2 ≤ completed.length * (2 * names plan + 1) + 1 := by
  have := (remainingW_fold completed (plan, 1)).2.2
  simp only at this
  unfold remainingW
  omega

/-- The configured plans' method names for one user and service: their
bytes plus one per method plus one per plan. -/
def planNames (c : Config) (user service : Bytes) : Nat :=
  ((c.plans user service).map (fun p => names p + 1)).sum

/-- One plan's remaining methods, then a test, per plan. -/
theorem plan_walk (plans : List (List Bytes)) (completed : List Bytes) (extra : List Bytes → Nat)
    (k : Nat) (each : ∀ p ∈ plans, extra p ≤ k * (names p + 1)) :
    walk (fun p => (remainingW p completed).2 + extra p) plans ≤
      (2 * completed.length + k + 1) * (plans.map (fun p => names p + 1)).sum + plans.length + 1 := by
  unfold walk
  have := sum_le_mul plans (fun p => (remainingW p completed).2 + extra p) (fun p => names p + 1)
    (2 * completed.length + k + 1) (fun p mem => by
      have r := remainingW_work p completed
      have e := each p mem
      have : completed.length * (2 * names p + 1) + 1 + k * (names p + 1) ≤
          (2 * completed.length + k + 1) * (names p + 1) := by grind
      omega)
  omega

theorem plans_length (c : Config) (user service : Bytes) :
    (c.plans user service).length ≤ planNames c user service := by
  unfold planNames
  generalize c.plans user service = plans
  induction plans with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- RFC 4252 sections 4, 5.2: some plan is complete. -/
def authCompleteW (c : Config) (a : Authentication) : Bool × Nat :=
  anyW (fun p => let r := remainingW p a.completed; (r.1.isEmpty, r.2 + 1)) (c.plans a.user a.service)

theorem authCompleteW_value (c : Config) (a : Authentication) :
    (authCompleteW c a).1 = authComplete c a := by
  simp only [authCompleteW, anyW_value, remainingW_value, authComplete]

theorem authCompleteW_work (c : Config) (a : Authentication) :
    (authCompleteW c a).2 ≤ (2 * a.completed.length + 3) * planNames c a.user a.service +
      planNames c a.user a.service + 1 := by
  have w : (authCompleteW c a).2 ≤
      walk (fun p => (remainingW p a.completed).2 + 1) (c.plans a.user a.service) :=
    anyW_work _ _
  have p := plan_walk (c.plans a.user a.service) a.completed (fun _ => 1) 1
    (fun p _ => by omega)
  have l := plans_length c a.user a.service
  unfold planNames at l ⊢
  have m : (2 * a.completed.length + 1 + 1) *
      ((c.plans a.user a.service).map (fun p => names p + 1)).sum ≤
      (2 * a.completed.length + 3) * ((c.plans a.user a.service).map (fun p => names p + 1)).sum :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- RFC 4252 section 5.1: some plan still requires the method. -/
def methodNeededW (c : Config) (a : Authentication) (method : Bytes) : Bool × Nat :=
  anyW (fun p => let r := remainingW p a.completed; let m := memW method r.1; (m.1, r.2 + m.2))
    (c.plans a.user a.service)

theorem methodNeededW_value (c : Config) (a : Authentication) (method : Bytes) :
    (methodNeededW c a method).1 = methodNeeded c a method := by
  simp only [methodNeededW, anyW_value, remainingW_value, memW_value, methodNeeded]

theorem methodNeededW_work (c : Config) (a : Authentication) (method : Bytes) :
    (methodNeededW c a method).2 ≤ (2 * a.completed.length + method.length + 4) *
      planNames c a.user a.service + planNames c a.user a.service + 1 := by
  have w : (methodNeededW c a method).2 ≤ walk (fun p => (remainingW p a.completed).2 +
      (memW method (remainingW p a.completed).1).2) (c.plans a.user a.service) :=
    anyW_work _ _
  have p := plan_walk (c.plans a.user a.service) a.completed
    (fun p => (memW method (remainingW p a.completed).1).2) (method.length + 3)
    (fun p _ => by
      have m := memW_work method (remainingW p a.completed).1
      have n := remainingW_names p a.completed
      have len := length_le_names (remainingW p a.completed).1
      have : (method.length + 2) * (remainingW p a.completed).1.length ≤
          (method.length + 2) * names p := Nat.mul_le_mul_left _ (by omega)
      have : (method.length + 2) * names p + 1 ≤ (method.length + 3) * (names p + 1) := by grind
      omega)
  have l := plans_length c a.user a.service
  unfold planNames at l ⊢
  have shape : 2 * a.completed.length + (method.length + 3) + 1 =
      2 * a.completed.length + method.length + 4 := by omega
  rw [shape] at p
  omega

/-! ## The continuation list (RFC 4252 section 5.1) -/

/-- Counted `List.eraseDupsBy.loop`: each name is compared with the names
kept so far. -/
def dedupW : List Bytes → List Bytes → List Bytes × Nat
  | [], kept => (kept.reverse, kept.length + 1)
  | a :: rest, kept =>
    let t := anyW (fun b => bytesEqW a b) kept
    if t.1 then ((dedupW rest kept).1, (dedupW rest kept).2 + t.2 + 1)
    else ((dedupW rest (a :: kept)).1, (dedupW rest (a :: kept)).2 + t.2 + 1)

theorem dedupW_value (l kept : List Bytes) :
    (dedupW l kept).1 = List.eraseDupsBy.loop (· == ·) l kept := by
  induction l generalizing kept with
  | nil => rfl
  | cons a rest ih =>
    simp only [dedupW, List.eraseDupsBy.loop, anyW_value, bytesEqW_beq]
    split <;> rename_i h <;> simp only [h] <;> simp [ih]

theorem dedupW_work (l kept : List Bytes) (N : Nat) (fits : kept.length + l.length ≤ N) :
    (dedupW l kept).2 ≤ 2 * N * names l + 2 * l.length + N + 1 := by
  induction l generalizing kept with
  | nil => simp only [dedupW, List.length_nil] at fits ⊢; omega
  | cons a rest ih =>
    simp only [List.length_cons] at fits
    have t := Nat.le_trans (anyW_work (fun b => bytesEqW a b) kept)
      (walk_le _ kept (a.length + 1) (fun b _ => bytesEqW_le a b))
    have kn : (a.length + 1 + 1) * kept.length ≤ (a.length + 2) * N :=
      Nat.mul_le_mul_left _ (by omega)
    have r1 := ih kept (by omega)
    have r2 := ih (a :: kept) (by simp only [List.length_cons]; omega)
    have : (a.length + 2) * N + 2 * N * names rest ≤ 2 * N * names (a :: rest) := by
      simp only [names, List.map_cons, List.sum_cons]; grind
    simp only [dedupW, List.length_cons]
    split <;> omega

/-- RFC 4252 section 5.1: the remaining methods of every plan, without
"none", without repeats. -/
def canContinueW (c : Config) (a : Authentication) : List Bytes × Nat :=
  let rests := (c.plans a.user a.service).map (fun p => remainingW p a.completed)
  let flat := (rests.map (·.1)).flatten
  let kept := filterW (fun m => let e := bytesEqW m («name» "none"); (!e.1, e.2)) flat
  let d := dedupW kept.1 []
  (d.1, (rests.map (·.2)).sum + rests.length + 1 + flat.length + 1 + kept.2 + d.2)

theorem canContinueW_value (c : Config) (a : Authentication) :
    (canContinueW c a).1 = canContinue c a := by
  simp only [canContinueW, dedupW_value, filterW_value, bytesEqW_beq, List.map_map,
    Function.comp_def, remainingW_value, canContinue, List.eraseDups, List.eraseDupsBy]
  rfl

theorem names_flatten (ls : List (List Bytes)) : names ls.flatten = (ls.map names).sum := by
  induction ls with
  | nil => simp [names]
  | cons l ls ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih, names, List.map_append,
      List.sum_append]

theorem canContinueW_work (c : Config) (a : Authentication) :
    (canContinueW c a).2 ≤ 2 * planNames c a.user a.service * planNames c a.user a.service +
      (2 * a.completed.length + 14) * planNames c a.user a.service + 6 := by
  let P := planNames c a.user a.service
  let plans := c.plans a.user a.service
  let rests := plans.map (fun p => remainingW p a.completed)
  let flat := (rests.map (·.1)).flatten
  -- the remaining lists are within the plans
  have flatNames : names flat ≤ P := by
    have : names flat = (plans.map (fun p => names (remainingW p a.completed).1)).sum := by
      simp only [flat, rests, names_flatten, List.map_map, Function.comp_def]
    rw [this]
    have := sum_le_mul plans (fun p => names (remainingW p a.completed).1) (fun p => names p + 1) 1
      (fun p _ => by have := remainingW_names p a.completed; omega)
    simp only [Nat.one_mul] at this
    exact this
  have flatLen : flat.length ≤ P := (length_le_names flat).trans flatNames
  have restsWork : (rests.map (·.2)).sum ≤ (2 * a.completed.length + 1) * P := by
    simp only [rests, List.map_map, Function.comp_def]
    exact sum_le_mul plans _ (fun p => names p + 1) _ (fun p _ => by
      have := remainingW_work p a.completed
      have : a.completed.length * (2 * names p + 1) + 1 ≤
        (2 * a.completed.length + 1) * (names p + 1) := by grind
      omega)
  have restsLen : rests.length ≤ P := by
    simp only [rests, List.length_map]; exact plans_length c a.user a.service
  let kept := filterW (fun m => let e := bytesEqW m («name» "none"); (!e.1, e.2)) flat
  have keptWork : kept.2 ≤ 6 * flat.length + 1 := by
    simp only [kept]
    rw [filterW_work]
    refine (walk_le _ flat 5 (fun m _ => ?_)).trans (by omega)
    have := bytesEqW_le_right m («name» "none")
    have len : («name» "none").length = 4 := by decide
    simp only; omega
  have keptNames : names kept.1 ≤ P := by
    simp only [kept, filterW_value]; exact (names_filter_le _ flat).trans flatNames
  have keptLen : kept.1.length ≤ P := (length_le_names kept.1).trans keptNames
  have d := dedupW_work kept.1 [] P (by simpa using keptLen)
  have dm : 2 * P * names kept.1 ≤ 2 * P * P := Nat.mul_le_mul_left _ keptNames
  show (rests.map (·.2)).sum + rests.length + 1 + flat.length + 1 + kept.2 + (dedupW kept.1 []).2 ≤
    2 * P * P + (2 * a.completed.length + 14) * P + 6
  have : (2 * a.completed.length + 1) * P + 13 * P ≤ (2 * a.completed.length + 14) * P := by grind
  omega

/-! ## Results and requests -/

/-- Every plan walk one authentication result can make: whether the method
is still needed (before recording it), then completion and the
continuation list (after). -/
def authResultW (c : Config) (s : State) (method : Bytes) (ok : Bool) : State × Nat :=
  let need := methodNeededW c s.auth method
  let s1 := if ok && methodNeeded c s.auth method then
    { s with auth := { s.auth with completed := s.auth.completed ++ [method] } } else s
  let comp := authCompleteW c s1.auth
  let cont := canContinueW c s1.auth
  (authResult c s method ok, need.2 + comp.2 + cont.2 + 6)

theorem authResultW_value (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    (authResultW c s method ok).1 = authResult c s method ok := rfl

/-- The plan work of one authentication step with `C` completed methods,
plans of size `P` and a method name of `M` bytes. -/
def planWork (C P M : Nat) : Nat := 2 * P * P + (6 * C + M + 30) * P + 20

theorem authResultW_work (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    (authResultW c s method ok).2 ≤
      planWork s.auth.completed.length (planNames c s.auth.user s.auth.service) method.length := by
  have need := methodNeededW_work c s.auth method
  let s1 := if ok && methodNeeded c s.auth method then
    { s with auth := { s.auth with completed := s.auth.completed ++ [method] } } else s
  have same : s1.auth.user = s.auth.user ∧ s1.auth.service = s.auth.service ∧
      s1.auth.completed.length ≤ s.auth.completed.length + 1 := by
    simp only [s1]; split <;> simp
  have comp := authCompleteW_work c s1.auth
  have cont := canContinueW_work c s1.auth
  rw [same.1, same.2.1] at comp cont
  have m1 : (2 * s1.auth.completed.length + 3) * planNames c s.auth.user s.auth.service ≤
      (2 * s.auth.completed.length + 5) * planNames c s.auth.user s.auth.service :=
    Nat.mul_le_mul_right _ (by omega)
  have m2 : (2 * s1.auth.completed.length + 14) * planNames c s.auth.user s.auth.service ≤
      (2 * s.auth.completed.length + 16) * planNames c s.auth.user s.auth.service :=
    Nat.mul_le_mul_right _ (by omega)
  show (methodNeededW c s.auth method).2 + (authCompleteW c s1.auth).2 +
    (canContinueW c s1.auth).2 + 6 ≤ _
  unfold planWork
  have : (2 * s.auth.completed.length + method.length + 4) * planNames c s.auth.user s.auth.service +
      (2 * s.auth.completed.length + 5) * planNames c s.auth.user s.auth.service +
      (2 * s.auth.completed.length + 16) * planNames c s.auth.user s.auth.service +
      2 * planNames c s.auth.user s.auth.service ≤
      (6 * s.auth.completed.length + method.length + 30) * planNames c s.auth.user s.auth.service := by
    grind
  omega

/-- Counted membership of a key in an account's authorized keys: both
fields compared per entry. -/
def keyMemW (alg key : Bytes) (keys : List (Bytes × Bytes)) : Bool × Nat :=
  anyW (fun e => let a := bytesEqW e.1 alg; let k := bytesEqW e.2 key; (a.1 && k.1, a.2 + k.2))
    keys

theorem keyMemW_work (alg key : Bytes) (keys : List (Bytes × Bytes)) :
    (keyMemW alg key keys).2 ≤ (alg.length + key.length + 3) * keys.length + 1 := by
  refine (anyW_work _ keys).trans ((walk_le _ keys (alg.length + key.length + 2) ?_).trans ?_)
  · intro e _
    have := bytesEqW_le_right e.1 alg
    have := bytesEqW_le_right e.2 key
    simp only; omega
  · have e : alg.length + key.length + 2 + 1 = alg.length + key.length + 3 := rfl
    rw [e]

/-- What an authentication request reads of the requested account: its
authorized keys and stored password. Account storage. -/
def accountWidth (a : Option Account) : Nat :=
  (a.map (fun a => a.publicKeys.length + (a.password.map List.length).getD 0)).getD 0

/-- The bytes of an authentication request's method-specific fields. -/
def methodBytes : AuthMethod → Nat
  | .methodNone => 0
  | .publickeyQuery alg key => alg.length + key.length
  | .publickeySigned alg key sig => alg.length + key.length + sig.length
  | .password pw => pw.length
  | .passwordChange old new => old.length + new.length
  | .hostbased alg key host user sig => alg.length + key.length + host.length + user.length + sig.length
  | .other n fields => n.length + fields.length

/-- The algorithm and key a public-key or host-based request names. -/
def methodKey : AuthMethod → Bytes × Bytes
  | .publickeyQuery alg key | .publickeySigned alg key _ => (alg, key)
  | .hostbased alg key .. => (alg, key)
  | _ => ([], [])

theorem methodKey_le (m : AuthMethod) :
    (methodKey m).1.length + (methodKey m).2.length ≤ methodBytes m := by
  cases m <;> simp [methodKey, methodBytes] <;> omega

theorem methodName_le (m : AuthMethod) : (methodName m).length ≤ methodBytes m + 9 := by
  have : (nm "none").length = 4 := rfl
  have : (nm "publickey").length = 9 := rfl
  have : (nm "password").length = 8 := rfl
  have : (nm "hostbased").length = 9 := rfl
  cases m <;> simp only [methodName, Ssh.methodName, methodBytes] <;> omega

/-- Every walk an authentication request can make: the user and service
comparisons; for the requested method the configured algorithm list, the
account's keys and stored password; and the plan walks of the result, on
the reset authentication state, for each method name a result can carry.
RFC 4252 section 8's protection check compares four negotiated names with
"none" (at most five bytes each). -/
def authenticateW (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) : State × Nat :=
  let eu := bytesEqW s.auth.user user
  let es := bytesEqW s.auth.service service
  let changed := s.auth.user != user || s.auth.service != service
  let a := if changed then { s.auth with user, service, completed := [], continuation := false }
           else { s.auth with continuation := false }
  let s1 := { s with auth := a }
  let account := s1.accounts (c.normalizeUser user)
  let algs := memW (methodKey m).1 c.authAlgorithms
  let keys := keyMemW (methodKey m).1 (methodKey m).2 ((account.map (·.publicKeys)).getD [])
  let stored := (account.bind (·.password)).map List.length |>.getD 0
  let comp := authCompleteW c s1.auth
  let names := [methodName m, «name» "none", «name» "publickey", «name» "password",
    «name» "hostbased"]
  let results := (names.map (fun n => (authResultW c s1 n false).2 + (authResultW c s1 n true).2)).sum
  (authenticate c s user service m,
    eu.2 + es.2 + algs.2 + keys.2 + stored + comp.2 + results + 40)

theorem authenticateW_value (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    (authenticateW c s user service m).1 = authenticate c s user service m := rfl

/-- The completed methods a request keeps: none when it names another user
or service, since RFC 4252 section 5 then resets them. -/
def completedFor (s : State) (user service : Bytes) : Nat :=
  if s.auth.user = user ∧ s.auth.service = service then s.auth.completed.length else 0

theorem planWork_mono {C C' P M M' : Nat} (hc : C ≤ C') (hm : M ≤ M') :
    planWork C P M ≤ planWork C' P M' := by
  unfold planWork
  have : (6 * C + M + 30) * P ≤ (6 * C' + M' + 30) * P := Nat.mul_le_mul_right _ (by omega)
  omega

/-- An authentication request costs, for the requested user and service:
the request's own bytes; the configured public-key algorithms times the
requested algorithm; the account's stored keys and password times the
request's key; and ten result evaluations over the configured plans, with
the completed methods the request keeps (`completedFor`; the reachable
`AuthBudget` bounds them by the same plans). -/
def authenticateBound (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) : Nat :=
  user.length + service.length + (methodBytes m + 2) * c.authAlgorithms.length +
    (methodBytes m + 4) * accountWidth (s.accounts (c.normalizeUser user)) +
    (2 * completedFor s user service + 4) * planNames c user service +
    10 * planWork (completedFor s user service) (planNames c user service) (methodBytes m + 9) + 46

theorem authenticateW_work (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    (authenticateW c s user service m).2 ≤ authenticateBound c s user service m := by
  let changed := s.auth.user != user || s.auth.service != service
  let a := if changed then { s.auth with user, service, completed := [], continuation := false }
           else { s.auth with continuation := false }
  let s1 : State := { s with auth := a }
  have who : s1.auth.user = user ∧ s1.auth.service = service ∧
      s1.auth.completed.length ≤ completedFor s user service := by
    simp only [s1, a]
    split
    · simp
    · rename_i same
      simp only [changed, Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at same
      simp [same.1, same.2, completedFor]
  have eu := bytesEqW_le_right s.auth.user user
  have es := bytesEqW_le_right s.auth.service service
  have key := methodKey_le m
  have algs := memW_work (methodKey m).1 c.authAlgorithms
  have algsMono : ((methodKey m).1.length + 2) * c.authAlgorithms.length ≤
      (methodBytes m + 2) * c.authAlgorithms.length := Nat.mul_le_mul_right _ (by omega)
  have keys := keyMemW_work (methodKey m).1 (methodKey m).2
    (((s.accounts (c.normalizeUser user)).map (·.publicKeys)).getD [])
  have width : (((s.accounts (c.normalizeUser user)).map (·.publicKeys)).getD []).length +
      (((s.accounts (c.normalizeUser user)).bind (·.password)).map List.length |>.getD 0) ≤
      accountWidth (s.accounts (c.normalizeUser user)) := by
    unfold accountWidth
    cases s.accounts (c.normalizeUser user) with
    | none => simp
    | some acc => cases acc.password <;> simp
  have stored : ∀ t u : Nat, t + u ≤ accountWidth (s.accounts (c.normalizeUser user)) →
      ((methodKey m).1.length + (methodKey m).2.length + 3) * t + u ≤
        (methodBytes m + 4) * accountWidth (s.accounts (c.normalizeUser user)) := by
    intro t u within
    have h1 : ((methodKey m).1.length + (methodKey m).2.length + 3) * t ≤ (methodBytes m + 3) * t :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (methodBytes m + 4) * (t + u) ≤
        (methodBytes m + 4) * accountWidth (s.accounts (c.normalizeUser user)) :=
      Nat.mul_le_mul_left _ within
    have h3 : (methodBytes m + 3) * t + u ≤ (methodBytes m + 4) * (t + u) := by grind
    omega
  have keysMono := stored _ _ width
  have comp := authCompleteW_work c s1.auth
  rw [who.1, who.2.1] at comp
  have compMono : (2 * s1.auth.completed.length + 3) * planNames c user service ≤
      (2 * completedFor s user service + 3) * planNames c user service :=
    Nat.mul_le_mul_right _ (by omega)
  let names := [methodName m, «name» "none", «name» "publickey", «name» "password",
    «name» "hostbased"]
  have short : ∀ n ∈ names, n.length ≤ methodBytes m + 9 := by
    intro n mem
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact methodName_le m
    all_goals
      have : («name» "hostbased").length = 9 := by decide
      have : («name» "publickey").length = 9 := by decide
      have : («name» "password").length = 8 := by decide
      have : («name» "none").length = 4 := by decide
      omega
  have each : ∀ n ∈ names, (authResultW c s1 n false).2 + (authResultW c s1 n true).2 ≤
      2 * planWork (completedFor s user service) (planNames c user service) (methodBytes m + 9) := by
    intro n mem
    have f := authResultW_work c s1 n false
    have t := authResultW_work c s1 n true
    rw [who.1, who.2.1] at f t
    have mono := planWork_mono (P := planNames c user service) who.2.2 (short n mem)
    omega
  have results := sum_le_mul names
    (fun n => (authResultW c s1 n false).2 + (authResultW c s1 n true).2) (fun _ => 1)
    (2 * planWork (completedFor s user service) (planNames c user service) (methodBytes m + 9))
    (fun n mem => by have := each n mem; simpa using this)
  have five : (names.map (fun _ => 1)).sum = 5 := rfl
  rw [five] at results
  show (bytesEqW s.auth.user user).2 + (bytesEqW s.auth.service service).2 +
    (memW (methodKey m).1 c.authAlgorithms).2 +
    (keyMemW (methodKey m).1 (methodKey m).2
      (((s.accounts (c.normalizeUser user)).map (·.publicKeys)).getD [])).2 +
    (((s.accounts (c.normalizeUser user)).bind (·.password)).map List.length |>.getD 0) +
    (authCompleteW c s1.auth).2 +
    (names.map (fun n => (authResultW c s1 n false).2 + (authResultW c s1 n true).2)).sum + 40 ≤ _
  have zc : (2 * completedFor s user service + 3) * planNames c user service +
      planNames c user service ≤ (2 * completedFor s user service + 4) * planNames c user service := by
    grind
  unfold authenticateBound
  omega

#print axioms remainingW_value
#print axioms canContinueW_value
#print axioms canContinueW_work
#print axioms authResultW_work
#print axioms authenticateW_work

end SshSpec.Counted
