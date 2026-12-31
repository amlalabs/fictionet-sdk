import Library
import DhcpEngine.Lemmas.Server.Lib

/-! # A step of the builder that answers

`Answers m`: `m` returns, and it does not blame the allocator. The steps of the builder are put
together by `Answers.try` (the `?` of the Rust), `loop_returns` and `Scans.answers`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- `m` returns, with an answer other than `BuildError::Allocation`. -/
def Answers {T : Type} (m : Result (core.result.Result T server.builder.BuildError)) : Prop :=
  ∃ r, m = ok r ∧ r ≠ .Err .Allocation

theorem Answers.ok_ {T : Type} (x : T) :
    Answers (ok (core.result.Result.Ok x) : Result (core.result.Result T _)) :=
  ⟨_, rfl, by simp⟩

theorem Answers.err {T : Type} {e : server.builder.BuildError} (other : e ≠ .Allocation) :
    Answers (ok (core.result.Result.Err e) : Result (core.result.Result T _)) :=
  ⟨_, rfl, by simpa using other⟩

/-- `m?`, and then `next`. -/
theorem Answers.step {T R : Type} {good : R → Prop}
    {m : Result (core.result.Result T server.builder.BuildError)}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never server.builder.BuildError) T
      →
      Result R}
    (first : Answers m) (more : ∀ x, m = ok (.Ok x) → ∃ r, next (.Continue x) = ok r ∧ good r)
    (stop : ∀ e, e ≠ .Allocation → ∃ r, next (.Break (.Err e)) = ok r ∧ good r) :
    ∃ r, (do
      let r ← m
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      next flow) = ok r ∧ good r := by
  obtain ⟨r, run, other⟩ := first
  cases r with
  | Ok x =>
    simp only [run, bind_ok, Library.result_branch_ok]
    exact more x run
  | Err e =>
    rw [run, bind_ok, Library.result_branch_err, bind_ok]
    exact stop e (by simpa using other)

/-- `m?` in a function whose errors are those of `m`. -/
theorem Answers.try {T U : Type} {m : Result (core.result.Result T server.builder.BuildError)}
    {next : core.ops.control_flow.ControlFlow (core.result.Result Never server.builder.BuildError) T
      →
      Result (core.result.Result U server.builder.BuildError)}
    (first : Answers m) (more : ∀ x, m = ok (.Ok x) → Answers (next (.Continue x)))
    (stop : ∀ e, next (.Break (.Err e)) = ok (.Err e) := by
      intro e; simp [Library.result_residual_same]) :
    Answers (do
      let r ← m
      let flow ← core.result.Result.Insts.CoreOpsTry.branch r
      next flow) :=
  first.step more fun e other => ⟨_, stop e, by simpa using other⟩

/-- A loop returns when each round does, and hands on a state that `I` holds of. -/
theorem loop_returns {S R : Type} {n : Nat} (most : n ≤ Usize.max) (I : Nat → S → Prop)
    {P : R → Prop} (L : Usize → S → Result R)
    (step : ∀ (i z : Usize) s, i.val < n → i + 1#usize = ok z → I i.val s →
      (∃ r, L i s = ok r ∧ P r) ∨ ∃ s', L i s = L z s' ∧ I (i.val + 1) s')
    (stop : ∀ (i : Usize) s, i.val = n → I n s → ∃ r, L i s = ok r ∧ P r)
    {i : Usize} {s : S} (inside : i.val ≤ n) (start : I i.val s) : ∃ r, L i s = ok r ∧ P r := by
  induction k : n - i.val generalizing i s with
  | zero =>
    have done : i.val = n := by omega
    exact stop i s done (done ▸ start)
  | succ k ih =>
    obtain ⟨z, next_, value⟩ := next i (by omega)
    rcases step i z s (by omega) next_ start with done | ⟨s', same, later⟩
    · exact done
    · rw [same]
      exact ih (by omega) (value ▸ later) (by omega)

/-- A scan answers when each row does that comes after rows that passed. -/
theorem Scans.answers {n : Nat}
    {f : (i : Usize) → i.val < n →
      Result (Option (core.result.Result Unit server.builder.BuildError))}
    {m : Result (core.result.Result Unit server.builder.BuildError)} (scan : Scans n f (.Ok ()) m)
    (rows : ∀ i hi, (∀ j hj, j.val < i.val → f j hj = ok none) → ∃ o, f i hi = ok o)
    (other : ∀ i hi, f i hi ≠ ok (some (.Err .Allocation))) : Answers m := by
  obtain ⟨r, run⟩ := scan.returns rows
  refine ⟨r, run, ?_⟩
  rintro rfl
  rcases scan.reads _ run with ⟨no, -⟩ | ⟨i, hi, some_⟩
  · cases no
  · exact other i hi some_

/-- A list that `check` looks at row by row, and whose errors `why` names. -/
theorem list_answers {E : Type} {n : Nat}
    {check : (i : Usize) → i.val < n → Result (core.result.Result Unit E)}
    {why : Usize → E → server.builder.BuildError}
    {m : Result (core.result.Result Unit server.builder.BuildError)}
    (scan : Scans n (fun i hi => refusal (fun e => .Err (why i e)) (check i hi)) (.Ok ()) m)
    (rows : ∀ i hi, (∀ j hj, j.val < i.val → check j hj = ok (.Ok ())) → ∃ r, check i hi = ok r)
    (other : ∀ i e, why i e ≠ .Allocation) : Answers m :=
  scan.answers
    (fun i hi before => refusal_returns (rows i hi fun j hj past =>
      refusal_none.1 (before j hj past)))
    (fun i hi run => by
      obtain ⟨e, -, same⟩ := refusal_some.1 run
      exact other i e (by simpa using same))

end DhcpServerEffect
