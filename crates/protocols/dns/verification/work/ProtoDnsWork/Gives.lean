import CoreProofs.Lemmas.CountedBound

/-! # What a call answers, and in how many steps

Where the steps depend on the answer, the two are stated together. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Counted

variable {α β : Type} {t : C α} {k : α → C β} {good : α → Nat → Prop} {goal : β → Nat → Prop} {K : Nat}

/-- Each run of `t` ends in an answer and a number of steps that are `good`. -/
def Gives (t : C α) (good : α → Nat → Prop) : Prop := ∀ a c, t.run = ok (a, c) → good a c

theorem Gives.of (runs : ∀ a c, t.run = ok (a, c) → good a c) : Gives t good := runs

theorem Gives.pure {a : α} (is : good a 0) : Gives (C.pure a) good := by
  intro _ _ run
  obtain ⟨rfl, rfl⟩ := run_pure_value_ok run
  exact is

theorem Gives.mono {more : α → Nat → Prop} (gives : Gives t good) (le : ∀ a c, good a c → more a c) : Gives t more :=
  fun a c run => le a c (gives a c run)

theorem Gives.bind (first : Gives t good) (rest : ∀ a c, good a c → Gives (k a) fun b d => goal b (c + d)) : Gives (C.bind t k) goal := by
  intro _ _ run
  obtain ⟨_, _, _, ran, then', rfl⟩ := run_bind_inv_explicit run
  exact rest _ _ (first _ _ ran) _ _ then'

/-- A call whose answer does not matter. -/
theorem Gives.after (first : Bounded t K) (rest : ∀ a c, c ≤ K → Gives (k a) fun b d => goal b (c + d)) : Gives (C.bind t k) goal :=
  .bind (fun _ _ => first.run_le) rest

theorem Gives.both {is : α → Prop} (work : Bounded t K) (gives : Gives t fun a _ => is a) : Gives t fun a c => c ≤ K ∧ is a :=
  fun a c run => ⟨work.run_le run, gives a c run⟩

theorem Gives.and {is : α → Nat → Prop} (first : Gives t is) (gives : Gives t good) : Gives t fun a c => is a c ∧ good a c :=
  fun a c run => ⟨first a c run, gives a c run⟩

/-- A counted call answers as the plain one does. -/
theorem Gives.plain {plain : Result α} (same : Erases plain t) : Gives t fun a _ => plain = ok a :=
  fun a _ run => (same a).mpr ⟨_, run⟩

theorem Gives.lift {x : Result α} (rest : ∀ a, x = ok a → Gives (k a) goal) : Gives (C.bind (Counted.lift x) k) goal := by
  intro _ _ run
  obtain ⟨_, _, _, ran, then', rfl⟩ := run_bind_inv_explicit run
  have := (Bounded.lift x).run_le ran
  rw [Nat.le_zero.mp this, Nat.zero_add]
  exact rest _ (run_lift_ok ran) _ _ then'

theorem Gives.run {x : Result α} {a : α} (is : x = ok a) (rest : Gives (k a) goal) : Gives (C.bind (Counted.lift x) k) goal :=
  .lift fun _ run => by
    rw [is, ok.injEq] at run
    exact run ▸ rest

/-- A look into a table is one step. -/
theorem Gives.storage {x : Result α} (rest : ∀ a, x = ok a → Gives (k a) fun b d => goal b (1 + d)) : Gives (C.bind (Counted.storage x) k) goal := by
  intro _ _ run
  obtain ⟨_, _, _, ran, then', rfl⟩ := run_bind_inv_explicit run
  have is := run_storage_ok ran
  simp only [Counted.storage, Counted.costed, C.run, is, bind_ok, ok.injEq, Prod.mk.injEq, true_and] at ran
  exact ran ▸ rest _ is _ _ then'

theorem Gives.lifted {x : Result α} (is : ∀ a, x = ok a → good a 0) : Gives (liftM x) good := by
  intro a c run
  rw [Nat.le_zero.mp ((Bounded.liftT x).run_le run)]
  exact is a (run_lift_ok run)

theorem Gives.ite {c : Prop} [Decidable c] {a b : C α} (yes : c → Gives a good) (no : ¬c → Gives b good) : Gives (if c then a else b) good := by
  split <;> [exact yes ‹_›; exact no ‹_›]

/-- The plain call's answer is the one given. -/
theorem Gives.known {plain : Result α} {a : α} (gives : Gives t good) (same : ∀ b, plain = ok b ↔ ∃ c, t.run = ok (b, c)) (run : plain = ok a) :
    Gives t fun b c => b = a ∧ good b c := by
  intro b c is
  have found := run.symm.trans ((same b).mpr ⟨_, is⟩)
  simp only [ok.injEq] at found
  exact ⟨found.symm, gives _ _ is⟩

theorem Gives.bounded (gives : Gives t fun _ c => c ≤ K) : Bounded t K := by
  rw [Bounded]
  exact gives

/-- Rust's `?` goes on with a good answer only. -/
theorem Gives.question {E : Type} {r : core.result.Result α E} {k : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → C β}
    (good : ∀ a, r = .Ok a → Gives (k (.Continue a)) goal) (bad : ∀ error, r = .Err error → Gives (k (.Break (.Err error))) goal) :
    Gives (C.bind (Counted.lift (core.result.Result.Insts.CoreOpsTry.branch r)) k) goal := by
  refine .lift fun _ run => ?_
  cases r with
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at run
    exact run ▸ good a rfl
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at run
    exact run ▸ bad error rfl

theorem residual_ok {E F : Type} {from' : core.convert.From F E} {error : E} {r : core.result.Result α F}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α from' (.Err error) = ok r) : ∃ error, r = .Err error := by
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  simp only [ok.injEq] at run
  exact ⟨_, run.symm⟩

/-- What `?` answers when it does not go on. -/
theorem Gives.residual {E F : Type} {from' : core.convert.From F E} {error : E} {k : core.result.Result α F → C β}
    (bad : ∀ error, Gives (k (.Err error)) goal) :
    Gives (C.bind (Counted.lift (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α from' (.Err error))) k) goal :=
  .lift fun _ run => by
    obtain ⟨_, rfl⟩ := residual_ok run
    exact bad _

theorem Gives.residual_last {E F : Type} {from' : core.convert.From F E} {error : E} {good : core.result.Result α F → Nat → Prop}
    (bad : ∀ error, good (.Err error) 0) :
    Gives (liftM (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α from' (.Err error))) good :=
  .lifted fun _ run => by
    obtain ⟨_, rfl⟩ := residual_ok run
    exact bad _

theorem Bounded.gives (work : Bounded t K) : Gives t fun _ c => c ≤ K := fun _ _ => work.run_le

attribute [irreducible] Gives

/-- One step through a call, for what it answers. -/
macro "gives_step" : tactic => `(tactic| first
  | bound_pair
  | (simp only [Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value, Counted.c_bind_ite])
  | (refine Gives.mono (by solve_by_elim) (fun _ _ _ => ?_))
  | (refine Gives.pure ?_)
  | (refine Gives.question (fun _ same => ?_) (fun _ same => ?_) <;> cases same)
  | (refine Gives.residual fun _ => ?_)
  | (refine Gives.residual_last fun _ => ?_)
  | (refine Gives.lifted fun _ _ => ?_)
  | (refine Gives.lift fun _ _ => ?_)
  | (refine Gives.storage fun _ _ => ?_)
  | (refine Gives.ite (fun _ => ?_) (fun _ => ?_))
  | (refine Gives.bind (by solve_by_elim) (fun _ _ _ => ?_))
  | (refine Gives.after (by bound_leaf) (fun _ _ _ => ?_))
  | split)

macro "gives_walk" : tactic => `(tactic| bound_walk_by gives_step)

end Counted
