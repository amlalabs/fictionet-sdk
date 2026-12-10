module

public import CoreProofs.Lemmas.Counted
public import CoreProofs.Lemmas.CountedLength

@[expose] public section

/-! # Bounds on the counts of counted twins

`Bounded t K` says every `ok` run of the twin `t` counts at most `K` steps.
The lemmas below bound each piece of a twin's text, and `bound_walk` walks a
twin's body with them: a bind adds its two bounds, an `if` or a `match` takes
the largest bound of its branches, a call of another twin uses that twin's
`bounded` lemma (or a hypothesis), and a lifted action costs 0.

The walk has two modes, chosen by the bound of the goal. When the bound is a
metavariable, the walk builds it (a sum over binds, a `max` over branches);
the metavariable cannot mention a value the run computes, so the walk stops
where the work depends on one. When the bound is given, each branch keeps it
and each leaf leaves a goal `K' ≤ K` for `omega`, with the branch's facts in
context.

`counted_cost f` runs the walk on `∀ args, Bounded (f args) ?K` for a twin
whose work is the same for every input (no loop and no copy on any path),
and declares the numeral `f.cost` and `f.bounded : ∀ args, Bounded (f args)
f.cost`. -/

open Aeneas Aeneas.Std Result

namespace Counted

universe u v

unseal C
attribute [local implicit_reducible] C

/-- Every `ok` run of the twin `t` counts at most `K` steps. -/
@[irreducible] def Bounded {α : Type u} (t : C α) (K : Nat) : Prop :=
  ∀ r c, t.run = ok (r, c) → c ≤ K

unseal Bounded

theorem Bounded.run_le {α : Type u} {t : C α} {K : Nat} (h : Bounded t K) {r : α} {c : Nat}
    (hr : t.run = ok (r, c)) : c ≤ K :=
  h r c hr

theorem Bounded.mono {α : Type u} {t : C α} {K K' : Nat} (h : Bounded t K) (hle : K ≤ K') :
    Bounded t K' :=
  fun r c hr => Nat.le_trans (h r c hr) hle

theorem Bounded.pure {α : Type u} (a : α) : Bounded (Pure.pure a : C α) 0 := by
  intro r c h
  simp only [C.run, Pure.pure, C.pure, ok.injEq, Prod.mk.injEq] at h
  omega

theorem Bounded.pure_le {α : Type u} (a : α) (K : Nat) : Bounded (Pure.pure a : C α) K :=
  (Bounded.pure a).mono (Nat.zero_le K)

theorem Bounded.costed {α : Type u} (m : Result α) (n : Nat) : Bounded (Counted.costed m n) n := by
  intro r c h
  simp only [C.run, Counted.costed] at h
  obtain ⟨a, _, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  omega

theorem Bounded.lift {α : Type u} (m : Result α) : Bounded (Counted.lift m) 0 := by
  intro r c h
  simp only [C.run, Counted.lift] at h
  obtain ⟨a, _, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  omega

theorem Bounded.monadLift {α : Type u} (m : Result α) : Bounded (MonadLift.monadLift m : C α) 0 :=
  Bounded.lift m

theorem Bounded.liftT {α : Type u} (m : Result α) : Bounded (MonadLiftT.monadLift m : C α) 0 :=
  Bounded.lift m

theorem Bounded.storage {α : Type u} (m : Result α) : Bounded (Counted.storage m) 1 :=
  Bounded.costed m 1

theorem Bounded.tick : Bounded Counted.tick 1 := by
  intro r c h
  simp only [C.run, Counted.tick, ok.injEq, Prod.mk.injEq] at h
  omega

theorem Bounded.copy_from_slice {T : Type u} (i : core.marker.Copy T) (s src : Slice T) :
    Bounded (Counted.copy_from_slice i s src) (1 + src.length) :=
  Bounded.costed _ _

/-- A copy's work by the slice it writes, which is as long as what it copies. -/
theorem Bounded.copy_from_slice_dst {T : Type u} (i : core.marker.Copy T) (s src : Slice T) :
    Bounded (Counted.copy_from_slice i s src) (1 + s.length) := by
  intro r c h
  simp only [C.run, Counted.copy_from_slice, Counted.costed] at h
  obtain ⟨a, ha, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := (Counted.len_copy_from_slice ha).2
  omega

/-- A copy's work by the shorter of the two slices (they are as long on a run). -/
theorem Bounded.copy_from_slice_min {T : Type u} (i : core.marker.Copy T) (s src : Slice T) :
    Bounded (Counted.copy_from_slice i s src) (1 + min s.length src.length) := by
  intro r c h
  simp only [C.run, Counted.copy_from_slice, Counted.costed] at h
  obtain ⟨a, ha, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := (Counted.len_copy_from_slice ha).2
  omega

/-- A copy's work by a bound on the slice it writes. -/
theorem Bounded.copy_from_slice_le {T : Type u} (i : core.marker.Copy T) (s src : Slice T)
    {X : Nat} (h : s.length ≤ X) : Bounded (Counted.copy_from_slice i s src) (1 + X) :=
  (Bounded.copy_from_slice_dst i s src).mono (by omega)

theorem Bounded.fill {T : Type u} (i : core.clone.Clone T) (s : Slice T) (v : T) :
    Bounded (Counted.fill i s v) (1 + s.length) :=
  Bounded.costed _ _

theorem Bounded.bind {α : Type u} {β : Type v} {m : C α} {k : α → C β} {K₁ K₂ : Nat}
    (hm : Bounded m K₁) (hk : ∀ a, Bounded (k a) K₂) : Bounded (C.bind m k) (K₁ + K₂) := by
  intro r c h
  simp only [C.run, C.bind] at h
  obtain ⟨p, hp, h'⟩ := bind_ok_inv h
  obtain ⟨q, hq, e⟩ := bind_ok_inv h'
  simp only [ok.injEq, Prod.mk.injEq] at e
  have h₁ := hm p.1 p.2 hp
  have h₂ := hk p.1 q.1 q.2 hq
  omega

theorem Bounded.bind_le {α : Type u} {β : Type v} {m : C α} {k : α → C β} {K₁ K₂ K : Nat}
    (hm : Bounded m K₁) (hk : ∀ a, Bounded (k a) K₂) (hle : K₁ + K₂ ≤ K) :
    Bounded (C.bind m k) K :=
  (Bounded.bind hm hk).mono hle

/-- A lifted action whose result is known. -/
theorem Bounded.lift_known {α : Type u} {β : Type v} {m : Result α} {v : α} {k : α → C β} {K : Nat}
    (h : m = ok v) (hk : Bounded (k v) K) : Bounded (C.bind (Counted.lift m) k) K := by
  intro r c hr
  simp only [C.run, C.bind, Counted.lift, h, bind_ok] at hr
  obtain ⟨q, hq, e⟩ := bind_ok_inv hr
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := hk q.1 q.2 hq
  omega

theorem Bounded.monadLift_known {α : Type u} {β : Type v} {m : Result α} {v : α} {k : α → C β} {K : Nat}
    (h : m = ok v) (hk : Bounded (k v) K) : Bounded (C.bind (MonadLift.monadLift m : C α) k) K :=
  Bounded.lift_known h hk

/-- A caller callback whose result is known. -/
theorem Bounded.storage_known {α : Type u} {β : Type v} {m : Result α} {v : α} {k : α → C β} {K : Nat}
    (h : m = ok v) (hk : Bounded (k v) K) : Bounded (C.bind (Counted.storage m) k) (1 + K) := by
  intro r c hr
  simp only [C.run, C.bind, Counted.storage, Counted.costed, h, bind_ok] at hr
  obtain ⟨q, hq, e⟩ := bind_ok_inv hr
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := hk q.1 q.2 hq
  omega

theorem Bounded.storage_known_le {α : Type u} {β : Type v} {m : Result α} {v : α} {k : α → C β} {K K' : Nat}
    (h : m = ok v) (hk : Bounded (k v) K) (hle : 1 + K ≤ K') : Bounded (C.bind (Counted.storage m) k) K' :=
  (Bounded.storage_known h hk).mono hle

theorem Bounded.liftT_known {α : Type u} {β : Type v} {m : Result α} {v : α} {k : α → C β} {K : Nat}
    (h : m = ok v) (hk : Bounded (k v) K) : Bounded (C.bind (MonadLiftT.monadLift m : C α) k) K :=
  Bounded.lift_known h hk

/-- A caller callback whose result is known, under a given bound. -/
theorem Bounded.storage_known_sub {α : Type u} {β : Type v} {m : Result α} {v : α} {k : α → C β} {K : Nat}
    (h : m = ok v) (hk : Bounded (k v) (K - 1)) (h1 : 1 ≤ K) :
    Bounded (C.bind (Counted.storage m) k) K :=
  (Bounded.storage_known h hk).mono (by omega)

/-- A bind whose second part is bounded knowing the first part's run. -/
theorem Bounded.bind_dep {α : Type u} {β : Type v} {m : C α} {k : α → C β} {K₁ K₂ : Nat}
    (hm : Bounded m K₁) (hk : ∀ a c, m.run = ok (a, c) → Bounded (k a) K₂) :
    Bounded (C.bind m k) (K₁ + K₂) := by
  intro r c h
  simp only [C.run, C.bind] at h
  obtain ⟨p, hp, h'⟩ := bind_ok_inv h
  obtain ⟨q, hq, e⟩ := bind_ok_inv h'
  simp only [ok.injEq, Prod.mk.injEq] at e
  have h₁ := hm p.1 p.2 hp
  have h₂ := hk p.1 p.2 hp q.1 q.2 hq
  omega

/-- The same under a given bound `K`: the second part gets what the first
leaves of `K`. -/
theorem Bounded.bind_sub {α : Type u} {β : Type v} {m : C α} {k : α → C β} {K₁ K : Nat}
    (hm : Bounded m K₁) (hk : ∀ a c, m.run = ok (a, c) → Bounded (k a) (K - K₁))
    (h1 : K₁ ≤ K) : Bounded (C.bind m k) K :=
  (Bounded.bind_dep hm hk).mono (by omega)

/-- A lifted action costs nothing: the rest is bounded knowing its result. -/
theorem Bounded.bind_lift {α : Type u} {β : Type v} {m : Result α} {k : α → C β} {K : Nat}
    (hk : ∀ a, m = ok a → Bounded (k a) K) : Bounded (C.bind (Counted.lift m) k) K := by
  intro r c hr
  simp only [C.run, C.bind, Counted.lift] at hr
  obtain ⟨p, hp, h'⟩ := bind_ok_inv hr
  obtain ⟨a, ha, e⟩ := bind_ok_inv hp
  simp only [ok.injEq] at e
  subst e
  obtain ⟨q, hq, e⟩ := bind_ok_inv h'
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := hk a ha q.1 q.2 hq
  omega

theorem Bounded.bind_monadLift {α : Type u} {β : Type v} {m : Result α} {k : α → C β} {K : Nat}
    (hk : ∀ a, m = ok a → Bounded (k a) K) :
    Bounded (C.bind (MonadLift.monadLift m : C α) k) K :=
  Bounded.bind_lift hk

theorem Bounded.bind_liftT {α : Type u} {β : Type v} {m : Result α} {k : α → C β} {K : Nat}
    (hk : ∀ a, m = ok a → Bounded (k a) K) :
    Bounded (C.bind (MonadLiftT.monadLift m : C α) k) K :=
  Bounded.bind_lift hk

/-- A callback costs one: the rest is bounded knowing its result. -/
theorem Bounded.bind_storage {α : Type u} {β : Type v} {m : Result α} {k : α → C β} {K : Nat}
    (hk : ∀ a, m = ok a → Bounded (k a) K) : Bounded (C.bind (Counted.storage m) k) (1 + K) := by
  intro r c hr
  simp only [C.run, C.bind, Counted.storage, Counted.costed] at hr
  obtain ⟨p, hp, h'⟩ := bind_ok_inv hr
  obtain ⟨a, ha, e⟩ := bind_ok_inv hp
  simp only [ok.injEq] at e
  subst e
  obtain ⟨q, hq, e⟩ := bind_ok_inv h'
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := hk a ha q.1 q.2 hq
  omega

theorem Bounded.bind_storage_sub {α : Type u} {β : Type v} {m : Result α} {k : α → C β} {K : Nat}
    (hk : ∀ a, m = ok a → Bounded (k a) (K - 1)) (h1 : 1 ≤ K) :
    Bounded (C.bind (Counted.storage m) k) K :=
  (Bounded.bind_storage hk).mono (by omega)

/-- A step costs one. -/
theorem Bounded.bind_tick {β : Type u} {k : PUnit.{v+1} → C β} {K : Nat}
    (hk : Bounded (k PUnit.unit) K) : Bounded (C.bind Counted.tick k) (1 + K) := by
  intro r c hr
  simp only [C.run, C.bind, Counted.tick, bind_ok] at hr
  obtain ⟨q, hq, e⟩ := bind_ok_inv hr
  simp only [ok.injEq, Prod.mk.injEq] at e
  have := hk q.1 q.2 hq
  omega

theorem Bounded.bind_tick_sub {β : Type u} {k : PUnit.{v+1} → C β} {K : Nat}
    (hk : Bounded (k PUnit.unit) (K - 1)) (h1 : 1 ≤ K) : Bounded (C.bind Counted.tick k) K :=
  (Bounded.bind_tick hk).mono (by omega)

theorem Bounded.ite {α : Type u} {p : Prop} [Decidable p] {a b : C α} {K₁ K₂ : Nat}
    (ha : p → Bounded a K₁) (hb : ¬p → Bounded b K₂) :
    Bounded (if p then a else b) (max K₁ K₂) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact (ha h).mono (Nat.le_max_left _ _)
  · simp only [h, ↓reduceIte]; exact (hb h).mono (Nat.le_max_right _ _)

theorem Bounded.ite_same {α : Type u} {p : Prop} [Decidable p] {a b : C α} {K : Nat}
    (ha : p → Bounded a K) (hb : ¬p → Bounded b K) : Bounded (if p then a else b) K := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem Bounded.dite {α : Type u} {p : Prop} [Decidable p] {a : p → C α} {b : ¬p → C α}
    {K₁ K₂ : Nat} (ha : ∀ h, Bounded (a h) K₁) (hb : ∀ h, Bounded (b h) K₂) :
    Bounded (if h : p then a h else b h) (max K₁ K₂) := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact (ha h).mono (Nat.le_max_left _ _)
  · simp only [h, ↓reduceDIte]; exact (hb h).mono (Nat.le_max_right _ _)

theorem Bounded.dite_same {α : Type u} {p : Prop} [Decidable p] {a : p → C α} {b : ¬p → C α}
    {K : Nat} (ha : ∀ h, Bounded (a h) K) (hb : ∀ h, Bounded (b h) K) :
    Bounded (if h : p then a h else b h) K := by
  by_cases h : p
  · simp only [h, ↓reduceDIte]; exact ha h
  · simp only [h, ↓reduceDIte]; exact hb h

/-! ## Runs of binds -/

theorem run_bind_inv_explicit {α : Type u} {β : Type v} {m : C α} {k : α → C β} {r : β} {c : Nat}
    (h : (C.bind m k).run = ok (r, c)) :
    ∃ a c₁ c₂, m.run = ok (a, c₁) ∧ (k a).run = ok (r, c₂) ∧ c = c₁ + c₂ := by
  simp only [C.run, C.bind] at h
  obtain ⟨p, hp, h'⟩ := bind_ok_inv h
  obtain ⟨q, hq, e⟩ := bind_ok_inv h'
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  refine ⟨p.1, p.2, q.2, hp, ?_, e2.symm⟩
  rw [← e1]
  exact hq

/-- Inverting a legacy same-universe monad bind. -/
theorem run_bind_inv {α β : Type u} {m : C α} {k : α → C β} {r : β} {c : Nat}
    (h : (m >>= k).run = ok (r, c)) :
    ∃ a c₁ c₂, m.run = ok (a, c₁) ∧ (k a).run = ok (r, c₂) ∧ c = c₁ + c₂ :=
  run_bind_inv_explicit h

theorem run_pure {α : Type u} (x : α) : (Pure.pure x : C α).run = ok (x, 0) := rfl

theorem run_pure_value {α : Type u} (x : α) : (C.pure x).run = ok (x, 0) := rfl

theorem run_pure_ok {α : Type u} {x y : α} {c : Nat} (h : (Pure.pure x : C α).run = ok (y, c)) :
    y = x ∧ c = 0 := by
  rw [run_pure, ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem run_pure_value_ok {α : Type u} {x y : α} {c : Nat}
    (h : (C.pure x).run = ok (y, c)) : y = x ∧ c = 0 := run_pure_ok h

theorem run_lift_ok {α : Type u} {m : Result α} {a : α} {c : Nat}
    (h : (Counted.lift m).run = ok (a, c)) : m = ok a := by
  simp only [C.run, Counted.lift] at h
  obtain ⟨b, hb, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  rw [hb, e.1]

theorem run_storage_ok {α : Type u} {m : Result α} {a : α} {c : Nat}
    (h : (Counted.storage m).run = ok (a, c)) : m = ok a := by
  simp only [C.run, Counted.storage, Counted.costed] at h
  obtain ⟨b, hb, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  rw [hb, e.1]

/-- One round of a loop over `[a, n)`: `n - a` rounds of `R` are one round and
the `n - b` rounds left, `b = a + 1`. -/
theorem mul_step {a b n : Nat} (R : Nat) (h : b = a + 1) (hlt : a < n) :
    (n - a) * R = (n - b) * R + R := by
  subst h
  have : n - a = (n - (a + 1)) + 1 := by omega
  rw [this, Nat.add_mul, Nat.one_mul]

/-- `pure x >>= k` is `k x`. -/
theorem c_pure_bind_explicit {α : Type u} {β : Type v} (x : α) (k : α → C β) :
    C.bind (Pure.pure x) k = k x := by
  show (Std.bind (Result.ok (x, 0)) fun p => Std.bind (k p.1) fun q => Result.ok (q.1, p.2 + q.2) :
    Result (β × Nat)) = k x
  simp only [bind_ok, Nat.zero_add, Prod.mk.eta]
  exact Std.bind_pure _

/-- Legacy monad notation for the same left identity. -/
theorem c_pure_bind {α β : Type u} (x : α) (k : α → C β) : (Pure.pure x >>= k) = k x :=
  c_pure_bind_explicit x k

/-- The left identity for an explicit counted value. -/
theorem c_pure_bind_value {α : Type u} {β : Type v} (x : α) (k : α → C β) :
    C.bind (C.pure x) k = k x := c_pure_bind_explicit x k

/-! ## Loops Aeneas writes with `loop` -/

/-- A `loop` whose body costs at most `R` a round, and whose rounds lower a
measure `μ`, runs at most `μ x + 1` rounds. -/
theorem Bounded.loop {α β : Type u} {body : α → C (ControlFlow α β)} (μ : α → Nat) {R : Nat}
    (hb : ∀ x, Bounded (body x) R)
    (hdec : ∀ x y c, (body x).run = ok (ControlFlow.cont y, c) → μ y < μ x) :
    ∀ x, Bounded (Counted.loop body x) ((μ x + 1) * R) := by
  intro x
  generalize hk : μ x = k
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
  intro r c h
  rw [Counted.loop] at h
  obtain ⟨cf, c1, c2, h1, h2, rfl⟩ := run_bind_inv h
  have hc1 := hb x cf c1 h1
  cases cf with
  | cont y =>
    have hy := hdec x y c1 h1
    have hc2 := ih (μ y) (by omega) y rfl r c2 h2
    have hm : (μ y + 1) * R ≤ k * R := Nat.mul_le_mul_right R (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | done b =>
    have hc2 := (run_pure_ok h2).2
    rw [Nat.add_mul, Nat.one_mul]
    omega

open Lean Meta Elab Tactic in
/-- Take a counted run apart: from `h : t.run = ok (r, c)`, peel each bind
(keeping what a lifted action or a callback answered as `x = ok a`), split
each `if` and `match` on what is known, down to the `pure` that answers. -/
elab "run_walk " h:ident : tactic => withMainContext do
  let mut todo : List (MVarId × Name) := [(← getMainGoal, h.getId)]
  let mut out : Array MVarId := #[]
  let mut fuel := 400
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | (g, hn) :: rest =>
      todo := rest
      setGoals [g]
      let s ← saveState
      -- Peel a bind only when the run names one. In particular, do not try
      -- to unfold a terminal action into a bind by unification.
      try
        let lem ← g.withContext do
          let decl ← getLocalDeclFromUserName hn
          let ty := (← instantiateMVars decl.type).cleanupAnnotations
          let some (_, lhs, _) := ty.eq? | throwError "not a run equality"
          unless lhs.isAppOfArity ``C.run 2 do throwError "not a counted run"
          let action := lhs.getArg! 1
          if action.isAppOfArity ``Bind.bind 6 then pure ``run_bind_inv
          else if action.isAppOfArity ``C.bind 4 then pure ``run_bind_inv_explicit
          else throwError "not a bind"
        evalTactic (← `(tactic| obtain ⟨_, _, _, hpart, $(mkIdent hn):ident, -⟩ :=
          $(mkIdent lem) $(mkIdent hn)))
        for g' in (← getGoals) do
          setGoals [g']
          try evalTactic (← `(tactic| replace hpart := Counted.run_lift_ok hpart)) catch _ =>
            try evalTactic (← `(tactic| replace hpart := Counted.run_storage_ok hpart)) catch _ =>
              pure ()
          try evalTactic (← `(tactic| dsimp only at $(mkIdent hn):ident)) catch _ => pure ()
          todo := todo ++ (← getGoals).map (·, hn)
        continue
      catch _ => s.restore
      -- An `if` or a `match`: split it.
      try
        evalTactic (← `(tactic| split at $(mkIdent hn):ident))
        for g' in (← getGoals) do
          todo := todo ++ [(g', hn)]
        continue
      catch _ => s.restore
      out := out.push g
  setGoals (out.toList ++ todo.map (·.1))

-- The run walk preserves the original bind notation and also reads explicit
-- binds between independent universes, without opening terminal actions.
example {α β : Type u} (m : Result α) (b r : β) (c : Nat)
    (h : (Counted.storage m >>= fun _ => Pure.pure b).run = ok (r, c)) :
    ∃ a, m = ok a := by
  run_walk h
  exact ⟨_, by assumption⟩

example {α : Type u} {β : Type v} (m : Result α) (b r : β) (c : Nat)
    (h : (C.bind (Counted.storage m) (fun _ => Pure.pure b)).run = ok (r, c)) :
    ∃ a, m = ok a := by
  run_walk h
  exact ⟨_, by assumption⟩

/-! ## The walk -/

open Lean Meta Elab Tactic

/-- The goals left that are propositions: the bounds' metavariables are
assigned by the walk, not proved. -/
meta def propGoals (gs : List MVarId) : MetaM (List MVarId) :=
  gs.filterM fun g => do
    if ← g.isAssigned then return false
    isProp (← g.getType)

/-- Beta-reduce the goal everywhere. -/
meta def betaGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let e ← Core.betaReduce (← instantiateMVars (← g.getType))
  g.replaceTargetDefEq e

/-- The parts of a goal `Bounded t K`. -/
meta def boundedParts? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Counted.Bounded 3 then some (e.getArg! 1, e.getArg! 2) else none

/-- Whether the goal's bound is still to be built (a metavariable). -/
meta def boundIsOpen (K : Expr) : MetaM Bool := do
  let K ← instantiateMVars K
  if !K.isMVar then return false
  return (← K.mvarId!.getKind).isNatural

/-- `K_i ≤ max K₁ (max K₂ (… Kₙ))`, for the `i`-th of `ks`. -/
meta partial def leMaxChain (ks : List Expr) (i : Nat) : MetaM Expr := do
  match ks with
  | [] => throwError "leMaxChain: no bounds"
  | [k] => mkAppM ``Nat.le_refl #[k]
  | k :: rest =>
    let r ← maxChain rest
    if i == 0 then mkAppM ``Nat.le_max_left #[k, r]
    else
      let inner ← leMaxChain rest (i - 1)
      mkAppM ``Nat.le_trans #[inner, ← mkAppM ``Nat.le_max_right #[k, r]]
where
  maxChain : List Expr → MetaM Expr
    | [] => return mkNatLit 0
    | [k] => return k
    | k :: rest => do mkAppM ``Max.max #[k, ← maxChain rest]

/-- `max K₁ (max K₂ (… Kₙ))`. -/
meta def maxOf (ks : List Expr) : MetaM Expr := leMaxChain.maxChain ks

/-- Split the main goal with `split`, and when its bound is open give each
branch a bound of its own, the bound of the whole being their `max`. -/
meta def boundBranches (g : MVarId) (drop : Array FVarId) (split : TacticM Unit) :
    TacticM Unit := do
  let tgt ← instantiateMVars (← g.getType)
  let some (_, K) := boundedParts? tgt | throwError "not a Bounded goal"
  let isOpen ← boundIsOpen K
  let rest := (← getGoals).drop 1
  -- The context the branches' bounds live in: the goal's, without what the
  -- split takes apart, so that a bound cannot read it (and the split does
  -- not abstract the bounds over it).
  let (lctx, insts) ← g.withContext do
    let mut lctx ← getLCtx
    let mut gone := drop
    for d in (← getLCtx) do
      if gone.contains d.fvarId then
        lctx := lctx.erase d.fvarId
      else if (← instantiateMVars d.type).hasAnyFVar (gone.contains ·) then
        gone := gone.push d.fvarId
        lctx := lctx.erase d.fvarId
    return (lctx, ← getLocalInstances)
  let J? ← if isOpen then do
      let J ← mkFreshExprMVarAt lctx insts (mkConst ``Nat)
      K.mvarId!.assign J
      pure (some J)
    else pure none
  setGoals [g]
  split
  let gs ← getGoals
  let some J := J? | setGoals (gs ++ rest); return
  -- One bound per branch; the whole's is their `max`.
  let ks ← gs.mapM fun _ => mkFreshExprMVarAt lctx insts (mkConst ``Nat)
  J.mvarId!.assign (← maxOf ks)
  let mut out := []
  for (b, i) in gs.zipIdx do
    let bty := (← instantiateMVars (← b.getType)).cleanupAnnotations
    let some (t, K') := boundedParts? bty
      | out := out ++ [b]; continue
    let k := ks[i]!
    let α := bty.getArg! 0
    let lvls := bty.getAppFn.constLevels!
    let hb ← b.withContext <| mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``Counted.Bounded lvls) #[α, t, k])
    let le ← b.withContext <| leMaxChain ks i
    b.assign (mkAppN (mkConst ``Counted.Bounded.mono lvls) #[α, t, k, K', hb, le])
    out := out ++ [hb.mvarId!]
  setGoals (out ++ rest)

/-- Case on the first `match` (or pattern `let`) of the twin in the goal. -/
elab "bound_cases" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, _) := boundedParts? tgt | throwError "bound_cases: not a Bounded goal"
  let env ← getEnv
  let isUncurry (e : Expr) : Bool :=
    e.isAppOfArity ``Function.uncurry 5 || e.isAppOfArity ``Aeneas.Std.uncurry 5
  let some m := t.find? (fun e =>
      if isUncurry e then !e.getAppArgs[4]!.hasLooseBVars else
      match isMatcherAppCore? env e with
      | some info => !(e.getAppArgs[info.getFirstDiscrPos]?.getD e).hasLooseBVars
      | none => false)
    | throwError "bound_cases: no match in the twin"
  let d := if isUncurry m then m.getAppArgs[4]! else
    match isMatcherAppCore? env m with
    | some info => m.getAppArgs[info.getFirstDiscrPos]!
    | none => m
  let drop := if d.isFVar then #[d.fvarId!] else #[]
  let byCases : TacticM Unit := do
    let g ← getMainGoal
    let (fv, g) ← if d.isFVar then pure (d.fvarId!, g) else do
      let (fvs, g') ← g.generalize #[{ expr := d, xName? := `d }]
      pure (fvs[0]!, g')
    let subgoals ← g.cases fv
    let mut out := []
    for sg in subgoals.toList do
      setGoals [sg.mvarId]
      try evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair,
        Function.uncurry_apply_pair])) catch _ => pure ()
      try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
      out := out ++ (← getGoals)
    setGoals out
  -- A match on a machine integer's literals is split, not cased (casing a
  -- scalar leaves its bit vector, and the match on it, to unfold).
  let dty ← whnfR (← instantiateMVars (← inferType d))
  if dty.isAppOf ``Aeneas.Std.UScalar || dty.isAppOf ``Aeneas.Std.IScalar then
    boundBranches g drop (evalTactic (← `(tactic| split)))
    return
  let s ← saveState
  try
    boundBranches g drop byCases
    -- A match on literals that casing leaves unreduced is split instead.
    for g' in (← getGoals) do
      let ty ← instantiateMVars (← g'.getType)
      if let some (t', _) := boundedParts? ty then
        if (t'.find? (fun e => e == m)).isSome then throwError "unreduced"
  catch _ =>
    s.restore
    boundBranches g drop (evalTactic (← `(tactic| split)))

/-- An `if` of the twin: the larger bound of the two branches when the bound
is open, the same bound in each branch when it is given. -/
elab "bound_ite" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, K) := boundedParts? tgt | throwError "bound_ite: not a Bounded goal"
  unless t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 do throwError "bound_ite: not an if"
  let isOpen ← boundIsOpen K
  let lem := match t.isAppOfArity ``ite 5, isOpen with
    | true, true => ``Counted.Bounded.ite
    | true, false => ``Counted.Bounded.ite_same
    | false, true => ``Counted.Bounded.dite
    | false, false => ``Counted.Bounded.dite_same
  let gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels lem))
  let mut out := []
  for g' in gs do
    if (← instantiateMVars (← g'.getType)).isForall then
      let (_, g'') ← g'.intro1
      out := out ++ [g'']
    else
      out := out ++ [g']
  replaceMainGoal out

/-- A bind of the twin. A lifted action or a callback whose result a
hypothesis `m = ok v` gives is run with that result; any other is bound for
every result. -/
elab "bound_bind" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, K) := boundedParts? tgt | throwError "bound_bind: not a Bounded goal"
  let m ← if t.isAppOfArity ``C.bind 4 then pure (t.getArg! 2)
    else if t.isAppOfArity ``Bind.bind 6 then pure (t.getArg! 4)
    else throwError "bound_bind: not a bind"
  let isOpen ← boundIsOpen K
  -- The action's kind, and the action a hypothesis `x = ok v` may know.
  let kind : Option (String × Expr) :=
    if m.isAppOfArity ``Counted.lift 2 then some ("lift", m.getArg! 1)
    else if m.isAppOfArity ``MonadLift.monadLift 5 then some ("monadLift", m.getArg! 4)
    else if m.isAppOfArity ``MonadLiftT.monadLift 5 then some ("liftT", m.getArg! 4)
    else if m.isAppOfArity ``liftM 5 then some ("liftM", m.getArg! 4)
    else if m.isAppOfArity ``Counted.storage 2 then some ("storage", m.getArg! 1)
    else if m.isConstOf ``Counted.tick || m.isAppOfArity ``Counted.tick 0 then
      some ("tick", m)
    else none
  -- Apply `lem`, closing its first premise with `hyp` if given, and enter the
  -- rest (introducing what it binds).
  let run (lem : Name) (hyp : Option Expr) : TacticM Unit := do
    let mut gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels lem))
    if let some h := hyp then
      let some hgoal := gs.head? | throwError "no premise"
      unless ← isDefEq (mkMVar hgoal) h do throwError "not this hypothesis"
      gs ← propGoals gs.tail
    let mut out := []
    for g' in gs do
      let mut g' := g'
      while (← instantiateMVars (← g'.getType)).isForall do
        let (_, g'') ← g'.intro1
        g' := g''
      out := out ++ [← liftMetaM (betaGoal g')]
    replaceMainGoal out
  if let some (k, x) := kind then
    -- A known result.
    let knownLem? := match k, isOpen with
      | "lift", _ => some ``Counted.Bounded.lift_known
      | "monadLift", _ => some ``Counted.Bounded.monadLift_known
      | "liftT", _ => some ``Counted.Bounded.liftT_known
      | "liftM", _ => some ``Counted.Bounded.liftT_known
      | "storage", true => some ``Counted.Bounded.storage_known
      | "storage", false => some ``Counted.Bounded.storage_known_sub
      | _, _ => none
    if let some lem := knownLem? then
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let some (_, lhs, rhs) := ty.eq? | continue
        unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
        unless lhs.getAppFn == x.getAppFn do continue
        unless ← withReducible (isDefEq lhs x) do continue
        let s ← saveState
        try
          run lem (some (mkFVar d.fvarId))
          return
        catch _ => s.restore
    -- Any result.
    let lem := match k, isOpen with
      | "lift", _ => ``Counted.Bounded.bind_lift
      | "monadLift", _ => ``Counted.Bounded.bind_monadLift
      | "liftT", _ => ``Counted.Bounded.bind_liftT
      | "liftM", _ => ``Counted.Bounded.bind_liftT
      | "storage", true => ``Counted.Bounded.bind_storage
      | "storage", false => ``Counted.Bounded.bind_storage_sub
      | _, true => ``Counted.Bounded.bind_tick
      | _, false => ``Counted.Bounded.bind_tick_sub
    let s ← saveState
    try
      run lem none
      return
    catch _ => s.restore
  run (if isOpen then ``Counted.Bounded.bind_dep else ``Counted.Bounded.bind_sub) none

/-- A leaf of the twin: `pure`, a lifted action, a callback, `tick`, a copy,
a call of another twin (by its `bounded` lem) or a hypothesis. With a given
bound the leaf's own bound is left to compare, `K' ≤ K`. -/
elab "bound_leaf" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, K) := boundedParts? tgt | throwError "bound_leaf: not a Bounded goal"
  let isOpen ← boundIsOpen K
  -- The candidate proofs: the kit's leaves, the callee's `bounded`, the hypotheses.
  let mut cands : Array Expr := #[]
  -- The kit's leaves, each tried only on its own action (a try at another
  -- would unfold the twin to match it).
  let head := t.getAppFn.constName?
  if !isOpen && (head == some ``Pure.pure || head == some ``C.pure) then
    let s ← saveState
    try
      let gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels ``Counted.Bounded.pure_le))
      replaceMainGoal gs
      return
    catch _ => s.restore
  let kit : List (Name × Name) :=
    [(``Pure.pure, ``Counted.Bounded.pure), (``C.pure, ``Counted.Bounded.pure),
      (``Counted.lift, ``Counted.Bounded.lift),
      (``MonadLift.monadLift, ``Counted.Bounded.monadLift),
      (``MonadLiftT.monadLift, ``Counted.Bounded.liftT), (``liftM, ``Counted.Bounded.liftT),
      (``Counted.storage, ``Counted.Bounded.storage), (``Counted.tick, ``Counted.Bounded.tick),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice_min),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice_dst),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice),
      (``Counted.copy_from_slice, ``Counted.Bounded.copy_from_slice_le),
      (``Counted.fill, ``Counted.Bounded.fill), (``Counted.costed, ``Counted.Bounded.costed)]
  for (h, n) in kit do
    if head == some h then
      cands := cands.push (← mkConstWithFreshMVarLevels n)
  -- The callee's own bound: `f.bounded` (a numeral), `f_rounds_le` (a loop's
  -- rounds) or `f.work` (a bound with premises, left as goals).
  if let .const c _ := t.getAppFn then
    for n in [c ++ `bounded, c.appendAfter "_rounds_le", c ++ `work, c ++ `work_le] do
      if (← getEnv).contains n then
        cands := cands.push (← mkConstWithFreshMVarLevels n)
  -- The latest hypotheses first: an induction's own hypothesis comes before
  -- the bound made from it.
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let isBound ← forallTelescopeReducing ty fun _ b => return (boundedParts? b).isSome
    if isBound then cands := cands.push (mkFVar d.fvarId)
  for c in cands do
    let s ← saveState
    try
      if isOpen then
        let gs ← propGoals (← g.apply c)
        replaceMainGoal gs
      else
        let gs ← propGoals (← g.apply (← mkConstWithFreshMVarLevels ``Counted.Bounded.mono))
        let some h := gs.head? | throwError "no premise"
        let gs' ← propGoals (← h.apply c)
        replaceMainGoal (gs' ++ (← propGoals gs.tail))
      return
    catch _ => s.restore
  throwError "bound_leaf: no leaf bound fits"

/-- A premise a leaf leaves (not a bound): close it with a hypothesis, or
with a hypothesis `∀ x, A x → B x` whose premises hypotheses close. -/
elab "bound_premise" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if (boundedParts? tgt).isSome then throwError "bound_premise: a bound"
  let mut rules : Array Expr := #[]
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isForall then rules := rules.push (mkFVar d.fvarId)
  for n in [``Counted.len_le_index_range_from, ``Counted.len_le_index_mut_range_from,
      ``Counted.len_le_index_range_to, ``Counted.len_le_index_mut_range_to,
      ``Counted.len_le_index_range, ``Counted.len_le_index_mut_range] do
    rules := rules.push (← mkConstWithFreshMVarLevels n)
  for rule in rules do
    let s ← saveState
    try
      let gs ← g.apply rule
      for g' in gs do
        unless ← g'.isAssigned do
          if ← isProp (← g'.getType) then g'.assumption
      if (← gs.filterM fun g' => do return !(← g'.isAssigned) && (← isProp (← g'.getType))).isEmpty
      then
        replaceMainGoal []
        return
      s.restore
    catch _ => s.restore
  throwError "bound_premise: no hypothesis closes it"

/-- Add `B a` for each hypothesis `∀ x…, A x → B x` and each `A a` in context. -/
elab "bound_saturate" : tactic => withMainContext do
  let mut g ← getMainGoal
  let decls := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  let mut added := false
  -- The hypotheses `∀ x…, A x → B x`, and the kit's slice length facts.
  let mut rules : Array Expr := #[]
  for d in decls do
    if (← instantiateMVars d.type).isForall then rules := rules.push (mkFVar d.fvarId)
  for n in [``Counted.len_index_range_from, ``Counted.len_index_mut_range_from',
      ``Counted.len_index_range_to, ``Counted.len_index_mut_range_to', ``Counted.len_index_range,
      ``Counted.len_index_mut_range', ``Counted.len_copy_from_slice, ``Counted.uscalar_add_ok,
      ``Counted.uscalar_sub_ok, ``Counted.iscalar_add_ok] do
    rules := rules.push (← mkConstWithFreshMVarLevels n)
  for rule in rules do
    let ty ← instantiateMVars (← inferType rule)
    for e in decls do
      unless ← isProp e.type do continue
      let s ← saveState
      try
        let pf ← g.withContext do
          let (ms, _, _) ← forallMetaTelescopeReducing ty
          let some last := ms.back? | throwError "no premise"
          let pt ← instantiateMVars (← inferType last)
          unless ← isProp pt do throwError "not a premise"
          -- A cheap look first: the same relation, and the same head on the left
          -- (unifying a run with an unrelated one would unfold the twin).
          let et ← instantiateMVars e.type
          let sameHead (a b : Expr) : Bool :=
            match a.getAppFn, b.getAppFn with
            | .const n _, .const m _ => n == m
            | .fvar x, .fvar y => x == y
            | _, _ => false
          unless sameHead pt et && pt.getAppNumArgs == et.getAppNumArgs do
            throwError "no match"
          if let (some (_, l1, _), some (_, l2, _)) := (pt.eq?, et.eq?) then
            unless l1.getAppFn.isMVar || sameHead l1 l2 do throwError "no match"
          unless ← isDefEq pt et do throwError "no match"
          unless ← isDefEq last (mkFVar e.fvarId) do throwError "no match"
          instantiateMVars (mkAppN rule ms)
        if pf.hasMVar then
          s.restore
          continue
        let pty ← g.withContext do
          let ty ← inferType pf
          -- Projections of the structures the run built (`{ start := a }.start`).
          let ctx ← Simp.mkContext (config := { }) (simpTheorems := #[])
            (congrTheorems := ← getSimpCongrTheorems)
          return (← Meta.dsimp ty ctx).1
        unless ← isProp pty do
          s.restore
          continue
        let (_, g') ← (← g.assert `hsat pty pf).intro1P
        g := g'
        added := true
      catch _ => s.restore
  unless added do throwError "bound_saturate: nothing to add"
  replaceMainGoal [g]

/-- Take apart a pair variable the goal reads: by a `match`, a pattern `let`
or a projection (the twin's `do` reads a bound pair by projections). -/
elab "bound_pair" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    unless ty.isAppOfArity ``Prod 2 do continue
    let fv := mkFVar d.fvarId
    let read := tgt.find? (fun e =>
      ((e.isAppOfArity ``Function.uncurry 5 || e.isAppOfArity ``Aeneas.Std.uncurry 5) &&
        e.getAppArgs[4]! == fv) ||
      ((e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) && e.getAppArgs[2]! == fv) ||
      (match e with
       | .proj ``Prod _ x => x == fv
       | _ => false) ||
      (match isMatcherAppCore? env e with
       | some info => (e.getAppArgs[info.getFirstDiscrPos]?.getD e) == fv
       | none => false))
    if read.isNone then continue
    let rest := (← getGoals).drop 1
    let subgoals ← (← getMainGoal).cases d.fvarId
    let mut out := []
    for sg in subgoals.toList do
      setGoals [sg.mvarId]
      try evalTactic (← `(tactic| simp only [Aeneas.Std.uncurry_apply_pair,
        Function.uncurry_apply_pair])) catch _ => pure ()
      try evalTactic (← `(tactic| dsimp only)) catch _ => pure ()
      out := out ++ (← getGoals)
    setGoals (out ++ rest)
    return
  throwError "bound_pair: no pair variable read"

/-- A bind of a `match` on a variable: case on the variable first, so the
rest of the twin sees what each branch gives (`pure x >>= k` is `k x`). -/
elab "bound_bind_match" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (t, _) := boundedParts? tgt | throwError "bound_bind_match: not a Bounded goal"
  let m ← if t.isAppOfArity ``C.bind 4 then pure (t.getArg! 2)
    else if t.isAppOfArity ``Bind.bind 6 then pure (t.getArg! 4)
    else throwError "bound_bind_match: not a bind"
  let env ← getEnv
  let some info := isMatcherAppCore? env m | throwError "bound_bind_match: not a match"
  let d := m.getAppArgs[info.getFirstDiscrPos]!
  unless d.isFVar do throwError "bound_bind_match: not on a variable"
  let gs ← g.cases d.fvarId!
  let mut out := []
  for sg in gs.toList do
    setGoals [sg.mvarId]
    try evalTactic (← `(tactic| simp only [Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value]))
    catch _ => pure ()
    out := out ++ (← getGoals)
  replaceMainGoal out

/-- Close a premise a leaf leaves: by a hypothesis, by `bound_premise`, or a
bound `a ≤ ?X` to be built by `?X := a`. A comparison of two given bounds is
left for `scalar_tac` (unifying them would unfold their arithmetic). -/
elab "bound_close_premise" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if (boundedParts? tgt).isSome then throwError "a bound"
  let isCmp := tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``LT.lt 4
  if isCmp && !tgt.hasExprMVar then throwError "a comparison for scalar_tac"
  let s ← saveState
  try
    g.assumption
    replaceMainGoal []
    return
  catch _ => s.restore
  try
    evalTactic (← `(tactic| bound_premise))
    return
  catch _ => s.restore
  if tgt.isAppOfArity ``LE.le 4 && (tgt.getArg! 3).isMVar then
    g.apply (← mkConstWithFreshMVarLevels ``Nat.le_refl) |> discard
    replaceMainGoal []
    return
  throwError "bound_close_premise: nothing closes it"

/-- For each `index_mut … s r = ok (x, back)` in context and each `back y` in
the goal, add `(back y).length = s.length`: a range's back function keeps
the slice's length. -/
elab "bound_back_len" : tactic => withMainContext do
  let mut g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let mut added := false
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless lhs.isAppOf ``core.slice.index.Slice.index_mut do continue
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let pr := rhs.getArg! 1
    unless pr.isAppOfArity ``Prod.mk 4 do continue
    let back := pr.getArg! 3
    unless back.isFVar do continue
    -- The applications `back y` the goal reads.
    let ref ← IO.mkRef (#[] : Array Expr)
    let scan (x : Expr) : MetaM Unit := forEachExpr x fun e => do
      if e.isApp && e.appFn! == back && !e.appArg!.hasLooseBVars then
        ref.modify (·.push e.appArg!)
    scan tgt
    for d' in (← getLCtx) do
      unless d'.isImplementationDetail do scan (← instantiateMVars d'.type)
    let ys ← ref.get
    for y in ys do
      for (n, k) in [(``Counted.len_index_mut_range_to, 2), (``Counted.len_index_mut_range, 2),
          (``Counted.len_index_mut_range_from, 1)] do
        let s ← saveState
        try
          let pf ← g.withContext do
            let h ← mkAppM n #[mkFVar d.fvarId]
            let mut q := h
            for _ in [0:k] do q ← mkAppM ``And.right #[q]
            return mkApp q y
          let pty ← g.withContext (inferType pf)
          let (_, g') ← (← g.assert `hback pty pf).intro1P
          g := g'
          added := true
          break
        catch _ => s.restore
  unless added do throwError "bound_back_len: nothing to add"
  replaceMainGoal [g]

/-- An explicit bind with a known primitive action needs no normalization
of its continuation before the first bound is taken. The ordinary walk
handles all other action heads. -/
elab "bound_direct_bind" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (t, _) := boundedParts? tgt | throwError "bound_direct_bind: not a bound"
  unless t.isAppOfArity ``C.bind 4 do throwError "bound_direct_bind: not an explicit bind"
  let m := t.getArg! 2
  unless m.isAppOf ``Counted.lift || m.isAppOf ``Counted.storage ||
      m.isAppOf ``Counted.tick do
    throwError "bound_direct_bind: not a primitive action"
  evalTactic (← `(tactic| first | bound_pair | bound_bind))

/-- One step of the walk. -/
macro "bound_step" : tactic => `(tactic| first
  | bound_direct_bind
  | bound_pair
  | (simp only [Counted.c_bind_std, Counted.c_bind_assoc, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value])
  | bound_bind
  | bound_ite
  | bound_leaf
  | bound_cases
  | (dsimp only)
  | bound_close_premise)

/-- Walk a twin's body, bounding it: `bound_step` on each goal until none
applies, depth first, with a work list (a long twin is deeper than
`repeat'`'s recursion allows). -/
elab "bound_walk" : tactic => do
  let mut todo ← getGoals
  let mut stuck : Array MVarId := #[]
  while true do
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then
        todo := rest
        continue
      setGoals [g]
      let s ← saveState
      try
        evalTactic (← `(tactic| bound_step))
        todo := (← getGoals) ++ rest
      catch _ =>
        s.restore
        stuck := stuck.push g
        todo := rest
  setGoals stuck.toList

/-- Write each `f.cost` in the goal as its numeral. -/
elab "cost_norm" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let tgt' ← deltaExpand tgt (fun n => match n with | .str _ "cost" => true | _ => false)
  if tgt' == tgt then throwError "cost_norm: no cost in the goal"
  replaceMainGoal [← g.replaceTargetDefEq tgt']

/-- Ready the comparisons the walk leaves for `scalar_tac`: costs as numerals,
and the facts hypotheses give. -/
macro "bound_sat" : tactic => `(tactic| all_goals (try bound_saturate))

/-- Ready the comparisons for `scalar_tac`: costs as numerals, and facts
three steps deep. -/
macro "bound_sat3" : tactic => `(tactic| (bound_sat; bound_sat; bound_sat))

macro "bound_prep" : tactic =>
  `(tactic| (all_goals (try cost_norm); bound_sat3; all_goals (try bound_back_len)))

/-- `bound_step`, casing first on the variable a bound `match` reads. -/
macro "bound_step_split" : tactic => `(tactic| first
  | bound_bind_match
  | bound_direct_bind
  | (simp only [Counted.c_bind_std, Counted.c_bind_ite, Counted.c_pure_bind_explicit, Counted.c_pure_bind_value, Counted.c_bind_assoc])
  | bound_step)

/-- `bound_walk` with `bound_step_split`. -/
elab "bound_walk_split" : tactic => do
  let mut todo ← getGoals
  let mut stuck : Array MVarId := #[]
  while true do
    match todo with
    | [] => break
    | g :: rest =>
      if ← g.isAssigned then
        todo := rest
        continue
      setGoals [g]
      let s ← saveState
      try
        evalTactic (← `(tactic| bound_step_split))
        todo := (← getGoals) ++ rest
      catch _ =>
        s.restore
        stuck := stuck.push g
        todo := rest
  setGoals stuck.toList

/-- Close `K ≤ B` for a bound `K` a walk built: costs as numerals, then
`scalar_tac`. -/
macro "bound_le" : tactic => `(tactic| first | (cost_norm; scalar_tac) | scalar_tac)

/-- Walk a twin's body under a given bound, and close what the walk leaves
(the comparisons `K' ≤ K` of its leaves, in their branches) with
`scalar_tac`. -/
macro "bound_done" : tactic => `(tactic| (bound_walk; bound_prep; all_goals scalar_tac))

/-- `bound_done` with `bound_walk_split`. -/
macro "bound_done_split" : tactic =>
  `(tactic| (bound_walk_split; bound_prep; all_goals scalar_tac))

/-- The value of a closed bound: numerals, `+`, `*`, `max` and constants
whose value is one. -/
meta partial def evalCost (e : Expr) : MetaM Nat := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then return n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => evalCost n
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← evalCost a) + (← evalCost b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← evalCost a) * (← evalCost b)
  | (``Max.max, #[_, _, a, b]) => return max (← evalCost a) (← evalCost b)
  | (``Nat.add, #[a, b]) => return (← evalCost a) + (← evalCost b)
  | (``Nat.mul, #[a, b]) => return (← evalCost a) * (← evalCost b)
  | (``Nat.max, #[a, b]) => return max (← evalCost a) (← evalCost b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← evalCost a) - (← evalCost b)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => return (← evalCost a) / (← evalCost b)
  | (``Nat.sub, #[a, b]) => return (← evalCost a) - (← evalCost b)
  | _ =>
    if let .const c _ := e then
      if let some v := (← getConstInfo c).value? then return ← evalCost v
    -- A closed term that computes to a numeral (`(4#usize).val`).
    let e' ← whnf e
    if e' != e then return ← evalCost e'
    let e'' ← withTransparency .all <| Meta.reduce e (skipTypes := true) (skipProofs := true)
    if let some n := e''.rawNatLit? then return n
    if let some n ← Meta.evalNat e'' then return n
    throwError "evalCost: not a closed bound: {e}"

open Lean Elab Command Term in
/-- `counted_cost f`: bound the twin `f` by a numeral for every input, and
declare `f.cost` and `f.bounded : ∀ args, Bounded (f args) f.cost`. -/
elab "counted_cost " id:ident : command => do
  let twin ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo twin
    let lvls := info.levelParams.map mkLevelParam
    let K ← mkFreshExprMVar (mkConst ``Nat)
    let stmt (bound : Expr) : MetaM Expr :=
      forallTelescope info.type fun xs _ => do
        mkForallFVars xs (← mkAppM ``Counted.Bounded #[mkAppN (mkConst twin lvls) xs, bound])
    let goal ← mkFreshExprSyntheticOpaqueMVar (← stmt K)
    let rest ← Tactic.run goal.mvarId! do
      evalTactic (← `(tactic| intros))
      evalTactic (← `(tactic| unfold $(mkIdent twin)))
      evalTactic (← `(tactic| bound_walk))
    unless rest.isEmpty do
      throwError "counted_cost: {twin}: the walk left {rest.length} goals: {← rest.mapM (·.getType)}"
    let v ← evalCost K
    let costName := twin ++ `cost
    -- Exported with its value: callers' bounds are checked by computing it.
    withExporting do
      addDecl (Declaration.defnDecl (DefinitionVal.mk (ConstantVal.mk costName [] (mkConst ``Nat))
        (mkNatLit v) ReducibilityHints.abbrev DefinitionSafety.safe [costName]))
    let proof ← instantiateMVars goal
    let bty ← stmt (mkConst costName)
    addDecl (Declaration.thmDecl (TheoremVal.mk
      (ConstantVal.mk (twin ++ `bounded) info.levelParams bty) proof [twin ++ `bounded]))

open Lean Elab Command Term in
/-- `counted_work f (h : P) …`: bound the twin `f` under the premises given,
which may name `f`'s parameters, the bound being what the walk builds (it may
read the parameters and the premises' variables, not what `f` computes), and
declare `f.work : ∀ args premises, Bounded (f args) K`. -/
elab "counted_work " id:ident bs:bracketedBinder* : command => do
  let twin ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo twin
    let lvls := info.levelParams.map mkLevelParam
    let (ty, proof) ← forallTelescope info.type fun xs _ => do
      elabBinders bs fun ys => do
        synthesizeSyntheticMVarsNoPostponing
        let K ← mkFreshExprMVar (mkConst ``Nat)
        let goal ← mkFreshExprSyntheticOpaqueMVar
          (← mkAppM ``Counted.Bounded #[mkAppN (mkConst twin lvls) xs, K])
        let rest ← Tactic.run goal.mvarId! do
          evalTactic (← `(tactic| unfold $(mkIdent twin)))
          evalTactic (← `(tactic| bound_walk))
        unless rest.isEmpty do
          throwError "counted_work: {twin}: the walk left {rest.length} goals: {← rest.mapM (·.getType)}"
        let K ← instantiateMVars K
        if K.hasExprMVar then throwError "counted_work: {twin}: the bound is not built: {K}"
        let ty ← mkForallFVars (xs ++ ys)
          (← mkAppM ``Counted.Bounded #[mkAppN (mkConst twin lvls) xs, K])
        let proof ← mkLambdaFVars (xs ++ ys) (← instantiateMVars goal)
        return (ty, proof)
    let ty ← instantiateMVars ty
    let proof ← instantiateMVars proof
    if ty.hasMVar || proof.hasMVar then
      throwError "counted_work: {twin}: metavariables left in {ty}"
    addDecl (Declaration.thmDecl (TheoremVal.mk
      (ConstantVal.mk (twin ++ `work) info.levelParams ty) proof [twin ++ `work]))

-- Two differently sized universe levels still keep each callback's cost.
example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Bounded (C.bind (Counted.storage m) (fun _ => Counted.storage n)) 2 := by
  bound_done

example {α : Type u} {β : Type v} (m : Result α) (n : Result β) :
    Bounded (C.bind (Counted.storage n) (fun _ => Counted.storage m)) 2 := by
  bound_done

end Counted
