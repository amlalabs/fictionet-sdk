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


end Counted
