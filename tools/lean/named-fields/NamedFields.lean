import Lean

/-!
`named_fields`: proves that a proposition and its named view state the same
facts.

The named view of a proposition `P` (a conjunction, perhaps under leading
`∃`s) is a structure whose fields are `P`'s conjuncts in order, with `P`'s
leading witnesses as parameters. `cargo xtask lint-fix` writes each view with
two lemmas, `of : P → View` and `to : View → P`, both proved by this tactic, so
no proof reads or builds those facts by position.

The tactic takes every hypothesis apart (`∧`, `∃` and structures in `Prop`,
unfolding definitions to find them), then builds the goal: a hypothesis of
the goal's type closes it, and a goal no hypothesis closes is split the same
way.
-/

open Lean Meta Elab Tactic

namespace NamedFields

/-- `ty` after unfolding, when it is an `∧`, an `∃` or a structure in
`Prop`: the facts it holds can be taken apart and put together. -/
def split? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfD ty
  let some n := ty.getAppFn.constName? | return none
  if n == ``And || n == ``Exists || (isStructure (← getEnv) n && (← isProp ty)) then
    return some ty
  return none

/-- `g` with every hypothesis that can be taken apart taken apart. -/
partial def splitHypotheses (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let some ty ← split? d.type | continue
    let g ← g.replaceLocalDeclDefEq d.fvarId ty
    let #[s] ← g.cases d.fvarId | throwError "named_fields: {d.userName} splits into cases"
    return ← splitHypotheses s.mvarId
  return g

/-- Close `g`: by a hypothesis of its type (the newest first), or by
splitting it and closing each part. -/
partial def build (g : MVarId) : MetaM Unit := do
  if ← g.isAssigned then return
  g.withContext do
    let target ← g.getType
    for d in (← getLCtx).decls.toArray.reverse do
      let some d := d | continue
      if d.isImplementationDetail then continue
      let saved ← saveState
      if ← isDefEq d.type target then
        g.assign d.toExpr
        return
      restoreState saved
    let some ty ← split? target | throwError "named_fields: no hypothesis proves{indentExpr target}"
    let parts ← (← g.replaceTargetDefEq ty).constructor
    for p in parts do build p

/-- Prove a goal from hypotheses that state the same facts, by name or by
position: `P → View` and `View → P` for a named view `View` of `P`. -/
elab "named_fields" : tactic => liftMetaFinishingTactic fun g => do
  let (_, g) ← g.intros
  build (← splitHypotheses g)

end NamedFields
