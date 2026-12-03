import Lean

/-! # One step down a long `do` block

`qcase h`, for `h : lhs = rhs`, takes one step down `lhs` without
traversing it: when the head of `lhs` reduces (a `match` on a constructor,
a `let`, a β-redex) it replaces `h` by the reduced equation; when the head
is a `match` on a local variable it cases on that variable (and the same
for the `uncurry` Aeneas binds a pair with). Only the head
is touched, so it works on the host's long `do` blocks (`take_general`),
where `split` and `simp` run out of recursion depth. -/

open Lean Meta Elab Tactic

namespace TcpLayerQueueWalk

elab "qcase " h:ident : tactic => withMainContext do
  let fvarId ← getFVarId h
  let ty ← instantiateMVars (← fvarId.getType)
  let some (α, lhs, rhs) := ty.eq? | throwError "qcase: {h} is not an equation"
  let lhs' ← whnfCore lhs
  if lhs' != lhs then
    -- the new equation reuses the old one's type and universe: inferring the
    -- type of a long `do` block would itself run out of recursion depth
    let eq := mkApp3 (mkConst ``Eq ty.getAppFn.constLevels!) α lhs' rhs
    let g ← (← getMainGoal).replaceLocalDeclDefEq fvarId eq
    replaceMainGoal [g]
    return
  -- Aeneas binds a pair with `uncurry f x`: case on a local `x`, then pass
  -- the pair's two parts to `f`
  if lhs.isAppOfArity `Aeneas.Std.uncurry 5 then
    let f := lhs.getArg! 3
    let x := lhs.getArg! 4
    if x.isFVar then
      let gs ← (← getMainGoal).cases x.fvarId!
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
    if x.isAppOfArity ``Prod.mk 4 then
      let eq := mkApp3 (mkConst ``Eq ty.getAppFn.constLevels!) α
        (mkApp2 f (x.getArg! 2) (x.getArg! 3)).headBeta rhs
      let g ← (← getMainGoal).replaceLocalDeclDefEq fvarId eq
      replaceMainGoal [g]
      return
  let some m ← matchMatcherApp? lhs | throwError "qcase: the head of {h} is not a match"
  for d in m.discrs do
    if d.isFVar then
      let gs ← (← getMainGoal).cases d.fvarId!
      replaceMainGoal (gs.map (·.mvarId)).toList
      return
  throwError "qcase: no match in {h} is on a local variable"

/-- The two sides of the equation `h` is. -/
def sides (h : Syntax) : TacticM (Expr × Expr) := withMainContext do
  let ty ← instantiateMVars (← (← getFVarId h).getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "{h} is not an equation"
  return (lhs.consumeMData, rhs.consumeMData)

/-- `qhead h c` succeeds when the left side of `h` is an application of the
constant `c`; it only looks at the head, so a walk can pick the lemma for a
step without unifying against every lemma it knows. -/
elab "qhead " h:ident c:ident : tactic => do
  let (lhs, _) ← sides h
  let n ← realizeGlobalConstNoOverload c
  unless lhs.getAppFn.isConstOf n do throwError "qhead: {h} is not a call of {n}"

/-- `qbind h`: the left side of `h` is a `bind`. -/
elab "qbind " h:ident : tactic => do
  let (lhs, _) ← sides h
  unless lhs.getAppFn.isConstOf `Aeneas.Std.bind || lhs.getAppFn.isConstOf ``Bind.bind do
    throwError "qbind: {h} is not a bind"

/-- `qite h`: the left side of `h` is an `if`. -/
elab "qite " h:ident : tactic => do
  let (lhs, _) ← sides h
  unless lhs.getAppFn.isConstOf ``ite do throwError "qite: {h} is not an if"

/-- `qdone h`: both sides of `h` are applications of the same constant (`ok`). -/
elab "qdone " h:ident : tactic => do
  let (lhs, rhs) ← sides h
  unless lhs.getAppFn.isConst && lhs.getAppFn == rhs.getAppFn do
    throwError "qdone: {h} is not between two results"

end TcpLayerQueueWalk
