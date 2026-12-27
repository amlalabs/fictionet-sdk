import CoreProofs.Lemmas.CountedBound

/-! # Naming the rest of a large twin

A twin's work bound is proved in one declaration, and a declaration has a
fixed budget (`maxHeartbeats`). `output.Conn.sent`'s twin is too large for
one: `counted_parts f n₁ n₂ …` names its parts. Following the twin's body
along its binds (entering each bind's continuation, a pattern `let`'s one
alternative, a `let`), the continuation of the `nᵢ`-th bind becomes the
definition `f.after<nᵢ>`, a function of the variables it reads; the deeper
parts are named first, so each part calls the next. `f.parts_eq` states the
twin is its body with the first part named (by `rfl`). Each part's bound is
then its own declaration (`counted_cost`, `counted_work`). -/

open Lean Meta Elab Command Term

namespace Counted

/-- The variables among `fvs` that `e` mentions, and those their types mention. -/
partial def partParams (fvs : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  let mut need : Std.HashSet FVarId := {}
  let mut todo : Array Expr := #[e]
  while todo.size > 0 do
    let t := todo.back!
    todo := todo.pop
    for x in fvs do
      let id := x.fvarId!
      if !need.contains id && t.containsFVar id then
        need := need.insert id
        todo := todo.push (← inferType x)
  return fvs.filter (need.contains ·.fvarId!)

/-- The counted body `e`, with the continuation of its `n`-th bind (counting
along the binds, entering continuations, pattern `let`s and `let`s) replaced
by `mk fvs cont`, `fvs` being the variables entered so far. -/
partial def foldAt (e : Expr) (n : Nat) (fvs : Array Expr)
    (mk : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
  if e.isLet then
    return ← foldAt (e.letBody!.instantiate1 e.letValue!) n fvs mk
  unless e.isAppOfArity ``Counted.C.bind 4 do
    throwError "counted_parts: a bind was expected, found {e}"
  let cont := e.getArg! 3
  let cont' ← if n ≤ 1 then mk fvs cont else
    lambdaBoundedTelescope cont 1 fun ys body => do
      let env ← getEnv
      let body' ← if let some info := isMatcherAppCore? env body then
          -- A pattern `let`: enter its one alternative.
          unless info.numAlts == 1 do throwError "counted_parts: a match of several arms"
          let args := body.getAppArgs
          let altPos := info.getFirstAltPos
          let alt := args[altPos]!
          let alt' ← lambdaBoundedTelescope alt info.altNumParams[0]! fun ps b => do
            mkLambdaFVars ps (← foldAt b (n - 1) (fvs ++ ys ++ ps) mk)
          pure (mkAppN body.getAppFn (args.set! altPos alt'))
        else foldAt body (n - 1) (fvs ++ ys) mk
      mkLambdaFVars ys body'
  return mkAppN e.getAppFn ((e.getAppArgs).set! 3 cont')

/-- `counted_parts f n₁ n₂ …`: name the continuations of the twin `f`'s
`nᵢ`-th binds as `f.after<nᵢ>`, and state `f.parts_eq`. -/
elab "counted_parts " id:ident ns:num* : command => do
  let twin ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
    let info ← getConstInfo twin
    let lps := info.levelParams
    let lvls := lps.map mkLevelParam
    let some value := info.value? | throwError "counted_parts: {twin} has no body"
    let depths := (ns.map (·.getNat)).qsort (· > ·)
    let (stmt, proof) ← lambdaTelescope value fun xs body => do
      let mut body := body
      for d in depths do
        let partName := twin ++ Name.mkSimple ("after" ++ toString d)
        let named : Array Expr → Expr → MetaM Expr := fun fvs cont => do
          let params ← partParams fvs cont
          let val ← instantiateMVars (← mkLambdaFVars params cont)
          let type ← inferType val
          addDecl (Declaration.defnDecl (DefinitionVal.mk (ConstantVal.mk partName lps type) val
            ReducibilityHints.abbrev DefinitionSafety.safe [partName]))
          return mkAppN (mkConst partName lvls) params
        body ← foldAt body d xs named
      let lhs := mkAppN (mkConst twin lvls) xs
      let stmt ← mkForallFVars xs (← mkEq lhs body)
      let proof ← mkLambdaFVars xs (← mkEqRefl lhs)
      return (stmt, proof)
    addDecl (Declaration.thmDecl (TheoremVal.mk (ConstantVal.mk (twin ++ `parts_eq) lps stmt)
      proof [twin ++ `parts_eq]))

end Counted
