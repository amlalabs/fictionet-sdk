import FragileLint.Resolve

/-!
The named view of a proposition a constant states: the body of a `Prop`
definition (or of one of its pattern-matching cases), or the conclusion of a
theorem. Its leading `∃`s are taken off as the view's witnesses, and the
conjuncts of what is left (`a ∧ b ∧ c`, along the right) are its fields.

`cargo xtask lint-fix` writes each view as a structure with the same fields in
the same order, and two lemmas: `of` from the proposition to the structure,
`to` back.
-/

open Lean Meta

namespace FragileFix

/-- A named view. Its expressions are closed: `full` and `body` are
functions of the parameters, `body` also of the witnesses. -/
structure View where
  /-- `<constant>` or `<constant>#<case>`. -/
  id : String
  /-- The structure's name. -/
  name : Name
  /-- The constant whose proposition it names. -/
  source : Name
  /-- The declaration it is written next to (the structure of a projection),
  and whether before it (a theorem, whose proof may use the view) or after
  (a definition, which the view's lemmas name). -/
  place : Name
  before : Bool
  /-- The proposition as the parameters give it: `c xs` for a definition,
  the conclusion for a theorem. -/
  full : Expr
  /-- What is left after the witnesses. -/
  body : Expr
  params : Nat
  witnesses : Nat
  fields : Nat
  deriving Inhabited

/-- The conjuncts of `e` along the right. -/
partial def spine (e : Expr) : Array Expr :=
  match e.consumeMData.and? with
  | some (a, b) => #[a] ++ spine b
  | none => #[e]

/-- `e` without its leading `∃`s, as binders (name and type) and what is
left, with the binders as loose bound variables. -/
partial def peel (e : Expr) (acc : Array (Name × Expr) := #[]) : Array (Name × Expr) × Expr :=
  match e.consumeMData with
  | .app (.app (.const ``Exists _) ty) (.lam n _ b _) => peel b (acc.push (n, ty))
  | e => (acc, e)

/-- `c` with its first letter in upper case. -/
def capital (s : String) : String :=
  match s.toList with
  | c :: cs => String.ofList (c.toUpper :: cs)
  | [] => s

/-- The parameters of a proposition that it names, in order, with the
parameters their types name. -/
def usedParams (xs : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut used : Std.HashSet FVarId := {}
  for e in es do
    for fv in (collectFVars {} (← instantiateMVars e)).fvarIds do used := used.insert fv
  -- the parameters the used ones' types name, from the last back
  for x in xs.reverse do
    if used.contains x.fvarId! then
      for fv in (collectFVars {} (← inferType x)).fvarIds do used := used.insert fv
  return xs.filter (used.contains ·.fvarId!)

/-- The view of `full` (closed over the parameters `xs`), named `name`. -/
def mkView (id : String) (name source place : Name) (before : Bool) (xs : Array Expr)
    (full : Expr) : MetaM (Option View) := do
  let full ← instantiateMVars full
  let (ws, rest) := peel full
  -- `full` for a definition is `c xs`: peel its unfolding.
  let (ws, rest) ← if ws.isEmpty && rest.and?.isNone then
      pure (peel (← whnfD full))
    else pure (ws, rest)
  let n := (spine rest).size
  if ws.size + n ≤ 1 then return none
  let ps ← usedParams xs #[full]
  let body := (ws.foldr (fun (w, ty) b => Expr.lam w ty b .default) rest)
  return some {
    id, name, source, place, before
    full := ← mkLambdaFVars ps full
    body := ← mkLambdaFVars ps body
    params := ps.size, witnesses := ws.size, fields := n }

/-- Whether constant `c` may have a view: hand-written, public, without
universe parameters. -/
def viewable (env : Environment) (c : Name) : Bool :=
  !FragileLint.generatedConst env c && !isPrivateName c && !c.isInternal &&
    match env.find? c with
    | some ci => ci.levelParams.isEmpty
    | none => false

/-- The last component of a view's name: `Facts` (`StepFacts` for a case),
or `Fields` when `c` already has a component `Facts` (Lean refuses a name with
a namespace twice). -/
def suffix (c : Name) (word : String) : Name :=
  let base := if c.components.any (·.toString == "Facts") then "Fields" else "Facts"
  Name.mkSimple (word ++ base)

/-- The views of constant `c`: one per pattern-matching case of a `Prop`
definition, the body of one without cases, the conclusion of a theorem (or of
a projection, written next to its structure). -/
def viewsOf (c : Name) : MetaM (Array View) := do
  let env ← getEnv
  unless viewable env c do return #[]
  let some ci := env.find? c | return #[]
  let place := if env.isProjectionFn c then c.getPrefix else c
  match ci with
  | .defnInfo v =>
    let isPropDef ← forallTelescope v.type fun _ r => return r.isProp
    unless isPropDef do return #[]
    let eqns ← try getEqnsFor? c catch _ => pure none
    match eqns with
    | some eqs =>
      if eqs.size > 1 then
        let mut out := #[]
        for i in [:eqs.size] do
          let eq := eqs[i]!
          let some eci := (← getEnv).find? eq | continue
          let view? ← forallTelescope eci.type fun xs eqn => do
            let some (_, lhs, _) := eqn.eq? | return none
            -- a case with conditions (a fall-through pattern) has no view
            for x in xs do
              if ← isProp (← inferType x) then return none
            let ctor? := lhs.getAppArgs.findSome? fun a =>
              match a.getAppFn.constName? with
              | some n => if (env.find? n).any (·.isCtor) then some n else none
              | none => none
            let some ctor := ctor? | return none
            let word := capital (ctor.componentsRev.head!.toString)
            mkView s!"{c}#{i}" (c ++ suffix c word) c place false xs lhs
          if let some view := view? then out := out.push view
        return out
      else body c place
    | none => body c place
  | _ =>
    unless ← isProp ci.type do return #[]
    forallTelescope ci.type fun xs concl => do
      let view? ← mkView c.toString (c ++ suffix c "") c place true xs concl
      return view?.toArray
where
  body (c place : Name) : MetaM (Array View) := do
    let some ci := (← getEnv).find? c | return #[]
    forallTelescope ci.type fun xs _ => do
      let view? ← mkView c.toString (c ++ suffix c "") c place false xs (mkAppN (.const c []) xs)
      return view?.toArray

/-- How `ty` is an instance of `view`: `full` (the whole proposition) or
`body` (after its witnesses), or not at all. -/
def matchView (view : View) (ty : Expr) : MetaM (Option String) := do
  let ty ← instantiateMVars ty
  let saved ← saveState
  let (_, _, full) ← lambdaMetaTelescope view.full (some view.params)
  if ← withReducible (isDefEq ty full) then
    restoreState saved
    return some "full"
  restoreState saved
  if view.witnesses > 0 then
    let (_, _, body) ← lambdaMetaTelescope view.body (some (view.params + view.witnesses))
    if ← withReducible (isDefEq ty body) then
      restoreState saved
      return some "body"
    restoreState saved
  return none

end FragileFix
