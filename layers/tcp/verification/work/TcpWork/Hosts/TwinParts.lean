import Lean

/-! # Named parts of a counted twin

`twin_parts f | p₁ := sel₁ | …` names pieces of the twin `f`'s body, so a
work bound can be proved a piece at a time, each piece in a theorem of its
own. Each selector picks binds of the body: `after g` a bind whose action
calls `g`, `after_match x` a bind whose action is a `match` on the variable
`x` answering a tuple. The continuation of each bind it picks, closed over
the variables it reads (in the order they are bound), becomes the definition
`f.pᵢ`, irreducible, with `f.pᵢ.eq : ∀ xs, f.pᵢ xs = <the continuation>`;
picked binds whose continuations are the same up to names share one part.
The parts are made in order, so a later part's text reads an earlier one's
name. `f.folded : ∀ args, f args = <the body, each picked continuation
replaced by its part>` holds by definition (both are the twin's own text);
a proof rewrites with it and bounds each part by the part's own theorem. -/

open Lean Meta Elab Command

namespace TcpWork

/-- The action and the continuation of a bind of a counted twin. -/
def bindParts? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity `Counted.C.bind 4 then some (e.getArg! 2, e.getArg! 3)
  else if e.isAppOfArity `Bind.bind 6 then some (e.getArg! 4, e.getArg! 5)
  else none

/-- Which binds a part takes the continuation of. -/
inductive PartSel where
  /-- A bind whose action calls the constant. -/
  | after (g : Name)
  /-- A bind whose action is a `match` on the variable named so, answering a tuple. -/
  | afterMatch (x : Name)

/-- Whether `e` is a bind `sel` picks. -/
def PartSel.picks (sel : PartSel) (e : Expr) : MetaM Bool := do
  let some (m, _) := bindParts? e | return false
  match sel with
  | .after g => return m.getAppFn.isConstOf g
  | .afterMatch x =>
    let some info := isMatcherAppCore? (← getEnv) m | return false
    let some d := m.getAppArgs[info.getFirstDiscrPos]? | return false
    unless d.isFVar do return false
    unless (← d.fvarId!.getDecl).userName.eraseMacroScopes == x do return false
    let ty := (← instantiateMVars (← inferType m)).headBeta
    unless ty.isAppOfArity `Counted.C 1 do return false
    return (← whnfR ty.appArg!).isAppOf ``Prod

/-- The free variables `e` reads and those their types read, in the order of
the local context. -/
def closedOver (e : Expr) : MetaM (Array Expr) := do
  let mut todo := (collectFVars {} e).fvarIds
  let mut seen : Std.HashSet FVarId := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let d ← x.getDecl
    if d.isLet then throwError "twin_parts: the part reads the let variable {d.userName}"
    todo := todo ++ (collectFVars {} (← instantiateMVars d.type)).fvarIds
  let lctx ← getLCtx
  let xs := seen.toArray.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index
  return xs.map mkFVar

structure FoldState where
  /-- The parts made so far, with their closed values. -/
  parts : Array (Name × Expr) := #[]

/-- `e` with the continuation of each bind `sel` picks replaced by its part,
named `base` (`base_2`, … for a part that differs). -/
partial def foldPicked (sel : PartSel) (base : Name) (lvls : List Name) (e : Expr) :
    StateRefT FoldState MetaM Expr := do
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      mkLambdaFVars #[x] (← foldPicked sel base lvls (b.instantiate1 x))
  | .letE n t v b nd =>
    let v' ← foldPicked sel base lvls v
    withLetDecl n t v' (nondep := nd) fun x => do
      mkLetFVars #[x] (← foldPicked sel base lvls (b.instantiate1 x)) (usedLetOnly := false)
  | .mdata d b => return .mdata d (← foldPicked sel base lvls b)
  | .proj s i b => return .proj s i (← foldPicked sel base lvls b)
  | .app .. =>
    if ← sel.picks e then
      let some (_, k) := bindParts? e | unreachable!
      let xs ← closedOver k
      let value ← instantiateMVars (← mkLambdaFVars xs k)
      let st ← get
      let name ← match st.parts.find? (·.2 == value) with
        | some (n, _) => pure n
        | none => do
          let n := if st.parts.isEmpty then base
            else base.appendAfter s!"_{st.parts.size + 1}"
          let type ← instantiateMVars (← inferType value)
          addDecl <| .defnDecl
            { name := n, levelParams := lvls, type := type, value := value
              hints := .regular 0, safety := .safe }
          setReducibilityStatus n .irreducible
          let us := lvls.map mkLevelParam
          let eqType ← lambdaTelescope value fun ys _ => do
            -- `ys` covers the closed-over variables and, when the continuation is
            -- itself a lambda, its argument too; state the equation over the former.
            let ys := ys[:xs.size].toArray
            mkForallFVars ys (← mkEq (mkAppN (.const n us) ys) (value.beta ys))
          let eqValue ← lambdaTelescope value fun ys _ => do
            let ys := ys[:xs.size].toArray
            mkLambdaFVars ys (← mkEqRefl (mkAppN (.const n us) ys))
          addDecl <| .thmDecl
            { name := n ++ `eq, levelParams := lvls, type := eqType, value := eqValue }
          modify fun s => { s with parts := s.parts.push (n, value) }
          logInfo m!"{n} : {type}"
          pure n
      let action ← foldPicked sel base lvls (e.getArg! (e.getAppNumArgs - 2))
      let args := e.getAppArgs
      let args := args.set! (args.size - 2) action
      let args := args.set! (args.size - 1) (mkAppN (.const name (lvls.map mkLevelParam)) xs)
      return mkAppN e.getAppFn args
    else
      e.withApp fun f args => do
        return mkAppN (← foldPicked sel base lvls f) (← args.mapM (foldPicked sel base lvls))
  | _ => return e

syntax twinPart := " | " ident " := " (&"after_match " <|> &"after ") ident

/-- See the module doc. -/
elab "twin_parts " f:ident ps:twinPart* : command => liftTermElabM do
  let fn ← realizeGlobalConstNoOverloadWithInfo f
  let info ← getConstInfoDefn fn
  let lvls := info.levelParams
  let mut sels : Array (Name × PartSel) := #[]
  for p in ps do
    match p with
    | `(twinPart| | $n:ident := after_match $x:ident) =>
      sels := sels.push (fn ++ n.getId, .afterMatch x.getId)
    | `(twinPart| | $n:ident := after $g:ident) =>
      sels := sels.push (fn ++ n.getId, .after (← realizeGlobalConstNoOverloadWithInfo g))
    | _ => throwUnsupportedSyntax
  let folded ← lambdaTelescope info.value fun params body => do
    let mut body := body
    for (n, sel) in sels do
      let (b, st) ← (foldPicked sel n lvls body).run {}
      if st.parts.isEmpty then throwError "twin_parts: {n} picks no bind"
      body := b
    let us := lvls.map mkLevelParam
    let type ← mkForallFVars params (← mkEq (mkAppN (.const fn us) params) body)
    let value ← mkLambdaFVars params (← mkEqRefl (mkAppN (.const fn us) params))
    return (type, value)
  addDecl <| .thmDecl
    { name := fn ++ `folded, levelParams := lvls, type := folded.1, value := folded.2 }

end TcpWork
