import Lean

/-!
What a shape touches, from the command's info trees: the type of the term at
a source range, the constant a name was resolved to, and where a constant
comes from (the generated translation or hand-written Lean).
-/

open Lean Elab Meta

namespace FragileLint

/-- A tactic as the info trees recorded it: its goals and metavariable
contexts before and after. -/
structure Tactic where
  before : List MVarId
  after : List MVarId
  mctxBefore : MetavarContext
  mctxAfter : MetavarContext

/-- The term infos of a command, by the source range they were made for
(the first in tree order, the outermost, for each range). -/
structure Index where
  terms : Std.HashMap (Nat × Nat) (ContextInfo × TermInfo) := {}
  /-- Every constant named in the source: name, and the syntax naming it. -/
  refs : Array (Name × Syntax) := #[]
  /-- A context of the command, for resolving names the trees do not hold. -/
  ctx? : Option ContextInfo := none
  /-- Each tactic, by its source range (the first in tree order for each
  range). -/
  tactics : Std.HashMap (Nat × Nat) Tactic := {}

/-- The canonical source range of `stx`, as byte offsets. -/
def rangeOf? (stx : Syntax) : Option (Nat × Nat) :=
  stx.getRange? (canonicalOnly := true) |>.map fun r => (r.start.byteIdx, r.stop.byteIdx)

/-- The index of the info trees `trees`. -/
def index (trees : PersistentArray InfoTree) : Index := Id.run do
  let mut out : Index := {}
  for tree in trees do
    out := tree.foldInfo (init := out) fun ci info acc =>
      let acc := if acc.ctx?.isNone then { acc with ctx? := some ci } else acc
      match info with
      | .ofTermInfo ti =>
        match rangeOf? ti.stx with
        | none => acc
        | some r =>
          let acc := if acc.terms.contains r then acc
            else { acc with terms := acc.terms.insert r (ci, ti) }
          match ti.expr.consumeMData with
          | .const n _ => if ti.stx.isIdent then { acc with refs := acc.refs.push (n, ti.stx) } else acc
          | _ => acc
      | .ofFieldInfo fi =>
        if (rangeOf? fi.stx).isSome then { acc with refs := acc.refs.push (fi.projName, fi.stx) }
        else acc
      | .ofTacticInfo ti =>
        match rangeOf? ti.stx with
        | some r =>
          if acc.tactics.contains r then acc
          else
            let t : Tactic := { before := ti.goalsBefore, after := ti.goalsAfter,
                                mctxBefore := ti.mctxBefore, mctxAfter := ti.mctxAfter }
            { acc with tactics := acc.tactics.insert r t }
        | none => acc
      | _ => acc
  return out

/-- The expression elaborated at `stx`, as the info trees recorded it (no
metavariable instantiated). -/
def exprAt? (ix : Index) (stx : Syntax) : Option Expr := do
  let r ← rangeOf? stx
  let (_, ti) ← ix.terms[r]?
  return ti.expr.consumeMData

/-- The tactic `stx` as the info trees recorded it. -/
def tacticAt? (ix : Index) (stx : Syntax) : Option Tactic := do
  ix.tactics[(← rangeOf? stx)]?

/-- The goals before and after the tactic `stx`. -/
def goalsAt? (ix : Index) (stx : Syntax) : Option (List MVarId × List MVarId) :=
  (tacticAt? ix stx).map fun t => (t.before, t.after)

/-- The type of the term at `stx`, with what its metavariables were assigned. -/
def typeAt? (ix : Index) (stx : Syntax) : IO (Option Expr) := do
  let some r := rangeOf? stx | return none
  let some (ci, ti) := ix.terms[r]? | return none
  try
    ci.runMetaM ti.lctx do
      return some (← instantiateMVars (← inferType ti.expr))
  catch _ => return none

/-- The type of goal `g` in `mctx`, with what its metavariables were assigned. -/
def goalType? (mctx : MetavarContext) (g : MVarId) : Option Expr :=
  (mctx.findDecl? g).map fun d => (instantiateMVarsCore mctx d.type).1

/-- The head constant of a type, without unfolding it (`ReopenBody s s'` is
`ReopenBody`; `a ∧ b` is `And`). -/
def headOf (ty : Expr) : Name :=
  ty.consumeMData.getAppFn.constName?.getD .anonymous

/-- The head constant of the type of the term elaborated at `stx`: its
expected type when the elaborator had one, else its inferred type. -/
def typeHeadAt (ix : Index) (stx : Syntax) : IO Name := do
  let some r := rangeOf? stx | return .anonymous
  let some (ci, ti) := ix.terms[r]? | return .anonymous
  try
    ci.runMetaM ti.lctx do
      let ty ← match ti.expectedType? with
        | some t => pure t
        | none => inferType ti.expr
      let ty ← instantiateMVars ty
      let h := headOf ty
      if h.isAnonymous then
        return headOf (← instantiateMVars (← inferType ti.expr))
      return h
  catch _ => return .anonymous

/-- The head constant of the type of the term at `stx` (its inferred type). -/
def inferredHeadAt (ix : Index) (stx : Syntax) : IO Name := do
  let some r := rangeOf? stx | return .anonymous
  let some (ci, ti) := ix.terms[r]? | return .anonymous
  try
    ci.runMetaM ti.lctx do
      return headOf (← instantiateMVars (← inferType ti.expr))
  catch _ => return .anonymous

/-- The constant `id` names: from the info trees, else by resolving the name
in the command's scope. -/
def constAt (ix : Index) (id : Syntax) : IO Name := do
  if let some r := rangeOf? id then
    if let some (_, ti) := ix.terms[r]? then
      if let .const n _ := ti.expr.consumeMData then return n
  let some ci := ix.ctx? | return .anonymous
  try ci.runCoreM (resolveGlobalConstNoOverload id)
  catch _ => return .anonymous

/-- Whether a module is generated: the Aeneas translation and the pz
modules, whose names start with `Fictionet`. -/
def generatedModule (mod : Name) : Bool :=
  mod.getRoot.toString.startsWith "Fictionet"

/-- Whether `n` is declared in a generated module. -/
def generatedConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => generatedModule env.header.moduleNames[i.toNat]!
  | none => false

/-- Whether `n` is a function of the generated translation: a definition of a
generated module that is not a structure projection or an auxiliary
definition. -/
def translatedFunction (env : Environment) (n : Name) : Bool :=
  generatedConst env n && !env.isProjectionFn n && !isAuxRecursor env n && !n.isInternal &&
    match env.find? n with
    | some (.defnInfo _) => true
    | _ => false

/-- The Aeneas loop `n` names, if any: `n` itself or its prefix up to a
component ending in `_loop` or `_loop<k>` (`f_loop`, `f_loop0.spec`), when
that loop is a generated constant. -/
def loopOf? (env : Environment) (n : Name) : Option Name :=
  let rec go : Name → Option Name
    | .anonymous => none
    | p@(.str q s) =>
      let t := String.ofList (s.toList.reverse.dropWhile Char.isDigit).reverse
      if t.endsWith "_loop" && generatedConst env p then some p else go q
    | .num q _ => go q
  go n

/-- Whether `n` is a structure of the generated translation (a native record). -/
def nativeRecord (env : Environment) (n : Name) : Bool :=
  generatedConst env n && isStructure env n

end FragileLint
