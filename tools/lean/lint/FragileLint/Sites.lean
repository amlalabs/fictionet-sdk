import FragileLint.Shapes
import FragileLint.Resolve
import FragileLint.Chains
import FragileLint.Restated
import FragileLint.Opaque

/-!
The sites of a command: each shape with what it touches, and whether the
lint refuses it.

The rules (the generated libraries do not load the plugin):

- `projection`: a numeric projection chain longer than 3;
- `slots`: an anonymous constructor, or an `rcases`/`obtain`/`rintro` tuple,
  with more than 4 slots; and (shapes `read` and `build`, `FragileLint.Chains`)
  a hypothesis read, or a goal built, by position in more than 4 slots across
  a chain of smaller pieces;
- `unfold`: `unfold`, `delta`, a `simp` lemma or a `rw` rule naming a
  translated function, outside an `Effect/` folder; and (shape `rfl`) `rfl`,
  `Eq.refl`, `decide` or `eq_refl` closing a goal that names one and needs
  its body: the goal does not close with every translated function kept
  opaque (`FragileLint.Opaque`; a constant on both sides is not unfolded);
- `loop`: an Aeneas loop (`*_loop`) named outside an `Effect/` folder;
- `literal`: a structure instance with no `with` source, or an anonymous
  constructor, of a native record;
- `conjunction`: a Prop definition, a theorem statement, or a hypothesis of
  either, with more than 4 top-level `∧` conjuncts;
- `limit`: `set_option` of `maxHeartbeats`, `maxRecDepth`,
  `maxSynthPendingDepth`, `debug.skipKernelTC`, any `synthInstance.*`
  option or any of this lint's own options (`fragile.*`: a file must not
  switch the lint) (as a command, with `in`, in a term or in a tactic block),
  `unlock_limits`, a tactic configuration setting `maxSteps`, `run_cmd`,
  `run_elab` or `run_meta`, and (shape `meta`) naming a meta function that
  changes the options or the scope (`modifyScope`, `withOptions`,
  `Options.set`, …; `changesLimit`), so no elaborator, macro helper or
  `#eval` of the file raises a limit. Unlike the other rules it is always on
  (`FragileLint.lean`);
- `restated`: a theorem whose statement is that of a shared lemma of
  `crates/base/codec` or `crates/base/core` the file imports (`FragileLint.Restated`). It
  is an error where `fragile.restated` is set (a package with no copies
  left), or where `fragile.strict` is;
- `step-import` and `length` are module checks (`FragileLint.Module`).

The sites of the rules added after packages had switched the lint on (the
chain sites of `slots` and the `rfl` sites of `unfold`) are `strict`: they are
errors only where `fragile.strict` is set too (`FragileLint.lean`).

The inventory also lists the sites under the limits (every projection chain,
every constructor and tuple of 2 or more slots, every conjunction of 2 or
more), and `uses`: every constant of the generated translation the source
names.
-/

open Lean Elab Meta Command

namespace FragileLint

/-- One site. -/
structure Site where
  rule : String
  /-- The form within the rule (`proj`, `anon`, `pattern`, `unfold`, `simp`,
  `rw`, `delta`, `structInst`, `definition`, `statement`, `hypothesis`, …). -/
  shape : String
  ref : Syntax
  /-- What it touches: the type a chain reads or a constructor builds, the
  constant named, the declaration. -/
  name : Name := .anonymous
  /-- Depth, slots, conjuncts or lines. -/
  size : Nat := 0
  refused : Bool
  message : String := ""
  /-- A site of a rule added after packages switched the lint on: an error
  only where `fragile.strict` is set. -/
  strict : Bool := false
  deriving Inhabited

/-- Whether module `mod` lives in a folder named `dir` of its package (its
name has that component). -/
def inFolder (mod : Name) (dir : String) : Bool :=
  mod.components.dropLast.any (·.toString == dir)

/-- The top-level conjuncts of `e`, through `∧` only. -/
partial def conjuncts (e : Expr) : Nat :=
  match e.consumeMData.and? with
  | some (a, b) => conjuncts a + conjuncts b
  | none => 1

def conjMessage (shape : String) (decl : Name) (n : Nat) : String :=
  s!"fragile proof (conjunction): the {shape} of {decl} has {n} conjuncts (more than {maxConjuncts}); make it a structure with named fields"

/-- The conjunction sites of declaration `decl`: its hypotheses, and its
statement (a theorem) or its body (a Prop definition). -/
def conjSites (decl : Name) (ref : Syntax) : MetaM (Array Site) := do
  let some ci := (← getEnv).find? decl | return #[]
  let mut out := #[]
  let site (shape : String) (n : Nat) : Site :=
    { rule := "conjunction", shape, ref, name := decl, size := n,
      refused := n > maxConjuncts, message := conjMessage shape decl n }
  let hyps ← forallTelescope ci.type fun xs body => do
    let mut hs := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then hs := hs.push (conjuncts (← instantiateMVars t))
    return (hs, body)
  for n in hyps.1 do
    if n > 1 then out := out.push (site "hypothesis" n)
  match ci with
  | .thmInfo _ =>
    let n := conjuncts hyps.2
    if n > 1 then out := out.push (site "statement" n)
  | .defnInfo v =>
    if hyps.2.isProp then
      let n ← lambdaTelescope v.value fun _ b => return conjuncts b
      if n > 1 then out := out.push (site "definition" n)
  | _ => pure ()
  return out

/-- The declarations a command declares, by its identifiers. -/
def declsOf (env : Environment) (ns : Name) (stx : Syntax) : Array (Name × Syntax) :=
  (declIds stx).filterMap fun id =>
    let n := id.getId
    let candidates := [ns ++ n, n.replacePrefix `_root_ .anonymous, mkPrivateName env (ns ++ n),
      mkPrivateName env n]
    candidates.find? (env.contains ·) |>.map (·, id)

/-- A site. -/
def site (rule shape : String) (ref : Syntax) (name : Name) (size : Nat) (refused : Bool)
    (message : String) : Site :=
  { rule, shape, ref, name, size, refused, message }

/-- The terms and tactics that close a goal by evaluation, the goal each
closes, and whether it still closes with every translated function opaque
(`closesOpaque`): `rfl`, `Eq.refl x`, `Iff.rfl`, `HEq.rfl` (by the type the
term was elaborated against), and the tactics `rfl`, `decide`, `eq_refl` (by
the goal before them). -/
partial def evaluations (ix : Index) (stx : Syntax) :
    StateT (Array (Syntax × Expr × Bool)) IO Unit := do
  let k := stx.getKind
  if k == `Lean.Parser.Tactic.tacticRfl || k == `Lean.Parser.Tactic.decide ||
      k == `Lean.Parser.Tactic.eqRefl then
    if let some t := tacticAt? ix stx then
      if let some g := t.before.head? then
        if let some ty := goalType? t.mctxBefore g then
          let closes ← match ix.ctx? with
            | some ci => safely <| ci.runMetaM {} do
                setMCtx t.mctxBefore
                g.withContext (closesOpaque (← g.getType))
            | none => pure false
          modify (·.push (stx, ty, closes))
    return
  let term? : Option Syntax :=
    if stx.isIdent then some stx
    else if k == `Lean.Parser.Term.app && stx[0].isIdent then some stx[0]
    else none
  if let some id := term? then
    if let some e := exprAt? ix id then
      if [``rfl, ``Eq.refl, ``Iff.rfl, ``HEq.rfl].contains (e.getAppFn.constName?.getD .anonymous) then
        if let some r := rangeOf? stx then
          if let some (ci, ti) := ix.terms[r]? then
            let goal? ← (try
                ci.runMetaM ti.lctx do
                  let ty ← match ti.expectedType? with
                    | some ty => pure ty
                    | none => inferType ti.expr
                  let ty ← instantiateMVars ty
                  return some (ty, ← closesOpaque ty)
              catch _ => pure none)
            -- `Eq.refl x` and its head `Eq.refl` start at one place: one site.
            let seen := (← get).any (·.1.getPos? == stx.getPos?)
            if let some (ty, closes) := goal? then
              unless seen do modify (·.push (stx, ty, closes))
  for a in stx.getArgs do evaluations ix a

/-- `" of T"`, or nothing when the type was not resolved. -/
def ofType (word : String) (ty : Name) : String :=
  if ty.isAnonymous then "" else s!" {word} {ty}"

def limitMessage (what : Name) : String :=
  s!"raised limit: {what} in hand-written Lean; make the proof smaller instead of raising the limit"

def literalAdvice : String :=
  "; write `{ x with … }` of a value the code made, or use its frame"

/-- The sites of one command. -/
def commandSites (stx : Syntax) (ix : Index) : CommandElabM (Array Site) := do
  let env ← getEnv
  let inEffect := inFolder (← getMainModule) "Effect"
  let mut out : Array Site := #[]
  let targets := ((patternTargets stx).run #[]).2
  for shape in shapes stx do
    match shape with
    | .proj s base d =>
      let ty ← inferredHeadAt ix base
      out := out.push <| site "projection" "proj" s ty d (d > maxDepth)
        s!"fragile proof (projection): a projection chain of {d} (longer than {maxDepth}){ofType "into" ty}; make it a structure and read the field by name"
    | .anon s n =>
      let ty ← typeHeadAt ix s
      if n > 1 then
        out := out.push <| site "slots" "anon" s ty n (n > maxSlots)
          s!"fragile proof (slots): an anonymous constructor with {n} slots (more than {maxSlots}){ofType "of" ty}; build it with named fields"
      if nativeRecord env ty then
        out := out.push <| site "literal" "anon" s ty 0 true
          (s!"fragile proof (literal): a full construction of the native record {ty}" ++ literalAdvice)
    | .pattern s n =>
      let target := targets.find? (fun (p, _) => some p == s.getPos?) |>.map (·.2)
      let ty ← match target with
        | some t => inferredHeadAt ix t
        | none => pure .anonymous
      if n > 1 then
        out := out.push <| site "slots" "pattern" s ty n (n > maxSlots)
          s!"fragile proof (slots): a pattern with {n} slots (more than {maxSlots}){ofType "of" ty}; read the fields by name"
    | .unfold id tactic =>
      let n ← constAt ix id
      if translatedFunction env n then
        out := out.push <| site "unfold" tactic id n 0 (!inEffect)
          s!"fragile proof (unfold): the translated function {n} is unfolded ({tactic}) outside Effect/; use its @[step] effect lemma"
    | .literal s =>
      let ty ← typeHeadAt ix s
      if nativeRecord env ty then
        out := out.push <| site "literal" "structInst" s ty 0 true
          (s!"fragile proof (literal): a full structure literal of the native record {ty}" ++ literalAdvice)
    | .limit s opt =>
      out := out.push <| site "limit" "set_option" s opt 0 true (limitMessage opt)
  -- Loops, uses and meta code changing a limit: every constant the source names.
  -- The field a step limit field site writes (`(config := { maxSteps := n })`)
  -- is that site, not a second one.
  let limitRanges := out.filterMap fun s =>
    if s.rule == "limit" && limitFields.contains s.name then
      s.ref.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx)
    else none
  let mut seen : Std.HashSet (Name × Nat) := {}
  for (n, id) in ix.refs do
    let pos := (id.getPos?.map (·.byteIdx)).getD 0
    if seen.contains (n, pos) then continue
    seen := seen.insert (n, pos)
    if let some l := loopOf? env n then
      out := out.push <| site "loop" "name" id l 0 (!inEffect)
        s!"fragile proof (loop): the Aeneas loop {l} is named outside Effect/; use its function's effect lemma"
    if generatedConst env n then
      out := out.push <| site "uses" "name" id n 0 false ""
    if changesLimit env n && !limitRanges.any (fun (a, b) => a ≤ pos && pos < b) then
      out := out.push <| site "limit" "meta" id n 0 true (limitMessage n)
  -- Evaluation: `rfl` or `decide` closing a goal that names a translated
  -- function and needs its body (it does not close with them opaque).
  let (_, evals) ← (evaluations ix stx).run #[]
  for (s, ty, closes) in evals do
    if closes then continue
    if let some f := ty.find? (fun e => e.isConst && translatedFunction env e.constName!) then
      let n := f.constName!
      let msg := s!"fragile proof (unfold): the translated function {n} is unfolded (rfl) outside Effect/; use its @[step] effect lemma"
      out := out.push { site "unfold" "rfl" s n 0 (!inEffect) msg with strict := true }
  -- Chains: one hypothesis read, or one goal built, by position in pieces.
  for ch in ← chains stx ix do
    if ch.pieces.size < 2 && !ch.bare then continue
    let n := ch.slots
    let (first, _, _) := ch.pieces[0]!
    let ty ← if ch.kind == "read" then
        inferredHeadAt ix (if first.getKind == projKind then (projChain first).2 else first)
      else typeHeadAt ix first
    let refused := n > maxSlots && !ch.pieces.any (·.2.2)
    let k := ch.pieces.size
    let steps := if k == 1 then "1 step" else s!"{k} steps"
    let msg := if ch.kind == "read" then
        s!"fragile proof (slots): a hypothesis read by position in {n} slots in {steps} (more than {maxSlots}){ofType "of" ty}; read the fields by name"
      else
        s!"fragile proof (slots): a goal built by position in {n} slots in {steps} (more than {maxSlots}){ofType "of" ty}; build it with named fields"
    out := out.push { site "slots" ch.kind first ty n refused msg with strict := true }
  -- Conjunctions: the declarations of the command.
  for (decl, id) in declsOf env (← getCurrNamespace) stx do
    let sites ← liftTermElabM <| try conjSites decl id catch _ => pure #[]
    out := out ++ sites
    -- Restated: a theorem whose statement a shared lemma already has.
    if let some (shared, mod) ← restates? decl then
      out := out.push { site "restated" "statement" id shared 0 true
        s!"fragile proof (restated): {privateToUserName decl} states what {shared} ({mod}) states; delete it and use {shared}" with strict := true }
  return out

end FragileLint
