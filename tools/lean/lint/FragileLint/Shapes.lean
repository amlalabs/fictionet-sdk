import Lean

/-!
The fragile shapes as they are written: one walk over a command's syntax.

The walk finds each shape where the source writes it. What each one touches
(the definition a projection chain reads, the record a literal builds, the
constant an `unfold` names) needs the elaborator; `FragileLint.Resolve`
looks it up in the command's info trees.
-/

open Lean

namespace FragileLint

/-- The longest projection chain allowed. -/
def maxDepth : Nat := 3
/-- The most slots a constructor or tuple pattern may have. -/
def maxSlots : Nat := 4
/-- The most top-level conjuncts a proposition may have. -/
def maxConjuncts : Nat := 4
/-- The most lines a hand-written file may have. -/
def maxLines : Nat := 1000

/-- A shape found in the syntax, before its names are resolved. -/
inductive Shape where
  /-- `e.2.2.1`: a chain of `depth` numeric projections read from `base`. -/
  | proj (stx base : Syntax) (depth : Nat)
  /-- `⟨a, b, …⟩` with `slots` slots, a nested constructor in the last slot
  counted in. -/
  | anon (stx : Syntax) (slots : Nat)
  /-- An `rcases`, `obtain` or `rintro` tuple pattern with `slots` slots, a
  nested tuple in the last slot counted in. -/
  | pattern (stx : Syntax) (slots : Nat)
  /-- A name given to `unfold` or `delta`, in a `simp` lemma list, or as a
  `rw` rule; `tactic` is which. -/
  | unfold (ident : Syntax) (tactic : String)
  /-- `{ f := … }`: a structure instance with no `with` source. -/
  | literal (stx : Syntax)
  /-- `set_option` of a resource limit, `unlock_limits`, `run_cmd`,
  `run_elab`, `run_meta`, or a tactic configuration raising a step limit. -/
  | limit (stx : Syntax) (opt : Name)
  deriving Inhabited

/-- The options that raise Lean's resource limits or skip a check:
`maxHeartbeats`, `maxRecDepth`, `maxSynthPendingDepth`,
`debug.skipKernelTC`, every `synthInstance.*` option, and every option of
this lint (`fragile.*`, `weak.fragile.*`): a file must not switch it. -/
def limitOptions : List Name :=
  [`maxHeartbeats, `maxRecDepth, `maxSynthPendingDepth, `debug.skipKernelTC]

/-- Whether `set_option opt` raises a limit or skips a check. -/
def raisesLimit (opt : Name) : Bool :=
  limitOptions.contains opt || (`synthInstance).isPrefixOf opt ||
    (`fragile).isPrefixOf opt || (`weak.fragile).isPrefixOf opt

/-- The configuration fields that raise a tactic's step limit (`simp`,
`dsimp`, `simp_all`, `grind` and the rest), written as a configuration item
(`(maxSteps := n)`, `+maxSteps`) or as a field of `(config := { ... })`, or
set in meta code (`{ cfg with maxSteps := n }`). -/
def limitFields : List Name := [`maxSteps]

/-- The meta functions that change the options or the scope of the code
they run, or reset the heartbeat count: an elaborator, a macro's helper or an
`#eval` calling one raises a limit with no `set_option` in sight. -/
def limitChangers : List Name :=
  [``Lean.Elab.Command.modifyScope, ``Lean.Elab.Command.withScope,
   ``Lean.Elab.Command.State.scopes, ``Lean.Elab.Command.Scope.opts,
   ``Lean.MonadWithOptions.withOptions, ``Lean.Core.withOptionsUnrestricted,
   ``Lean.withSetOption, ``Lean.withSetOptionByName, ``Lean.withAtLeastMaxRecDepth,
   ``Lean.Core.withCurrHeartbeats, ``IO.addHeartbeats, ``IO.setNumHeartbeats,
   ``Lean.Core.Context.Cold.options,
   ``Lean.Options.insert, ``Lean.Options.set, ``Lean.Options.setBool, ``Lean.Option.set,
   ``Lean.Option.setIfNotSet, ``Lean.KVMap.insert, ``Lean.KVMap.set, ``Lean.KVMap.setNat,
   ``Lean.KVMap.setBool, ``Lean.KVMap.setInt, ``Lean.KVMap.setString, ``Lean.KVMap.setName,
   ``Lean.KVMap.setSyntax, ``Lean.Elab.elabSetOption, ``Lean.Elab.Command.elabSetOption,
   ``Lean.Elab.Term.elabSetOption, ``Lean.Elab.Tactic.elabSetOption]

/-- Whether the constant `n` changes the options, the scope or a resource
limit: one of `limitChangers`, or, declared in Lean's own library or in this
lint, a name ending in a limit option (`Lean.maxHeartbeats`, the context
field `Lean.Core.Context.Cold.maxHeartbeats`, `Lean.Meta.synthInstance.maxSize`,
`FragileLint.fragile.enabled`), in a step limit field (`limitFields`: the
configuration field `Lean.Meta.Simp.Config.maxSteps`) or `initHeartbeats`. -/
def changesLimit (env : Environment) (n : Name) : Bool :=
  limitChangers.contains n ||
    (match env.getModuleIdxFor? n with
      | some i => [`Init, `Std, `Lean, `FragileLint].contains
          env.header.moduleNames[i.toNat]!.getRoot
      | none => false) &&
    ((match n with
        | .str _ s => s == "initHeartbeats" || limitFields.contains (.mkSimple s)
        | _ => false) ||
      -- each suffix of `n`: `c`, `b.c`, `a.b.c`
      (n.components.reverse.foldl (init := (Name.anonymous, false)) fun (suffix, hit) c =>
        (c ++ suffix, hit || raisesLimit (c ++ suffix))).2)

/-- The commands that run meta code the file writes: it can change the
options or the scope, so hand-written Lean must not use them. -/
def metaCommands : List (SyntaxNodeKind × Name) :=
  [(`Lean.runCmd, `run_cmd), (`Lean.runElab, `run_elab), (`Lean.runMeta, `run_meta)]

/-- The configuration item or structure field `stx`, when its field name is
one of `limitFields`. -/
def limitField? (stx : Syntax) : Option Name :=
  let k := stx.getKind.toString
  if k.endsWith "configItem" || k.endsWith "ConfigItem" ||
      stx.getKind == `Lean.Parser.Term.structInstField then
    match stx.find? (·.isIdent) with
    | some id => if limitFields.contains id.getId then some id.getId else none
    | none => none
  else none

/-- The syntax kinds the walk reads. -/
def projKind : SyntaxNodeKind := `Lean.Parser.Term.proj
def anonKind : SyntaxNodeKind := `Lean.Parser.Term.anonymousCtor
def tupleKind : SyntaxNodeKind := `Lean.Parser.Tactic.rcasesPat.tuple
def structInstKind : SyntaxNodeKind := `Lean.Parser.Term.structInst
def explicitKind : SyntaxNodeKind := `Lean.Parser.Term.explicit
def simpLemmaKind : SyntaxNodeKind := `Lean.Parser.Tactic.simpLemma
def rwRuleKind : SyntaxNodeKind := `Lean.Parser.Tactic.rwRule
def unlockKind : SyntaxNodeKind := `Lean.Parser.Command.unlock_limits
def obtainKind : SyntaxNodeKind := `Lean.Parser.Tactic.obtain
def rcasesKind : SyntaxNodeKind := `Lean.Parser.Tactic.rcases

def unfoldKinds : List (SyntaxNodeKind × String) :=
  [(`Lean.Parser.Tactic.unfold, "unfold"), (`Lean.Parser.Tactic.delta, "delta"),
   (`Lean.Parser.Tactic.Conv.unfold, "unfold"), (`Lean.Parser.Tactic.Conv.delta, "delta")]

def setOptionKinds : List SyntaxNodeKind :=
  [`Lean.Parser.Command.set_option, `Lean.Parser.Term.set_option,
   `Lean.Parser.Tactic.set_option]

/-- The items of a separated list, whether `stx` is the list itself or a
node whose one argument is the list. -/
def items (stx : Syntax) : Array Syntax :=
  if stx.getNumArgs == 1 && stx[0].getKind == nullKind then stx[0].getSepArgs
  else stx.getSepArgs

/-- The chain of numeric projections ending at `stx`, and the term it starts
from. -/
partial def projChain (stx : Syntax) : Nat × Syntax :=
  if stx.getKind == projKind && (stx[2].isFieldIdx?).isSome then
    let (d, base) := projChain stx[0]
    (d + 1, base)
  else (0, stx)

/-- The slots of an anonymous constructor: its terms, with a constructor in
the last place counted as more slots of this one (`⟨a, ⟨b, c⟩⟩` has 3). -/
partial def anonSlots (stx : Syntax) : Nat :=
  let els := stx[1].getSepArgs
  match els.back? with
  | some last => if last.getKind == anonKind then els.size - 1 + anonSlots last else els.size
  | none => 0

/-- The tuple a pattern item is, when it is a tuple and nothing else (no
alternatives, no type ascription). -/
def tupleOf? (lo : Syntax) : Option Syntax :=
  if lo.getKind == tupleKind then some lo
  else
    let pats := items lo[0]
    if lo[1].getNumArgs == 0 && pats.size == 1 && pats[0]!.getKind == tupleKind then
      some pats[0]!
    else none

/-- The slots of a tuple pattern, a tuple in the last place counted in. -/
partial def tupleSlots (stx : Syntax) : Nat :=
  let els := stx[1].getSepArgs
  match els.back? with
  | some last =>
    match tupleOf? last with
    | some t => els.size - 1 + tupleSlots t
    | none => els.size
  | none => 0

/-- The constant name a lemma or rule term gives, when it is a bare name
(`f` or `@f`). -/
def nameOf? (t : Syntax) : Option Syntax :=
  if t.isIdent then some t
  else if t.getKind == explicitKind && t[1].isIdent then some t[1]
  else none

/-- Every shape in `stx`. A constructor or tuple in the last place of
another is part of it, not a shape of its own (`tail`). -/
partial def walk (stx : Syntax) (tail : Bool := false) : StateM (Array Shape) Unit := do
  let k := stx.getKind
  if k == projKind && (stx[2].isFieldIdx?).isSome then
    let (d, base) := projChain stx
    modify (·.push (.proj stx base d))
    walk base
    return
  if k == anonKind then
    unless tail do modify (·.push (.anon stx (anonSlots stx)))
    let els := stx[1].getSepArgs
    for i in [:els.size] do
      let el := els[i]!
      walk el (tail := i + 1 == els.size && el.getKind == anonKind)
    return
  if k == tupleKind then
    unless tail do modify (·.push (.pattern stx (tupleSlots stx)))
    let els := stx[1].getSepArgs
    for i in [:els.size] do
      let el := els[i]!
      match (if i + 1 == els.size then tupleOf? el else none) with
      | some t => walk t (tail := true)
      | none => walk el
    return
  for (kind, tactic) in unfoldKinds do
    if k == kind then
      for id in stx[1].getArgs do
        if id.isIdent then modify (·.push (.unfold id tactic))
  if k == simpLemmaKind then
    if let some id := nameOf? stx[stx.getNumArgs - 1] then modify (·.push (.unfold id "simp"))
  if k == rwRuleKind then
    if let some id := nameOf? stx[1] then modify (·.push (.unfold id "rw"))
  if k == structInstKind && stx[1].getNumArgs == 0 then
    modify (·.push (.literal stx))
  if setOptionKinds.contains k && raisesLimit stx[1].getId then
    modify (·.push (.limit stx stx[1].getId))
  if let some field := limitField? stx then
    modify (·.push (.limit stx field))
    return
  if k == unlockKind then
    modify (·.push (.limit stx `unlock_limits))
  if let some (_, cmd) := metaCommands.find? (·.1 == k) then
    modify (·.push (.limit stx cmd))
  for a in stx.getArgs do
    walk a

/-- The shapes of a command. -/
def shapes (stx : Syntax) : Array Shape :=
  ((walk stx).run #[]).2

/-- The terms `obtain` and `rcases` destructure, by the position of the
tuple pattern that destructures each. -/
partial def patternTargets (stx : Syntax) : StateM (Array (String.Pos.Raw × Syntax)) Unit := do
  let k := stx.getKind
  if k == obtainKind then
    -- `obtain pat? (: type)? (:= term,+)?`
    let pats := stx[1]
    let vals := stx[3]
    if pats.getNumArgs > 0 && vals.getNumArgs > 0 then
      let alts := items pats[0]
      let terms := vals[1].getSepArgs
      if alts.size == 1 && terms.size == 1 then
        if let some t := tupleOf? alts[0]! then
          if let some p := t.getPos? then modify (·.push (p, terms[0]!))
  if k == rcasesKind then
    -- `rcases target,* (with pat)?`
    let targets := stx[1].getSepArgs
    let withPat := stx[2]
    if targets.size == 1 && withPat.getNumArgs > 0 then
      if let some t := tupleOf? withPat[1] then
        if let some p := t.getPos? then
          let target := targets[0]!
          modify (·.push (p, target[target.getNumArgs - 1]))
  for a in stx.getArgs do
    patternTargets a

/-- The declaration identifiers of a command (`def x`, `theorem y`, …). -/
partial def declIds (stx : Syntax) : Array Syntax :=
  if stx.getKind == `Lean.Parser.Command.declId then #[stx[0]]
  else if stx.getKind == `Lean.Parser.Command.declaration || stx.getKind == nullKind ||
      stx.getKind == `Lean.Parser.Command.in || stx.getKind == `Lean.Parser.Command.mutual then
    stx.getArgs.flatMap declIds
  else if (stx.getKind.toString.splitOn "Lean.Parser.Command.").length > 1 then
    -- the declaration bodies (`def`, `theorem`, …): their identifier is an argument
    stx.getArgs.filterMap fun a =>
      if a.getKind == `Lean.Parser.Command.declId then some a[0] else none
  else #[]

end FragileLint
