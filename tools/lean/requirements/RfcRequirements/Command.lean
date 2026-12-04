import Lean
import RfcAcceptance
import RfcRequirements.Text

/-! # The requirement map's commands

A map file declares one RFC, then one row per requirement, then checks the
RFC's list is complete:

```lean
#rfc_document "RFC 768" "rfc768.txt" "lower"
#rfc_requirement "RFC 768" "s5" "<the sentence, verbatim>" => stated UdpProtoSpec.Received
#rfc_requirement "RFC 768" "s9" "<the sentence, verbatim>" => missing
#rfc_requirement "RFC 768" "s12" "<the sentence, verbatim>" => not_applicable "<the RFC's reason>"
#rfc_requirements "RFC 768"
```

`#rfc_document name file mode sections*` reads `rfc/texts/<file>` and finds
its requirements (`Text.lean`): mode `"tagged"` (RFC 9293's IDs), `"table"`
(RFC 1122's summary tables, in the sections listed), `"upper"` (sentences
with an upper-case BCP 14 keyword) or `"lower"` (sentences with must, shall
or should in any case), the last two limited to the sections listed, when
any are.

`#rfc_requirement name id quote => outcome` refuses the row unless:

1. `id` is a requirement of the text, and `quote` is its text, verbatim
   (whitespace runs as one space);
2. no other row has the same `id`;
3. for `stated r₁ r₂ …`: each `rᵢ` resolves to one constant, of an RFC spec
   package (a package under `rfc/`, or one an `rfc/` package requires, as
   `RfcAcceptance` finds them), and that constant is a rule: its type ends in
   `Prop` or `Bool` (a predicate, a structure field that is one, or a
   decision), or it is a constructor or a projection whose type ends in a
   proposition (a clause of an inductive or structure rule). Theorems and
   functions that compute data are refused;
4. for `not_applicable reason`: the reason is not empty.

`#rfc_requirements name` fails when a requirement of the text has no row,
printing the rows to add, and otherwise reports the counts (stated,
missing, not applicable), then every missing requirement with its text,
every inapplicable one with its reason, and every stated one with its rules
and where each is written (`file:line`).

`#rfc_skeleton name` prints a row for each requirement that has none yet,
with its quote, for a person to finish.
-/

open Lean Elab Command Meta

namespace RfcRequirements

/-- What a row says about its requirement. -/
inductive Outcome where
  /-- The rules that state it, each with where it is written. -/
  | stated (rules : Array (Name × String))
  | missing
  | notApplicable (reason : String)
  deriving Inhabited

/-- One row of the map. -/
structure Entry where
  id : String
  quote : String
  outcome : Outcome
  deriving Inhabited

/-- A declared document: its requirements and the rows so far. -/
structure Doc where
  file : String
  reqs : Array Req
  entries : Array Entry := #[]
  deriving Inhabited

initialize docsRef : IO.Ref (Std.HashMap String Doc) ← IO.mkRef {}

declare_syntax_cat rfcOutcome
syntax (name := outcomeStated) "stated" (ppSpace ident)+ : rfcOutcome
syntax (name := outcomeMissing) "missing" : rfcOutcome
syntax (name := outcomeNotApplicable) "not_applicable" ppSpace str : rfcOutcome

syntax (name := rfcDocument) "#rfc_document " str ppSpace str ppSpace str (ppSpace str)* : command
syntax (name := rfcRequirement)
  "#rfc_requirement " str ppSpace str ppIndent(ppLine str) " => " rfcOutcome : command
syntax (name := rfcRequirements) "#rfc_requirements " str : command
syntax (name := rfcSkeleton) "#rfc_skeleton " str : command

/-- The SDK's top folder, from the file being checked. -/
def root : CommandElabM String := do
  let file ← RfcAcceptance.real (← getFileName)
  let some r ← RfcAcceptance.sdkRoot ((file : System.FilePath).parent.getD ".")
    | throwError "{file} is not inside the SDK (no folder above it has rust-toolchain.toml and rfc/)"
  return r

@[command_elab rfcDocument] def elabRfcDocument : CommandElab := fun stx => do
  let name := stx[1].isStrLit?.getD ""
  let file := stx[2].isStrLit?.getD ""
  let mode := stx[3].isStrLit?.getD ""
  let secs := stx[4].getArgs.toList.filterMap (·.isStrLit?)
  let path : System.FilePath := (← root) / "rfc" / "texts" / file
  unless ← path.pathExists do throwError "#rfc_document: {path} is missing"
  let text ← IO.FS.readFile path
  let reqs ← match mode with
    | "tagged" =>
      let (reqs, tableIds) := taggedReqs text
      if tableIds.isEmpty then throwError "#rfc_document: {file} has no tagged summary table"
      pure reqs
    | "table" =>
      match tableReqs text secs with
      | .ok r => pure r
      | .error e => throwError "#rfc_document: {e}"
    | "upper" => pure (sentenceReqs text true secs)
    | "lower" => pure (sentenceReqs text false secs)
    | m => throwError "#rfc_document: unknown mode {m} (tagged, table, upper, lower)"
  if reqs.isEmpty then throwError "#rfc_document: no requirements found in {file}"
  if mode == "upper" || mode == "lower" then
    let ss := sentences text
    for s in secs do
      unless ss.any (underSection ·.section_ s) do
        throwError "#rfc_document: {file} has no section {s}"
  docsRef.modify (·.insert name { file, reqs })

/-- The document a row names. -/
def doc (name : String) : CommandElabM Doc := do
  let some d := (← docsRef.get)[name]? | throwError "{name} is not declared: #rfc_document first"
  return d

/-- Whether a constant is a rule (see the module documentation, check 3). -/
def isRule (c : Name) : MetaM Bool := do
  let info ← getConstInfo c
  -- A field of a structure that is a proposition is declared as a theorem.
  let clause := info matches .ctorInfo _ || (← getEnv).isProjectionFn c
  if (info matches .thmInfo _) && !clause then return false
  forallTelescopeReducing info.type fun _ r => do
    let r ← whnfR r
    if r.isProp || r.isConstOf ``Bool then return true
    return clause && (← isProp r)

/-- Where a constant is written: its source file relative to the SDK, and
the line. -/
def whereWritten (ctx : RfcAcceptance.Context) (c : Name) : CoreM String := do
  let some m := RfcAcceptance.moduleOf (← getEnv) c | return "?"
  let file ← match ← RfcAcceptance.place ctx m with
    | some p => pure ((← RfcAcceptance.real p.source).dropPrefix (ctx.root ++ "/")).toString
    | none => pure m.toString
  let line := match ← findDeclarationRanges? c with
    | some r => toString r.range.pos.line
    | none => "?"
  return s!"{file}:{line}"

@[command_elab rfcRequirement] def elabRfcRequirement : CommandElab := fun stx => do
  let name := stx[1].isStrLit?.getD ""
  let id := stx[2].isStrLit?.getD ""
  let quote := stx[3].isStrLit?.getD ""
  let d ← doc name
  let texts := d.reqs.filter (·.id == id) |>.map (·.quote)
  if texts.isEmpty then throwError "{name} has no requirement {id}"
  unless texts.contains (squash quote) do
    throwError "the quote is not the text of {name} {id}, which is:{texts.foldl (fun a t => a ++ "\n  " ++ t.quote) ""}"
  if d.entries.any (·.id == id) then throwError "{name} {id} already has a row"
  let o := stx[5]
  let outcome ← match o.getKind with
    | ``outcomeStated =>
      let ctx ← RfcAcceptance.context
      let mut rules := #[]
      for r in o[1].getArgs do
        let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo r
        match ← liftCoreM <| RfcAcceptance.constSource ctx c with
        | .rfc _ => pure ()
        | _ => throwErrorAt r "{c} is not a constant of an RFC spec package"
        unless ← liftTermElabM (isRule c) do
          throwErrorAt r "{c} is not a rule: its type does not end in Prop or Bool, and it is no clause of a rule"
        rules := rules.push (c, ← liftCoreM <| whereWritten ctx c)
      pure (Outcome.stated rules)
    | ``outcomeMissing =>
      pure Outcome.missing
    | ``outcomeNotApplicable =>
      let reason := o[1].isStrLit?.getD ""
      if (squash reason).isEmpty then throwError "not_applicable needs the RFC's reason"
      pure (Outcome.notApplicable reason)
    | k => throwError "unknown outcome {k}"
  docsRef.modify (·.insert name { d with entries := d.entries.push { id, quote, outcome } })

/-- The requirement IDs of a document, each once, in text order. -/
def ids (d : Doc) : List String := (d.reqs.toList.map (·.id)).eraseDups

/-- A row to paste for a requirement. -/
def skeletonRow (name : String) (r : Req) : String :=
  s!"#rfc_requirement {name.quote} {r.id.quote}\n  {r.quote.quote} => missing"

@[command_elab rfcSkeleton] def elabRfcSkeleton : CommandElab := fun stx => do
  let name := stx[1].isStrLit?.getD ""
  let d ← doc name
  let mut out := #[]
  for id in ids d do
    unless d.entries.any (·.id == id) do
      if let some r := d.reqs.find? (·.id == id) then
        out := out.push s!"{if r.section_.isEmpty then "" else s!"-- §{r.section_}\n"}{skeletonRow name r}"
  logInfo m!"{"\n".intercalate out.toList}"

@[command_elab rfcRequirements] def elabRfcRequirements : CommandElab := fun stx => do
  let name := stx[1].isStrLit?.getD ""
  let d ← doc name
  let absent := (ids d).filter (fun id => !d.entries.any (·.id == id))
  unless absent.isEmpty do
    let rows := absent.filterMap (fun id => (d.reqs.find? (·.id == id)).map (skeletonRow name))
    throwError "{name}: {absent.length} requirements have no row:\n{"\n".intercalate rows}"
  let mut statedRows := #[]
  let mut missingRows := #[]
  let mut na := #[]
  for e in d.entries do
    match e.outcome with
    | .stated rules =>
      let rs := ", ".intercalate (rules.toList.map (fun (c, w) => s!"{c} ({w})"))
      statedRows := statedRows.push s!"  {e.id}: {rs}"
    | .missing => missingRows := missingRows.push s!"  {e.id}: {e.quote}"
    | .notApplicable reason => na := na.push s!"  {e.id}: {reason}"
  let lines := [s!"{name} ({d.file}): {d.entries.size} requirements: {statedRows.size} stated, {missingRows.size} missing, {na.size} not applicable"]
    ++ ["missing:"] ++ missingRows.toList ++ ["not applicable:"] ++ na.toList ++ ["stated:"] ++ statedRows.toList
  logInfo m!"{"\n".intercalate lines}"

end RfcRequirements
