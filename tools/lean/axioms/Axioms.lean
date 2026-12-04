import Lean

/-!
The axiom check of `cargo xtask verify`. `Lake.lean` runs it with
`lean --run` on each package once the package builds.

Every theorem the package's hand-written modules declare is checked against
its transitive kernel axioms. Each axiom falls in one of three classes:
- Lean's foundations, `propext`, `Classical.choice` and `Quot.sound`;
- a translation axiom: a declaration without a body in a module Aeneas
  generated and the gate checked, or a non-proposition declaration in the
  pinned Aeneas library's model of Rust's standard library.
  A theorem that rests on one is reported: it is about a Rust function whose
  behavior the translation assumes instead of defining;
- anything else, such as `sorryAx`, `Lean.ofReduceBool` from
  `native_decide`, or an axiom a hand-written module declares. These fail
  the check.

The translation axioms the package's generated modules declare are reported
too, whether or not a theorem reaches them.

Usage: `lean --run Axioms.lean <modules> <report> <generated> <library>`.
Each line of `<modules>`
is `proof <Module>` for a hand-written module or `translation <Module>` for a
generated one, or `required <Name>` for a release theorem. The generated
listing contains the source paths checked against the current translation.
The report gets one JSON object per line: a `theorem` with the
translation `axioms` it rests on, or a `translation` axiom the package's
generated modules declare.
-/

open Lean

/-- Lean's foundations, the axioms every checked theorem may rest on. -/
def foundations : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The provenance of an assumption: checked translation, pinned Aeneas
library, or neither. -/
def translationModule (sources : SearchPath) (files : Std.HashSet String)
    (library : String) (module : Name) : IO (Bool × Bool) := do
  let some file ← sources.findModuleWithExt "lean" module
    | return (false, false)
  let path := (← IO.FS.realPath file).toString
  return (files.contains path, !library.isEmpty && module.getRoot == `Aeneas &&
    path.startsWith (library ++ "/"))

/-- A declaration a reader would name, as opposed to an auxiliary one Lean
made for it (`_proof_1`, `match_1`). Private names count. -/
def named (name : Name) : Bool :=
  !(privateToUserName name).isInternal

/-- The module that declares a constant. -/
def moduleOf (env : Environment) (name : Name) : Name :=
  (env.getModuleIdxFor? name).bind (env.header.moduleNames[·.toNat]?) |>.getD .anonymous

/-- The theorems and the axioms the given modules declare. -/
def declared (env : Environment) (modules : NameSet) : Array Name × Array Name :=
  env.constants.fold (init := (#[], #[])) fun (theorems, axioms) name info =>
    if !modules.contains (moduleOf env name) then
      (theorems, axioms)
    else
      match info with
      | .thmInfo _ => (if named name then theorems.push name else theorems, axioms)
      | .axiomInfo _ => (theorems, axioms.push name)
      | _ => (theorems, axioms)

/-- `{"axiom": …, "module": …}` -/
def axiomJson (name module : Name) : Json :=
  Json.mkObj [("axiom", toJson name.toString), ("module", toJson module.toString)]

unsafe def main (args : List String) : IO UInt32 := do
  let [listing, report, generatedPaths, library] := args
    | throw <| IO.userError "usage: lean --run Axioms.lean <modules> <report> <generated> <library>"
  let files := (← IO.FS.lines generatedPaths).foldl (fun files file => files.insert file)
    ({} : Std.HashSet String)
  let mut proofs : NameSet := {}
  let mut generated : NameSet := {}
  let mut required : NameSet := {}
  for line in (← IO.FS.lines listing) do
    match line.splitOn " " with
    | ["proof", module] => proofs := proofs.insert module.toName
    | ["translation", module] => generated := generated.insert module.toName
    | ["required", name] => required := required.insert name.toName
    | _ => throw <| IO.userError s!"{listing}: unexpected line {line}"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let sources ← getSrcSearchPath
  let imports := (proofs.toArray ++ generated.toArray).map ({ module := ·, importAll := true })
  let env ← importModules imports {} (loadExts := true)
  let (theorems, written) := declared env proofs
  let collect : CoreM (Array (Name × Array Name)) :=
    theorems.mapM fun name => return (name, ← collectAxioms name)
  let closures ← collect.toIO' { fileName := "<axioms>", fileMap := default } { env }
  let mut translation : NameMap (Bool × Bool) := {}
  let mut failed := false
  let mut lines : Array String := #[]
  let mut resting := 0
  for name in required.toArray do
    unless (env.find? name).any (fun info => match info with
      | .thmInfo _ => proofs.contains (moduleOf env name)
      | _ => false) do
      IO.println s!"error: required theorem {name} is missing from this package's default libraries"
      failed := true
  for name in written do
    IO.println s!"error: {name} is an axiom declared by the hand-written module {moduleOf env name}"
    failed := true
  for (name, closure) in closures do
    let mut assumed : Array Json := #[]
    for assumption in closure do
      if foundations.contains assumption then
        continue
      let module := moduleOf env assumption
      let (isGenerated, isLibrary) ← match translation.find? module with
        | some known => pure known
        | none => do
          let known ← translationModule sources files library module
          translation := translation.insert module known
          pure known
      let isProof ← if isLibrary then
        (Meta.isProp (env.find? assumption).get!.type).run'.toIO'
          { fileName := "<axioms>", fileMap := default } { env }
        else pure false
      if isProof then
        IO.println s!"error: theorem {name} depends on proposition-valued Aeneas library axiom {assumption}"
        failed := true
      else if isGenerated || isLibrary then
        assumed := assumed.push (axiomJson assumption module)
      else
        IO.println s!"error: theorem {name} depends on {assumption}, which is neither a \
          foundation (propext, Classical.choice, Quot.sound) nor a translation axiom"
        failed := true
    unless assumed.isEmpty do
      resting := resting + 1
      lines := lines.push <| Json.compress <| Json.mkObj
        [("theorem", toJson name.toString), ("axioms", toJson assumed)]
  let (_, assumptions) := declared env generated
  for name in assumptions do
    lines := lines.push <| Json.compress <| Json.mkObj
      [("translation", axiomJson name (moduleOf env name))]
  IO.FS.writeFile report (String.join (lines.toList.map (· ++ "\n")))
  IO.println s!"axioms: {theorems.size} theorems checked, {resting} rest on translation axioms; \
    the translation assumes {assumptions.size} declarations without bodies (listed in {report})"
  return if failed then 1 else 0
