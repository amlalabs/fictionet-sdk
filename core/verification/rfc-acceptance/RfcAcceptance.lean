import Lean

/-! # The RFC acceptance test

`#rfc_acceptance` passes only if a named theorem states that the translated
Rust meets the RFC spec, and `#rfc_coverage` reports which rules of the RFC
spec such theorems cover. Each package keeps them in its `Acceptance.lean`;
`core/verification/README.md` says how to write one and how it is run.

`#rfc_acceptance t (witness := w) (mutant f := m) (refutes := r)` refuses
`t`, naming the reason, unless all of these hold:

1. **About the real code.** The statement of `t` mentions a function of the
   package's Aeneas translation: a definition with a function type in
   `<Module>` or `<Module>.Groups.*`, where `<Module>` is the translation
   `cargo xtask aeneas` writes for the crate whose `verification` folder
   holds the acceptance file, and the file carries the Aeneas header.
   Structure projections and Lean's auxiliary definitions do not count.
2. **Against the RFC spec and nothing else.** Every constant in the
   statement, conclusion and hypotheses alike, comes from an RFC spec (a
   package under `rfc/`, or a package an `rfc/` package requires, such as
   `codec/verification/prelude`), the generated translation (`<Module>`,
   `<Module>.Groups.*` and `<Module>Pz` of any crate), Aeneas's library
   (with the packages it ships, such as Mathlib), or Lean's core. A
   definition from `core/verification` or any package under it (the forms,
   and `rfc-form`'s readings of the RFC specs as `Rfc`) is unfolded and its
   body checked the same way, and so is an inductive type from there (a
   structure such as `Rfc`, `Reading` or `Calls.MeetsRfc`), by its type and
   its constructors' types; each one unfolded is named in the report. A
   definition written in the acceptance file's own package, or anywhere
   else, is refused, however it is named. Auxiliary definitions Lean makes
   (`match_1`, `casesOn`) are unfolded; proofs inside the statement are
   allowed, since a proof cannot change what a proposition says. The
   statement must mention at least one constant of an RFC spec.
3. **Not vacuous.** `w` proves that some values meet every hypothesis: for
   `∀ (x : α) (h : P x), Q x` it proves `∃ (x : α), ∃ (_ : P x), True`.
4. **Can fail.** `f` is one of the functions of check 1, named in the
   statement itself; `m` is a mutant of it, of the same type (for an `f`
   with universe parameters, its type at the one instantiation the statement
   uses); `r` proves that the statement, with `m` in place of `f`, is false.
5. **Proved honestly.** `t`, `w` and `r` rest only on `propext`,
   `Classical.choice` and `Quot.sound` (so no `sorry`, `admit`, `axiom`,
   `native_decide` or `bv_decide`), and no hand-written module they depend
   on (every module the theorem's module imports, transitively, the modules
   of the constants `w` and `r` use, and the acceptance file) raises `maxHeartbeats` or `synthInstance.maxHeartbeats`.
   Modules of the generated translation are not scanned: Aeneas writes
   `set_option maxHeartbeats 1000000` into its own output.

Then **the pin** (`(pin := n)`, after the four arguments above): `n` must be
the hash of the statement and of the meaning of everything it depends on
outside the generated translation, Aeneas's library and Lean's core (the
RFC specs, core's forms): a definition by its type and value, an inductive
type by its type and its constructors' types, a theorem by its statement
alone, since a proof changes no meaning. An RFC spec, a core form or the
statement changing under an accepted theorem fails it until the pin is set
again, in a commit that says why. The refusal and the report print the
current hash. The translation is left out: `cargo xtask aeneas --check`
ties it to the Rust.

`#rfc_coverage (spec := M₁, M₂) rule => t ... rule => not covered` checks
that each listed rule is a constant of an RFC spec, that each covering
theorem passed `#rfc_acceptance` above it, and that the theorem's statement
mentions the rule (directly or through RFC spec definitions). It reports
every rule with its theorem or "not covered", and lists the rules of
`M₁, M₂` (their proposition-valued definitions) that the listing leaves out,
so no gap is hidden.
-/

open Lean Elab Command Meta

namespace RfcAcceptance

/-- Where a constant comes from. -/
inductive Source where
  /-- Lean's core library (the toolchain). -/
  | leanCore
  /-- Aeneas's Lean library and the packages it ships. -/
  | library
  /-- A generated translation. `aeneas` is true for the modules Aeneas wrote
  (`<Module>`, `<Module>.Groups.*`), false for `<Module>Pz`; `folder` is the
  translation's `verification` folder. -/
  | translation (aeneas : Bool) (folder : String)
  /-- An RFC spec package, given by its folder. -/
  | rfc (folder : String)
  /-- A hand-written module of `core/verification` or a package under it
  (`rfc-form`): the forms and the readings, unfolded and checked, never
  trusted. -/
  | framework
  /-- The acceptance file, or a module of its own package. -/
  | own
  /-- Anything else, given by where it was found. -/
  | other (place : String)
  deriving Inhabited, BEq

/-- What a check needs to know about the files on disk. -/
structure Context where
  /-- The acceptance file's folder (real path): its package. -/
  here : String
  /-- The SDK's top folder. -/
  root : String
  /-- The folders of the RFC spec packages. -/
  rfcFolders : Std.HashSet String
  /-- Lean's library folder. -/
  leanLib : String
  /-- Folders whose modules are Aeneas's library. -/
  libraries : Array String
  deriving Inhabited

/-- A path as messages show it: relative to the SDK's top folder. -/
def Context.show (ctx : Context) (path : String) : String :=
  if path == ctx.root then "." else (path.dropPrefix (ctx.root ++ "/")).toString

/-- The real path of a file or folder, or the path as given when it is missing. -/
def real (path : System.FilePath) : IO String := do
  try
    return (← IO.FS.realPath path).toString
  catch _ =>
    return path.toString

/-- `path` is `folder` or below it. -/
def within (path folder : String) : Bool :=
  path == folder || path.startsWith (folder ++ "/")

/-- The folders below `dir` (itself included) that hold a `lakefile.lean`. -/
partial def lakeFolders (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut found := #[]
  if ← (dir / "lakefile.lean").pathExists then
    found := found.push dir
  for entry in ← dir.readDir do
    if entry.fileName.startsWith "." then continue
    if ← entry.path.isDir then
      found := found ++ (← lakeFolders entry.path)
  return found

/-- The folders a lakefile requires by path: `require x from "path"`. -/
def requiredFolders (dir : System.FilePath) : IO (Array System.FilePath) := do
  let mut found := #[]
  for line in (← IO.FS.readFile (dir / "lakefile.lean")).splitOn "\n" do
    let line := line.trimAscii.toString
    unless line.startsWith "require " do continue
    match line.splitOn " from \"" with
    | _ :: rest :: _ =>
      match rest.splitOn "\"" with
      | path :: _ => found := found.push (dir / path)
      | [] => pure ()
    | _ => pure ()
  return found

/-- A crate's `verification` folder: it holds the crate's translation. -/
def translationHost (folder : String) : IO Bool := do
  let path : System.FilePath := folder
  return path.fileName == some "verification" &&
    (← ((path.parent.getD path) / "Cargo.toml").pathExists)

/-- The RFC spec packages: every package under `rfc/`, and every package one
of them requires, transitively, inside the SDK and outside the crates'
`verification` folders, which hold translations and proofs. -/
def rfcFolders (root : String) : IO (Std.HashSet String) := do
  let mut pending := #[]
  for dir in ← lakeFolders ((root : System.FilePath) / "rfc") do
    pending := pending.push (← real dir)
  let mut seen : Std.HashSet String := {}
  repeat
    let some folder := pending.back? | break
    pending := pending.pop
    if seen.contains folder then continue
    unless within folder root do continue
    if ← translationHost folder then continue
    unless ← ((folder : System.FilePath) / "lakefile.lean").pathExists do continue
    seen := seen.insert folder
    for dep in ← requiredFolders folder do
      pending := pending.push (← real dep)
  return seen

/-- The SDK's top folder: the nearest folder above `start` with a
`rust-toolchain.toml` and an `rfc` folder. -/
partial def sdkRoot (start : System.FilePath) : IO (Option String) := do
  if (← (start / "rust-toolchain.toml").pathExists) && (← (start / "rfc").isDir) then
    return some (← real start)
  match start.parent with
  | some up => if up == start then return none else sdkRoot up
  | none => return none

initialize contextRef : IO.Ref (Option Context) ← IO.mkRef none

/-- The context of the acceptance file being checked. -/
def context : CommandElabM Context := do
  if let some ctx ← contextRef.get then return ctx
  let file ← real (← getFileName)
  let here := ((file : System.FilePath).parent.getD ".").toString
  let some root ← sdkRoot here
    | throwError "#rfc_acceptance: {file} is not inside the SDK (no folder above it has rust-toolchain.toml and rfc/)"
  let leanLib ← real (← getLibDir (← getBuildDir))
  let mut libraries := #[]
  if let some aeneasRoot ← (← searchPathRef.get).findRootWithExt "olean" `Aeneas then
    -- `<aeneas>/.lake/build/lib/lean`
    let aeneas := aeneasRoot.toString.dropSuffix "/.lake/build/lib/lean" |>.toString
    for dir in [aeneas, aeneas ++ "/.lake/packages"] do
      libraries := libraries.push dir
      libraries := libraries.push (← real dir)
  let ctx := { here, root, rfcFolders := ← rfcFolders root, leanLib, libraries }
  contextRef.set (some ctx)
  return ctx

/-- The crate's translation module, from its manifest: `fictionet-proto-udp`
gives `FictionetProtoUdp`, as `cargo xtask aeneas` names it. -/
def translationModule (folder : String) : IO (Option Name) := do
  let path : System.FilePath := folder
  let manifest := (path.parent.getD path) / "Cargo.toml"
  unless ← manifest.pathExists do return none
  for line in (← IO.FS.readFile manifest).splitOn "\n" do
    let line := line.trimAscii.toString
    if line.startsWith "name = \"fictionet-" then
      let crate := ((line.drop "name = \"".length).toString.dropSuffix "\"").toString
      let words := crate.splitOn "-" |>.flatMap (·.splitOn "_")
      let camel := String.join (words.map String.capitalize)
      return some (Name.mkSimple camel)
  return none

/-- Where a module's output and source are: its package's folder and its
source file. -/
structure Place where
  folder : String
  source : System.FilePath
  olean : String

initialize sourceCache : IO.Ref (Std.HashMap Name Source) ← IO.mkRef {}

/-- The place of an imported module, if it was built by a Lake package. -/
def place (module : Name) : IO (Option Place) := do
  let some outputs ← (← searchPathRef.get).findRootWithExt "olean" module | return none
  let olean := (modToFilePath outputs module "olean").toString
  let outputs := outputs.toString
  let suffix := "/.lake/build/lib/lean"
  unless outputs.endsWith suffix do
    return some { folder := "", source := "", olean }
  let folder ← real (outputs.dropSuffix suffix).toString
  return some { folder, source := modToFilePath folder module "lean", olean }

/-- The first line of every module Aeneas writes. -/
def aeneasHeader : String := "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS"

/-- The line `cargo xtask aeneas` writes into the `<Module>Pz` modules. -/
def pzHeader : String := "-- GENERATED by `cargo xtask aeneas`"

/-- Whether `module`, in `folder`, is a generated translation module. -/
def generated (folder : String) (module : Name) (source : System.FilePath) :
    IO (Option Bool) := do
  unless ← translationHost folder do return none
  let some top ← translationModule folder | return none
  let groups := module.getPrefix.getPrefix == top && module.getPrefix == top.str "Groups"
  let pz := module == Name.mkSimple (top.toString ++ "Pz")
  unless module == top || groups || pz do return none
  unless ← source.pathExists do return none
  let text ← IO.FS.readFile source
  if pz then
    return if (text.splitOn "\n").take 4 |>.any (·.startsWith pzHeader) then some false else none
  return if text.startsWith aeneasHeader then some true else none

/-- Where a module comes from. -/
def moduleSource (ctx : Context) (module : Name) : IO Source := do
  if let some known := (← sourceCache.get)[module]? then return known
  let found ← do
    let some p ← place module | pure (Source.other s!"{module} (no output on the search path)")
    let olean ← real p.olean
    if within olean ctx.leanLib then pure .leanCore
    else if ctx.libraries.any (fun lib => within p.olean lib || within olean lib) then
      pure .library
    else if p.folder.isEmpty then pure (.other p.olean)
    else if let some aeneas ← generated p.folder module p.source then
      pure (.translation aeneas p.folder)
    else if ctx.rfcFolders.contains p.folder then pure (.rfc p.folder)
    else if p.folder == ctx.here then pure .own
    else if within p.folder (ctx.root ++ "/core/verification") then pure .framework
    else pure (.other (p.folder.dropPrefix (ctx.root ++ "/")).toString)
  sourceCache.modify (·.insert module found)
  return found

/-- The module that declares a constant, or none for this file. -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)

/-- Where a constant comes from. -/
def constSource (ctx : Context) (c : Name) : CoreM Source := do
  match moduleOf (← getEnv) c with
  | none => return .own
  | some module => moduleSource ctx module

/-- A declaration Lean makes for another: a matcher, an auxiliary recursor,
`noConfusion`, or a name with a `_` component. -/
def auxiliary (env : Environment) (c : Name) : Bool :=
  isMatcherCore env c || isAuxRecursor env c || isNoConfusion env c || c.isInternal

/-- What the walk over a statement found. -/
structure Walk where
  seen : NameSet := {}
  /-- Translated constants, with whether Aeneas wrote them and their folder. -/
  translated : Array (Name × Bool × String) := #[]
  rfc : Array Name := #[]
  unfolded : Array Name := #[]
  refused : Array String := #[]

/-- Walks the constants of `e`: allowed sources end the walk, definitions and
inductive types of `core/verification` (and the packages under it) and Lean's auxiliary definitions are
unfolded, anything else is refused with its reason. -/
partial def walk (ctx : Context) (e : Expr) : StateT Walk CoreM Unit := do
  let refuse (reason : String) : StateT Walk CoreM Unit :=
    modify fun w => { w with refused := w.refused.push reason }
  for c in e.getUsedConstants do
    if (← get).seen.contains c then continue
    modify fun w => { w with seen := w.seen.insert c }
    let env ← getEnv
    let some info := env.find? c | refuse s!"{c} is not in the environment"
    -- A proof cannot change what a proposition says.
    if info matches .thmInfo _ then continue
    let source ← constSource ctx c
    let why : String := match source with
      | .own => s!"{c} is declared in the acceptance file's own package ({ctx.show ctx.here}), not in the RFC spec: a restated copy of the rules is refused, however it is named"
      | .other place => s!"{c} comes from {place}, which is neither an RFC spec, the generated translation, Aeneas's library nor Lean's core"
      | _ => s!"{c} comes from core/verification and is not a definition, so it cannot be unfolded to the RFC spec"
    match source, info with
    | .leanCore, _ | .library, _ => pure ()
    | .translation aeneas folder, _ =>
      modify fun w => { w with translated := w.translated.push (c, aeneas, folder) }
    | .rfc _, _ => modify fun w => { w with rfc := w.rfc.push c }
    | .framework, .defnInfo d =>
      modify fun w => { w with unfolded := w.unfolded.push c }
      walk ctx d.type
      walk ctx d.value
    -- An inductive type of core/verification (a structure such as `Rfc`,
    -- `Reading` or `Calls.MeetsRfc`) means its type and its constructors'
    -- types, as the pin reads it; those are checked the same way. Its
    -- constructors and recursor add nothing past them.
    | .framework, .inductInfo i =>
      modify fun w => { w with unfolded := w.unfolded.push c }
      walk ctx i.type
      for k in i.ctors do
        if let some ki := env.find? k then
          walk ctx ki.type
    | .framework, .ctorInfo k => walk ctx k.type
    | .framework, .recInfo r => walk ctx r.type
    | _, .defnInfo d =>
      if auxiliary env c then
        walk ctx d.type
        walk ctx d.value
      else
        refuse why
    | _, _ => refuse why

/-- `∃ x₁, ∃ x₂, … True` over the binders of `type`: some values meet every
hypothesis. -/
partial def satisfiable (type : Expr) : MetaM Expr := do
  match type with
  | .forallE name domain body info =>
    withLocalDecl name info domain fun x => do
      let rest ← satisfiable (body.instantiate1 x)
      mkAppM ``Exists #[← mkLambdaFVars #[x] rest]
  | _ => return mkConst ``True

/-- Elaborates `stx` against `type`. Errors, holes and `sorry` make it fail
with `what` and the elaborator's messages. -/
def elabAgainst (stx : Syntax) (type : Expr) (what : String) : TermElabM Expr := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let result ← try
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTermEnsuringType stx type
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      pure (Except.ok e)
    catch ex => pure (Except.error ex)
  let inner ← Core.getMessageLog
  Core.setMessageLog saved
  let errors ← inner.toList.filter (·.severity == .error) |>.mapM (·.data.toString)
  match result with
  | .error ex => throwError "{what}: {ex.toMessageData}{if errors.isEmpty then "" else "\n" ++ "\n".intercalate errors}"
  | .ok e =>
    unless errors.isEmpty do throwError "{what}: {"\n".intercalate errors}"
    if e.hasMVar then throwError "{what}: it leaves holes"
    if e.hasSorry then throwError "{what}: it uses sorry"
    return e

/-- The foundations every proof may rest on. -/
def foundations : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- The `maxHeartbeats` settings a source raises, comments left out. -/
def raisedHeartbeats (text : String) : List String := Id.run do
  -- Drop comments: `--` to the end of the line, and nested `/- … -/`.
  let mut kept := ""
  let mut depth := 0
  let chars := text.toList.toArray
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    let d := chars[i + 1]?.getD ' '
    if depth == 0 && c == '-' && d == '-' then
      while i < chars.size && chars[i]! != '\n' do i := i + 1
    else if c == '/' && d == '-' then
      depth := depth + 1
      i := i + 2
    else if depth > 0 && c == '-' && d == '/' then
      depth := depth - 1
      i := i + 2
    else
      if depth == 0 then kept := kept.push c
      i := i + 1
  let mut found := []
  for piece in (kept.splitOn "maxHeartbeats").drop 1 |>.zip (kept.splitOn "maxHeartbeats") do
    let (after, before) := piece
    let digits := (after.trimAsciiStart.toString.takeWhile Char.isDigit).toString
    let some n := digits.toNat? | continue
    let synth := before.endsWith "synthInstance."
    let default := if synth then 20000 else 200000
    if n == 0 || n > default then
      found := s!"{if synth then "synthInstance." else ""}maxHeartbeats {n}" :: found
  return found.reverse

/-- The modules `roots` import, transitively, roots included. -/
def importClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut pending := roots
  let mut seen : NameSet := {}
  repeat
    let some m := pending.back? | break
    pending := pending.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some idx := env.getModuleIdx? m then
      if let some data := env.header.moduleData[idx.toNat]? then
        pending := pending ++ data.imports.map (·.module)
  return seen

/-- Check 5's source scan: the hand-written modules the declarations depend
on, and this file, raise no `maxHeartbeats`. -/
def scanSources (ctx : Context) (decls : Array Name) : CoreM (Array String) := do
  let env ← getEnv
  let mut roots := #[]
  for d in decls do
    match moduleOf env d with
    | some m => roots := roots.push m
    | none =>
      if let some info := env.find? d then
        let value := match info with
          | .thmInfo t => t.value
          | .defnInfo v => v.value
          | _ => mkConst ``True
        for c in info.type.getUsedConstants ++ value.getUsedConstants do
          if let some m := moduleOf env c then roots := roots.push m
  let mut problems := #[]
  let file ← getFileName
  for raised in raisedHeartbeats (← IO.FS.readFile file) do
    problems := problems.push s!"{ctx.show (← real file)} sets {raised}"
  for m in (importClosure env roots).toList do
    match ← moduleSource ctx m with
    | .leanCore | .library | .translation .. => pure ()
    | _ =>
      let some p ← place m
        | problems := problems.push s!"cannot find module {m} to check its source"
      unless ← p.source.pathExists do
        problems := problems.push s!"cannot read the source of {m} ({ctx.show p.source.toString}) to check it"
        continue
      for raised in raisedHeartbeats (← IO.FS.readFile p.source) do
        problems := problems.push s!"{ctx.show p.source.toString} sets {raised}"
  return problems

/-- The universe levels each occurrence of the constant `f` in `e` is used at. -/
partial def levelsAt (f : Name) (e : Expr) (acc : Array (List Level)) : Array (List Level) :=
  match e with
  | .const n ls => if n == f && !acc.contains ls then acc.push ls else acc
  | .app g a => levelsAt f a (levelsAt f g acc)
  | .lam _ t b _ => levelsAt f b (levelsAt f t acc)
  | .forallE _ t b _ => levelsAt f b (levelsAt f t acc)
  | .letE _ t v b _ => levelsAt f b (levelsAt f v (levelsAt f t acc))
  | .mdata _ b => levelsAt f b acc
  | .proj _ _ b => levelsAt f b acc
  | _ => acc

/-- Theorems that passed `#rfc_acceptance` in this file. -/
initialize acceptedRef : IO.Ref NameSet ← IO.mkRef {}

/-- Adds a kernel-checked theorem. -/
def addTheorem (name : Name) (type value : Expr) : TermElabM Unit :=
  addDecl (.thmDecl { name, levelParams := [], type, value })

/-- The axioms a declaration rests on, beyond the foundations. -/
def extraAxioms (c : Name) : CoreM (Array Name) := do
  return (← collectAxioms c).filter (!foundations.contains ·)

/-- The statement of a theorem, after checking that it is one. -/
def statementOf (thm : Name) : CoreM Expr := do
  match (← getEnv).find? thm with
  | some (.thmInfo t) =>
    unless t.levelParams.isEmpty do
      throwError "#rfc_acceptance: {thm} has universe parameters; state it at fixed universes"
    return t.type
  | some _ => throwError "#rfc_acceptance: {thm} is not a theorem"
  | none => throwError "#rfc_acceptance: unknown constant {thm}"

/-- What a constant means, for the pin: a definition's type and value, an
inductive type's type and its constructors' types, a theorem's statement
(not its proof), any other constant's type. -/
def meaning (env : Environment) (c : Name) : List Expr :=
  match env.find? c with
  | some (.defnInfo d) => [d.type, d.value]
  | some (.thmInfo t) => [t.type]
  | some (.opaqueInfo o) => [o.type, o.value]
  | some (.inductInfo i) => i.type :: i.ctors.filterMap fun k => (env.find? k).map (·.type)
  | some info => [info.type]
  | none => []

/-- Every constant the statement reaches through meanings, stopping at the
generated translation (`cargo xtask aeneas --check` ties it to the Rust),
Aeneas's library and Lean's core (the toolchain pins them). -/
partial def pinClosure (ctx : Context) (todo : List Name) (seen : NameSet) : CoreM NameSet := do
  match todo with
  | [] => return seen
  | c :: rest =>
    if seen.contains c then return ← pinClosure ctx rest seen
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => pinClosure ctx rest seen
    | _ =>
      let env ← getEnv
      let mut used := (meaning env c).foldl (fun acc e => acc ++ e.getUsedConstants.toList) []
      match env.find? c with
      | some (.inductInfo i) => used := used ++ i.ctors
      | some (.ctorInfo k) => used := used ++ [k.induct]
      | _ => pure ()
      pinClosure ctx (used ++ rest) (seen.insert c)

/-- The pin of a statement: a hash of the statement and of the meaning of
everything it depends on outside the translation and the libraries (the RFC
specs, core's forms), by name. -/
def pinOf (ctx : Context) (type : Expr) : CoreM UInt64 := do
  let names := (← pinClosure ctx type.getUsedConstants.toList {}).toList.toArray.qsort Name.lt
  let env ← getEnv
  return names.foldl (fun h c =>
    (meaning env c).foldl (fun h e => mixHash h e.hash) (mixHash h (hash c.toString)))
    (mixHash 7 type.hash)

syntax (name := rfcAcceptance) "#rfc_acceptance " ident
  ppIndent(ppLine "(" &"witness" " := " term ")")
  ppIndent(ppLine "(" &"mutant " ident " := " term ")")
  ppIndent(ppLine "(" &"refutes" " := " term ")")
  ppIndent(ppLine "(" &"pin" " := " num ")") : command

@[command_elab rfcAcceptance] def elabRfcAcceptance : CommandElab := fun stx => do
  let `(#rfc_acceptance $thmId (witness := $witness) (mutant $fId := $mutant) (refutes := $refutes) (pin := $pinned)) := stx
    | throwUnsupportedSyntax
  let ctx ← context
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thmId
  let type ← liftCoreM <| statementOf thm
  let fail (check : String) (reason : String) : CommandElabM Unit :=
    throwError "#rfc_acceptance {thm} refused by check {check}:\n{reason}"
  -- Checks 2 and 1: what the statement is made of.
  let ((), w) ← liftCoreM <| (walk ctx type).run {}
  unless w.refused.isEmpty do
    fail "2 (against the RFC spec and nothing else)" ("\n".intercalate w.refused.toList)
  let mut functions := #[]
  for (c, aeneas, folder) in w.translated do
    if aeneas && folder == ctx.here then
      if let some info := (← getEnv).find? c then
        let env ← getEnv
        if info matches .defnInfo _ && info.type.isForall && !auxiliary env c &&
            !env.isProjectionFn c then
          functions := functions.push c
  if functions.isEmpty then
    fail "1 (about the real code)"
      s!"the statement mentions no function of the Aeneas translation in {ctx.show ctx.here}"
  if w.rfc.isEmpty then
    fail "2 (against the RFC spec and nothing else)"
      "the statement mentions no constant of an RFC spec"
  -- Check 3: the hypotheses hold for some values.
  let witnessName := thm.str "rfcAcceptanceWitness"
  try
    liftTermElabM do
      let sat ← satisfiable type
      let e ← elabAgainst witness sat "the witness does not prove that the hypotheses can hold"
      addTheorem witnessName sat e
  catch ex => fail "3 (not vacuous)" (← ex.toMessageData.toString)
  -- Check 4: the statement is false of a mutant.
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo fId
  unless type.getUsedConstants.contains f do
    fail "4 (can fail)" s!"the statement does not mention {f}, so a mutant of it changes nothing"
  unless functions.contains f do
    fail "4 (can fail)" s!"{f} is not one of the translated functions the statement mentions ({functions.toList})"
  let some fInfo := (← getEnv).find? f | fail "4 (can fail)" s!"unknown constant {f}"; return
  -- A function with universe parameters (a translated generic `K : Type _`) is
  -- mutated at the one instantiation the statement uses it at.
  let fType ← match levelsAt f type #[] with
    | #[ls] => pure (fInfo.type.instantiateLevelParams fInfo.levelParams ls)
    | uses => throwError "#rfc_acceptance {thm} refused by check 4 (can fail):\n\
        {f} is used at {uses.size} universe instantiations; state the theorem at one"
  let refutedName := thm.str "rfcAcceptanceMutantRefuted"
  try
    liftTermElabM do
      let m ← elabAgainst mutant fType s!"the mutant is not a term of the type of {f}"
      let mutated := type.replace fun e => if e.isConstOf f then some m else none
      let goal := mkNot mutated
      let e ← elabAgainst refutes goal s!"the refutation does not prove the statement false with the mutant in place of {f}"
      addTheorem refutedName goal e
  catch ex => fail "4 (can fail)" (← ex.toMessageData.toString)
  -- Check 5: the proofs rest on the foundations alone.
  let mut dishonest := #[]
  for d in #[thm, witnessName, refutedName] do
    let extra ← liftCoreM <| extraAxioms d
    unless extra.isEmpty do
      let hints := (if extra.contains ``sorryAx then [" (sorryAx is sorry or admit)"] else []) ++
        (if extra.contains `Lean.ofReduceBool then [" (Lean.ofReduceBool is native_decide or bv_decide)"] else [])
      dishonest := dishonest.push s!"{d} rests on {extra.toList}{String.join hints}"
  dishonest := dishonest ++ (← liftCoreM <| scanSources ctx #[thm, witnessName, refutedName])
  unless dishonest.isEmpty do
    fail "5 (proved honestly)" ("\n".intercalate dishonest.toList)
  -- The pin: the statement and what it depends on mean what they meant when
  -- the test was set.
  let pin ← liftCoreM <| pinOf ctx type
  unless pin.toNat == pinned.getNat do
    fail "pin (the statement and the RFC spec it names are unchanged)"
      s!"the statement, an RFC spec or a core form it depends on changed: pin {pin}, pinned {pinned.getNat}. If the change is meant, set (pin := {pin}) in a commit that says why."
  acceptedRef.modify (·.insert thm)
  let names (xs : Array Name) : String :=
    if xs.isEmpty then "none" else ", ".intercalate (xs.toList.map toString)
  logInfo m!"#rfc_acceptance {thm}: accepted\n\
    translated functions: {names functions}\n\
    RFC spec constants: {names w.rfc}\n\
    core/verification definitions unfolded: {names w.unfolded}\n\
    mutant: {f}\n\
    pin: {pin}"

/-- The constants a statement reaches through RFC spec definitions. -/
partial def rfcReach (ctx : Context) (e : Expr) : StateT NameSet CoreM Unit := do
  for c in e.getUsedConstants do
    if (← get).contains c then continue
    modify (·.insert c)
    match ← constSource ctx c with
    | .rfc _ =>
      if let some (.defnInfo d) := (← getEnv).find? c then rfcReach ctx d.value
    | _ => pure ()

/-- The rules of a module: its proposition-valued definitions. -/
def rulesOf (module : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some idx := env.getModuleIdx? module | throwError "#rfc_coverage: {module} is not imported"
  let some data := env.header.moduleData[idx.toNat]? | return #[]
  let mut rules := #[]
  for info in data.constants do
    let .defnInfo d := info | continue
    if auxiliary env d.name || isPrivateName d.name then continue
    if ← forallTelescopeReducing d.type fun _ body => return body.isProp then
      rules := rules.push d.name
  return rules.qsort Name.lt

syntax rfcCoverageEntry := ident " => " ((&"not" &"covered") <|> ident)

syntax (name := rfcCoverage) "#rfc_coverage " "(" &"spec" " := " ident,+ ")"
  (ppLine rfcCoverageEntry)* : command

@[command_elab rfcCoverage] def elabRfcCoverage : CommandElab := fun stx => do
  let `(#rfc_coverage (spec := $mods,*) $entries*) := stx | throwUnsupportedSyntax
  let ctx ← context
  let accepted ← acceptedRef.get
  let mut listed : NameSet := {}
  let mut lines := #[]
  let mut problems := #[]
  let mut covered := 0
  let mut uncovered := 0
  for entry in entries do
    let rule ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo entry.raw[0]
    listed := listed.insert rule
    match ← liftCoreM <| constSource ctx rule with
    | .rfc _ => pure ()
    | _ => problems := problems.push s!"{rule} is not a constant of an RFC spec"
    let target := entry.raw[2]
    if target.isIdent then
      let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
      unless accepted.contains thm do
        problems := problems.push s!"{thm} has not passed #rfc_acceptance in this file"
      let type ← liftCoreM <| statementOf thm
      let ((), reached) ← liftCoreM <| (rfcReach ctx type).run {}
      unless reached.contains rule do
        problems := problems.push s!"{thm} does not mention {rule}"
      lines := lines.push s!"{rule}: {thm}"
      covered := covered + 1
    else
      lines := lines.push s!"{rule}: not covered"
      uncovered := uncovered + 1
  unless problems.isEmpty do
    throwError "#rfc_coverage refused:\n{"\n".intercalate problems.toList}"
  let mut unlisted := #[]
  for m in mods.getElems do
    let module := m.getId
    match ← liftCoreM <| moduleSource ctx module with
    | .rfc _ => pure ()
    | _ => throwError "#rfc_coverage: {module} is not a module of an RFC spec"
    for rule in ← liftTermElabM (rulesOf module) do
      unless listed.contains rule do unlisted := unlisted.push rule
  logInfo m!"#rfc_coverage: {covered} covered, {uncovered} not covered, {unlisted.size} not listed\n\
    {"\n".intercalate lines.toList}\
    {if unlisted.isEmpty then "" else "\nnot listed: " ++ ", ".intercalate (unlisted.toList.map toString)}"

end RfcAcceptance
