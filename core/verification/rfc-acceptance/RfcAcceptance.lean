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

/-! # The shape of a top theorem: `#stack_shape`

`#rfc_acceptance` checks what a statement is made of: which constants, and
that it can fail. It does not check the statement's form. A hypothesis on an
arriving packet, or on the layer's own state, passes it when written as a
`notation` over RFC spec constants, since a notation leaves no constant; and
so does a conclusion of hand-written clauses with antecedents of their own,
or an API that admits only some calls. `#stack_shape` checks the form, as
checks B and C of the stack acceptance proposal define it
(`crm/ideas/stack-acceptance-proposal-fable-20261123.md`, section 5).
`core/verification/README.md`, "The shape of a top theorem", says how to use
it.

`#stack_shape t (starts := s₁ s₂ …)` refuses `t`, listing every check it
fails, unless all of these hold. Before any check, every definition of the
statement written outside an RFC spec, a translation, Aeneas's library,
Lean's core and `core/verification` is unfolded (the acceptance file's own
package, and any other package), and every `let` is substituted; a notation
is already gone when the statement is elaborated. So a hypothesis hidden in
a notation, a local `def` or `abbrev` is checked as written out.

* **B1, the hypotheses.** Of the statement's binders, the only
  propositions, and the only data whose type carries a proof about its
  arguments (`{s // P s}`, `Fin n`, a structure with a proof field over its
  parameters), are listed below. A data type of Aeneas's library is a
  Rust type, not an assumption: `UScalar`, `IScalar`, `Array`, `Slice`
  and `Vec` carry only their own representation invariant (`Slice`'s
  bound on its own length), and the proof in a value written in a type
  (`6#usize` in `Std.Array U8 6#usize`, `UScalar.ofNat 6 h`) is that
  invariant: a proof given to a library function whose result is such a
  type, of a proposition about the data that value is built from. So a
  binder of such a type, or of a translated structure or enum applied to
  them, is data. Any other proof in a binder's type counts, and the
  binders that are hypotheses are:
  - exactly one constructor answer, `new a₁ … aₙ = ok (some s₀)` or
    `new a₁ … aₙ = ok s₀`, where `new` is a function of an Aeneas
    translation and `a₁ … aₙ` (the configuration) and `s₀` (the start
    state) are binders;
  - lawfulness of the storage the user supplies: an application of one of
    `storageForms`, forms of `core/verification`, whose arguments name only
    binders the constructor or the form's layers take, never `s₀`;
  - liveness: an application of one of `livenessForms`, forms of
    `core/verification`, that does not name `s₀`.
  Any other is refused with its binder's name and its text: one on the
  start state, an input, a call, the configuration or a parameter.
* **B2, a configuration the constructor accepts.** Each theorem `sᵢ` states
  `∃ s, new c₁ … cₙ = ok (some s)` for the same `new` and a configuration
  with no free variable (name the default configuration and the bench's),
  and rests on the foundations alone. At least one is named.
* **B3, every configuration.** A literal given as a value to the form, to a
  function of a translation, to an RFC spec or to any part of the value
  built there (a structure, a tuple, a list, a function) fixes a value of
  the configuration and is refused. A literal stands only as a bound: an
  operand of `≤`, `<`, `≥` or `>` (or a sum, maximum or minimum in one), or
  a parameter the form uses only as one (`MeetsRfc`'s `bound`; the stack
  form's `b₁ … b₄`, which it passes only to its layers' `MeetsRfc` and to
  the sum that bounds the stack's lengths). Types, instances and proofs are not values. Each
  of the constructor's arguments is a binder or a trait-impl dictionary:
  a closed term of a trait's type (a structure Aeneas wrote with the
  trait's `Self` as a parameter and only methods, associated constants and
  other dictionaries as fields) built from impl constants Aeneas wrote,
  applied to types and such dictionaries only. Rust's monomorphisation
  fixes a dictionary, as it fixes a type argument. Any other argument, a
  configuration constant or structure, a number, a dictionary written in
  place or an impl constant given a value (a size), fixes the
  configuration and is refused.
* **C1, the form.** After the binders, the conclusion is
  `∃ Rel, Rel s₀ [] [] ∧ F …` where `F` is one of `forms`, a form of
  `core/verification` (a layer's `MeetsRfc`, or the four-layer stack's
  `StackMeetsRfc`), with the existential relation as its relation: one
  designated form, not clauses written by hand, so no antecedent can carry a
  hypothesis into the conclusion. Each layer the form takes is an instance
  of an Aeneas translation, its API's call runs a function of a translation, and
  no argument but the relation names the start state `s₀`: the RFC spec is
  a function of the configuration, not read off the code's state.
* **C2, the API.** Every `Api` the form takes admits every call: `admits`
  reduces to `True` under its binders.
* **C3, the reading.** Every `Reading` the form takes is a constant of an
  RFC spec or of `core/verification` (where `rfc-form` reads the RFC specs
  as `Rfc`, and `Reading.id`), never one written at the theorem. (An `rfc/`
  package cannot name a translated record type, so a reading of the
  translation's records is shared and pinned in `core/verification`.)
* **C4, nothing ruled out.** No relation the form takes reduces to `False`
  under its binders (a `back` or `backUp` of `fun _ _ => False` rules out
  every refusal instead of checking it); the readings' `up` and `down` do
  not reduce to `False`; and the type of the API's calls has a value (not
  `Empty`, or another type with no constructor, as `Api.none` has).

`#stack_shape` is not `#rfc_acceptance`: a top theorem passes both.
-/

namespace StackShape

open RfcAcceptance

/-- The forms a top theorem may conclude with: `∃ Rel, Rel s₀ [] [] ∧ F …`:
a layer's (`MeetsRfc`), or the four-layer stack's (`StackMeetsRfc`,
`core/verification/StackForm.lean`), whose relation relates the stack's
state to its log and to what crossed its two outer sides. -/
def forms : Array Name := #[`Machines.Calls.MeetsRfc, `Machines.Calls.StackMeetsRfc]

/-- The forms a hypothesis on the storage the user supplies may take. -/
def storageForms : Array Name :=
  #[`Machines.Storage.SliceLawful, `Machines.Storage.RowsLawful, `PoolProofs.Lawful]

/-- The forms a liveness hypothesis may take: the caller polled on time.
The proposal's `Driven` is not in `core/verification` yet, so no theorem
can use it until it is. -/
def livenessForms : Array Name := #[`Machines.Calls.Driven]

/-- A short form of an expression for a message: one line, at most `width`
characters. -/
def short (e : Expr) (width : Nat := 120) : MetaM String := do
  let text := (← ppExpr e).pretty 100000
  let text := " ".intercalate (text.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ ""))
  return if text.length > width then (text.take width).toString ++ " …" else text

/-- Whether `c` is a constant of `core/verification` (or a package under it). -/
def framework (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  if (← getEnv).find? c |>.isNone then return false
  return (← constSource ctx c) == .framework

/-- Whether `c` is a function or instance of an Aeneas translation. -/
def translated (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  if (← getEnv).find? c |>.isNone then return false
  return (← constSource ctx c) matches .translation true _

/-- `e` with every definition written outside an RFC spec, a translation,
Aeneas's library, Lean's core and `core/verification` unfolded, and every
`let` substituted. -/
def unfoldLocal (ctx : RfcAcceptance.Context) (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  let e ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c ls =>
      match (← getEnv).find? c with
      | some (.defnInfo d) =>
        match ← constSource ctx c with
        | .own | .other _ =>
          return .visit ((d.value.instantiateLevelParams d.levelParams ls).beta x.getAppArgs)
        | _ => return .continue
      | _ => return .continue
    | _ => return .continue)
  Core.betaReduce (← zetaReduce e)

/-- Whether `t` is a type, or a family of types or propositions. -/
def isTypeLike (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ b => return b.isSort

/-- Whether a value of the inductive type `c` carries a proof: it has a
constructor with a proof field. For a type of Lean's core, Aeneas's library
or a translation, only a proof about the type's parameters counts (`Fin n`'s
`isLt`, `Subtype`'s `property`); `Slice`'s bound on its own length is how
the library represents a slice. For any other type, every proof field
counts. -/
def carriesField (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  let some (.inductInfo i) := (← getEnv).find? c | return false
  let representation := (← constSource ctx c) matches .leanCore | .library | .translation ..
  for k in i.ctors do
    let some info := (← getEnv).find? k | continue
    let found ← forallTelescope info.type fun ys _ => do
      let params := ys.extract 0 i.numParams
      for y in ys.extract i.numParams ys.size do
        let yt ← inferType y
        if ← isProp yt then
          if !representation || params.any (fun p => yt.containsFVar p.fvarId!) then return true
      return false
    if found then return true
  return false

/-- Whether `t` is the type of a type or a family of types (not of a
proposition or a predicate). -/
def isTypeFamily (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ b => return b.isSort && !b.isProp

/-- Whether `c` is a constant Aeneas wrote: in a module of a translation
that Aeneas generated, or in Aeneas's library. -/
def byAeneas (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  if (← getEnv).find? c |>.isNone then return false
  return (← constSource ctx c) matches .translation true _ | .library

mutual

/-- Whether the structure `c` is a trait as Aeneas translates one: a
structure Aeneas wrote, with an explicit parameter that is a type (the
trait's `Self`), whose every field is a method or an associated constant
(a function, or a `Result`, as Aeneas translates a function of no
arguments) or the dictionary of another trait (a supertrait or a bound).
A structure translated from a Rust `struct` has a field of data, so it is
not one. -/
partial def traitStructure (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  let env ← getEnv
  unless isStructure env c do return false
  unless ← byAeneas ctx c do return false
  let some (.inductInfo i) := env.find? c | return false
  let [k] := i.ctors | return false
  let some info := env.find? k | return false
  -- The structure's own type says which parameters are explicit (its
  -- constructor takes them all implicitly).
  let self ← forallBoundedTelescope i.type i.numParams fun ps _ =>
    ps.anyM fun p => do
      return (← p.fvarId!.getBinderInfo).isExplicit && (← isTypeFamily (← inferType p))
  unless self do return false
  forallTelescope info.type fun ys _ => do
    for y in ys.extract i.numParams ys.size do
      unless ← traitField ctx (← inferType y) do return false
    return true

/-- Whether a field of type `t` is one a trait has: a method, an associated
constant, or another trait's dictionary. -/
partial def traitField (ctx : RfcAcceptance.Context) (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isForall then return true
  match t.getAppFn with
  | .const c _ => return c == `Aeneas.Std.Result || (← traitStructure ctx c)
  | _ => return false

end

/-- Whether the structure `c` is a data type of Aeneas's library: a
structure of the library, not a trait, whose values carry no proof about
its parameters (`carriesField`). `UScalar` and `IScalar` (a bit vector),
`Array` (a `ListN` of length `n.val`), `Slice` (a `ListN` and the bound
`leng ≤ Usize.max` on its own length) and `Vec` (a `Slice`) are. -/
def libraryData (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  unless isStructure (← getEnv) c do return false
  unless (← constSource ctx c) == .library do return false
  if ← traitStructure ctx c then return false
  return !(← carriesField ctx c)

/-- Whether the `i`-th argument of an application of `f` is the proof of a
representation invariant: `f` is a constant of Aeneas's library whose
declared result is a library data type (`libraryData`), and its `i`-th
parameter is a proposition about the parameters before it that are data,
the condition for those to be a value of that type (`UScalar.ofNat x h`
in `6#usize`, `h : x ≤ UScalar.cMax ty`; `Array.from l h`,
`h : l.length = n.val`; `Slice.mk leng list bound`). A proof given to any
other function, or to a parameter that states nothing about the data the
value is built from, is not one. -/
def invariantArgument (ctx : RfcAcceptance.Context) (f : Expr) (i : Nat) : MetaM Bool := do
  let .const c ls := f | return false
  unless (← constSource ctx c) == .library do return false
  let some info := (← getEnv).find? c | return false
  forallTelescope (info.instantiateTypeLevelParams ls) fun ps r => do
    let some p := ps[i]? | return false
    let pt ← inferType p
    unless ← isProp pt do return false
    let .const result _ := (← whnfR r).getAppFn | return false
    unless ← libraryData ctx result do return false
    (ps.extract 0 i).anyM fun q => do
      return pt.containsFVar q.fvarId! && !(← isTypeFamily (← inferType q))

/-- Whether the type `t` carries a proposition: it has a proposition or a
predicate as an argument somewhere, or a type whose values carry a proof
(`carriesField`). A proof inside `t` is checked as written, except the
proof of a representation invariant of a library data type
(`invariantArgument`, the bound in `Std.Array U8 6#usize`): it is how the
library writes a value of that type, not an assumption. -/
partial def carriesProof (ctx : RfcAcceptance.Context) (t : Expr) : MetaM Bool := do
  match t with
  | .mdata _ b => carriesProof ctx b
  | .forallE n d b bi =>
    if ← carriesProof ctx d then return true
    withLocalDecl n bi d fun x => carriesProof ctx (b.instantiate1 x)
  | .lam n d b bi => withLocalDecl n bi d fun x => carriesProof ctx (b.instantiate1 x)
  | .app .. =>
    if let .const c _ := t.getAppFn then
      if ← carriesField ctx c then return true
    let args := t.getAppArgs
    for i in [0:args.size] do
      let a := args[i]!
      let ta ← inferType a
      if ← isProp a then return true
      if ← forallTelescope ta fun _ r => return r.isProp then return true
      if (← isProp ta) && (← invariantArgument ctx t.getAppFn i) then continue
      if ← carriesProof ctx a then return true
    return false
  | .const c _ => carriesField ctx c
  | _ => return false

/-- Whether `e` is a type, an instance or a proof: not a value. A
proposition or a relation is a value. -/
def notValue (e : Expr) : MetaM Bool := do
  try
    let t ← inferType e
    if ← isTypeFamily t then return true
    if (← isClass? t).isSome then return true
    isProp t
  catch _ => return true

/-- Whether `e` is a literal: a raw natural number or `OfNat.ofNat`. -/
def isLiteral (e : Expr) : Bool :=
  e matches .lit (.natVal _) || e.isAppOfArity ``OfNat.ofNat 3

/-- Whether `e` is an order: `≤`, `<`, `≥` or `>`. -/
def isOrder (e : Expr) : Bool :=
  (e.isAppOf ``LE.le || e.isAppOf ``LT.lt || e.isAppOf ``GE.ge || e.isAppOf ``GT.gt) &&
    e.getAppNumArgs == 4

/-- Check B3 on a value: each value in it built on a literal (the
application whose argument is the literal), except an order, whose operands
are bounds. Types, instances and proofs inside are not values. -/
partial def literals (e : Expr) : StateT (Array String) MetaM Unit := do
  if isLiteral e then
    let text ← short e 80
    modify (·.push text)
    return
  match e with
  | .mdata _ b => literals b
  | .lam n d b bi => withLocalDecl n bi d fun x => literals (b.instantiate1 x)
  | .forallE n d b bi =>
    if ← isProp d then literals d
    withLocalDecl n bi d fun x => literals (b.instantiate1 x)
  | .proj _ _ b => literals b
  | .app .. =>
    if isOrder e then return
    let mut fixed := false
    for a in e.getAppArgs do
      if ← notValue a then continue
      if isLiteral a then fixed := true
      else literals a
    if fixed then
      let text ← short e 80
      modify (·.push text)
  | _ => pure ()

mutual

/-- Whether `x`, an operand of an order or an argument a form uses only as a
bound, uses `p` only as a bound: `p` itself, a sum, maximum or minimum of
such operands, or an expression that uses `p` only as a bound. -/
partial def boundOperand (known : NameMap (Array Bool)) (p : FVarId) (x : Expr) : Bool :=
  x == .fvar p ||
    (match x.getAppFn with
      | .const c _ =>
        (c == ``HAdd.hAdd || c == ``Max.max || c == ``Min.min) && x.getAppNumArgs ≥ 2 &&
          (x.getAppArgs.extract 0 (x.getAppNumArgs - 2)).all (onlyAsBound known p) &&
          boundOperand known p (x.getArg! (x.getAppNumArgs - 2)) &&
          boundOperand known p (x.getArg! (x.getAppNumArgs - 1))
      | _ => false) ||
    onlyAsBound known p x

/-- Whether every occurrence of `p` in `e` is an operand of an order, or an
argument of a form in `known` that the form uses only as a bound (its mask
from `boundParams`). -/
partial def onlyAsBound (known : NameMap (Array Bool)) (p : FVarId) (e : Expr) : Bool :=
  match e with
  | .fvar q => q != p
  | .mdata _ b => onlyAsBound known p b
  | .proj _ _ b => onlyAsBound known p b
  | .lam _ d b _ | .forallE _ d b _ => onlyAsBound known p d && onlyAsBound known p b
  | .letE _ t v b _ => onlyAsBound known p t && onlyAsBound known p v && onlyAsBound known p b
  | .app .. =>
    let args := e.getAppArgs
    let order := e.isAppOf ``LE.le || e.isAppOf ``LT.lt || e.isAppOf ``GE.ge || e.isAppOf ``GT.gt
    if order && args.size == 4 then
      onlyAsBound known p args[0]! && onlyAsBound known p args[1]! &&
        boundOperand known p args[2]! && boundOperand known p args[3]!
    else
      let mask := match e.getAppFn with
        | .const c _ => known.find? c
        | _ => none
      onlyAsBound known p e.getAppFn &&
        (args.zipIdx.all fun (a, i) =>
          if mask.any (·.getD i false) then boundOperand known p a else onlyAsBound known p a)
  | _ => true

end

/-- The parameters (by position) that the inductive form `f` uses only as
an operand of an order, or passes only where another form of
`core/verification` uses its argument only as one (the stack form passes
each layer's bound to that layer's `MeetsRfc`), in every constructor field.
`depth` bounds how far the forms it names are followed. -/
partial def boundParamsAt (depth : Nat) (f : Name) : MetaM (Array Bool) := do
  let env ← getEnv
  let some (.inductInfo i) := env.find? f | return #[]
  let mut known : NameMap (Array Bool) := {}
  if depth > 0 then
    for k in i.ctors do
      let some info := env.find? k | continue
      for c in info.type.getUsedConstants do
        if c == f || known.contains c then continue
        if let some (.inductInfo j) := env.find? c then
          if isStructure env c && j.numParams > 0 && c.getPrefix == f.getPrefix then
            known := known.insert c (← boundParamsAt (depth - 1) c)
  let mut out : Array Bool := Array.replicate i.numParams true
  for k in i.ctors do
    let some info := env.find? k | continue
    let marks ← forallTelescope info.type fun ys _ => do
      let rest ← ys.extract i.numParams ys.size |>.mapM fun y => inferType y
      return (ys.extract 0 i.numParams).map fun p => rest.all (onlyAsBound known p.fvarId!)
    out := (out.zip marks).map fun (a, b) => a && b
  return out

/-- The parameters (by position) that the inductive form `f` uses only as
a bound, in every constructor field. -/
def boundParams (f : Name) : MetaM (Array Bool) := boundParamsAt 2 f

/-- Whether `e`, applied to fresh binders for its arguments, reduces to
`False`. -/
def holdsOfNothing (e : Expr) : MetaM Bool := do
  forallTelescope (← inferType e) fun ys _ => do
    return (← whnf (mkAppN e ys)).isConstOf ``False

/-- Whether the type `t` has no value: an inductive type with no
constructor. -/
def noValue (t : Expr) : MetaM Bool := do
  match (← whnf t).getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.inductInfo i) => return i.ctors.isEmpty
    | _ => return false
  | _ => return false

/-- Whether `a` is a trait-impl dictionary: its type is an application of a
trait (`traitStructure`), and it is closed (no free variable) and built from
impl constants: a definition Aeneas wrote (not a constructor, a projection
or an auxiliary definition), applied only to types, instances, proofs and
other such dictionaries. Rust's monomorphisation fixes it, as it fixes a
type argument, so it is not a value of the configuration. A structure
written in place (`{ reserved := … }`), and a number or any other value
given to an impl constant (a const generic's size), are not. -/
partial def dictionary (ctx : RfcAcceptance.Context) (a : Expr) : MetaM Bool := do
  if a.hasFVar || a.hasMVar then return false
  let .const trait _ := (← whnfR (← inferType a)).getAppFn | return false
  unless ← traitStructure ctx trait do return false
  let .const c _ := a.getAppFn | return false
  let env ← getEnv
  unless env.find? c matches some (.defnInfo _) do return false
  if env.isProjectionFn c || auxiliary env c then return false
  unless ← byAeneas ctx c do return false
  for x in a.getAppArgs do
    unless (← notValue x) || (← dictionary ctx x) do return false
  return true

/-- The constructor answer `new a₁ … aₙ = ok (some s₀)` or `= ok s₀`, when
`t` is one: the constructor, its arguments that are values, and the start
state. An argument that is not a binder fixes the configuration (B3). -/
def constructorAnswer (ctx : RfcAcceptance.Context) (xs : Array Expr) (t : Expr) :
    MetaM (Option (Name × Array Expr × Expr)) := do
  let some (_, lhs, rhs) := t.eq? | return none
  let start (r : Expr) : Option Expr :=
    match r.getAppFnArgs with
    | (`Aeneas.Std.Result.ok, #[_, v]) =>
      match v.getAppFnArgs with
      | (``Option.some, #[_, s]) => if s.isFVar && xs.contains s then some s else none
      | _ => if v.isFVar && xs.contains v then some v else none
    | _ => none
  let call (l : Expr) : MetaM (Option (Name × Array Expr)) := do
    let .const c _ := l.getAppFn | return none
    -- A function the translation defines: not a field of a translated
    -- trait or structure (`rows.count`), not an auxiliary definition.
    let env ← getEnv
    unless env.find? c matches some (.defnInfo _) do return none
    if env.isProjectionFn c || auxiliary env c then return none
    unless ← translated ctx c do return none
    let mut config := #[]
    for a in l.getAppArgs do
      unless ← notValue a do config := config.push a
    return some (c, config)
  for (l, r) in [(lhs, rhs), (rhs, lhs)] do
    if let some s := start r then
      if let some (c, config) ← call l then
        unless config.any (·.containsFVar s.fvarId!) do return some (c, config, s)
  return none

/-- The antecedents of the implications of `e`, in positive position, as
text (printed where their binders are in scope), leaving out those that
apply a binder (a relation's `Rel s l h`). -/
partial def antecedents (e : Expr) (acc : Array String) : MetaM (Array String) := do
  match e with
  | .forallE n t b bi =>
    -- The relation's own antecedent (`Rel s l h`, its head a binder) is not
    -- a condition of the clause's own.
    let own := !b.hasLooseBVars && (← isProp t) && !t.getAppFn.isFVar
    let acc ← if own then pure (acc.push (← short t 150)) else pure acc
    withLocalDecl n bi t fun x => antecedents (b.instantiate1 x) acc
  | _ =>
    match e.getAppFnArgs with
    | (``And, #[a, b]) => antecedents b (← antecedents a acc)
    | (``Or, #[a, b]) => antecedents b (← antecedents a acc)
    | (``Exists, #[_, .lam n t b bi]) =>
      withLocalDecl n bi t fun x => antecedents (b.instantiate1 x) acc
    | _ => return acc

/-- The names of the binders among `xs` that `e` names. -/
def namesIn (xs : Array Expr) (e : Expr) : MetaM (List String) := do
  let mut out := []
  for x in xs do
    if e.containsFVar x.fvarId! && !(← isTypeFamily (← inferType x)) then
      out := out ++ [toString (← x.fvarId!.getUserName).eraseMacroScopes]
  return out

/-- What the checks found: the refusals, and what the report names. -/
structure Found where
  refusals : Array String := #[]
  report : Array String := #[]
  constructor : Option Name := none

/-- Adds a refusal. -/
def Found.refuse (f : Found) (why : String) : Found := { f with refusals := f.refusals.push why }

/-- Adds a report line. -/
def Found.note (f : Found) (line : String) : Found := { f with report := f.report.push line }

/-- Check B3 on `e`, which `what` names: its literals, at most four listed. -/
def checkLiterals (found : Found) (what : String) (e : Expr) : MetaM Found := do
  let (_, lits) ← (literals e).run #[]
  let mut found := found
  for l in lits.toList.take 4 do
    found := found.refuse
      s!"B3 (every configuration): {what} fixes the value {l}; a literal stands only as a bound"
  if lits.size > 4 then
    found := found.refuse s!"B3 (every configuration): and {lits.size - 4} more literals in {what}"
  return found

/-- Checks C1 to C4, and B3, on the argument `a` of the form, the parameter
`nm`; `s` is the start state; `bound` when the form uses the parameter only
as a bound. The layer, when `a` is one. -/
def checkArgument (ctx : RfcAcceptance.Context) (found : Found) (nm : Name) (a s : Expr) (bound : Bool) :
    MetaM (Found × Option Expr) := do
  let mut found := found
  -- B3 skips a bound, and an argument C1 or C3 already refused.
  let mut skip := bound
  let mut machine := none
  if ← notValue a then return (found, none)
  if a.containsFVar s.fvarId! then
    found := found.refuse
      s!"C1 (form): the form's argument {nm} names the start state {← s.fvarId!.getUserName}: {← short a}"
    skip := true
  -- What B3 reads of the argument: an API's call (its `admits` is C2's).
  let mut value := a
  let ty ← whnfR (← inferType a)
  match ty.getAppFn.constName? with
  | some `fictionet_core.layer.Takes =>
    machine := some a
    let ok ← match a.getAppFn with
      | .const c _ => translated ctx c
      | _ => pure false
    unless ok do
      found := found.refuse
        s!"C1 (form): the form's layer {nm} is not an instance of an Aeneas translation: {← short a}"
      skip := true
  | some `Machines.Calls.Api =>
    let admits ← whnf (← mkAppM `Machines.Calls.Api.admits #[a])
    let all ← lambdaTelescope admits fun _ b => do return (← whnf b).isConstOf ``True
    unless all do
      found := found.refuse s!"C2 (API): the API admits only some calls: {← short admits 300}"
    let call ← whnf (← mkAppM `Machines.Calls.Api.call #[a])
    value := call
    let runs ← lambdaTelescope call fun _ b => b.getUsedConstants.anyM (translated ctx)
    unless runs do
      found := found.refuse
        s!"C1 (form): the API's call runs no function of an Aeneas translation: {← short call}"
    if ← noValue (ty.getArg! 1) then
      found := found.refuse
        s!"C4 (nothing ruled out): the API's calls are of type {← short (ty.getArg! 1)}, which has no value: the theorem covers no call"
  | some `Machines.Reading =>
    -- A constant of an RFC spec or of core/verification, applied to types
    -- and binders only: not a structure written in place, and not a
    -- combinator given conversions written in place.
    let mut ok ← match a.getAppFn with
      | .const c _ => do
        let src ← constSource ctx c
        let ctor := (← getEnv).find? c matches some (.ctorInfo _)
        pure (!ctor && (src matches .rfc _ || src == .framework))
      | _ => pure false
    for x in a.getAppArgs do
      unless (← notValue x) || x.isFVar do ok := false
    unless ok do
      found := found.refuse
        s!"C3 (reading): the reading {nm} is not a constant of an RFC spec or of core/verification applied to binders: it is written at the theorem: {← short a}"
      skip := true
    for field in [`Machines.Reading.up, `Machines.Reading.down] do
      if ← holdsOfNothing (← mkAppM field #[a]) then
        found := found.refuse
          s!"C4 (nothing ruled out): the reading's {field.getString!} is False: nothing it reads is checked"
  | _ =>
    if ← forallTelescope ty fun _ b => return b.isProp then
      if ← holdsOfNothing a then
        found := found.refuse s!"C4 (nothing ruled out): the form's relation {nm} holds of nothing: {← short a}"
  unless skip do
    found ← checkLiterals found s!"the form's argument {nm}" value
  return (found, machine)

/-- Checks C1 to C4 on the conclusion `body`: `∃ Rel, Rel s₀ [] [] ∧ F …`.
The form's layers (one for a layer's form, four for the stack's). -/
def checkForm (ctx : RfcAcceptance.Context) (found : Found) (start : Option Expr) (body : Expr) :
    MetaM (Found × Array Expr) := do
  let handWritten : MetaM (Found × Array Expr) := do
    let ants ← antecedents body #[]
    let lines := (ants.toList.take 3).map fun a => s!"\n   antecedent: {a}"
    return (found.refuse
      (s!"C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of {forms.toList}: it is written by hand, with {ants.size} antecedent{if ants.size == 1 then "" else "s"} of its own" ++
        String.join lines), #[])
  let (``Exists, #[_, .lam n t b bi]) := body.getAppFnArgs | handWritten
  withLocalDecl n bi t fun r => do
    let (``And, #[first, form]) := (b.instantiate1 r).getAppFnArgs | handWritten
    let .const f ls := form.getAppFn | handWritten
    unless forms.contains f && (← framework ctx f) do return ← handWritten
    let startOk := first.getAppFn == r && first.getAppNumArgs == 3 &&
      (first.getArg! 1).isAppOfArity ``List.nil 1 && (first.getArg! 2).isAppOfArity ``List.nil 1 &&
      (match start with
        | some s => first.getArg! 0 == s
        | none => (first.getArg! 0).isFVar)
    unless startOk do
      return (found.refuse
        s!"C1 (form): the first conjunct is not `Rel s₀ [] []` for the start state: {← short first}", #[])
    let s := first.getArg! 0
    let names ← forallTelescope (← inferType (mkConst f ls)) fun ps _ =>
      ps.mapM fun p => p.fvarId!.getUserName
    let bounds ← boundParams f
    let args := form.getAppArgs
    let mut found := found.note s!"form: {f}"
    let mut machines := #[]
    let mut related := false
    for i in [0:args.size] do
      let a := args[i]!
      if a == r then
        related := true
        continue
      let (found', m) ← checkArgument ctx found (names.getD i `arg) a s (bounds.getD i false)
      found := found'
      if let some m := m then machines := machines.push m
    unless related do
      found := found.refuse "C1 (form): the form's relation is not the existential `Rel`"
    return (found, machines)

/-- The binder `s` of a conclusion `∃ Rel, Rel s [] [] ∧ …`. -/
def startOf (xs : Array Expr) (body : Expr) : MetaM (Option Expr) := do
  let (``Exists, #[_, .lam n t b bi]) := body.getAppFnArgs | return none
  withLocalDecl n bi t fun r => do
    let (``And, #[first, _]) := (b.instantiate1 r).getAppFnArgs | return none
    if first.getAppFn == r && first.getAppNumArgs == 3 then
      let s := first.getArg! 0
      if s.isFVar && xs.contains s then return some s
    return none

/-- Checks B1, B3 (on the hypotheses) and C1 to C4 on a statement. -/
def checkStatement (ctx : RfcAcceptance.Context) (type : Expr) : MetaM Found := do
  let type ← unfoldLocal ctx type
  forallTelescope type fun xs body => do
    let mut found : Found := {}
    let mut hyps : Array Expr := #[]
    for x in xs do
      let t ← inferType x
      if ← isTypeLike t then continue
      if (← isProp t) || (← carriesProof ctx t) then hyps := hyps.push x
    -- B1: the constructor answer, for the start state the conclusion
    -- relates to the empty log when it does.
    let related ← startOf xs body
    let mut answer : Option (Expr × Name × Array Expr × Expr) := none
    let mut answers := 0
    for h in hyps do
      if let some a ← constructorAnswer ctx xs (← inferType h) then
        unless related.all (· == a.2.2) do continue
        answers := answers + 1
        if answer.isNone then answer := some (h, a)
    if answers > 1 then
      found := found.refuse
        s!"B1 (hypotheses): {answers} hypotheses are constructor answers; the start state is built by one"
    let start := answer.map fun (_, _, _, s) => s
    match answer with
    | none =>
      found := found.refuse
        "B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built"
    | some (h, c, config, s) =>
      found := { found with constructor := some c }
      found := found.note
        s!"constructor: {← h.fvarId!.getUserName}, {c} on {← namesIn xs (mkAppN (mkConst c) config)} builds {← s.fvarId!.getUserName}"
      for a in config do
        -- A trait-impl dictionary is fixed by monomorphisation, not by the
        -- configuration.
        unless (a.isFVar && xs.contains a) || (← dictionary ctx a) do
          found := found.refuse
            s!"B3 (every configuration): the constructor's argument {← short a 80} is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts"
    -- C1 to C4.
    let (found', machines) ← checkForm ctx found start body
    found := found'
    -- B1: every other hypothesis.
    let users := (match answer with | some (_, _, config, _) => config.toList | none => []) ++
      machines.toList
    for h in hyps do
      if answer.any (·.1 == h) then continue
      let t ← inferType h
      let name := (← h.fvarId!.getUserName).eraseMacroScopes
      let head := t.getAppFn.constName?
      let isForm (list : Array Name) : MetaM Bool := do
        match head with
        | some c => return list.contains c && (← framework ctx c)
        | none => return false
      if ← isForm storageForms then
        let mut others := #[]
        for x in xs do
          if !t.containsFVar x.fvarId! || (← isTypeLike (← inferType x)) then continue
          if start == some x || !users.any (·.containsFVar x.fvarId!) then others := others.push x
        if others.isEmpty then
          found := found.note s!"storage: {name}, {head.get!}"
          found ← checkLiterals found s!"hypothesis {name}" t
        else
          found := found.refuse
            s!"B1 (hypotheses): {name} is a storage form on {← namesIn others t}, which is not storage the constructor or the layer takes: {← short t}"
      else if ← isForm livenessForms then
        if start.any (t.containsFVar ·.fvarId!) then
          found := found.refuse s!"B1 (hypotheses): {name} is a liveness form on the start state: {← short t}"
        else
          found := found.note s!"liveness: {name}, {head.get!}"
          found ← checkLiterals found s!"hypothesis {name}" t
      else if !(← isProp t) then
        found := found.refuse
          s!"B1 (hypotheses): {name} is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form {storageForms.toList}: {← short t}"
      else
        found := found.refuse
          s!"B1 (hypotheses): {name} names {← namesIn xs t} and is not a constructor answer, a storage form {storageForms.toList} or a liveness form {livenessForms.toList}: {← short t}"
    return found

/-- Whether `type` is `∃ s, new c = ok (some s)` with `c` closed. -/
def startsShape (new : Name) (type : Expr) : MetaM Bool := do
  let (``Exists, #[_, .lam n t b bi]) := type.getAppFnArgs | return false
  withLocalDecl n bi t fun s => do
    let some (_, l, r) := (b.instantiate1 s).eq? | return false
    let rightStart := match r.getAppFnArgs with
      | (`Aeneas.Std.Result.ok, #[_, v]) => v.isAppOfArity ``Option.some 2 && v.appArg! == s
      | _ => false
    return rightStart && l.isAppOf new && !l.hasFVar

/-- Check B2 on one theorem: `∃ s, new c = ok (some s)` for the constructor
`new` on a closed configuration, proved on the foundations. -/
def checkStart (ctx : RfcAcceptance.Context) (new : Option Name) (thm : Name) :
    MetaM (Option String) := do
  let type ← unfoldLocal ctx (← statementOf thm)
  let some new := new
    | return some s!"B2 (a configuration the constructor accepts): {thm} cannot be checked: the statement has no constructor answer"
  unless ← startsShape new type do
    return some s!"B2 (a configuration the constructor accepts): {thm} does not state `∃ s, {new} c = ok (some s)` with a configuration c that has no free variable: {← short type}"
  let extra ← extraAxioms thm
  unless extra.isEmpty do
    return some s!"B2 (a configuration the constructor accepts): {thm} rests on {extra.toList}"
  return none

syntax (name := stackShape) "#stack_shape " ident
  (ppIndent(ppLine "(" &"starts" " := " ident+ ")"))? : command

@[command_elab stackShape] def elabStackShape : CommandElab := fun stx => do
  let `(#stack_shape $thmId $[(starts := $starts*)]?) := stx | throwUnsupportedSyntax
  let ctx ← context
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thmId
  let type ← liftCoreM <| statementOf thm
  let found ← liftTermElabM <| checkStatement ctx type
  let mut refusals := found.refusals
  let mut report := found.report
  let starts := starts.getD #[]
  if starts.isEmpty then
    refusals := refusals.push
      "B2 (a configuration the constructor accepts): no theorem is named in `(starts := …)` that the constructor accepts the default configuration"
  for s in starts do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    match ← liftTermElabM <| checkStart ctx found.constructor name with
    | some why => refusals := refusals.push why
    | none => report := report.push s!"starts: {name}"
  unless refusals.isEmpty do
    -- In the order of the checks, each check's lines in the order found.
    let order := ["B1", "B2", "B3", "C1", "C2", "C3", "C4"]
    let sorted := order.flatMap fun k => refusals.toList.filter (·.startsWith k)
    throwError "#stack_shape {thm} refused:\n{"\n".intercalate sorted}"
  logInfo m!"#stack_shape {thm}: accepted\n{"\n".intercalate report.toList}"

end StackShape
