import Lean
import RfcTags
import RfcPins
import RfcPinsStale

/-! # The RFC acceptance test

`#rfc_acceptance` passes only if a named theorem states that the translated
Rust meets the RFC spec, and `#rfc_coverage` reports which rules of the RFC
spec such theorems cover. Each crate keeps them in an acceptance file in its
`verification` folder, a module of the build (`<Lib>Acceptance.lean`, the root of
the library `<lib>Acceptance`); `base/core/verification/README.md` says how to
write one.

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
   library whose source folder is under `rfc/`), the generated translation
   (`<Module>`, `<Module>.Groups.*` and `<Module>Pz` of any crate),
   Aeneas's library (with the packages it ships, such as Mathlib), or Lean's
   core. A definition from a library of the framework (`frameworkFolders`:
   core's proofs and specs, and `rfc-form`'s readings of the RFC specs as
   `Rfc`) is unfolded and its
   body checked the same way, and so is an inductive type from there (a
   structure such as `Rfc`, `Reading` or `Calls.MeetsRfc`), by its type and
   its constructors' types; each one unfolded is named in the report. A
   definition written in the acceptance file's own library, or anywhere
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
   `native_decide` or `bv_decide`). That no hand-written file raises
   `maxHeartbeats` or `synthInstance.maxHeartbeats` is checked once for the
   whole tree, by `cargo xtask verify`, every run.

Then **the pin** (`(pin := n)`, after the four arguments above): `n` must be
the hash of the theorem's section in the acceptance file's manifest,
`<Module>.pins` beside it (`RfcPins.lean`), and that section must be the
current one: the statement and the meaning of everything it depends on
outside the generated translation, Aeneas's library and Lean's core (the
RFC specs, core's forms), each constant with where it lives and the hash of
its meaning: a definition by its type and value, an inductive type by its
type and its constructors' types, a theorem by its statement alone, since a
proof changes no meaning. An RFC spec, a core form or the statement
changing under an accepted theorem fails it, naming each constant that
changed, until `cargo xtask update-pin` sets the pin again for a reason that
fits the change. The translation is left out: `cargo xtask aeneas --check`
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
  /-- An RFC spec library, given by its source folder. -/
  | rfc (folder : String)
  /-- A hand-written module of the framework (`frameworkFolders`): the forms
  and the readings, unfolded and checked, never trusted. -/
  | framework
  /-- The acceptance file, or a module of its own library. -/
  | own
  /-- Anything else, given by where it was found. -/
  | other (place : String)
  deriving Inhabited, BEq

/-- A library of the SDK's Lake package, as Lake reads it from the root
lakefile: the root lakefile's `libraries` target writes them all to
`.lake/build/libraries.json`. -/
structure Library where
  name : String
  /-- Its source folder (real path). -/
  srcDir : String
  roots : Array Name
  /-- Its globs as Lake writes them: `A`, `A.+` (the submodules of `A`),
  `A.*` (`A` and its submodules). -/
  globs : Array String
  deriving Inhabited, BEq

/-- Whether a glob, as Lake writes it, matches `m` (`Lake.Glob.matches`). -/
def globMatches (glob : String) (m : Name) : Bool :=
  if glob.endsWith ".*" then (glob.dropSuffix ".*").toString.toName.isPrefixOf m
  else if glob.endsWith ".+" then
    let n := (glob.dropSuffix ".+").toString.toName
    n.isPrefixOf m && n != m
  else glob.toName == m

/-- Whether Lake builds `m` as a module of the library
(`Lake.LeanLibConfig.isBuildableModule`). -/
def Library.builds (lib : Library) (m : Name) : Bool :=
  lib.globs.any (globMatches · m) ||
    lib.roots.any fun r => r.isPrefixOf m && lib.globs.any (globMatches · r)

/-- What a check needs to know about the files on disk. -/
structure Context where
  /-- The acceptance file's folder (real path): its library's source folder. -/
  here : String
  /-- The SDK's top folder. -/
  root : String
  /-- The libraries of the SDK's package, in the lakefile's order. -/
  libs : Array Library
  /-- The source folders of the RFC spec libraries: those under `rfc/`. -/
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

/-- The hand-written framework, by the source folders of its libraries,
relative to the SDK's top folder: core's proofs and the specs below them,
each layer's RFC forms, the stack's consequences, and the acceptance and
requirement tools. -/
def frameworkFolders : List String :=
  ["base/core/verification", "layers/link/verification/rfc-form",
    "layers/ip/verification/rfc-form", "layers/udp/verification/rfc-form",
    "layers/tcp/verification/rfc-form", "stack/verification/consequences",
    "tools/lean/acceptance", "tools/lean/requirements"]

/-- The libraries of the SDK's package, from `.lake/build/libraries.json`. -/
def readLibraries (root : String) : IO (Array Library) := do
  let file := (root : System.FilePath) / ".lake" / "build" / "libraries.json"
  unless ← file.pathExists do
    throw <| IO.userError s!"{file} is missing: `lake build` (or `lake build libraries`) writes it"
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  (← IO.ofExcept json.getArr?).mapM fun lib => do
    let name ← IO.ofExcept (lib.getObjValAs? String "name")
    let srcDir ← IO.ofExcept (lib.getObjValAs? String "srcDir")
    let roots ← IO.ofExcept (lib.getObjValAs? (Array String) "roots")
    let globs ← IO.ofExcept (lib.getObjValAs? (Array String) "globs")
    return { name, srcDir := ← real ((root : System.FilePath) / srcDir),
             roots := roots.map (·.toName), globs }

/-- A crate's `verification` folder: it holds the crate's translation. -/
def translationHost (folder : String) : IO Bool := do
  let path : System.FilePath := folder
  return path.fileName == some "verification" &&
    (← ((path.parent.getD path) / "Cargo.toml").pathExists)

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
    -- Aeneas's own dependencies (Mathlib, Batteries, ...): in the SDK's root
    -- workspace Lake clones them beside Aeneas, in the folder that holds it.
    let beside := (aeneas.dropSuffix "/aeneas/backends/lean").toString
    let dirs := if beside == aeneas then [aeneas, aeneas ++ "/.lake/packages"]
      else [aeneas, aeneas ++ "/.lake/packages", beside]
    for dir in dirs do
      libraries := libraries.push dir
      libraries := libraries.push (← real dir)
  let libs ← readLibraries root
  let rfcFolders := libs.foldl (init := {}) fun found lib =>
    if within lib.srcDir (root ++ "/rfc") then found.insert lib.srcDir else found
  let ctx := { here, root, libs, rfcFolders, leanLib, libraries }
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

/-- Where a module's output and source are: the library that builds it (none
for a module of Lean's core or of another package), its source folder, and
its source file. -/
structure Place where
  lib : Option Library
  folder : String
  source : System.FilePath
  olean : String

initialize sourceCache : IO.Ref (Std.HashMap Name Source) ← IO.mkRef {}

/-- The place of an imported module, if it has an output on the search path.
Its library is the one Lake builds it in: the last library of the package
that builds it (`Lake.Package.findModule?`). -/
def place (ctx : Context) (module : Name) : IO (Option Place) := do
  let some outputs ← (← searchPathRef.get).findRootWithExt "olean" module | return none
  let olean := (modToFilePath outputs module "olean").toString
  let some lib := ctx.libs.reverse.find? (·.builds module)
    | return some { lib := none, folder := "", source := "", olean }
  return some { lib, folder := lib.srcDir, source := modToFilePath lib.srcDir module "lean", olean }

/-- The first line of every module Aeneas writes. -/
def aeneasHeader : String := "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS"

/-- The line `cargo xtask aeneas` writes into the `<Module>Pz` modules. -/
def pzHeader : String := "-- GENERATED by `cargo xtask aeneas`"

/-- Whether `module`, a module of `lib`, is a generated translation module,
and the crate's `verification` folder. A crate's translation is the library
whose one root is the module `cargo xtask aeneas` names after the crate
(`translationModule`) and whose source folder is in the crate's
`verification` folder: Aeneas wrote its `<Module>` and `<Module>.Groups.*`.
`<Module>Pz`, which `cargo xtask aeneas` writes too, is a module of the library
whose source folder is the `verification` folder itself. -/
def generated (lib : Library) (module : Name) (source : System.FilePath) :
    IO (Option (Bool × String)) := do
  unless ← source.pathExists do return none
  let src : System.FilePath := lib.srcDir
  if let some host := src.parent then
    let host := host.toString
    if ← translationHost host then
      if let some top ← translationModule host then
        let groups := module.getPrefix.getPrefix == top && module.getPrefix == top.str "Groups"
        if lib.roots == #[top] && (module == top || groups) then
          let text ← IO.FS.readFile source
          return if text.startsWith aeneasHeader then some (true, host) else none
  if ← translationHost lib.srcDir then
    if let some top ← translationModule lib.srcDir then
      if module == Name.mkSimple (top.toString ++ "Pz") then
        let text ← IO.FS.readFile source
        return if (text.splitOn "\n").take 4 |>.any (·.startsWith pzHeader) then
          some (false, lib.srcDir) else none
  return none

/-- Where a module comes from. -/
def moduleSource (ctx : Context) (module : Name) : IO Source := do
  if let some known := (← sourceCache.get)[module]? then return known
  let found ← do
    let some p ← place ctx module | pure (Source.other s!"{module} (no output on the search path)")
    let olean ← real p.olean
    if within olean ctx.leanLib then pure .leanCore
    else if ctx.libraries.any (fun lib => within p.olean lib || within olean lib) then
      pure .library
    else match p.lib with
    | none => pure (.other p.olean)
    | some lib =>
      if let some (aeneas, host) ← generated lib module p.source then
        pure (.translation aeneas host)
      else if ctx.rfcFolders.contains lib.srcDir then pure (.rfc lib.srcDir)
      else if lib.srcDir == ctx.here then pure .own
      else if frameworkFolders.any (fun f => within lib.srcDir (ctx.root ++ "/" ++ f)) then
        pure .framework
      else pure (.other (lib.srcDir.dropPrefix (ctx.root ++ "/")).toString)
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

/-- The hash of what a constant means. -/
def meaningHash (env : Environment) (c : Name) : UInt64 :=
  (meaning env c).foldl (fun h e => mixHash h e.hash) 7

/-- How a pin's manifest names where a constant lives. -/
def pinGroup : Source → String
  | .rfc _ => "spec"
  | .framework => "framework"
  | .own => "own"
  | _ => "other"

/-- The section of a statement in its manifest (`RfcPins.lean`): the
statement, and every constant it depends on outside the translation and the
libraries (the RFC specs, core's forms), by name. -/
def pinSection (ctx : Context) (thm : Name) (type : Expr) : CoreM RfcPins.Section := do
  let names := (← pinClosure ctx type.getUsedConstants.toList {}).toList.toArray.qsort Name.lt
  let env ← getEnv
  let entries ← names.mapM fun c => do
    return { group := pinGroup (← constSource ctx c),
             module := ((moduleOf env c).getD env.mainModule).toString,
             constant := c.toString, hash := meaningHash env c : RfcPins.Entry }
  return { name := thm.toString, statement := type.hash, entries }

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
  RfcPins.noteChecked thm.toString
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
  unless dishonest.isEmpty do
    fail "5 (proved honestly)" ("\n".intercalate dishonest.toList)
  -- The pin: the statement and what it depends on mean what they meant when
  -- the pin was set, as its manifest records.
  let current ← liftCoreM <| pinSection ctx thm type
  let pin := current.pin
  let file : System.FilePath := ← getFileName
  let recorded ← RfcPins.recorded (RfcPins.manifestOf file) thm.toString
  unless pin.toNat == pinned.getNat && recorded == some current do
    let finding := RfcPins.examine pinned.getNat.toUInt64 recorded current
    if let some folder ← RfcPins.recordFolder then
      let some start := pinned.raw.getPos? | throwError "#rfc_acceptance: the pin has no position"
      let some stop := pinned.raw.getTailPos? | throwError "#rfc_acceptance: the pin has no position"
      RfcPins.record folder (← real file) start.byteIdx stop.byteIdx pinned.getNat.toUInt64 current finding
    fail "pin (the statement and what it depends on are unchanged)"
      s!"pin {pin}, pinned {pinned.getNat}, against {(RfcPins.manifestOf file).fileName.getD ""}:\n\
        {"\n".intercalate finding.lines.toList}\n\
        If the change is meant, run `cargo xtask update-pin {thm} --reason <ruling:#N|refactor|native>`."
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
or an API that admits only some calls. `#stack_shape` checks the form (checks B and C).
`base/core/verification/README.md`, "The shape of a top theorem", says how to use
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
    state) are binders; the related state may also be reached by a chain of
    translated calls of the same translation, each taking the previously
    built state. An optional call has identity in the absent case and the
    translated call in the present case, both reaching the related state;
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

/-- A state-transform argument is supplied by the theorem, a translated
dictionary, or a constructor packing supplied values. -/
partial def suppliedArgument (ctx : RfcAcceptance.Context) (xs : Array Expr)
    (a : Expr) : MetaM Bool := do
  if xs.contains a then return true
  if ← dictionary ctx a then return true
  let .const c _ := a.getAppFn | return false
  unless (← getEnv).find? c matches some (.ctorInfo _) do return false
  let mut supplied := false
  for arg in a.getAppArgs do
    if ← notValue arg then continue
    unless ← suppliedArgument ctx xs arg do return false
    supplied := true
  return supplied

/-- A translated call from the previous state, returning a distinct state
of the same type. It belongs to the constructor's translation. -/
def stateCall (ctx : RfcAcceptance.Context) (xs : Array Expr)
    (constructor : Name) (previous t : Expr) : MetaM (Option Expr) := do
  let some (call, args, next) ← constructorAnswer ctx xs t | return none
  unless (← constSource ctx call) == (← constSource ctx constructor) do return none
  unless args.contains previous && next != previous do return none
  unless ← isDefEq (← inferType previous) (← inferType next) do return none
  for a in args do
    unless ← suppliedArgument ctx xs a do return none
  return some next

/-- A state-building hypothesis may be a translated call, or an optional
call with identity in the absent branch and the same result in the present
branch. An equality alone is not a state-building hypothesis. -/
def stateStep (ctx : RfcAcceptance.Context) (xs : Array Expr)
    (constructor : Name) (previous t : Expr) : MetaM (Option Expr) := do
  if let some next ← stateCall ctx xs constructor previous t then return some next
  let (``Option.casesOn, #[_, _, choice, absent, present]) := t.getAppFnArgs | return none
  unless xs.contains choice do return none
  let some (_, l, r) := absent.eq? | return none
  let next := if l == previous then r else if r == previous then l else previous
  unless xs.contains next && next != previous do return none
  let .lam n ty body bi := present | return none
  withLocalDecl n bi ty fun value => do
    let result ← stateCall ctx (xs.push value) constructor previous (body.instantiate1 value)
    return if result == some next then some next else none

/-- The hypotheses and states on a constructor path. -/
structure StartPath where
  used : Array Expr := #[]
  states : Array Expr := #[]

/-- Find paths from a constructor answer to the related state. Each step
consumes a distinct hypothesis and never revisits a state. Two paths are
enough to detect ambiguity. -/
def startPaths (ctx : RfcAcceptance.Context) (xs hyps : Array Expr)
    (constructor : Name) (current target : Expr) (path : StartPath) :
    Nat → MetaM (Array StartPath)
  | 0 => pure (if current == target then #[path] else #[])
  | fuel + 1 => do
    if current == target then return #[path]
    let mut paths := #[]
    for h in hyps do
      if path.used.contains h then continue
      let some next ← stateStep ctx xs constructor current (← inferType h) | continue
      if path.states.contains next then continue
      let more ← startPaths ctx xs hyps constructor next target
        { used := path.used.push h, states := path.states.push next } fuel
      paths := paths ++ more
      if paths.size > 1 then return paths
    return paths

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
    let mut acceptedPath : StartPath := {}
    let mut candidates : Array (Expr × Name × Array Expr × Expr) := #[]
    for h in hyps do
      if let some a ← constructorAnswer ctx xs (← inferType h) then
        candidates := candidates.push (h, a)
    let mut answers := 0
    for candidate in candidates do
      let (h, c, _, s) := candidate
      -- A call from a state built by another candidate is a step, not a
      -- second constructor. Do not let it bypass that earlier answer.
      let mut derived := false
      for other in candidates do
        if other.1 == h then continue
        let next ← stateCall ctx xs other.2.1 other.2.2.2 (← inferType h)
        if next == some s then derived := true
      if derived then continue
      let path : StartPath := { used := #[h], states := #[s] }
      let paths ← startPaths ctx xs hyps c s (related.getD s) path hyps.size
      answers := answers + paths.size
      if answer.isNone then
        if let some path := paths[0]? then
          answer := some candidate
          acceptedPath := path
    if answers > 1 then
      found := found.refuse
        s!"B1 (hypotheses): {answers} hypotheses are constructor answers; the start state is built by one"
    let start := acceptedPath.states.back?
    match answer with
    | none =>
      found := found.refuse
        "B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built"
    | some (h, c, config, s) =>
      found := { found with constructor := some c }
      found := found.note
        s!"constructor: {← h.fvarId!.getUserName}, {c} on {← namesIn xs (mkAppN (mkConst c) config)} builds {← s.fvarId!.getUserName}"
      for step in acceptedPath.used.toList.drop 1 do
        found := found.note s!"initialization: {← step.fvarId!.getUserName}"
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
      if acceptedPath.used.contains h then continue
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
          if acceptedPath.states.contains x || !users.any (·.containsFVar x.fvarId!) then
            others := others.push x
        if others.isEmpty then
          found := found.note s!"storage: {name}, {head.get!}"
          found ← checkLiterals found s!"hypothesis {name}" t
        else
          found := found.refuse
            s!"B1 (hypotheses): {name} is a storage form on {← namesIn others t}, which is not storage the constructor or the layer takes: {← short t}"
      else if ← isForm livenessForms then
        if acceptedPath.states.any (t.containsFVar ·.fvarId!) then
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

/-! # The shape report: `#stack_shape_report`

`#stack_shape` checks the form of a top theorem. The classes of holes found
in the readings of link, IP, UDP and TCP sit inside the readings it
accepts: the `Rfc` a top theorem names. `#stack_shape_report t` reads them.
It is report only: it prints its findings as information and fails no
build. When the plan's step 4 lands, its checks move into `#stack_shape`'s
refusals. `t` is a top theorem (each `Rfc` its form takes is read) or a
definition whose value is an `Rfc` (read for any arguments).

The reading is the `Rfc` with its wrappers unfolded (`tcpHostForm` is
`HostCalls.form` with its configuration); its events are the constructors
of its event type. Each constructor is followed down every way its four
sides (`below`, `above`, `up`, `down`) can come out: where a side is stuck
on an argument (a `match` on an `Option`, the list of frames), the argument
is split into its constructors, at most six deep. A path is one such
event: a constructor with the constructors chosen for its arguments.

* **C5, tagged discards.** A path that takes an input (`below` or `above`
  not empty) and gives nothing (`up` and `down` empty) is a discard. Each
  one must be named, by constructor, by an `@[rfc_discard P C …]` tag (see
  `RfcTags`): the predicate `P` quotes the RFC's permission in its
  docstring (`RFC text (verbatim):`), the step at that constructor reaches
  `P`, and the tagged theorem is a negative witness about `P` or the
  constructor resting on the foundations alone. Untagged discards are
  listed, with whether the step leaves the state unchanged (a drop) or
  keeps the input in the state.
* **C6, a nonvacuous `Due`.** The reading's `Due` must not be the default
  `False`, unless it is a definition tagged `@[rfc_no_deadline]` whose
  docstring quotes the RFC. A theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l
  t` for the same reading must exist (the witness that recoverability can
  fail), and the theorems stating `r.Recoverable l t` at every `t` (no
  hypothesis names `t`) are listed: each one says the reading has no
  deadline.
* **C7, logs finished only by timer or drain events.** A path that takes
  nothing from either neighbour is an `Own` event, the kind
  `Rfc.Recoverable` may finish a log with. Each must be tagged
  `@[rfc_trigger timer C …]` or `@[rfc_trigger drain C …]` on a negative
  witness naming the constructor. The theorems concluding `r.Recoverable`
  for the reading whose proofs name the constructor are listed with it: an
  untagged event they name is an event used to finish logs with no trigger.
  An event argument of function type, or a structure of functions, is a
  free choice of the log and is listed too.
* **B3, the readings' configuration.** The values the reading is applied
  to are followed into the structures they build (unfolding the
  definitions of the specs, of `core/verification` and of the theorem's own
  package that build them, which `#stack_shape`'s B3 does not enter), and
  every field fixed to a closed value (a literal, a Rust constant, a
  function written in place) is listed, with the field's tag; so are the
  literals inside a function written in place for a field built from
  binders (`getMaxSizes := fun … => (lengthLimit true 0, …)`). Each
  `Reading` the form takes is read the same way: every structure written in
  its definition, or in the `rfc-form` definitions it names, with a field
  given a closed value (TCP's `returnRoute := none`, IP's link failure read
  as a constant record).
* **E, configuration fields.** Every field of those structures carries one
  of `@[rfc_must v]` (only the value `v`), `@[rfc_from_config]` (a binder,
  never a literal) or `@[rfc_optional S.f …]` (on the theorem that the Rust
  implements the branch chosen, the field's docstring quoting the RFC). A
  fixed value in an `rfc_from_config` field, or one other than `v` in an
  `rfc_must` field, is listed as a violation; untagged fields are listed.
-/

namespace ShapeReport

open RfcAcceptance StackShape RfcTags

/-- Runs `x` with a heartbeat budget of its own (the limit itself is not
raised); a timeout or an error gives `none`, so the report never fails a
build. -/
def guarded (x : MetaM α) : MetaM (Option α) :=
  withCurrHeartbeats do
    tryCatchRuntimeEx (some <$> x) fun _ => pure none

/-- What one side of an event gives, as far as its constructors show. -/
inductive Side where
  | empty
  | some
  | unknown
  deriving BEq, Inhabited

/-- The side `e` (a list) as its head shows it. -/
def sideOf (e : Expr) : MetaM Side := do
  let w ← whnf e
  if w.isAppOf ``List.nil then return .empty
  if w.isAppOf ``List.cons then return .some
  return .unknown

/-- Whether nothing blocks `w`: a constructor, a literal, a binder. -/
def settled (w : Expr) : MetaM Bool := do
  if w.isLit || w.isLambda || w.isForall || w.isSort then return true
  isConstructorApp w

/-- The variable among `cands` whose value `t` waits on: the discriminant
of a stuck `match`, the major premise of a stuck recursor, or one found in
the arguments of a stuck application. -/
partial def blocker (cands : Array Expr) (fuel : Nat) (t : Expr) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let w ← whnf t
  if w.isFVar then return if cands.contains w then some w else none
  if ← settled w then return none
  if let .proj _ _ b := w then return ← blocker cands (fuel - 1) b
  if let some app ← matchMatcherApp? w (alsoCasesOn := true) then
    for d in app.discrs do
      if let some x ← blocker cands (fuel - 1) d then return some x
    -- A nested pattern (`.send4 … (.refused why)`) waits inside the
    -- matcher's body, on an argument of a discriminant: unfold the matcher.
    let .const m ls := w.getAppFn | return none
    let some (.defnInfo d) := (← getEnv).find? m | return none
    return ← blocker cands (fuel - 1) ((d.value.instantiateLevelParams d.levelParams ls).beta w.getAppArgs)
  if let .const c _ := w.getAppFn then
    if let some (.recInfo rv) := (← getEnv).find? c then
      match w.getAppArgs[rv.getMajorIdx]? with
      | some m => return ← blocker cands (fuel - 1) m
      | none => return none
  for a in w.getAppArgs.reverse do
    if ← notValue a then continue
    if let some x ← blocker cands (fuel - 1) a then return some x
  return none

/-- The constructors a variable can be split into: those of an inductive
type with no indices that is not a proposition, with its parameters and
universe levels. -/
def splittable (x : Expr) : MetaM (Option (Array Name × Array Expr × List Level)) := do
  let t ← whnf (← inferType x)
  if ← isProp t then return none
  let .const i us := t.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? i | return none
  if iv.numIndices != 0 then return none
  return some (iv.ctors.toArray, t.getAppArgs.extract 0 iv.numParams, us)

/-- The short name of a constant: its last component. -/
def shortName (n : Name) : String := (n.updatePrefix .anonymous).toString

/-- One event as far as the report reads it. -/
structure Path where
  /-- The constructors chosen, the event's own first. -/
  ctors : Array Name := #[]
  /-- The arguments split, as `x := c`. -/
  splits : Array String := #[]
  below : Side := .unknown
  above : Side := .unknown
  up : Side := .unknown
  down : Side := .unknown
  /-- What the report says of it (filled in by the checks). -/
  notes : Array String := #[]
  /-- The step leaves the state as it was (`q' = q`); none when the reading
  has no step relation to read. -/
  unchanged : Option Bool := none
  /-- The step at this event reduces to `False`: no log has it. -/
  ruledOut : Bool := false
  deriving Inhabited

/-- The path as text: `recv4 [out := none]`. -/
def Path.show (p : Path) : String :=
  let top := shortName (p.ctors[0]?.getD .anonymous)
  if p.splits.isEmpty then top else s!"{top} [{", ".intercalate p.splits.toList}]"

/-- Takes an input from a neighbour and gives nothing to either. -/
def Path.silent (p : Path) : Bool :=
  (p.below != .empty || p.above != .empty) && p.up == .empty && p.down == .empty &&
    (p.below == .some || p.above == .some)

/-- Takes nothing from either neighbour (`Rfc.Own`). -/
def Path.own (p : Path) : Bool := p.below == .empty && p.above == .empty

/-- Every path of the event `ev` (whose argument variables are `cands`),
`depth` splits deep at most; `k` reads each path inside its binders, with
the variables of its arguments. -/
partial def explore (r : Expr) (cands : Array Expr) (ev : Expr) (p : Path) (depth : Nat)
    (k : Path → Expr → Array Expr → MetaM Path) : MetaM (Array Path) := do
  let fields := #[`Machines.Rfc.below, `Machines.Rfc.above, `Machines.Rfc.up, `Machines.Rfc.down]
  let mut sides : Array (Expr × Side) := #[]
  for f in fields do
    let e ← mkAppM f #[r, ev]
    sides := sides.push (e, ← sideOf e)
  let p := { p with below := sides[0]!.2, above := sides[1]!.2, up := sides[2]!.2, down := sides[3]!.2 }
  if depth == 0 || sides.all (·.2 != .unknown) then return #[← k p ev cands]
  let mut found := none
  for (e, s) in sides do
    if s == .unknown then
      if let some x ← blocker cands 12 e then
        found := some x
        break
  let some x := found | return #[← k p ev cands]
  let some (ks, params, us) ← splittable x | return #[← k p ev cands]
  let name := (← x.fvarId!.getUserName).eraseMacroScopes
  let mut out := #[]
  for kn in ks do
    let kApp := mkAppN (mkConst kn us) params
    let sub ← forallTelescopeReducing (← inferType kApp) fun ys _ => do
      let ev' := ev.replaceFVar x (mkAppN kApp ys)
      let ys' ← ys.filterM fun y => return !(← notValue y)
      explore r ((cands.erase x) ++ ys') ev'
        { p with splits := p.splits.push s!"{name} := {shortName kn}", ctors := p.ctors.push kn }
        (depth - 1) k
    out := out ++ sub
  return out

/-- Whether `t`, the type of an event's argument, is a function or a
structure with a function among its fields: a free choice of the log. -/
def functionTyped (t : Expr) : MetaM Bool := do
  let t ← whnf t
  if t.isForall then return !(← isProp t)
  let .const c _ := t.getAppFn | return false
  let env ← getEnv
  unless isStructure env c do return false
  let some (.inductInfo i) := env.find? c | return false
  let [k] := i.ctors | return false
  let some info := env.find? k | return false
  forallTelescopeReducing (info.instantiateTypeLevelParams (t.getAppFn.constLevels!)) fun ys _ => do
    (ys.extract i.numParams ys.size).anyM fun y => do
      let yt ← whnf (← inferType y)
      return yt.isForall && !(← isProp yt)

/-- The constants `start` reaches through the definitions of the specs, of
`core/verification` and of any hand-written package, at most `limit` of them,
stopping at the translation, Aeneas's library and Lean's core. -/
partial def reaches (ctx : RfcAcceptance.Context) (start : Array Name) (target : Name) (limit : Nat := 4000) :
    CoreM Bool := do
  let mut todo := start.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if c == target then return true
    if seen.contains c || seen.size ≥ limit then continue
    seen := seen.insert c
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => continue
    | _ =>
      match (← getEnv).find? c with
      | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ todo
      | _ => pure ()
  return false

/-- The docstring of `c` holds a quote `cargo xtask rfc-quotes` checks. -/
def quoted (c : Name) : CoreM Bool := do
  match ← findDocString? (← getEnv) c with
  | some s => return (s.splitOn "RFC text (verbatim):").length > 1
  | none => return false

/-- Why the witness `w` is not a negative witness about one of `about`, or
none: a theorem whose conclusion is a negation, naming one of `about`,
resting on the foundations alone. -/
def badWitness (w : Name) (about : Array Name) : MetaM (Option String) := do
  let some (.thmInfo ti) := (← getEnv).find? w | return some s!"{w} is not a theorem"
  let negation ← forallTelescope ti.type fun _ b => return b.isAppOf ``Not || b.isConstOf ``False
  unless negation do return some s!"{w} does not conclude a negation"
  let used := ti.type.getUsedConstants
  unless about.any used.contains do
    return some s!"{w} names none of {about.toList}"
  let extra ← extraAxioms w
  unless extra.isEmpty do return some s!"{w} rests on {extra.toList}"
  return none

/-- The step relation of a reading built by `Rfc.ofSteps`: the `step` its
`Allowed` runs (`∃ q, Rfc.Runs init step log q`). -/
def stepOf (r : Expr) : MetaM (Option Expr) := do
  let allowed ← whnf (← mkAppM `Machines.Rfc.Allowed #[r])
  let found := allowed.find? fun e => e.isAppOf `Machines.Rfc.Runs && e.getAppNumArgs == 6
  match found with
  | some e =>
    let step := e.getArg! 3
    return if step.hasLooseBVars then none else some step
  | none => return none

/-- The body of the step at the event `ev`, with fresh states. -/
def stepAt (step ev : Expr) (k : Expr → Expr → Expr → MetaM α) : MetaM (Option α) := do
  let ty ← whnf (← inferType step)
  let .forallE n q _ _ := ty | return none
  withLocalDeclD n q fun s => withLocalDeclD `q' q fun s' => do
    let body ← whnf (mkApp3 step s ev s')
    return some (← k body s s')

/-- Whether the proposition `e` reduces to `False` through its
conjunctions, existentials and disjunctions (each disjunct): a step no log
has, such as UDP's `.step (.arrival …) (.send …)`. -/
partial def refuted (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let w ← whnf e
  if w.isConstOf ``False then return true
  -- `x ≠ x` (`SendResultUp6`'s `frames ≠ []` at `frames := []`).
  if let .forallE _ d b _ := w then
    if b.isConstOf ``False then
      if let some (_, x, y) := d.eq? then
        if ← withReducible (isDefEq x y) then return true
  match w.getAppFnArgs with
  | (``And, #[a, b]) => return (← refuted (fuel - 1) a) || (← refuted (fuel - 1) b)
  | (``Or, #[a, b]) => return (← refuted (fuel - 1) a) && (← refuted (fuel - 1) b)
  -- Two different constructors are never equal (`.sent = .refused why`).
  | (``Eq, #[_, x, y]) =>
    let x ← whnf x
    let y ← whnf y
    match x.getAppFn, y.getAppFn with
    | .const cx _, .const cy _ =>
      let env ← getEnv
      return cx != cy && (env.find? cx matches some (.ctorInfo _)) &&
        (env.find? cy matches some (.ctorInfo _))
    | _, _ => return false
  | (``Exists, #[_, .lam n t b bi]) =>
    withLocalDecl n bi t fun x => refuted (fuel - 1) (b.instantiate1 x)
  | _ => return false

/-- Whether some conjunct of the proposition `e`, reduced through its
conjunctions and existentials, meets `f`. -/
partial def anyConjunct (fuel : Nat) (e : Expr) (f : Expr → Bool) : MetaM Bool := do
  if fuel == 0 then return false
  let w ← whnf e
  if f w then return true
  match w.getAppFnArgs with
  | (``And, #[a, b]) => return (← anyConjunct (fuel - 1) a f) || (← anyConjunct (fuel - 1) b f)
  | (``Exists, #[_, .lam n t b bi]) =>
    withLocalDecl n bi t fun x => anyConjunct (fuel - 1) (b.instantiate1 x) f
  | _ => return false

/-- The heads a reading goes by: `r`'s head constant and the heads of what
it unfolds to, wrapper by wrapper, at most four. -/
def headChain (env : Environment) (r : Expr) : Array Name := Id.run do
  let mut out := #[]
  let mut e := r
  for _ in [0:4] do
    let .const c ls := e.getAppFn | break
    -- `Rfc.ofSteps` and the structure are how every reading is built, not
    -- which one it is.
    if c == `Machines.Rfc.ofSteps || c == `Machines.Rfc.mk then break
    out := out.push c
    let some (.defnInfo d) := env.find? c | break
    e := (d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs
    e := e.headBeta
  return out

/-- The reading `r` with its wrappers unfolded: each definition of a spec,
of `core/verification` or of a hand-written package whose value is another
application of a definition of the same type, until one whose value is the
`Rfc` itself (`Rfc.ofSteps`, a structure). -/
partial def readingOf (ctx : RfcAcceptance.Context) (r : Expr) (fuel : Nat := 4) : MetaM Expr := do
  if fuel == 0 then return r
  let .const c ls := r.getAppFn | return r
  let some (.defnInfo d) := (← getEnv).find? c | return r
  match ← constSource ctx c with
  | .leanCore | .library | .translation .. => return r
  | _ =>
    let v := ((d.value.instantiateLevelParams d.levelParams ls).beta r.getAppArgs).headBeta
    let .const c' _ := v.getAppFn | return r
    if c' == `Machines.Rfc.ofSteps || c' == `Machines.Rfc.mk then return r
    unless (← getEnv).find? c' matches some (.defnInfo _) do return r
    readingOf ctx v (fuel - 1)

/-- The theorems about the reading the report reads, from one pass over
the environment's hand-written theorems. -/
structure Scan where
  /-- Theorems concluding `r.Recoverable l t`, with the constants their
  proofs name. -/
  finishers : Array (Name × Array NameSet) := #[]
  /-- Of those, the ones for every `t`. -/
  always : Array Name := #[]
  /-- Theorems `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t`. -/
  witnesses : Array Name := #[]

/-- `∃ x, …` stripped of its existentials. -/
partial def stripExists (e : Expr) : Expr :=
  match e.getAppFnArgs with
  | (``Exists, #[_, .lam _ _ b _]) => stripExists b
  | _ => e

/-- Whether the `Rfc` argument of `e` (`Rfc.Recoverable` or `Rfc.Allowed`
applied) goes by one of `heads`. -/
def about (env : Environment) (heads : Array Name) (e : Expr) : Bool :=
  match e.getAppArgs[5]? with
  | some r => (headChain env r).any heads.contains
  | none => false

/-- The proof of a theorem concluding `r.Recoverable`, with what builds its
finishing extension: the definitions of the hand-written packages outside
the specs and `core/verification` it names (`reclaimTag`, `drainAll`), the
auxiliary lemmas Lean split it into, and the lemmas of those packages that
hand back an extension of the reading's own events (their statement names
`r.Own` or `r.Recoverable`, as `finish_one_live_record` does), transitively,
at most `limit` constants. -/
partial def finisherValues (ctx : RfcAcceptance.Context) (heads : Array Name) (value : Expr)
    (limit : Nat := 20000) : CoreM (Array Expr) := do
  let mut todo := value.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out := #[value]
  let env ← getEnv
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c || seen.size ≥ limit then continue
    seen := seen.insert c
    match ← constSource ctx c with
    | .own | .other _ =>
      match env.find? c with
      | some (.defnInfo d) =>
        out := out.push d.value
        todo := d.value.getUsedConstants.toList ++ todo
      | some (.thmInfo t) =>
        let builds := (t.type.find? fun e =>
          (e.isAppOf `Machines.Rfc.Own || e.isAppOf `Machines.Rfc.Recoverable) &&
            about env heads e).isSome
        if c.isInternal || builds then
          out := out.push t.value
          todo := t.value.getUsedConstants.toList ++ todo
      | _ => pure ()
    | _ => pure ()
  return out

/-- The constructors an event term is built from, unfolding the
definitions of the hand-written packages at its head (`reclaimTag t` is
`{ pair := none, opens := none, ev := .entry (.reclaimed t) }`). -/
partial def ctorsIn (ctx : RfcAcceptance.Context) (fuel : Nat) (e : Expr) : CoreM NameSet := do
  if fuel == 0 then return {}
  let e := e.headBeta
  let .const c ls := e.getAppFn | return {}
  let env ← getEnv
  match env.find? c with
  | some (.ctorInfo _) =>
    let mut out : NameSet := ({} : NameSet).insert c
    for a in e.getAppArgs do
      out := (← ctorsIn ctx (fuel - 1) a).foldl (·.insert ·) out
    return out
  | some (.defnInfo d) =>
    match ← constSource ctx c with
    | .own | .other _ =>
      ctorsIn ctx (fuel - 1) ((d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs)
    | _ => return {}
  | _ => return {}

/-- The events the expressions build, each as the constructors it is built
from: an element of a list of events (`[.host (.conn nm (reclaimTag t))]`),
or the body of a function that makes one (`replies.map fun r => .sendReply
…`). A case analysis names constructors in neither place. -/
partial def builtEvents (ctx : RfcAcceptance.Context) (ev : Name) (values : Array Expr) :
    CoreM (Array NameSet) := do
  let env ← getEnv
  let isEvent (e : Expr) : Bool := match e.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo k) => k.induct == ev
      | _ => false
    | _ => false
  let mut seen : Std.HashSet Expr := {}
  let mut out := #[]
  let mut stack := values.toList
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a =>
      if e.isAppOfArity ``List.cons 3 && (e.getArg! 0).getAppFn.constName? == some ev then
        out := out.push (← ctorsIn ctx 8 (e.getArg! 1))
      -- `have e := .deliverError r; …` then `e :: ext`.
      if f.isLambda && isEvent a then out := out.push (← ctorsIn ctx 8 a)
      -- `refine ⟨.completeReasm4 …, …⟩` for `∃ e, …`, then `e :: ext`.
      if e.isAppOfArity ``Exists.intro 4 && isEvent (e.getArg! 2) then
        out := out.push (← ctorsIn ctx 8 (e.getArg! 2))
      stack := f :: a :: stack
    | .lam _ t b _ =>
      if isEvent b then out := out.push (← ctorsIn ctx 8 b)
      stack := t :: b :: stack
    | .forallE _ t b _ => stack := t :: b :: stack
    | .letE _ t v b _ =>
      if isEvent v then out := out.push (← ctorsIn ctx 8 v)
      stack := t :: v :: b :: stack
    | .mdata _ b | .proj _ _ b => stack := b :: stack
    | _ => pure ()
  return out

/-- One pass over the theorems of the hand-written packages. -/
def scan (ctx : RfcAcceptance.Context) (heads : Array Name) (ev : Name) : MetaM Scan := do
  let env ← getEnv
  let mut out : Scan := {}
  let mut cands : Array (Name × TheoremVal) := #[]
  for (n, info) in env.constants.toList do
    let .thmInfo ti := info | continue
    -- Theorems of this file have no module; they are its own.
    if let some m := moduleOf env n then
      match ← moduleSource ctx m with
      | .leanCore | .library | .translation .. => continue
      | _ => pure ()
    let used := ti.type.getUsedConstants
    if used.contains `Machines.Rfc.Recoverable then cands := cands.push (n, ti)
  -- In name order, so the report reads the same on every run.
  for (n, ti) in cands.qsort (fun a b => toString a.1 < toString b.1) do
    let concl := ti.type.getForallBody
    if concl.isAppOf `Machines.Rfc.Recoverable && about env heads concl then
      let names ← builtEvents ctx ev (← finisherValues ctx heads ti.value)
      out := { out with finishers := out.finishers.push (n, names) }
      let every ← forallTelescope ti.type fun xs b => do
        let t := b.appArg!
        unless t.isFVar && xs.contains t do return false
        xs.allM fun x => do
          if x == t then return true
          return !(← inferType x).containsFVar t.fvarId!
      if every then out := { out with always := out.always.push n }
    if !ti.type.isForall then
      match (stripExists ti.type).getAppFnArgs with
      | (``And, #[a, b]) =>
        if a.isAppOf `Machines.Rfc.Allowed && b.isAppOf ``Not &&
            b.appArg!.isAppOf `Machines.Rfc.Recoverable && about env heads b.appArg! &&
            (← extraAxioms n).isEmpty then
          out := { out with witnesses := out.witnesses.push n }
      | _ => pure ()
  return out

/-- The checks on one path, read inside its binders: C5 on a discard, C7
on an event of this side alone. -/
def readPath (ctx : RfcAcceptance.Context) (step : Option Expr) (allowed : Expr)
    (finishers : Array (Name × Array NameSet)) (p : Path) (ev : Expr) (vars : Array Expr) :
    MetaM Path := do
  let env ← getEnv
  let mut p := p
  -- The step at this event: whether any log has it, whether it leaves the
  -- state as it was, and which arguments it pins by an equation.
  let read ← match step with
    | some st => stepAt st ev fun body s s' => do
        let same := (body.find? fun e => match e.eq? with
          | some (_, a, b) => (a == s' && b == s) || (a == s && b == s')
          | none => false).isSome
        let pinned ← vars.filterM fun v => anyConjunct 8 body fun e => match e.eq? with
          | some (_, a, b) => a == v || b == v
          | none => false
        let gone := (← guarded (refuted 16 body)).getD false
        return (body.getUsedConstants, same, gone, pinned)
    | none => pure none
  if let some (_, _, true, _) := read then return { p with ruledOut := true }
  if let some (_, same, _, _) := read then p := { p with unchanged := some same }
  let reachFrom := match read with
    | some (cs, _, _, _) => cs
    | none => allowed.getUsedConstants
  let pinned := match read with | some (_, _, _, ps) => ps | none => #[]
  -- Arguments the log picks freely: a function the step does not pin.
  for v in vars do
    if pinned.contains v then continue
    if ← functionTyped (← inferType v) then
      let name := (← v.fvarId!.getUserName).eraseMacroScopes
      let ty ← short (← inferType v) 80
      let line := s!"C7 free choice: {shortName p.ctors[0]!} has the argument {name} : {ty}, a function the log picks per event"
      p := { p with notes := p.notes.push line }
  if p.silent then
    let tagged := (tagsOf env .discard).filter fun t => (t.about.extract 1 t.about.size).any p.ctors.contains
    if tagged.isEmpty then
      let what := match p.unchanged with
        | some true => "; the step leaves the state as it was (a drop)"
        | some false => "; the step changes the state"
        | none => ""
      let took := if p.below == .some then "from below" else "from above"
      p := { p with notes := p.notes.push s!"C5 untagged discard: {p.show} takes an input {took} and gives nothing up or down{what}" }
    for t in tagged do
      let pred := t.about[0]!
      let mut why := #[]
      unless ← quoted pred do why := why.push s!"{pred}'s docstring has no `RFC text (verbatim):` quote"
      unless ← reaches ctx reachFrom pred do why := why.push s!"the step at {p.show} does not reach {pred}"
      if let some w ← badWitness t.decl (t.about) then why := why.push w
      p := { p with notes := p.notes.push <|
        if why.isEmpty then s!"C5 tagged: {p.show} by {t.decl} ({pred})"
        else s!"C5 tag fails: {p.show} by {t.decl}: {"; ".intercalate why.toList}" }
  if p.own then
    let tagged := ((tagsOf env .timer) ++ (tagsOf env .drain)).filter
      fun t => t.about.any p.ctors.contains
    -- A proof finishes a log with the event when it builds an event of
    -- every constructor of the path.
    let named := finishers.filter (fun f => f.2.any fun s => p.ctors.all s.contains) |>.map (·.1)
    let finishing := if named.isEmpty then ""
      else s!"; built in {named.size} proof{if named.size == 1 then "" else "s"} of `Recoverable`: {", ".intercalate ((named.toList.take 3).map toString)}{if named.size > 3 then ", …" else ""}"
    if tagged.isEmpty then
      let head := if named.isEmpty then "C7 untagged" else "C7 finishes logs, no trigger"
      p := { p with notes := p.notes.push s!"{head}: {p.show} takes nothing from either neighbour{finishing}" }
    for t in tagged do
      let kind := if t.kind == .timer then "timer" else "drain"
      p := { p with notes := p.notes.push <|
        match ← badWitness t.decl t.about with
        | none => s!"C7 tagged {kind}: {p.show} by {t.decl}"
        | some why => s!"C7 tag fails: {p.show} by {t.decl}: {why}" }
  return p

/-- A field of a configuration structure, or an argument of the reading,
and the value it is given. -/
structure Field where
  /-- Where it is: `ipChoices.timestampOption`. -/
  place : String
  /-- The structure's projection (none for an argument of the reading). -/
  proj : Option Name
  value : String
  /-- The value has no free variable: it is fixed, not the configuration's. -/
  fixed : Bool
  /-- The tag's verdict, or none for an untagged field. -/
  tag : Option String := none
  /-- A tagged field whose value breaks its tag. -/
  breaks : Bool := false
  /-- For a value built from binders: the literals written inside it. -/
  inner : Array String := #[]

/-- Whether values of type `t` are structures of the specs or of
`core/verification` (not of Lean's core or of a library or a translation),
after its arguments. -/
def configType (ctx : RfcAcceptance.Context) (t : Expr) : MetaM Bool :=
  forallTelescopeReducing t fun _ b => do
    let .const c _ := (← whnf b).getAppFn | return false
    unless isStructure (← getEnv) c do return false
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => return false
    | _ => return true

/-- The tag of a field and what its value makes of it. -/
def fieldTag (proj : Name) (value : Expr) (fixed : Bool) : MetaM (Option String × Bool) := do
  let env ← getEnv
  let ts := (tags env).filter fun t =>
    (t.decl == proj && (t.kind == .must || t.kind == .fromConfig)) ||
    (t.kind == .optional && t.about.contains proj)
  let some t := ts[0]? | return (none, false)
  match t.kind with
  | .must =>
    let some v := t.value | return (some "rfc_must", false)
    let same ← try isDefEq value v catch _ => pure false
    let shown ← short v 40
    return (some (if same then "rfc_must" else s!"rfc_must {shown}, given another value"), !same)
  | .fromConfig =>
    return (some (if fixed then "rfc_from_config, given a fixed value" else "rfc_from_config"), fixed)
  | _ =>
    let mut why := #[]
    unless ← quoted proj do why := why.push "no `RFC text (verbatim):` quote in its docstring"
    if let some w := (← badConsistency t.decl) then why := why.push w
    return (some (if why.isEmpty then s!"rfc_optional ({t.decl})" else s!"rfc_optional ({t.decl}): {"; ".intercalate why.toList}"),
      !why.isEmpty)
where
  badConsistency (w : Name) : MetaM (Option String) := do
    let some (.thmInfo _) := (← getEnv).find? w | return some s!"{w} is not a theorem"
    let extra ← extraAxioms w
    return if extra.isEmpty then none else some s!"{w} rests on {extra.toList}"

/-- The fields the value `v` (at `place`) fixes or takes from binders,
following structures and the definitions that build them. -/
partial def configFields (ctx : RfcAcceptance.Context) (place : String) (v : Expr) (fuel : Nat) :
    StateT (Array Field) MetaM Unit := do
  if fuel == 0 then return
  if ← notValue v then return
  -- A function building a structure (`cfgOf := tcpLocalConfigOf r`): its body.
  let v ← instantiateMVars v
  if v.isLambda then
    lambdaTelescope v fun _ b => configFields ctx place b (fuel - 1)
    return
  let w ← whnfCore v
  let env ← getEnv
  let .const c ls := w.getAppFn | return
  match env.find? c with
  | some (.ctorInfo kv) =>
    unless isStructure env kv.induct do return
    let names := getStructureFields env kv.induct
    for i in [0:names.size] do
      let some fv := w.getAppArgs[kv.numParams + i]? | continue
      let fname := names[i]!
      let proj := kv.induct ++ fname
      let here := s!"{place}.{fname}"
      if ← notValue fv then continue
      if ← configType ctx (← inferType fv) then
        configFields ctx here fv (fuel - 1)
      else
        let fw ← whnfCore fv
        let fixed := !fw.hasFVar
        let (tag, breaks) ← fieldTag proj fw fixed
        -- A function written in place (`getMaxSizes := fun … => (lengthLimit true 0, …)`):
        -- the values it fixes inside.
        let (_, lits) ← if fixed || !fw.isLambda then pure ((), #[]) else (literals fw).run #[]
        let value ← short fw 70
        modify (·.push { place := here, proj := some proj, value, fixed, tag, breaks, inner := lits })
  | some (.defnInfo d) =>
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => return
    | _ =>
      let body := ((d.value.instantiateLevelParams d.levelParams ls).beta w.getAppArgs).headBeta
      configFields ctx place body (fuel - 1)
  | _ => return

/-- The configuration the reading `rd` is applied to: each value argument,
followed into the structures it builds. -/
def readingFields (ctx : RfcAcceptance.Context) (rd : Expr) : MetaM (Array Field) := do
  let .const c _ := rd.getAppFn | return #[]
  let names ← forallTelescope (← inferType rd.getAppFn) fun ps _ => ps.mapM fun p => p.fvarId!.getUserName
  let mut out := #[]
  let args := rd.getAppArgs
  for i in [0:args.size] do
    let a := args[i]!
    if ← notValue a then continue
    let place := s!"{shortName c} {(names[i]?.getD `arg).eraseMacroScopes}"
    if ← configType ctx (← inferType a) then
      let (_, fs) ← (configFields ctx place a 6).run #[]
      out := out ++ fs
    else if (← whnf (← inferType a)).isForall then
      -- A function argument (`cfgOf`): the structures it builds.
      let (_, fs) ← (configFields ctx place a 6).run #[]
      out := out ++ fs
    else
      let fixed := !a.hasFVar
      out := out.push { place, proj := none, value := ← short a 70, fixed }
  return out

/-- C6 on the reading `r`: its `Due`, the witness and the theorems that it
is recoverable at every time. -/
def checkDue (r : Expr) (sc : Scan) : MetaM (Array String) := do
  let env ← getEnv
  let mut out := #[]
  let rw ← whnf r
  let fields := getStructureFields env `Machines.Rfc
  let some i := fields.findIdx? (· == `Due) | return #["C6: the reading's `Due` cannot be read"]
  let due ← if rw.isAppOf `Machines.Rfc.mk then pure (rw.getArg! (5 + i)) else mkAppM `Machines.Rfc.Due #[r]
  let tagged := (tagsOf env .noDeadline).filter fun t =>
    due.getAppFn.constName? == some t.decl ||
      (due.isLambda && (due.getUsedConstants.contains t.decl))
  if let some t := tagged[0]? then
    if ← quoted t.decl then
      out := out.push s!"C6: Due is {t.decl}, no deadline by the RFC (tagged rfc_no_deadline, quoted)"
    else
      out := out.push s!"C6 tag fails: Due is {t.decl}, tagged rfc_no_deadline, with no `RFC text (verbatim):` quote in its docstring"
  else if rw.isAppOf `Machines.Rfc.mk then
    let isFalse ← forallTelescopeReducing (← inferType due) fun ys _ => do
      return (← whnf (mkAppN due ys)).isConstOf ``False
    if isFalse then
      out := out.push "C6 no deadline: Due is the default `fun _ _ => False`, so `MeetsRfc.prepare`'s `¬ Due` asks nothing"
    else
      out := out.push s!"C6: Due is {← short due 100}"
  if sc.witnesses.isEmpty then
    out := out.push "C6 no witness: no theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t` for this reading, so no deadline is shown to bind"
  else
    out := out.push s!"C6 witness: {", ".intercalate (sc.witnesses.toList.map toString)}"
  for n in sc.always do
    out := out.push s!"C6 recoverable at every time: {n} states `Recoverable l t` with no hypothesis on t"
  return out

/-- The report on one reading `r` (an `Rfc`, in the binders of the
statement). -/
def reportRfc (ctx : RfcAcceptance.Context) (r : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let rd ← readingOf ctx r
  let heads := (headChain env r ++ headChain env rd).foldl
    (fun acc h => if acc.contains h then acc else acc.push h) #[]
  let rty ← whnf (← inferType r)
  let some evType := rty.getAppArgs[0]? | return #["the reading's type is not `Rfc E B U W D`"]
  let evType ← whnf evType
  let .const i us := evType.getAppFn | return #[s!"the events {← short evType} are not an inductive type"]
  let some (.inductInfo iv) := env.find? i | return #[s!"the events {i} are not an inductive type"]
  -- Each section with a heartbeat budget of its own (`guarded`).
  let sc := (← guarded (scan ctx heads i)).getD {}
  let step := (← guarded (stepOf r)).getD none
  let allowed := (← guarded do whnf (← mkAppM `Machines.Rfc.Allowed #[r])).getD (mkConst ``True)
  let params := evType.getAppArgs.extract 0 iv.numParams
  let mut paths : Array Path := #[]
  let mut slow : Array Name := #[]
  for kn in iv.ctors do
    let kApp := mkAppN (mkConst kn us) params
    -- Each constructor with its own budget: one that takes too long is
    -- reported, not a failed build.
    let ps ← guarded <| do forallTelescopeReducing (← inferType kApp) fun xs _ => do
      let vars ← xs.filterM fun x => return !(← notValue x)
      explore r vars (mkAppN kApp xs) { ctors := #[kn] } 6
        (readPath ctx step allowed sc.finishers)
    match ps with
    | some ps => paths := paths ++ ps
    | none => slow := slow.push kn
  let ruled := (paths.filter (·.ruledOut)).size
  paths := paths.filter (!·.ruledOut)
  let mut out := #[s!"reading: {", ".intercalate (heads.toList.map toString)}; events {i} ({iv.ctors.length} constructors, {paths.size} paths, {ruled} more the step rules out){if step.isSome then "; steps by Rfc.ofSteps" else "; no step relation (the step labels are left out)"}"]
  let notes := (paths.flatMap (·.notes)).foldl
    (fun acc l => if acc.contains l then acc else acc.push l) #[]
  let unknown := paths.filter fun p => p.below == .unknown || p.above == .unknown || p.up == .unknown || p.down == .unknown
  for p in unknown do
    out := out.push s!"undetermined: {p.show}: a side could not be read after the splits"
  for k in slow do
    out := out.push s!"undetermined: {shortName k}: reading it ran past the heartbeat budget, so the report leaves it out"
  let count (pre : String) := (notes.filter (·.startsWith pre)).size
  out := out.push s!"C5 (tagged discards): {count "C5 untagged"} untagged, {count "C5 tagged"} tagged, {count "C5 tag fails"} failing tags"
  out := out ++ notes.filter (·.startsWith "C5")
  out := out.push "C6 (nonvacuous Due):"
  out := out ++ ((← guarded (checkDue r sc)).getD #["C6: the report ran past its heartbeat budget reading Due"])
  out := out.push s!"C7 (logs finished only by timer or drain events): {count "C7 finishes logs"} untagged events built by proofs of `Recoverable`, {count "C7 untagged"} other untagged, {count "C7 tagged"} tagged, {count "C7 tag fails"} failing tags, {count "C7 free choice"} free-choice arguments"
  out := out ++ notes.filter (·.startsWith "C7 finishes")
  out := out ++ notes.filter (·.startsWith "C7 untagged")
  out := out ++ notes.filter (·.startsWith "C7 tag")
  out := out ++ notes.filter (·.startsWith "C7 free")
  let fields := (← guarded (readingFields ctx rd)).getD #[]
  let fixed := fields.filter (·.fixed)
  let broken := fields.filter (·.breaks)
  out := out.push s!"B3 (configuration in the readings): {fixed.size} fixed values of {fields.size} fields and arguments, {broken.size} breaking their tags"
  for f in fixed do
    let tag := match f.tag with | some t => s!" [{t}]" | none => ""
    out := out.push s!"B3 fixed: {f.place} := {f.value}{tag}"
  for f in broken do
    unless f.fixed do
      out := out.push s!"B3 breaks its tag: {f.place} := {f.value} [{f.tag.getD ""}]"
  for f in fields do
    unless f.inner.isEmpty do
      let more := if f.inner.size > 3 then s!" and {f.inner.size - 3} more" else ""
      out := out.push s!"B3 literal inside a configured value: {f.place} has {", ".intercalate (f.inner.toList.take 3)}{more}"
  let tagged := fields.filter (·.tag.isSome)
  let untagged := fields.filter fun f => f.proj.isSome && f.tag.isNone
  out := out.push s!"E (configuration fields): {untagged.size} untagged, {tagged.size} tagged of {(fields.filter (·.proj.isSome)).size} fields"
  for f in untagged do
    out := out.push s!"E untagged: {f.place} ({if f.fixed then "fixed" else "from binders"})"
  return out

/-- Whether `c` is declared in a layer's `rfc-form` library, where the
readings of the RFC specs are written. -/
def inRfcForm (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  let some m := moduleOf (← getEnv) c | return false
  let some p ← place ctx m | return false
  return frameworkFolders.any fun f => f.endsWith "/rfc-form" && p.folder == ctx.root ++ "/" ++ f

/-- B3 on a `Reading` the form takes: every structure written in its
definition, or in the `rfc-form` definitions it names (two deep), with a
field given a closed value. These are what the reading hands the RFC spec
in place of what the record carries (`returnRoute := none`), or a record
read as a constant (IP's link failure with empty addresses). -/
def readingStructs (ctx : RfcAcceptance.Context) (rd : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let .const c _ := rd.getAppFn | return #[]
  -- A reading written in place (`{ below := … }`, a notation at the theorem)
  -- is read as it is written.
  let inPlace := env.find? c matches some (.ctorInfo _)
  let mut defs : Array (Name × Expr) := #[]
  let mut todo : List (Name × Nat) :=
    if inPlace then rd.getUsedConstants.toList.map (·, 1) else [(c, 0)]
  if inPlace then defs := defs.push (`written_in_place, rd)
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let (n, depth) :: rest := todo | break
    todo := rest
    if seen.contains n || seen.size ≥ 400 then continue
    seen := seen.insert n
    let some (.defnInfo v) := env.find? n | continue
    unless n == c || (← inRfcForm ctx n) do continue
    defs := defs.push (n, v.value)
    if depth < 2 then
      todo := todo ++ v.value.getUsedConstants.toList.map (·, depth + 1)
  let mut out : Array String := #[]
  let mut visited : Std.HashSet Expr := {}
  for (n, v) in defs do
    let mut stack := [v]
    while !stack.isEmpty do
      let e :: rest := stack | break
      stack := rest
      if visited.contains e then continue
      visited := visited.insert e
      match e with
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b | .proj _ _ b => stack := b :: stack
      | _ => pure ()
      let .const k _ := e.getAppFn | continue
      let some (.ctorInfo kv) := env.find? k | continue
      unless isStructure env kv.induct && e.getAppNumArgs == kv.numParams + kv.numFields do continue
      -- The reading itself is code, not a value it fixes.
      if kv.induct == `Machines.Reading then continue
      match ← constSource ctx kv.induct with
      | .leanCore | .library | .translation .. => continue
      | _ => pure ()
      let names := getStructureFields env kv.induct
      for i in [0:names.size] do
        let some a := e.getAppArgs[kv.numParams + i]? | continue
        if a.hasLooseBVars || a.hasFVar || a.hasMVar then continue
        if a.isConstOf ``Unit.unit || a.isConstOf ``PUnit.unit then continue
        if ← notValue a then continue
        let proj := kv.induct ++ names[i]!
        let (tag, _) ← fieldTag proj a true
        let tagText := match tag with | some t => s!" [{t}]" | none => ""
        let line := s!"B3 fixed in the reading: {proj} := {← short a 60} (in {n}){tagText}"
        unless out.contains line do out := out.push line
  return out

/-- `unfoldLocal`, except a definition whose value is an `Rfc` or a `Reading` (a reading
written in the theorem's own package, as the Discard example's): the
report reads it by its name, as the theorems about it do. -/
def unfoldLocalKeepingReadings (ctx : RfcAcceptance.Context) (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  let e ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c ls =>
      match (← getEnv).find? c with
      | some (.defnInfo d) =>
        let reading ← forallTelescope d.type fun _ b => do
          let b ← whnf b
          return b.isAppOf `Machines.Rfc || b.isAppOf `Machines.Reading
        if reading then return .continue
        match ← constSource ctx c with
        | .own | .other _ =>
          return .visit ((d.value.instantiateLevelParams d.levelParams ls).beta x.getAppArgs)
        | _ => return .continue
      | _ => return .continue
    | _ => return .continue)
  Core.betaReduce (← zetaReduce e)

/-- The report on one reading, never a failure: past its heartbeat budget or
on an error it says so in one line. -/
def guardedReport (ctx : RfcAcceptance.Context) (r : Expr) : MetaM (Array String) := do
  match ← guarded (reportRfc ctx r) with
  | some lines => return lines
  | none => return #["the report on this reading stopped: it ran past its heartbeat budget or failed"]

syntax (name := stackShapeReport) "#stack_shape_report " ident : command

@[command_elab stackShapeReport] def elabStackShapeReport : CommandElab := fun stx => do
  let `(#stack_shape_report $id) := stx | throwUnsupportedSyntax
  let ctx ← context
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some info := (← getEnv).find? c | throwError "unknown constant {c}"
  let lines ← liftTermElabM do
    let type ← unfoldLocalKeepingReadings ctx info.type
    forallTelescope type fun xs body => do
      -- A definition whose value is an `Rfc`: read it for any arguments.
      if (← whnf body).isAppOf `Machines.Rfc then
        return #[s!"Rfc {c}:"] ++
          (← guardedReport ctx (mkAppN (mkConst c (info.levelParams.map Level.param)) xs))
      -- A top theorem: each `Rfc` its form takes.
      let (``Exists, #[_, .lam n t b bi]) := body.getAppFnArgs
        | return #["no form `∃ Rel, Rel s₀ [] [] ∧ F …` in the statement, and it is not an Rfc"]
      withLocalDecl n bi t fun rel => do
        let (``And, #[_, form]) := (b.instantiate1 rel).getAppFnArgs
          | return #["no form `∃ Rel, Rel s₀ [] [] ∧ F …` in the statement"]
        let mut out := #[]
        for a in form.getAppArgs do
          -- Each argument, and each part of its report, with a heartbeat
          -- budget of its own (`guarded`).
          let ty := (← guarded do whnfR (← inferType a)).getD (mkConst ``True)
          if ty.isAppOf `Machines.Rfc then
            out := out.push ((← guarded do return s!"Rfc {← short a 120}:").getD "Rfc:")
            out := out ++ (← guardedReport ctx a)
          if ty.isAppOf `Machines.Reading then
            let lines := (← guarded (readingStructs ctx a)).getD
              #["the report ran past its heartbeat budget reading this Reading"]
            let head := (← guarded do return s!"Reading {← short a 120}").getD "Reading"
            out := out.push s!"{head}: B3 (structures the reading writes): {lines.size} fixed fields"
            out := out ++ lines
        return out
  logInfo m!"#stack_shape_report {c} (report only: nothing here fails a build)\n{"\n".intercalate lines.toList}"

end ShapeReport
