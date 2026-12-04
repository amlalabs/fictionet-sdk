import Lean

/-!
`review-walk`: the declarations the statements of the top theorems reach,
for `cargo xtask review-doc`.

Usage: `review-walk <out.json> <Module>:<Name>...` (the walk) and
`review-walk --witnesses <out.json> <names> <modules>` (below), run by `lake exe` in
`xtask/review-doc` so that `LEAN_PATH` reaches the built modules. Each
`<Module>:<Name>` is a top theorem (or structure) and the module that
declares it.

The walk is the one of the trusted-surface measure
(`crm/ideas/trusted-surface-20261124/Measure.lean`, mode A): start from the
constants in the type of each root (its proof is not read), then follow the
type and value of every definition, instance, opaque, structure (its
constructor), inductive (its constructors) and abbreviation reached. A
theorem reached is recorded and not followed. Each constant gets a category
by the path of its module's `.olean`:

- `a`: a module of an RFC spec, a package under `rfc/` other than the
  shared specs (`sharedSpecs`);
- `b`: any other hand-written module of the tree (the proof form, and the
  shared specs);
- `c`: a generated translation (a module whose name starts with
  `Fictionet`);
- `d`: the Aeneas Lean library;
- `e`: Lean, Std, Mathlib and the other cloned packages.

Only `a` and `b` are followed (and the roots). Every constant reached gets
the source range of its declaration, or, for one Lean made without a range
(a matcher, a projection), that of its nearest named parent in the same
module (`o`, `s`, `e` below).

The JSON written:

- `roots`: per root, `name`, `module`, `source` (its `.lean` file), `s` and
  `e` (its lines), and `parent`: for every node (by index), the index of the
  node it was first reached from, `-1` for the root, `-2` when this root does
  not reach it;
- `nodes`: per constant reached from any root: `n` its name, `k` its kind,
  `m` its module, `f` its module's `.lean` file, `c` its category, `o` the
  declaration whose range it takes, `s` and `e` the lines, `prop` whether it
  is proposition-valued (its type, after every `∀`, is `Prop`);
- `decls`: per `.lean` file that holds a reached `a` or `b` constant, every
  declaration of its module with a source range: `[start, end, name]`,
  sorted (`cargo xtask review-doc` attaches the RFC quotes of a comment to
  the declaration that holds it or follows it).

The witnesses: `review-walk --witnesses <out.json> <names> <modules>` reads
the constants of `<names>` (one per line, as `nodes` names them) and imports
the modules of `<modules>` (one per line; `cargo xtask review-doc` lists
every built module of the packages that hold reached `a` and `b` constants,
so the witness files the top theorems do not import are read too). It
writes, as a JSON array, each theorem of those modules that is a positive
or negative witness of a listed constant: a theorem with no hypothesis (no
binder whose type is a proposition) whose conclusion, through `∧`, `∃` and
`¬`, applies the constant to at least one explicit argument that is
concrete (no free variable in it, not a type). Per theorem: `n`, `f` (its
`.lean` file), `line`, `pos` the constants stated to hold, `neg` those
stated not to (under an odd number of `¬`).
-/

open Lean Meta System

/-- The packages under `rfc/` that are not RFC specs: the shared specs the
RFC specs import (addresses and routes, the byte stream, crypto, serial
arithmetic, timers, the wire prelude). They lived under `core/` and `codec/`
before the layout move put them beside the RFC specs they serve. -/
def sharedSpecs : List String :=
  ["addresses", "byte-stream", "crypto", "serial", "timers", "prelude"]

/-- The folder under `rfc/` of the package that built `.olean` path `path`
(`.../rfc/<name>/.lake/build/lib/lean/...`), if it is under `rfc/`. -/
def rfcFolder? (path : String) : Option String :=
  match path.splitOn "/.lake/build/" with
  | pkg :: _ :: _ =>
    let parts := pkg.splitOn "/"
    match (parts.zip (parts.drop 1)).reverse.find? (·.1 == "rfc") with
    | some (_, name) => some name
    | none => none
  | _ => none

/-- Category by module and `.olean` path, as the trusted-surface measure. -/
def catOf (path : String) (mod : Name) : String :=
  let root := mod.getRoot.toString
  if root == "Init" || root == "Lean" || root == "Std" || root == "Lake" then "e"
  else if (path.splitOn "/backends/lean/").length > 1 then "d"
  else if (path.splitOn "/.lake/packages/").length > 1 then
    if (path.splitOn "/aeneas/").length > 1 then "d" else "e"
  else if root.startsWith "Fictionet" then "c"
  else match rfcFolder? path with
    | some name => if sharedSpecs.contains name then "b" else "a"
    | none => "b"

/-- The `.lean` source of a module from its `.olean` path:
`<package>/.lake/build/lib/lean/<A/B>.olean` is `<package>/<A/B>.lean`. -/
def sourceOf (olean : String) : String :=
  match olean.splitOn "/.lake/build/lib/lean/" with
  | [pkg, rel] => pkg ++ "/" ++ (rel.dropEnd ".olean".length).toString ++ ".lean"
  | _ => olean

/-- A module's `.olean` path, by the search path. -/
def oleanOf (mod : Name) : IO String := do
  return (← findOLean mod).toString

def kindOf (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec" | .quotInfo _ => "quot"

/-- The constants a node leads to, as the measure follows them. -/
def neighbors (ci : ConstantInfo) (isRoot : Bool) : Array Name :=
  match ci with
  | .thmInfo v => if isRoot then v.type.getUsedConstants else #[]
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .axiomInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | .ctorInfo v => v.type.getUsedConstants ++ #[v.induct]
  | .recInfo v => #[v.getMajorInduct]
  | .quotInfo _ => #[]

/-- The range of `n`, or of its nearest named parent in the same module. -/
def rangeFor (n : Name) : CoreM (Option (Name × Nat × Nat)) := do
  let env ← getEnv
  let mut cur := n
  repeat
    match ← findDeclarationRanges? cur with
    | some r =>
      if env.getModuleIdxFor? cur == env.getModuleIdxFor? n then
        return some (cur, r.range.pos.line, r.range.endPos.line)
    | none => pure ()
    match cur with
    | .str p _ => cur := p
    | .num p _ => cur := p
    | .anonymous => return none
  return none

/-- Where a constant is: its module, `.olean`, source and category. -/
structure Place where
  module : Name
  olean : String
  cat : String

def placeOf (env : Environment) (cache : IO.Ref (Std.HashMap Name Place)) (n : Name) :
    IO Place := do
  match env.getModuleIdxFor? n with
  | none => return { module := env.mainModule, olean := "", cat := "e" }
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    if let some p := (← cache.get)[m]? then return p
    let o ← oleanOf m
    let p := { module := m, olean := o, cat := catOf o m : Place }
    cache.modify (·.insert m p)
    return p

/-- Breadth-first walk from one root: each node reached, with the node it
was first reached from. -/
def reach (env : Environment) (root : Name) (cache : IO.Ref (Std.HashMap Name Place)) :
    IO (Std.HashMap Name (Option Name)) := do
  let mut seen : Std.HashMap Name (Option Name) := {}
  let mut queue : Array Name := #[root]
  seen := seen.insert root none
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some ci := env.find? n | continue
    let place ← placeOf env cache n
    let go := n == root || place.cat == "a" || place.cat == "b"
    if !go then continue
    for k in neighbors ci (n == root) do
      unless seen.contains k do
        seen := seen.insert k (some n)
        queue := queue.push k
  return seen

/-- Whether a type, after every `∀`, is `Prop`. -/
def propValued (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => do
    let body ← whnf body
    return body.isProp

/-- Whether `a` is a concrete argument: no free variable in it, and not a
type. -/
def concrete (a : Expr) : MetaM Bool := do
  if a.hasFVar || a.hasLooseBVars || a.hasMVar then return false
  let t ← try inferType a catch _ => return false
  let t ← whnf t
  return !t.isSort

/-- The constants a witness conclusion states, with their polarity
(`true`: under an odd number of `¬`), each applied to a concrete explicit
argument. -/
partial def stated (e : Expr) (neg : Bool) : MetaM (Array (Name × Bool)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Not 1 then
    return ← stated e.appArg! (!neg)
  if !neg && e.isAppOfArity ``And 2 then
    return (← stated (e.getArg! 0) neg) ++ (← stated (e.getArg! 1) neg)
  if e.isAppOfArity ``Exists 2 then
    match e.getArg! 1 with
    | .lam n t b bi =>
      return ← withLocalDecl n bi t fun x => stated (b.instantiate1 x) neg
    | _ => return #[]
  let fn := e.getAppFn
  let some c := fn.constName? | return #[]
  let args := e.getAppArgs
  let info ← getFunInfoNArgs fn args.size
  let mut any := false
  for j in [0:args.size] do
    let explicit := match info.paramInfo[j]? with
      | some p => p.binderInfo.isExplicit
      | none => true
    if explicit && (← concrete args[j]!) then
      any := true
  return if any then #[(c, neg)] else #[]

/-- A theorem's witness reading: `none` when it has a hypothesis. -/
def witnessOf (type : Expr) : MetaM (Option (Array (Name × Bool))) :=
  forallTelescope type fun xs body => do
    for x in xs do
      if ← isProp (← inferType x) then return none
    return some (← stated body false)

def jsonNat (n : Nat) : Json := Json.num (n : Int)

def run (out : String) (roots : Array (Name × Name)) : MetaM Unit := do
  let env ← getEnv
  let cache ← IO.mkRef ({} : Std.HashMap Name Place)
  for (_, r) in roots do
    unless env.contains r do throwError "root {r} is not declared"
  let mut results : Array (Std.HashMap Name (Option Name)) := #[]
  for (_, r) in roots do
    results := results.push (← reach env r cache)
  -- The union of nodes, in first-reached order.
  let mut idx : Std.HashMap Name Nat := {}
  let mut order : Array Name := #[]
  for m in results do
    for (k, _) in m.toList do
      unless idx.contains k do
        idx := idx.insert k order.size
        order := order.push k
  let mut nodes : Array Json := #[]
  let mut abModules : Std.HashMap Name String := {}
  for n in order do
    let ci := (env.find? n).get!
    let place ← placeOf env cache n
    let cat := place.cat
    let r ← if cat == "a" || cat == "b" || cat == "c" then rangeFor n else pure none
    if cat == "a" || cat == "b" then
      abModules := abModules.insert place.module (sourceOf place.olean)
    let prop ← if cat == "a" || cat == "b" then
        (try propValued ci.type catch _ => pure false) else pure false
    nodes := nodes.push <| Json.mkObj [
      ("n", Json.str (privateToUserName n).toString), ("k", Json.str (kindOf ci)),
      ("m", Json.str place.module.toString), ("f", Json.str (sourceOf place.olean)),
      ("c", Json.str cat),
      ("o", match r with | some (o, _, _) => Json.str (privateToUserName o).toString | none => Json.null),
      ("s", match r with | some (_, s, _) => jsonNat s | none => Json.null),
      ("e", match r with | some (_, _, e) => jsonNat e | none => Json.null),
      ("prop", Json.bool prop)]
  -- Roots.
  let mut rootsJ : Array Json := #[]
  for (mod, r) in roots, m in results do
    let par : Array Json := order.map fun n =>
      match m[n]? with
      | none => Json.num (-2 : Int)
      | some none => Json.num (-1 : Int)
      | some (some p) => jsonNat idx[p]!
    let place ← placeOf env cache r
    unless place.module == mod do
      throwError "root {r} is declared in {place.module}, not {mod}"
    let range ← findDeclarationRanges? r
    rootsJ := rootsJ.push <| Json.mkObj [
      ("name", Json.str r.toString), ("module", Json.str mod.toString),
      ("source", Json.str (sourceOf place.olean)),
      ("s", match range with | some x => jsonNat x.range.pos.line | none => Json.null),
      ("e", match range with | some x => jsonNat x.range.endPos.line | none => Json.null),
      ("parent", Json.arr par)]
  -- Every declaration with a range in the modules of reached a and b nodes.
  let mut perModule : Std.HashMap Name (Array (Nat × Nat × String)) := {}
  for (n, _) in env.constants.map₁.toList do
    if n.isInternal then continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless abModules.contains mod do continue
    if let some r ← findDeclarationRanges? n then
      let arr := perModule.getD mod #[]
      perModule := perModule.insert mod
        (arr.push (r.range.pos.line, r.range.endPos.line, (privateToUserName n).toString))
  let mut decls : Array (String × Json) := #[]
  for (mod, file) in abModules.toList do
    let arr := (perModule.getD mod #[]).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 > b.2.1)
    decls := decls.push (file, Json.arr (arr.map fun (s, e, n) =>
      Json.arr #[jsonNat s, jsonNat e, Json.str n]))
  let out' := Json.mkObj [("roots", Json.arr rootsJ), ("nodes", Json.arr nodes),
    ("decls", Json.mkObj decls.toList)]
  IO.FS.writeFile out out'.compress
  IO.println s!"review-walk: {order.size} nodes from {roots.size} roots"

/-- The witnesses among the theorems of `mods` in `env`, of the constants
named in `reached` (by `privateToUserName`, as the walk writes them). -/
def witnessesIn (mods : NameSet) (reached : Std.HashSet String) : MetaM (Array Json) := do
  let env ← getEnv
  let mut out : Array Json := #[]
  for (n, ci) in env.constants.map₁.toList do
    if n.isInternal then continue
    let .thmInfo v := ci | continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless mods.contains mod do continue
    let some heads ← (try witnessOf v.type catch _ => pure none) | continue
    let heads := heads.filter fun (c, _) => reached.contains (privateToUserName c).toString
    if heads.isEmpty then continue
    let some r ← findDeclarationRanges? n | continue
    let pos := heads.filter (!·.2) |>.map fun (c, _) => Json.str (privateToUserName c).toString
    let neg := heads.filter (·.2) |>.map fun (c, _) => Json.str (privateToUserName c).toString
    out := out.push <| Json.mkObj [
      ("n", Json.str (privateToUserName n).toString),
      ("f", Json.str (sourceOf (← oleanOf mod))),
      ("line", jsonNat r.range.pos.line), ("pos", Json.arr pos), ("neg", Json.arr neg)]
  return out

/-- The witnesses in `mods`: the modules imported together, or, when they
cannot be (two declare one name), each half on its own, down to the
modules that clash. -/
unsafe def importWitnesses (mods : Array Name) (reached : Std.HashSet String) :
    IO (Array Json) := do
  enableInitializersExecution
  let imports := mods.map fun m => { module := m : Import }
  match ← (importModules imports {} (loadExts := true)).toBaseIO with
  | .ok env =>
    let set : NameSet := mods.foldl (·.insert ·) {}
    let ctx : Core.Context := { fileName := "<review-walk>", fileMap := default, maxHeartbeats := 0 }
    ((witnessesIn set reached).run' {} {}).toIO' ctx { env }
  | .error e =>
    if mods.size ≤ 1 then throw e
    let half := mods.size / 2
    return (← importWitnesses (mods.extract 0 half) reached) ++
      (← importWitnesses (mods.extract half mods.size) reached)

/-- `review-walk --witnesses <out.json> <names> <modules>`: the witnesses
among the theorems of the modules listed in `<modules>` (one per line) of
the constants listed in `<names>` (one per line). -/
unsafe def witnessesMain (out names modules : String) : IO UInt32 := do
  let reached : Std.HashSet String := (← IO.FS.lines names).foldl (·.insert ·) {}
  let mods := (← IO.FS.lines modules).filter (!·.isEmpty) |>.map String.toName
  let found ← importWitnesses mods reached
  -- One per theorem, though halves may both import its module.
  let mut seen : Std.HashSet String := {}
  let mut kept : Array Json := #[]
  for w in found do
    let key := (w.getObjValD "n").compress
    unless seen.contains key do
      seen := seen.insert key
      kept := kept.push w
  IO.FS.writeFile out (Json.arr kept).compress
  IO.println s!"review-walk: {kept.size} witnesses in {mods.size} modules"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if let ["--witnesses", out, names, modules] := args then
    return ← witnessesMain out names modules
  let out :: rootArgs := args
    | IO.eprintln "usage: review-walk <out.json> <Module>:<Name>..."; return 2
  let mut roots : Array (Name × Name) := #[]
  for a in rootArgs do
    match a.splitOn ":" with
    | [m, n] => roots := roots.push (m.toName, n.toName)
    | _ => IO.eprintln s!"review-walk: expected <Module>:<Name>, not {a}"; return 2
  if roots.isEmpty then
    IO.eprintln "usage: review-walk <out.json> <Module>:<Name>..."; return 2
  enableInitializersExecution
  let mods := roots.foldl (fun acc (m, _) => if acc.contains m then acc else acc.push m) #[]
  let env ← importModules (mods.map fun m => { module := m : Import }) {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<review-walk>", fileMap := default, maxHeartbeats := 0 }
  ((run out roots).run' {} {}).toIO' ctx { env }
  return 0
