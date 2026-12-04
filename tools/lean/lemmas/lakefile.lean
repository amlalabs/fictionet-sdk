import Lake
open Lake DSL System

/-!
The lemma index as a Lake build output. `cargo xtask lemmas` searches it.

`lake build toolsLemmas/lemmas`, in a workspace that requires this package,
writes the declarations of every module the build builds, one file per
module:

- the modules are those of the default libraries of the packages required
  by the root package (the packages a lane or gate build asks for;
  `lake-workspace.sh` makes that root), or of the root's own when it has
  libraries, with every module they import from the tree and from the Aeneas
  Lean library (not Mathlib or the other packages Lake cloned into
  `.lake/packages`);
- a module's file is `<package>/.lake/build/lemmas/<Module path>.jsonl`, or,
  for a package outside the tree (the Aeneas Lean library), the root
  package's `.lake/build/lemmas-library/<Module path>.jsonl`, so that the
  whole index of a build is inside the tree;
- beside it, `<file>.key` records what the file was made from: the hashes of
  the module's `.olean` (Lake's), of its source, and of `lemma-extract`. A
  module whose key is unchanged is not read again;
- the modules of one package are read together, by one `lemma-extract`
  process, as soon as they are built: importing them costs a second or two
  and is shared, and the reading runs while the rest of the build goes on.
-/

package toolsLemmas

@[default_target] lean_exe «lemma-extract» where
  root := `LemmaExtract
  supportInterpreter := true

/-- Whether the index covers a module: those of every package but the ones
Lake cloned into a `.lake/packages` folder (Mathlib, Batteries, ...). -/
def indexed (mod : Module) : Bool :=
  (mod.pkg.dir.toString.splitOn "/.lake/packages/").length == 1

/-- The git tree a folder is in: the nearest folder above it, itself
included, that holds `.git`. -/
partial def treeOf (dir : FilePath) : IO (Option FilePath) := do
  if ← (dir / ".git").pathExists then return some dir
  match dir.parent with
  | some up => if up == dir then return none else treeOf up
  | none => return none

/-- Whether `dir` is `top` or inside it. -/
def inside (top dir : FilePath) : Bool :=
  (dir.toString ++ "/").startsWith (top.toString ++ "/")

/-- The packages whose builds the index covers: the root package when it has
libraries, else those it requires. -/
def coveredPackages : FetchM (Array Package) := do
  let root ← getRootPackage
  if !root.leanLibs.isEmpty then return #[root]
  root.depConfigs.filterMapM fun dep => findPackageByName? dep.name

/-- One module to read: `<module> <source> <out> <tree|library> <key>`,
tab-separated, as `lemma-extract` reads it. -/
def listLine (mod : Module) (out : FilePath) (inTree : Bool) (key : String) : String :=
  s!"{mod.name}\t{mod.leanFile}\t{out}\t{if inTree then "tree" else "library"}\t{key}\n"

/-- Reads the modules of one package (all in the tree, or all outside it)
once they are built: those whose key changed, in one `lemma-extract` run. -/
def readGroup (exe : Job FilePath) (outs : Array (Module × FilePath)) (inTree : Bool)
    (list : FilePath) : FetchM (Job Unit) := do
  let mut built : Array (Job Unit) := #[]
  for (mod, _) in outs do
    built := built.push ((← mod.olean.fetch).mix (← mod.lean.fetch))
  exe.bindM fun exeFile => (Job.mixArray built).mapM fun _ => do
    let exeHash ← fetchFileHash exeFile
    let mut stale := ""
    let mut count := 0
    for (mod, out) in outs do
      let key := s!"{← fetchFileHash mod.oleanFile} {← computeFileHash mod.leanFile} {exeHash}"
      let keyFile : FilePath := out.toString ++ ".key"
      let kept ← if ← keyFile.pathExists then IO.FS.readFile keyFile else pure ""
      unless kept == key && (← out.pathExists) do
        stale := stale ++ listLine mod out inTree key
        count := count + 1
    if count > 0 then
      if let some dir := list.parent then IO.FS.createDirAll dir
      IO.FS.writeFile list stale
      proc {
        cmd := exeFile.toString
        args := #[list.toString]
        -- The list gives the extractor its source paths. The workspace source
        -- search path can exceed the operating system's environment limit.
        env := (← getAugmentedEnv).filter (fun (name, _) => name != "LEAN_SRC_PATH")
      } (quiet := true)
      logInfo s!"read {count} of {outs.size} modules"

target lemmas : Unit := do
  let exe ← «lemma-extract».fetch
  let root ← getRootPackage
  let top ← treeOf (← IO.FS.realPath root.dir)
  -- Every module the covered packages' default libraries build.
  let mut seen : Lean.NameSet := {}
  let mut mods : Array Module := #[]
  for pkg in ← coveredPackages do
    for lib in pkg.leanLibs do
      unless pkg.defaultTargets.contains lib.name do continue
      for mod in ← (← lib.modules.fetch).await do
        for m in (← (← mod.transImports.fetch).await).push mod do
          if indexed m && !seen.contains m.name then
            seen := seen.insert m.name
            mods := mods.push m
  -- Grouped by package; the file of each.
  let mut groups : Std.HashMap Lean.Name (Array (Module × FilePath) × Bool) := {}
  for mod in mods do
    let dir ← IO.FS.realPath mod.pkg.dir
    let inTree := top.any fun top => inside top dir
    let out := if inTree then mod.filePath (mod.pkg.buildDir / "lemmas") "jsonl"
      else mod.filePath (root.buildDir / "lemmas-library") "jsonl"
    let (outs, _) := groups.getD mod.pkg.baseName (#[], inTree)
    groups := groups.insert mod.pkg.baseName (outs.push (mod, out), inTree)
  let mut jobs : Array (Job Unit) := #[]
  for (name, outs, inTree) in groups.toArray do
    let list := root.buildDir / "lemmas-work" / s!"{name}.list"
    jobs := jobs.push (← withRegisterJob s!"{name}:lemmas" (readGroup exe outs inTree list))
  return Job.mixArray jobs "lemmas"
