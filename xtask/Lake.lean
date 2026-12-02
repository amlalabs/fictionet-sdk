import Lake
import Lake.Load.Workspace
import Lake.CLI.Build
import Lake.Build.Index
import Lake.Build.Topological

open Lake System Lean

private def quoted (s : String) : String := (toJson s).compress

/-- The requested packages as (name, folder) pairs. -/
private def namedFolders : List String → IO (List (String × String))
  | [] => pure []
  | name :: folder :: rest => return (name, folder) :: (← namedFolders rest)
  | _ => throw <| IO.userError "expected a name for each package directory"

-- Lake tells packages apart by the name they are required under. Each folder
-- is required here under the name its dependents use, so Lake loads it once.
private def aggregate (env : Lake.Env) (dir : FilePath) (inputs : String) (folders : List (String × String)) : IO Workspace := do
  let mut config := s!"# Package configurations: {inputs}\nname = \"verification\"\nenableArtifactCache = true\nrestoreAllArtifacts = true\n"
  for (name, folder) in folders do
    if some folder == folders.head?.map (·.2) then
      let some ws ← (loadWorkspaceRoot {lakeEnv := env, wsDir := folder}).toBaseIO
        | throw <| IO.userError s!"could not load {folder}"
      config := config ++ s!"packagesDir = {quoted ws.root.pkgsDir.toString}\n"
    config := config ++ s!"\n[[require]]\nname = {quoted name}\npath = {quoted folder}\n"
  let file := dir / "lakefile.toml"
  let previous ← if ← file.pathExists then IO.FS.readFile file else pure ""
  if previous != config then
    IO.FS.writeFile file config
    let manifest := dir / "lake-manifest.json"
    if ← manifest.pathExists then IO.FS.removeFile manifest
  let cfg : LoadConfig := {
    lakeEnv := env
    wsDir := dir
    relConfigFile := "lakefile.toml"
    updateToolchain := false
  }
  let some ws ← (loadWorkspace cfg).toBaseIO
    | throw <| IO.userError "could not load verification workspace"
  -- Two packages in one folder would run two sets of jobs over the same build output.
  let mut loaded : Array (FilePath × Package) := #[]
  for pkg in ws.packages do
    let folder ← IO.FS.realPath pkg.dir
    if let some (_, other) := loaded.find? (·.1 == folder) then
      throw <| IO.userError s!"{folder} is required as both {other.baseName} and {pkg.baseName}"
    loaded := loaded.push (folder, pkg)
  return ws

/-- The module a build output is for: its path below the output folder, up to
the first dot of the file name (`A/B.olean.hash` is for `A.B`). -/
private def outputModule (components : List String) : Name :=
  match components.reverse with
  | [] => .anonymous
  | file :: folders =>
    (folders.reverse ++ [(file.splitOn ".").headD file]).foldl Name.str .anonymous

/-- Removes the outputs under `dir` of modules the package does not build from
a source file it has, and says which. `pre` is the path of `dir` below the
package's output folder. -/
private partial def removeStaleOutputs (pkg : Package) (dir : FilePath) (pre : List String) :
    IO Unit := do
  unless ← dir.isDir do return
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      removeStaleOutputs pkg entry.path (pre ++ [entry.fileName])
    else
      let mod := outputModule (pre ++ [entry.fileName])
      let current ← match pkg.findTargetModule? mod with
        | some module => module.leanFile.pathExists
        | none => pure false
      unless current do
        IO.println s!"removing {entry.path}: no source of {pkg.baseName} builds module {mod}"
        IO.FS.removeFile entry.path

-- A module's outputs stay in a package's build folder after its source is
-- renamed or deleted: Lake never removes them. The axiom check imports
-- modules by search path, the first folder holding the name winning. After
-- `Machine.lean` became `UdpMachine.lean`, the UDP package's old `Machine`
-- outputs came before core's `Machine` on a dependent's path, so one source
-- loaded under both names and its declarations twice.
-- Each repository package's build folder is kept to the modules it builds
-- from its own sources, so every module name has one source file. The Lake
-- packages folder and the Aeneas library are outside the repository.
private def keepCurrentOutputs (ws : Workspace) : IO Unit := do
  let packagesDir ← if ← ws.root.pkgsDir.pathExists then IO.FS.realPath ws.root.pkgsDir
    else pure ws.root.pkgsDir
  for pkg in ws.packages do
    let folder ← IO.FS.realPath pkg.dir
    if pkg.baseName == `aeneas || folder.toString.startsWith (packagesDir.toString ++ "/") then
      continue
    removeStaleOutputs pkg pkg.leanLibDir []
    removeStaleOutputs pkg pkg.irDir []

private def requestLine (input : IO.FS.Stream) : IO String := do
  return (← input.getLine).dropSuffix "\n" |>.toString

private def dependencyIndices (ws : Workspace) (packages : Array Package) (pkg : Package) : Array (Fin packages.size) :=
  pkg.depIdxs.filterMap fun i => do
    let dep ← ws.packages[i]?
    packages.findFinIdx? (·.keyName == dep.keyName)

private def reindexPackage (ws : Workspace) (packages : Array Package) (i : Fin packages.size) : Nat → Package
  | 0 => {packages[i] with wsIdx := i, depIdxs := #[], depPkgs := #[]}
  | fuel + 1 =>
    let pkg := packages[i]
    let deps := dependencyIndices ws packages pkg
    {pkg with
      wsIdx := i
      depIdxs := deps.map Fin.val
      depPkgs := deps.map (reindexPackage ws packages · fuel)}

private def packageWorkspace (ws : Workspace) (pkg : Package) : Workspace := Id.run do
  -- Every package imports the Aeneas library the root pins, without naming it.
  let mut pending := #[pkg] ++ ws.packages.filter (·.baseName == `aeneas)
  for i in [:ws.packages.size] do
    if h : i < pending.size then
      for j in pending[i].depIdxs do
        if let some dep := ws.packages[j]? then
          unless pending.any (·.keyName == dep.keyName) do
            pending := pending.push dep
  -- Preserve keys for the shared job store, but expose only this dependency closure.
  let packages := #[pkg] ++ pending.filter (·.keyName != pkg.keyName)
  let indexed := packages.mapFinIdx fun i pkg h => {
    reindexPackage ws packages ⟨i, h⟩ packages.size with
    wsIdx := i
    depIdxs := (dependencyIndices ws packages pkg).map Fin.val
  }
  return {
    ws with
    packages := indexed
    packageMap := indexed.foldl (fun map pkg => map.insert pkg.keyName pkg) {}
    size_packages_pos := by
      simp only [indexed, packages, Array.size_mapFinIdx, Array.size_append, Array.size_singleton]
      omega
    packages_wsIdx := by
      intro i hi
      simp [indexed]
    depIdxs_packages := by
      intro p hp i hi
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hp
      simp only [indexed, Array.getElem_mapFinIdx] at hi
      obtain ⟨k, _, rfl⟩ := Array.mem_map.mp hi
      simp [indexed]
  }

open Lake DSL

package verificationDriver

private def keyPackage : BuildKey → Option Name
  | .package p | .packageModule p _ | .packageTarget p _ => some p
  | .facet key _ => keyPackage key
  | .module _ => none

private def packageBuild (info : BuildInfo) : FetchM (Job (BuildData info.key)) :=
  match info with
  | .target pkg name => do
    let some decl := pkg.findTargetDecl? name
      | error s!"target not found: {info}"
    if h : decl.kind.isAnonymous then
      fetchOrCreate (BuildKey.packageTarget pkg.keyName name) do
        (decl.targetConfig h).fetchFn pkg
    else
      let kind := ⟨decl.kind, by simp [decl.target_eq_type h]⟩
      let job := Job.pure (kind := kind) (decl.mkConfigTarget pkg)
      return cast (by simp [decl.data_eq_target h]) job
  | .facet key kind data facet => do
    let some config := (← getWorkspace).findFacetConfig? facet
      | error s!"unknown facet: {info}"
    if h : config.kind = kind then
      let build := config.fetchFn (cast (by simp [h]) data)
      if config.memoize then fetchOrCreate (BuildKey.facet key facet) build else build
    else
      error s!"facet input kind mismatch: {info}"

private def packageFetch (queues : NameMap JobQueue) : IndexBuildFn RecBuildM :=
  recFetchAcyclic (β := (Job <| BuildData ·.key)) BuildInfo.key fun info =>
    FetchM.ofFn fun fetch pkg stack store ctx log =>
      let jobs := (keyPackage info.key).bind (queues.find? ·)
      (packageBuild info).toFn fetch pkg stack store
        {ctx with registeredJobs := jobs.getD ctx.registeredJobs} log

/-- The first line of every module Aeneas writes. -/
private def generatedHeader : String := "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS"

/-- The Lean files in a package's folder, outside nested packages, hidden
folders and `target`. -/
private partial def sourceFiles (dir : FilePath) : IO (Array FilePath) := do
  let mut found := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      unless entry.fileName.startsWith "." || entry.fileName == "target" ||
          (← (entry.path / "lakefile.lean").pathExists) ||
          (← (entry.path / "lakefile.toml").pathExists) do
        found := found ++ (← sourceFiles entry.path)
    else if entry.path.extension == some "lean" && entry.fileName != "lakefile.lean" then
      found := found.push (← IO.FS.realPath entry.path)
  return found

/-- The given modules and every module of the package they import, each with
its file and whether its header claims it was generated. -/
private def localImports (pkg : Package) (roots : Array Name) :
    IO (Array (Name × FilePath × Bool)) := do
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut reached := #[]
  repeat
    let some module := pending.back?
      | break
    pending := pending.pop
    if seen.contains module then
      continue
    seen := seen.insert module
    let file := modToFilePath pkg.srcDir module "lean"
    -- Modules of other packages are checked with those packages.
    unless ← file.pathExists do
      continue
    let source ← IO.FS.readFile file
    reached := reached.push (module, ← IO.FS.realPath file, source.startsWith generatedHeader)
    let header ← Lean.parseImports' source file.toString
    pending := pending ++ header.imports.map (·.module)
  return reached

/-- A package's RFC acceptance file: `Acceptance.lean` in its folder. No
target builds it; it is checked with `lean` once the package builds
(`core/verification/README.md`). -/
private def acceptanceFile (pkg : Package) : IO (Option FilePath) := do
  let file := pkg.dir / "Acceptance.lean"
  unless ← file.pathExists do return none
  return some (← IO.FS.realPath file)

/-- The folder of the RFC acceptance test, `core/verification/rfc-acceptance`,
found from a package's folder upward. -/
private partial def acceptanceTest (dir : FilePath) : IO (Option FilePath) := do
  let dir ← IO.FS.realPath dir
  let test := dir / "core" / "verification" / "rfc-acceptance"
  if ← (test / "lakefile.lean").pathExists then return some test
  match dir.parent with
  | some up => if up == dir then return none else acceptanceTest up
  | none => return none

/-- The modules an acceptance file imports, as Lake target specs (`+Module`),
built with the package so that `lean` finds them. -/
private def acceptanceImports (view : Workspace) : IO (List String) := do
  let some file ← acceptanceFile view.root | return []
  let header ← Lean.parseImports' (← IO.FS.readFile file) file.toString
  -- Lean's own modules (the implicit `Init`) are no package's to build.
  return header.imports.toList.filterMap fun i =>
    (view.findModule? i.module).map fun _ => s!"+{i.module}"

/-- Checks what the build of a package's default targets claims: every Lean
file in the package is a module those targets build, and, once the package
builds, every theorem of its hand-written modules rests only on Lean's
foundations or on translation axioms (`Axioms.lean`), and its acceptance
file, if it has one, passes. -/
private def checkPackage (driver : FilePath) (library : String)
    (generated : Std.HashSet String) (required : Array String)
    (view : Workspace) (log : FilePath)
    (out : IO.FS.Stream) (built : Bool) : IO Bool := do
  let pkg := view.root
  let report := log.withExtension "axioms"
  if ← report.pathExists then IO.FS.removeFile report
  let mut ok := built
  let mut roots := #[]
  for name in pkg.defaultTargets do
    if let some lib := pkg.findLeanLib? name then
      roots := roots ++ (← lib.getModuleArray).map (·.name)
    else
      out.putStrLn s!"error: default target {name} is not a lean_lib, so no proof checks it"
      ok := false
  -- The default libraries' modules: what the package claims, checked below.
  let modules ← localImports pkg roots
  -- A `lean_exe` is a program, such as a table generator, and claims nothing.
  let programs ← localImports pkg (pkg.leanExes.map (·.config.root))
  for (_, file, claimsGenerated) in modules ++ programs do
    if claimsGenerated && !generated.contains file.toString then
      out.putStrLn s!"error: {file}: claims to be generated but is absent from the checked translation"
      ok := false
  let acceptance ← acceptanceFile pkg
  for file in ← sourceFiles pkg.dir do
    unless modules.any (·.2.1 == file) || programs.any (·.2.1 == file) || acceptance == some file do
      out.putStrLn s!"error: {file}: no default target of its package builds this module; \
        make it a default lean_lib root or import it from one"
      ok := false
  if !ok then
    return false
  let listing := log.withExtension "modules"
  let folder ← IO.FS.realPath pkg.dir
  let mut contents := #[]
  for (module, file, _) in modules do
    contents := contents.push s!"{if generated.contains file.toString then "translation" else "proof"} {module}\n"
  for entry in required do
    let [owner, name] := entry.splitOn "\t"
      | throw <| IO.userError s!"invalid required theorem entry: {entry}"
    if owner == folder.toString then
      contents := contents.push s!"required {name}\n"
  IO.FS.writeFile listing (String.join contents.toList)
  let checked ← IO.Process.output {
    cmd := view.lakeEnv.lean.lean.toString
    args := #["--run", (driver / "Axioms.lean").toString, listing.toString, report.toString,
      (driver / "generated").toString, library]
    env := view.augmentedEnvVars
  }
  out.putStr checked.stdout
  out.putStr checked.stderr
  let mut passed := checked.exitCode == 0
  if let some file := acceptance then
    -- The test (`core/verification/rfc-acceptance`) is no Lake dependency of
    -- the package: it is built on its own and added to the search path.
    let mut env := view.augmentedEnvVars
    if let some test ← acceptanceTest pkg.dir then
      let built ← IO.Process.output {
        cmd := view.lakeEnv.lake.lake.toString
        args := #["build", "--wfail"]
        cwd := test
      }
      out.putStr built.stdout
      out.putStr built.stderr
      if built.exitCode != 0 then
        out.putStrLn s!"error: {test}: the RFC acceptance test does not build"
        return false
      let lib := (test / ".lake" / "build" / "lib" / "lean").toString
      env := env.map fun (name, value) =>
        if name == "LEAN_PATH" then (name, some ((value.map (· ++ ":")).getD "" ++ lib))
        else (name, value)
    let accepted ← IO.Process.output {
      cmd := view.lakeEnv.lean.lean.toString
      args := #["-DwarningAsError=true", file.toString]
      env
    }
    out.putStr accepted.stdout
    out.putStr accepted.stderr
    if accepted.exitCode != 0 then
      out.putStrLn s!"error: {file}: the RFC acceptance test failed"
      passed := false
  return passed

private def buildPackages (ws : Workspace) (driver : FilePath) (library : String)
    (generated : Std.HashSet String) (required : Array String) (requests : Array (String × String)) :
    IO (Array Bool) := do
  let store ← IO.mkRef BuildStore.empty
  let mut queues : NameMap JobQueue := {}
  for pkg in ws.packages do
    queues := queues.insert pkg.keyName (← mkJobQueue)
  let views ← requests.mapM fun (folder, _) => do
    let folder ← IO.FS.realPath folder
    let some pkg ← ws.packages.findM? fun pkg => return (← IO.FS.realPath pkg.dir) == folder
      | throw <| IO.userError s!"package not loaded: {folder}"
    return packageWorkspace ws pkg
  -- Each fetch sees only its package's imports, but all fetches share one job graph.
  let build : FetchM (Array (Job Unit)) := do
    views.mapM fun view => do
      let some jobs := queues.find? view.root.keyName | error "missing package jobs"
      let imports ← acceptanceImports view
      let action : FetchM (Job Unit) := do
        let specs ← (parseTargetSpecs view []).toIO (IO.userError ∘ toString)
        -- The modules the acceptance file imports, which the defaults may not build.
        let extra ← if imports.isEmpty then pure #[]
          else (parseTargetSpecs view imports).toIO (IO.userError ∘ toString)
        buildSpecs (specs ++ extra)
      FetchM.ofFn fun _ pkg stack _ ctx log =>
        (ensureJob action).toFn (packageFetch queues) pkg stack store
          {ctx with opaqueWs := view, registeredJobs := jobs} log
  let targets ← ws.runFetchM build {failLv := .warning}
  let results ← targets.mapM (·.wait)
  requests.mapIdxM fun i (_, log) => do
    let some view := views[i]? | throw <| IO.userError "missing package workspace"
    let out := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk log .append)
    let logger := MonadLog.stream out .info false
    let result := results[i]!
    result.state.log.replay (logger := logger)
    let mut ok := result.result?.isSome && result.state.log.maxLv < .warning
    -- Registered jobs shed their logs before consumers see them. Inspect the
    -- original jobs of this package and its dependencies, including replayed warnings.
    for pkg in view.packages do
      let some jobs := queues.find? pkg.keyName | throw <| IO.userError "missing package jobs"
      for job in (← jobs.get) do
        let result := job.task.get
        result.state.log.replay (logger := logger)
        if result.result?.isNone || result.state.log.maxLv ≥ .warning then
          ok := false
    let checked ← checkPackage driver library generated required view ⟨log⟩ out ok
    out.flush
    return checked

script verify args do
  let token :: dir :: inputs :: library :: folders := args
    | throw <| IO.userError "expected workspace directory and named package directories"
  let folders ← namedFolders folders
  let reply ← IO.getStdout
  let _ ← IO.setStdout (← IO.getStderr)
  let ws ← try
    let ws ← aggregate (← getWorkspace).lakeEnv dir inputs folders
    unless library.isEmpty do
      for pkg in ws.packages do
        if pkg.baseName == `aeneas && (← IO.FS.realPath pkg.dir).toString != library then
          throw <| IO.userError s!"{pkg.dir}: expected the pinned Aeneas Lean library at {library}"
    keepCurrentOutputs ws
    pure ws
  catch error =>
    reply.putStrLn s!"\n{token}:configuration-error"
    reply.flush
    throw error
  let driver := (← getWorkspace).root.dir
  let generated := (← IO.FS.lines (driver / "generated")).foldl (fun files file => files.insert file)
    ({} : Std.HashSet String)
  let required ← IO.FS.lines (driver / "required")
  let input ← IO.getStdin
  reply.putStrLn s!"\n{token}:ready"
  reply.flush
  repeat
    let mut requests := #[]
    repeat
      let folder ← requestLine input
      if folder.isEmpty then break
      requests := requests.push (folder, ← requestLine input)
    if requests.isEmpty then break
    let results ← buildPackages ws driver library generated required requests
    for ok in results do
      reply.putStrLn s!"\n{token}:{if ok then "ok" else "error"}"
    reply.flush
  return 0
