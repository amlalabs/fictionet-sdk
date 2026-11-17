import Lake
import Lake.Load.Workspace
import Lake.CLI.Build
import Lake.Build.Index
import Lake.Build.Topological

open Lake System Lean

private def quoted (s : String) : String := (toJson s).compress

private def aggregate (env : Lake.Env) (dir : FilePath) (inputs : String) (folders : List String) : IO Workspace := do
  let mut config := s!"# Package configurations: {inputs}\nname = \"verification\"\n"
  let mut index := 0
  for folder in folders do
    if folder == folders.head! then
      let some ws ← (loadWorkspaceRoot {lakeEnv := env, wsDir := folder}).toBaseIO
        | throw <| IO.userError s!"could not load {folder}"
      config := config ++ s!"packagesDir = {quoted ws.root.pkgsDir.toString}\n"
    config := config ++ s!"\n[[require]]\nname = \"verificationPackage{index}\"\npath = {quoted folder}\n"
    index := index + 1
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
  return ws

private def requestLine (input : IO.FS.Stream) : IO String := do
  return (← input.getLine).dropSuffix "\n" |>.toString

private def canonicalPackage (aliases : NameMap Package) (pkg : Package) : Package :=
  (aliases.find? pkg.keyName).getD pkg

private def dependencyIndices (ws : Workspace) (aliases : NameMap Package) (packages : Array Package) (pkg : Package) : Array (Fin packages.size) :=
  pkg.depIdxs.filterMap fun i => do
    let dep ← ws.packages[i]?
    let dep := canonicalPackage aliases dep
    packages.findFinIdx? (·.keyName == dep.keyName)

private def reindexPackage (ws : Workspace) (aliases : NameMap Package) (packages : Array Package) (i : Fin packages.size) : Nat → Package
  | 0 => {packages[i] with wsIdx := i, depIdxs := #[], depPkgs := #[]}
  | fuel + 1 =>
    let pkg := packages[i]
    let deps := dependencyIndices ws aliases packages pkg
    {pkg with
      wsIdx := i
      depIdxs := deps.map Fin.val
      depPkgs := deps.map (reindexPackage ws aliases packages · fuel)}

private def packageWorkspace (ws : Workspace) (aliases : NameMap Package) (pkg : Package) : Workspace := Id.run do
  let pkg := canonicalPackage aliases pkg
  let mut pending := #[pkg]
  for i in [:ws.packages.size] do
    if h : i < pending.size then
      for j in pending[i].depIdxs do
        if let some dep := ws.packages[j]? then
          let dep := canonicalPackage aliases dep
          unless pending.any (·.keyName == dep.keyName) do
            pending := pending.push dep
  -- Preserve keys for the shared job store, but expose only this dependency closure.
  let packages := #[pkg] ++ pending.filter (·.keyName != pkg.keyName)
  let indexed := packages.mapFinIdx fun i pkg h => {
    reindexPackage ws aliases packages ⟨i, h⟩ packages.size with
    wsIdx := i
    depIdxs := (dependencyIndices ws aliases packages pkg).map Fin.val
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

private def buildPackages (ws : Workspace) (requests : Array (String × String)) : IO (Array Bool) := do
  -- Aliases of one directory must share jobs: Lake removes old outputs before rebuilding.
  let mut directories : Array (FilePath × Package) := #[]
  let mut aliases : NameMap Package := {}
  for pkg in ws.packages do
    let dir ← IO.FS.realPath pkg.dir
    let canonical := (directories.find? (·.1 == dir)).map Prod.snd |>.getD pkg
    directories := directories.push (dir, canonical)
    aliases := aliases.insert pkg.keyName canonical
  let store ← IO.mkRef BuildStore.empty
  let mut queues : NameMap JobQueue := {}
  for pkg in ws.packages do
    queues := queues.insert pkg.keyName (← mkJobQueue)
  let views ← requests.mapM fun (folder, _) => do
    let dir ← IO.FS.realPath folder
    let some (_, pkg) := directories.find? (·.1 == dir)
      | throw <| IO.userError s!"package not loaded: {folder}"
    return packageWorkspace ws aliases pkg
  -- Each fetch sees only its package's imports, but all fetches share one job graph.
  let build : FetchM (Array (Job Unit)) := do
    views.mapM fun view => do
      let some jobs := queues.find? view.root.keyName | error "missing package jobs"
      let action : FetchM (Job Unit) := do
        let specs ← (parseTargetSpecs view []).toIO (IO.userError ∘ toString)
        buildSpecs specs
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
    out.flush
    return ok

script verify args do
  let token :: dir :: inputs :: folders := args
    | throw <| IO.userError "expected workspace directory and package directories"
  let reply ← IO.getStdout
  let _ ← IO.setStdout (← IO.getStderr)
  let ws ← aggregate (← getWorkspace).lakeEnv dir inputs folders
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
    let results ← buildPackages ws requests
    for ok in results do
      reply.putStrLn s!"\n{token}:{if ok then "ok" else "error"}"
    reply.flush
  return 0
