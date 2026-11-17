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
  let mut config := s!"# Package configurations: {inputs}\nname = \"verification\"\n"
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
  let mut pending := #[pkg]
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

private def buildPackages (ws : Workspace) (requests : Array (String × String)) : IO (Array Bool) := do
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
    | throw <| IO.userError "expected workspace directory and named package directories"
  let folders ← namedFolders folders
  let reply ← IO.getStdout
  let _ ← IO.setStdout (← IO.getStderr)
  let ws ← try
    aggregate (← getWorkspace).lakeEnv dir inputs folders
  catch error =>
    reply.putStrLn s!"\n{token}:configuration-error"
    reply.flush
    throw error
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
