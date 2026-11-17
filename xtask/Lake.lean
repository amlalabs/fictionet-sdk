import Lake
import Lake.Load.Workspace
import Lake.CLI.Build

open Lake System Lean

private def quoted (s : String) : String := (toJson s).compress

private def aggregate (env : Lake.Env) (dir : FilePath) (inputs : String) (folders : List String) : IO Workspace := do
  let mut config := s!"# Package configurations: {inputs}\nname = \"verification\"\n"
  let mut index := 0
  for folder in folders do
    let some ws ← (loadWorkspaceRoot {lakeEnv := env, wsDir := folder}).toBaseIO
      | throw <| IO.userError s!"could not load {folder}"
    if folder == folders.head! then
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

script verify args do
  let token :: dir :: inputs :: folders := args
    | throw <| IO.userError "expected workspace directory and package directories"
  let reply ← IO.getStdout
  let _ ← IO.setStdout (← IO.getStderr)
  let ws ← aggregate (← getWorkspace).lakeEnv dir inputs folders
  let store ← IO.mkRef BuildStore.empty
  let input ← IO.getStdin
  reply.putStrLn s!"\n{token}:ready"
  reply.flush
  repeat
    let folder ← requestLine input
    if folder.isEmpty then break
    let log ← requestLine input
    let out := IO.FS.Stream.ofHandle (← IO.FS.Handle.mk log .append)
    let ok ← IO.withStdout out <| IO.withStderr out do
      try
        let some pkg := ws.packages.find? (·.dir.normalize == (FilePath.mk folder).normalize)
          | throw <| IO.userError s!"package not loaded: {folder}"
        let view := packageWorkspace ws pkg
        let specs ← (parseTargetSpecs view []).toIO (IO.userError ∘ toString)
        -- Keep successful dependency jobs across package monitors.
        let build := FetchM.ofFn fun fetch pkg stack _ ctx log =>
          (buildSpecs specs).toFn fetch pkg stack store ctx log
        view.runBuild build {failLv := .warning, showSuccess := true}
        pure true
      catch error =>
        out.putStrLn s!"{error}"
        -- Registered jobs lose their logs. A warning must fail every consumer.
        store.set BuildStore.empty
        pure false
    out.flush
    reply.putStrLn s!"\n{token}:{if ok then "ok" else "error"}"
    reply.flush
  return 0
