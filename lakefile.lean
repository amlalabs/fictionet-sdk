import Lake
open Lake DSL System

/-! The Fictionet SDK's Lean package.

`lake build` builds every library below; `lake build <library>` builds one
(`lake build layerTcp`), and `lake build +<Module>` one module with what it
imports. There is one library per tree, named after its folder: each crate's
Aeneas translation (`cargo xtask aeneas` writes it to
`<crate>/verification/generated`), each crate's counted twins (`<Module>Counted`,
which `cargo xtask counted` writes to `<crate>/verification/counted`), each tree
of hand-written proofs, each RFC
spec under `rfc/` and each tool under `tools/lean`. A tree with an RFC
acceptance file also has `<lib>Acceptance`, the `acceptance` folder beside its
proofs with that one module (`<Lib>Acceptance.lean`), so `lake build` checks the
acceptance file with the proofs, and needs the input file `<lib>AcceptancePins`,
the file's pin manifest (`<Lib>Acceptance.pins`, which `cargo xtask update-pin`
writes), so a changed manifest checks the file again. Every hand-written library
loads the lint plugin (`plugins := #[`@fictionet/lintPlugin]`), which
fails any raised limit; the generated ones (each crate's translation, its
`<Module>Pz` and its `<Module>Counted`, libraries of their own) do not, and `cargo xtask verify` refuses any
other library without it. A new folder is one `lean_lib` here. Modules are found by their library's `srcDir`, `roots` and
`globs`; the RFC acceptance checker and `cargo xtask lint`, `lemmas` and
`verify` read the same from `.lake/build/libraries.json` (the `libraries`
target), and `cargo xtask verify` the programs from
`.lake/build/executables.json` (the `executables` target). -/

require aeneas from git "https://github.com/amlalabs/aeneas" @ "7c0bd56293c24b0a39c27bf4b1aa304e466be805" / "backends/lean"

package fictionet where
  -- A warning fails the build, so a `sorry` does too. The heartbeat limit
  -- is set here, once, for every module: 1,000,000 (Lean's default is
  -- 200,000; the heaviest declaration measured takes about 483,000). A file
  -- cannot raise a limit itself (the lint plugin refuses it). The limit goes
  -- back down as the frame and effect lemma cleanup restructures the
  -- heavy proofs.
  leanOptions := #[⟨`warningAsError, true⟩, ⟨`maxHeartbeats, (1000000 : Nat)⟩]
  -- Compiled modules go into Lake's shared artifact cache, keyed by their
  -- inputs, so every clone and worktree with the same sources reuses them.
  enableArtifactCache := true
  -- Also link cached outputs into `.lake/build`, where `lake env lean` and
  -- the RFC acceptance checker read them.
  restoreAllArtifacts := true

/-- Whether library `lib` sets the Boolean Lean option `opt` on. -/
def isOn (lib : LeanLib) (opt : Lean.Name) : Bool :=
  match lib.leanOptions.values.find? opt with
  | some (.ofBool b) => b
  | _ => false

/-- The package's libraries as Lake reads them, for the tools that place a
module in its library (the RFC acceptance checker, `cargo xtask lint` and
`cargo xtask lemmas`): `.lake/build/libraries.json`, one object per library
with its `name`, its `srcDir`, its `roots` and `globs` (`A`, `A.+` for the
submodules of `A`, `A.*` for `A` and its submodules), whether `lake
build` builds it (`default`), whether it loads the lint plugin (`lint`),
its fragile-proof lint switch (`switch`: `off`, `on` when
`weak.fragile.enabled` is set, `strict` when `weak.fragile.strict` is set
too), and the Lean options it builds with (`options`, as
`lean` arguments: the package's and its own). -/
@[default_target]
target libraries : FilePath := do
  let pkg ← getRootPackage
  let file := pkg.buildDir / "libraries.json"
  let json := Lean.Json.arr <| pkg.leanLibs.map fun lib => Lean.Json.mkObj [
    ("name", Lean.toJson lib.name.toString),
    ("srcDir", Lean.toJson lib.config.srcDir.normalize.toString),
    ("roots", Lean.toJson (lib.config.roots.map (·.toString))),
    ("globs", Lean.toJson (lib.config.globs.map (·.toString))),
    ("default", Lean.toJson (pkg.defaultTargets.contains lib.name)),
    ("lint", Lean.toJson (!lib.config.plugins.isEmpty)),
    ("switch", Lean.toJson (if !isOn lib `weak.fragile.enabled then "off"
      else if isOn lib `weak.fragile.strict then "strict" else "on")),
    ("options", Lean.toJson (lib.leanOptions.values.foldl (init := #[]) fun acc n v =>
      acc.push s!"-D{n}={v.asCliFlagValue}"))]
  let text := json.pretty ++ "\n"
  let kept ← if ← file.pathExists then IO.FS.readFile file else pure ""
  unless kept == text do
    IO.FS.createDirAll pkg.buildDir
    IO.FS.writeFile file text
  return Job.pure file

/-- The package's programs, for `cargo xtask verify`, which counts their
modules as built: `.lake/build/executables.json`, one object per `lean_exe`
with its `name`, its `srcDir` and its `root` module. -/
target executables : FilePath := do
  let pkg ← getRootPackage
  let file := pkg.buildDir / "executables.json"
  let json := Lean.Json.arr <| pkg.leanExes.map fun exe => Lean.Json.mkObj [
    ("name", Lean.toJson exe.name.toString),
    ("srcDir", Lean.toJson exe.config.srcDir.normalize.toString),
    ("root", Lean.toJson exe.config.root.toString)]
  let text := json.pretty ++ "\n"
  let kept ← if ← file.pathExists then IO.FS.readFile file else pure ""
  unless kept == text do
    IO.FS.createDirAll pkg.buildDir
    IO.FS.writeFile file text
  return Job.pure file

/-- The lint plugin: the shared library of `FragileLint`, which the libraries
below load by this name. Lake (v4.36.0-rc2) looks up a plugin written with a
facet, `` `@fictionet/FragileLint:shared ``, on a thread of its own for each
module that loads it. Several threads then build the same library at once and
fail with "permission denied" on each other's files. A target's name has no
facet, so Lake looks it up on one thread and builds it once. Remove this
target, and name the facet again, once Lake starts such a build only once. -/
target lintPlugin pkg : Dynlib := do
  let some lib := pkg.findLeanLib? `FragileLint | error "no library FragileLint"
  lib.shared.fetch

/-! ## `crates/base/` -/

@[default_target] lean_lib codecChecksumSimd where
  srcDir := "crates/base/codec/verification/checksum-simd"
  roots := #[`CodecChecksumSimd, `CodecChecksumSimdExamples]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetCodec where
  srcDir := "crates/base/codec/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetCodecCounted where
  srcDir := "crates/base/codec/verification/counted"

-- The work bounds over the codec's counted twins.
@[default_target] lean_lib codecWork where
  srcDir := "crates/base/codec/verification/work"
  roots := #[`CodecWork]
  globs := #[.andSubmodules `CodecWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib codec where
  srcDir := "crates/base/codec/verification/proofs"
  roots := #[`Library, `Proofs, `Driver, `CodecMeaning, `CodecRfc]
  globs := #[`Library, `Proofs, `Driver, .andSubmodules `CodecMeaning,
    .submodules `CodecRfc]
  plugins := #[`@fictionet/lintPlugin]

input_file codecAcceptancePins where
  path := "crates/base/codec/verification/acceptance/CodecAcceptance.pins"
  text := true

@[default_target] lean_lib codecAcceptance where
  srcDir := "crates/base/codec/verification/acceptance"
  roots := #[`CodecAcceptance]
  needs := #[libraries, codecAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetCoreExamples where
  srcDir := "crates/base/core-examples/verification/generated"

@[default_target] lean_lib coreExamples where
  srcDir := "crates/base/core-examples/verification/proofs"
  roots := #[`CoreExamples]
  globs := #[.submodules `CoreExamples]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib coreExamplesAcceptance where
  srcDir := "crates/base/core-examples/verification/acceptance"
  roots := #[`CoreExamplesAcceptance]
  needs := #[libraries]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib coreAdmissionSpec where
  srcDir := "crates/base/core/verification/admission-spec"
  roots := #[`Admission]
  globs := #[.andSubmodules `Admission]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib coreEntropySpec where
  srcDir := "crates/base/core/verification/entropy-spec"
  roots := #[`EntropySpec, `EntropySatisfiable, `EntropySpec.Vectors, `EntropySpec.Runs,
    `EntropySpec.ModelRuns, `EntropySpec.Work]
  globs := #[.andSubmodules `EntropySpec, .andSubmodules `EntropySatisfiable]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetCore where
  srcDir := "crates/base/core/verification/generated"

-- Models written by hand of Rust's own library, for the translations of more than one crate.
@[default_target] lean_lib coreModels where
  srcDir := "crates/base/core/verification/proofs"
  roots := #[`CoreModels]
  globs := #[.submodules `CoreModels]
  plugins := #[`@fictionet/lintPlugin]

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetCoreCounted where
  srcDir := "crates/base/core/verification/counted"

-- The work bounds over core's counted twins.
@[default_target] lean_lib coreWork where
  srcDir := "crates/base/core/verification/work"
  roots := #[`CoreWork]
  globs := #[.andSubmodules `CoreWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib core where
  srcDir := "crates/base/core/verification/proofs"
  roots := #[`Table, `AddressOctets, `CidrFacts, `Endpoints, `QueueFacts, `Queue, `Deque, `Machine, `Wakes, `Millis, `ClockEnd, `ClockEndProofs,
    `Kept, `Liveness, `Entropy, `EntropyFacts, `TimersFacts, `Timers, `Serial, `SerialFacts,
    `RttProofs, `RttFacts, `RttAdapter, `CreditProofs, `ReceiveBufferFacts, `ReceiveBufferProofs,
    `OctetsProofs, `Pool, `StorageLaws, `RfcRefines, `CallTime, `LayerRfc, `LayerDeferred, `LayerJoin,
    `JoinDeferred, `LayerOnTime, `LayerNoHangs, `StackForm, `DeferralRuns, `StreamOver, `Feed,
    `PartFrame]
  globs := #[.submodules `CoreProofs, .submodules `LayerRfc, .submodules `LayerJoin,
    .submodules `ReceiveBufferProofs, .submodules `Entropy, .submodules `Timers,
    .submodules `Endpoints] ++ (#[`Table,
    `AddressOctets, `CidrFacts, `Endpoints, `QueueFacts,
    `Queue, `Deque, `Machine, `Wakes, `Millis, `ClockEnd, `ClockEndProofs, `Kept, `Liveness, `Entropy, `EntropyFacts, `TimersFacts,
    `Timers, `Serial, `SerialFacts, `RttProofs, `RttFacts, `RttAdapter, `CreditProofs,
    `ReceiveBufferFacts, `ReceiveBufferProofs, `OctetsProofs, `Pool, `StorageLaws, `RfcRefines,
    `CallTime, `LayerRfc, `LayerDeferred, `LayerJoin, `JoinDeferred, `LayerOnTime, `LayerNoHangs,
    `StackForm, `DeferralRuns, `StreamOver, `Feed, `PartFrame] : Array Lean.Name).map Glob.one
  plugins := #[`@fictionet/lintPlugin]

input_file coreAcceptancePins where
  path := "crates/base/core/verification/acceptance/CoreAcceptance.pins"
  text := true

@[default_target] lean_lib coreAcceptance where
  srcDir := "crates/base/core/verification/acceptance"
  roots := #[`CoreAcceptance]
  needs := #[libraries, coreAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib coreRttSpec where
  srcDir := "crates/base/core/verification/rtt-spec"
  roots := #[`RttSpec]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetKdf where
  srcDir := "crates/base/crypto/kdf/verification/generated"

@[default_target] lean_lib kdf where
  srcDir := "crates/base/crypto/kdf/verification/proofs"
  roots := #[`KdfProofs]
  globs := #[.submodules `KdfProofs]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetPzCheck where
  srcDir := "crates/base/pz/check/verification/generated"

@[default_target] lean_lib FictionetPzCheckPz where
  srcDir := "crates/base/pz/check/verification"
  roots := #[`FictionetPzCheckPz]

@[default_target] lean_lib pzCheck where
  srcDir := "crates/base/pz/check/verification/proofs"
  roots := #[`PzCheckProofs]
  globs := #[.submodules `PzCheckProofs]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetPz where
  srcDir := "crates/base/pz/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetPzCounted where
  srcDir := "crates/base/pz/verification/counted"

@[default_target] lean_lib pz where
  srcDir := "crates/base/pz/verification/proofs"
  roots := #[`PzAttr, `Pz, `PzProofs, `PzBe, `PzBits, `PzVar]
  globs := #[`PzAttr, .submodules `Pz, `PzProofs, `PzBe, `PzBits, `PzVar]
  plugins := #[`@fictionet/lintPlugin]

-- What the translation of `block` takes from models written by hand.
@[default_target] lean_lib blockModels where
  srcDir := "crates/base/block/verification/proofs"
  roots := #[`BlockModels]
  globs := #[.submodules `BlockModels]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetBlock where
  srcDir := "crates/base/block/verification/generated"

-- What the proofs of the crates on blocks say of a block.
@[default_target] lean_lib blockProofs where
  srcDir := "crates/base/block/verification/proofs"
  roots := #[`BlockProofs]
  globs := #[.submodules `BlockProofs]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetSimd where
  srcDir := "crates/base/simd/verification/generated"

@[default_target] lean_lib simdSpec where
  srcDir := "crates/base/simd/verification/spec"
  roots := #[`SimdSpec, `SimdExamples]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/engines/` -/

-- What the translation of `engine-dhcp` takes from a model written by hand.
@[default_target] lean_lib engineDhcpModels where
  srcDir := "crates/engines/dhcp/verification/proofs"
  roots := #[`DhcpModels]
  globs := #[.submodules `DhcpModels]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetEngineDhcp where
  srcDir := "crates/engines/dhcp/verification/generated"

@[default_target] lean_lib engineDhcp where
  srcDir := "crates/engines/dhcp/verification/proofs"
  roots := #[`DhcpEngine]
  globs := #[.submodules `DhcpEngine]
  plugins := #[`@fictionet/lintPlugin]

input_file engineDhcpAcceptancePins where
  path := "crates/engines/dhcp/verification/acceptance/EngineDhcpAcceptance.pins"
  text := true

@[default_target] lean_lib engineDhcpAcceptance where
  srcDir := "crates/engines/dhcp/verification/acceptance"
  roots := #[`EngineDhcpAcceptance]
  needs := #[libraries, engineDhcpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

-- What the translation of `engine-dns` takes from a model written by hand.
@[default_target] lean_lib engineDnsModels where
  srcDir := "crates/engines/dns/verification/proofs"
  roots := #[`DnsModels]
  globs := #[.submodules `DnsModels]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetEngineDns where
  srcDir := "crates/engines/dns/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetEngineDnsCounted where
  srcDir := "crates/engines/dns/verification/counted"

-- The work bounds over the DNS engine's counted twins.
@[default_target] lean_lib engineDnsWork where
  srcDir := "crates/engines/dns/verification/work"
  roots := #[`DnsWork]
  globs := #[.andSubmodules `DnsWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib engineDns where
  srcDir := "crates/engines/dns/verification/proofs"
  roots := #[`DnsEngine]
  globs := #[.submodules `DnsEngine]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib engineDnsSockets where
  srcDir := "crates/engines/dns/verification/sockets"
  roots := #[`DnsSockets]
  globs := #[.submodules `DnsSockets]
  plugins := #[`@fictionet/lintPlugin]

input_file engineDnsAcceptancePins where
  path := "crates/engines/dns/verification/acceptance/EngineDnsAcceptance.pins"
  text := true

@[default_target] lean_lib engineDnsAcceptance where
  srcDir := "crates/engines/dns/verification/acceptance"
  roots := #[`EngineDnsAcceptance]
  needs := #[libraries, engineDnsAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetEngineHttp1 where
  srcDir := "crates/engines/http1/verification/generated"

@[default_target] lean_lib engineHttp1 where
  srcDir := "crates/engines/http1/verification/proofs"
  roots := #[`Http1Engine, `Http1EngineRuns.Rfc]
  globs := #[.submodules `Http1Engine, `Http1EngineRuns.Rfc]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file engineHttp1AcceptancePins where
  path := "crates/engines/http1/verification/acceptance/EngineHttp1Acceptance.pins"
  text := true

@[default_target] lean_lib engineHttp1Acceptance where
  srcDir := "crates/engines/http1/verification/acceptance"
  roots := #[`EngineHttp1Acceptance]
  needs := #[libraries, engineHttp1AcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetEngineSsh where
  srcDir := "crates/engines/ssh/verification/generated"

@[default_target] lean_lib engineSsh where
  srcDir := "crates/engines/ssh/verification/proofs"
  roots := #[`SshEngine]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩, ⟨`weak.fragile.strict, true⟩]
  globs := #[.submodules `SshEngine]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/interfaces/` -/

@[default_target] lean_lib FictionetInterfaceByteStream where
  srcDir := "crates/interfaces/byte-stream/verification/generated"

@[default_target] lean_lib interfaceByteStream where
  srcDir := "crates/interfaces/byte-stream/verification/proofs"
  roots := #[`ByteStreamProofs]
  globs := #[.submodules `ByteStreamProofs]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetInterfaceDatagramsWithPorts where
  srcDir := "crates/interfaces/datagrams-with-ports/verification/generated"

@[default_target] lean_lib FictionetInterfaceDatagrams where
  srcDir := "crates/interfaces/datagrams/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetInterfaceDatagramsCounted where
  srcDir := "crates/interfaces/datagrams/verification/counted"

-- The work bounds over the datagram interface's counted twins.
@[default_target] lean_lib interfaceDatagramsWork where
  srcDir := "crates/interfaces/datagrams/verification/work"
  roots := #[`DatagramsWork]
  globs := #[.andSubmodules `DatagramsWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib interfaceDatagrams where
  srcDir := "crates/interfaces/datagrams/verification/proofs"
  roots := #[`DatagramsInterface]
  globs := #[.submodules `DatagramsInterface]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩, ⟨`weak.fragile.strict, true⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetInterfaceFrames where
  srcDir := "crates/interfaces/frames/verification/generated"

@[default_target] lean_lib FictionetInterfacePackets where
  srcDir := "crates/interfaces/packets/verification/generated"

@[default_target] lean_lib FictionetInterfaceStreams where
  srcDir := "crates/interfaces/streams/verification/generated"

@[default_target] lean_lib interfaceStreams where
  srcDir := "crates/interfaces/streams/verification/proofs"
  roots := #[`StreamsProofs]
  globs := #[.submodules `StreamsProofs]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/layers/` -/

@[default_target] lean_lib FictionetLayerIp where
  srcDir := "crates/layers/ip/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetLayerIpCounted where
  srcDir := "crates/layers/ip/verification/counted"

-- The IP work bounds over its counted twins.
@[default_target] lean_lib layerIpWork where
  srcDir := "crates/layers/ip/verification/work"
  roots := #[`IpWork]
  globs := #[.andSubmodules `IpWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib layerIp where
  srcDir := "crates/layers/ip/verification/proofs"
  roots := #[`IpLayer]
  globs := #[.andSubmodules `IpLayer]
  plugins := #[`@fictionet/lintPlugin]

input_file layerIpAcceptancePins where
  path := "crates/layers/ip/verification/acceptance/LayerIpAcceptance.pins"
  text := true

input_file layerIpAcceptanceRoutesPins where
  path := "crates/layers/ip/verification/acceptance/LayerIpAcceptanceRoutes.pins"
  text := true

input_file layerIpAcceptanceReassemblyPins where
  path := "crates/layers/ip/verification/acceptance/LayerIpAcceptanceReassembly.pins"
  text := true

-- One acceptance file per topic, each with its manifest beside it; the
-- fixtures they share are in `LayerIpAcceptance/`.
@[default_target] lean_lib layerIpAcceptance where
  srcDir := "crates/layers/ip/verification/acceptance"
  roots := #[`LayerIpAcceptance, `LayerIpAcceptanceRoutes, `LayerIpAcceptanceReassembly, `LayerIpAcceptanceClause]
  needs := #[libraries, layerIpAcceptancePins, layerIpAcceptanceRoutesPins,
    layerIpAcceptanceReassemblyPins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib layerIpRfcForm where
  srcDir := "crates/layers/ip/verification/rfc-form"
  roots := #[`RfcFormIp, `RfcFormIpHost, `RfcFormIpHost.StateRfcQuotes, `RfcFormIpReading, `IpHostAuditR3Witnesses,
    `IpHostClassWitnesses, `IpHostUnreachableWitnesses, `IpHostOneRedirectWitnesses, `IpHostLeftWitnesses,
        `IpHostHeldTooBigWitnesses, `IpHostTooLongWitnesses,
    `IpHostPmtuAgingWitnesses, `IpHostFullTableWitnesses, `IpHostSlotCountWitnesses, `IpHostFullTable6Witnesses, `IpHostExpireWitnesses,
    `IpHostEmptyFragmentWitnesses, `IpHostErrorInFragmentsWitnesses, `IpHostQuoteCutWitnesses, `RfcFormRouter,
    `RfcFormIpAcquisitionCompletion, `RfcFormIpCalls.Memory,
    `RfcFormIpHostAnyIds4, `RfcFormIpHostDraws4, `RfcFormIpHostDraws4Whole, `RfcFormIpHostDraws4Refuses,
    `RfcFormIpHostDraws4Prefix, `RfcFormIpHostDraws4Owed, `RfcFormIpHostDraws4Places, `RfcFormIpHostOwedFirst,
    `RfcFormIpHostOwedHop]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetLayerLink where
  srcDir := "crates/layers/link/verification/generated"

@[default_target] lean_lib layerLink where
  srcDir := "crates/layers/link/verification/proofs"
  roots := #[`LinkLayer]
  globs := #[.andSubmodules `LinkLayer]
  plugins := #[`@fictionet/lintPlugin]

input_file layerLinkAcceptancePins where
  path := "crates/layers/link/verification/acceptance/LayerLinkAcceptance.pins"
  text := true

@[default_target] lean_lib layerLinkAcceptance where
  srcDir := "crates/layers/link/verification/acceptance"
  roots := #[`LayerLinkAcceptance]
  needs := #[libraries, layerLinkAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib layerLinkRfcForm where
  srcDir := "crates/layers/link/verification/rfc-form"
  roots := #[`RfcFormLink, `RfcFormLinkStation, `RfcFormLinkCalls, `RfcFormLinkCalls.State, `RfcFormLinkCalls.Events, `RfcFormLinkCalls.Step, `RfcFormLinkCalls.Checks, `RfcFormLinkReading,
    `RfcFormLinkClassWitnesses, `RfcFormLinkClassWitnesses.Arp, `RfcFormLinkClassWitnesses.RoutersAndDad, `RfcFormLinkWorth.Inert,
    `RfcFormLinkWorth.Defers, `RfcFormLinkWorth.Premise,
    `RfcFormLinkWorth.Runs, `RfcFormLinkWorth.Admissible, `RfcFormLinkWorth.TestWitness,
    `RfcFormLinkWorth.TestFinish, `RfcFormLinkWorth.TestLog, `RfcFormLinkWorth.MtuBoundLog,
    `RfcFormLinkWorth.AnycastWitness, `RfcFormLinkWorth.AnycastLog]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetLayerTcp where
  srcDir := "crates/layers/tcp/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetLayerTcpCounted where
  srcDir := "crates/layers/tcp/verification/counted"

-- The work bounds over TCP's counted twins.
@[default_target] lean_lib layerTcpWork where
  srcDir := "crates/layers/tcp/verification/work"
  roots := #[`TcpWork]
  globs := #[.andSubmodules `TcpWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib layerTcp where
  srcDir := "crates/layers/tcp/verification/proofs"
  roots := #[`TcpLayer]
  globs := #[.submodules `TcpLayer]
  plugins := #[`@fictionet/lintPlugin]

input_file layerTcpAcceptancePins where
  path := "crates/layers/tcp/verification/acceptance/LayerTcpAcceptance.pins"
  text := true

input_file layerTcpAcceptanceCongestionPins where
  path := "crates/layers/tcp/verification/acceptance/LayerTcpAcceptanceCongestion.pins"
  text := true

input_file layerTcpAcceptanceTier1Pins where
  path := "crates/layers/tcp/verification/acceptance/LayerTcpAcceptanceTier1.pins"
  text := true

input_file layerTcpAcceptanceTopPins where
  path := "crates/layers/tcp/verification/acceptance/LayerTcpAcceptanceTop.pins"
  text := true

input_file layerTcpAcceptanceReleasePins where
  path := "crates/layers/tcp/verification/acceptance/LayerTcpAcceptanceRelease.pins"
  text := true

-- One acceptance file per topic, each with its manifest beside it; the
-- examples they share are in `LayerTcpAcceptance/`.
@[default_target] lean_lib layerTcpAcceptance where
  srcDir := "crates/layers/tcp/verification/acceptance"
  roots := #[`LayerTcpAcceptance, `LayerTcpAcceptanceCongestion, `LayerTcpAcceptanceTier1,
    `LayerTcpAcceptanceTop, `LayerTcpAcceptanceRelease, `LayerTcpAcceptance.PawsAndRetryMutants,
    `LayerTcpAcceptance.PawsAndRetryProof]
  needs := #[libraries, layerTcpAcceptancePins, layerTcpAcceptanceCongestionPins,
    layerTcpAcceptanceTier1Pins, layerTcpAcceptanceTopPins, layerTcpAcceptanceReleasePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib layerTcpRfcForm where
  srcDir := "crates/layers/tcp/verification/rfc-form"
  roots := #[`IpHostPmtuWitnesses, `RfcFormTcp, `RfcFormTcp.Theorems,
    `RfcFormTcpHost, `RfcFormTcpHost.Facts1, `RfcFormTcpHost.Facts2, `RfcFormTcpHost.Facts3, `RfcFormTcpHost.Facts4, `RfcFormTcpHost.Alone,
    `RfcFormTcpCalls, `RfcFormTcpCalls.Bridge, `RfcFormTcpCalls.OldestTo, `RfcFormTcpCalls.LastRules, `RfcFormTcpCalls.Witnesses, `RfcFormTcpCalls.UnsentKept, `RfcFormTcpReplyPorts,
    `RfcFormTcpUniqProtoRel, `RfcFormTcpUniqAcks, `RfcFormTcpUniqAnswers, `RfcFormTcpUniqAccepted, `RfcFormTcpUniqStartPrefix,
    `RfcFormTcpUniqProtoAlign, `RfcFormTcpUniqPlaces, `RfcFormTcpUniqOwnSyns, `RfcFormTcpUniqTags, `RfcFormTcpUniqOwnExt,
    `RfcFormTcpUniqDeadlines, `RfcFormTcpUniqPaws, `RfcFormTcpUniqSackedSkip, `RfcFormTcpUniq,
    `RfcFormTcpReading, `RfcFormTcpRowPlaces, `RfcFormTcpCookieTag, `RfcFormTcpSettled, `RfcFormTcpHeldReadingsBase, `RfcFormTcpHeldRebuilt, `RfcFormTcpKept,
    `RfcFormTcpHeldListen, `RfcFormTcpHeldActiveOpen, `RfcFormTcpHeldListenAgain,
    `RfcFormTcpHeldReadback,
    `RfcFormTcpHeldEveryReading, `RfcFormTcpHeldSettings, `RfcFormTcpHeldCalls, `RfcFormTcpTimerRecords, `RfcFormTcpTimerFront, `RfcFormTcpHeldReadings,
    `RfcFormTcpDataPutOff, `RfcFormTcpEndedReadings, `RfcFormTcpAborted,
    `RfcFormTcpR3Fixtures, `RfcFormTcpR3Traces, `RfcFormTcpR3RecReadsInv,
    `RfcFormTcpR3FourTuple, `RfcFormTcpR3CrossInc, `RfcFormTcpR3Icmp,
    `RfcFormTcpR3Reopened, `RfcFormTcpR3Relisten, `RfcFormTcpR3TimeWaitSyn,
    `RfcFormTcpR3Handoff, `RfcFormTcpR3Witnesses, `RfcFormTcpInPlace, `CookieWitnesses, `CookieMappedWitness, `MappedSynWitness,
    `RfcFormTcpDeferredCeilingWitness, `RfcFormTcpReceiveRefusedWitness, `RfcFormTcpReleaseWitness,
    `RfcFormTcpSettle.Events, `RfcFormTcpSettle.Form]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetLayerUdp where
  srcDir := "crates/layers/udp/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetLayerUdpCounted where
  srcDir := "crates/layers/udp/verification/counted"

@[default_target] lean_lib layerUdp where
  srcDir := "crates/layers/udp/verification/proofs"
  roots := #[`UdpLayer]
  globs := #[.submodules `UdpLayer]
  plugins := #[`@fictionet/lintPlugin]

input_file layerUdpAcceptancePins where
  path := "crates/layers/udp/verification/acceptance/LayerUdpAcceptance.pins"
  text := true

@[default_target] lean_lib layerUdpAcceptance where
  srcDir := "crates/layers/udp/verification/acceptance"
  roots := #[`LayerUdpAcceptance]
  needs := #[libraries, layerUdpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

-- The work bounds over UDP's counted twins.
@[default_target] lean_lib layerUdpWork where
  srcDir := "crates/layers/udp/verification/work"
  roots := #[`UdpWork]
  globs := #[.andSubmodules `UdpWork]
  plugins := #[`@fictionet/lintPlugin]

-- The stack's work bounds per call.
@[default_target] lean_lib stackWork where
  srcDir := "crates/stack/verification/work"
  roots := #[`StackWork]
  globs := #[.andSubmodules `StackWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib layerUdpRfcForm where
  srcDir := "crates/layers/udp/verification/rfc-form"
  roots := #[`RfcFormUdp, `RfcFormUdpReading, `RfcFormUdpAuditR3Witnesses, `RfcFormUdpViews, `RfcFormUdpCoherentView]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/net/` -/

@[default_target] lean_lib FictionetNet where
  srcDir := "crates/net/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetNetCounted where
  srcDir := "crates/net/verification/counted"

@[default_target] lean_lib net where
  srcDir := "crates/net/verification/proofs"
  roots := #[`NetProofs]
  globs := #[.submodules `NetProofs]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/router/` -/

@[default_target] lean_lib FictionetRouter where
  srcDir := "crates/router/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetRouterCounted where
  srcDir := "crates/router/verification/counted"

@[default_target] lean_lib routerAcceptance where
  srcDir := "crates/router/verification"
  roots := #[`RouterAcceptance]
  globs := #[.andSubmodules `RouterAcceptance]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib routerProofs where
  srcDir := "crates/router/verification"
  roots := #[`RouterProofs]
  globs := #[.submodules `RouterProofs]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/protocols/` -/

@[default_target] lean_lib FictionetProtoAsn1 where
  srcDir := "crates/protocols/asn1/verification/generated"

@[default_target] lean_lib protoAsn1 where
  srcDir := "crates/protocols/asn1/verification/proofs"
  roots := #[`Asn1Proofs]
  globs := #[.submodules `Asn1Proofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoAsn1AcceptancePins where
  path := "crates/protocols/asn1/verification/acceptance/ProtoAsn1Acceptance.pins"
  text := true

@[default_target] lean_lib protoAsn1Acceptance where
  srcDir := "crates/protocols/asn1/verification/acceptance"
  roots := #[`ProtoAsn1Acceptance]
  needs := #[libraries, protoAsn1AcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoCharsets where
  srcDir := "crates/protocols/charsets/verification/generated"

@[default_target] lean_lib protoCharsets where
  srcDir := "crates/protocols/charsets/verification/proofs"
  roots := #[`CharsetsProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  globs := #[.submodules `CharsetsProofs]
  plugins := #[`@fictionet/lintPlugin]

input_file protoCharsetsAcceptancePins where
  path := "crates/protocols/charsets/verification/acceptance/ProtoCharsetsAcceptance.pins"
  text := true

@[default_target] lean_lib protoCharsetsAcceptance where
  srcDir := "crates/protocols/charsets/verification/acceptance"
  roots := #[`ProtoCharsetsAcceptance]
  needs := #[libraries, protoCharsetsAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoDhcp where
  srcDir := "crates/protocols/dhcp/verification/generated"

@[default_target] lean_lib protoDhcp where
  srcDir := "crates/protocols/dhcp/verification/proofs"
  roots := #[`DhcpArea, `DhcpSpecFacts, `DhcpDirection, `DhcpRead, `DhcpValues, `DhcpDecode,
    `DhcpDerived, `DhcpIndex, `DhcpOptionKind, `DhcpEncodeBase, `DhcpEncodeValidate,
    `DhcpEncodeAreas, `DhcpEncodeAlloc, `DhcpEncode, `DhcpEncodePackDP, `DhcpEncodePackComplete,
    `DhcpEncodeWitness, `DhcpEncodeComplete, `DhcpOrder, `DhcpRfc, `DhcpRfcCheck, `DhcpEncodeTotal,
    `DhcpWriter, `DhcpWriterEmit]
  plugins := #[`@fictionet/lintPlugin]

input_file protoDhcpAcceptancePins where
  path := "crates/protocols/dhcp/verification/acceptance/ProtoDhcpAcceptance.pins"
  text := true

@[default_target] lean_lib protoDhcpAcceptance where
  srcDir := "crates/protocols/dhcp/verification/acceptance"
  roots := #[`ProtoDhcpAcceptance]
  needs := #[libraries, protoDhcpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoDns where
  srcDir := "crates/protocols/dns/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetProtoDnsCounted where
  srcDir := "crates/protocols/dns/verification/counted"

-- The work bounds over the DNS message reader's counted twins.
@[default_target] lean_lib protoDnsWork where
  srcDir := "crates/protocols/dns/verification/work"
  roots := #[`ProtoDnsWork]
  globs := #[.andSubmodules `ProtoDnsWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoDnsPz where
  srcDir := "crates/protocols/dns/verification"
  roots := #[`FictionetProtoDnsPz]

@[default_target] lean_lib protoDns where
  srcDir := "crates/protocols/dns/verification/proofs"
  roots := #[`DnsSrvReceive, `DnsFraming, `DnsName, `DnsTail, `DnsChars,
    `DnsNameRun, `DnsData, `DnsRData, `DnsMessage, `DnsRowsShape, `DnsRows, `DnsEncWalkDefs,
    `DnsEncName, `DnsEncWalkChars, `DnsEncWalkOpt, `DnsEncFlatRData, `DnsEncFlat, `DnsEncWalkOpaque,
    `DnsEncAccept, `DnsEncWalkRest, `DnsEncEmitDefs, `DnsEncEmitHeader, `DnsEncWalkTailsCore,
    `DnsEncWalkTails, `DnsEncWalkNaptrA6, `DnsEncWalkNames, `DnsEncSender, `DnsEncLogicRec,
    `DnsEncLogicSpec, `DnsEncLogic, `DnsEncWalkOctets, `DnsEncEmitEntries, `DnsEncRData,
    `DnsEncCheckRec, `DnsEncCheckLoop, `DnsEncCheck, `DnsEncEmitLoop, `DnsEncEmitCopy,
    `DnsEncEmitNext, `DnsEncEmitElsewhere, `DnsEncWrite, `DnsEncoder, `DnsEncRows, `DnsEncBackWalk, `DnsEncBackFormats,
    `DnsEncBackDecode, `DnsEncBackPass, `DnsEncBackEmit, `DnsEncBackCursor, `DnsEncOne,
    `DnsEncReturnsName, `DnsEncReturnsData, `DnsEncReturnsEmitter, `DnsEncReturnsEmit]
  plugins := #[`@fictionet/lintPlugin]

input_file protoDnsAcceptanceFieldsPins where
  path := "crates/protocols/dns/verification/acceptance/ProtoDnsAcceptanceFields.pins"
  text := true

input_file protoDnsAcceptancePins where
  path := "crates/protocols/dns/verification/acceptance/ProtoDnsAcceptance.pins"
  text := true

@[default_target] lean_lib protoDnsAcceptance where
  srcDir := "crates/protocols/dns/verification/acceptance"
  roots := #[`ProtoDnsAcceptanceFields, `ProtoDnsAcceptance]
  needs := #[libraries, protoDnsAcceptanceFieldsPins, protoDnsAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoDomainNames where
  srcDir := "crates/protocols/domain-names/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetProtoDomainNamesCounted where
  srcDir := "crates/protocols/domain-names/verification/counted"

@[default_target] lean_lib protoDomainNames where
  srcDir := "crates/protocols/domain-names/verification/proofs"
  roots := #[`DomainNamesProofs]
  globs := #[.submodules `DomainNamesProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoDomainNamesAcceptancePins where
  path := "crates/protocols/domain-names/verification/acceptance/ProtoDomainNamesAcceptance.pins"
  text := true

@[default_target] lean_lib protoDomainNamesAcceptance where
  srcDir := "crates/protocols/domain-names/verification/acceptance"
  roots := #[`ProtoDomainNamesAcceptance]
  needs := #[libraries, protoDomainNamesAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoHpack where
  srcDir := "crates/protocols/hpack/verification/generated"

@[default_target] lean_lib protoHpack where
  srcDir := "crates/protocols/hpack/verification/proofs"
  roots := #[`HpackProofs]
  globs := #[.submodules `HpackProofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoHpackAcceptancePins where
  path := "crates/protocols/hpack/verification/acceptance/ProtoHpackAcceptance.pins"
  text := true

@[default_target] lean_lib protoHpackAcceptance where
  srcDir := "crates/protocols/hpack/verification/acceptance"
  roots := #[`ProtoHpackAcceptance]
  needs := #[libraries, protoHpackAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

@[default_target] lean_lib FictionetProtoHttp1 where
  srcDir := "crates/protocols/http1/verification/generated"

@[default_target] lean_lib protoHttp1 where
  srcDir := "crates/protocols/http1/verification/proofs"
  roots := #[`Http1NumeralFacts, `Http1Numeral, `Http1ChunkLineFacts, `Http1ChunkLine,
    `Http1BridgeClass, `Http1BridgeUriFacts, `Http1BridgeUri, `Http1BridgeIpFacts, `Http1BridgeIp,
    `Http1BridgeUriScheme, `Http1BridgeField, `Http1BridgeIpDecimal, `Http1BridgeStartVersion,
    `Http1BridgeUriMirror, `Http1BridgeTargetFacts, `Http1BridgeIpLiteral, `Http1BridgeUriHost,
    `Http1BridgeUriHost5, `Http1BridgeUriHost2, `Http1BridgeUriHost3, `Http1BridgeUriHost4,
    `Http1BridgeUriStop, `Http1BridgeUriStop4, `Http1BridgeUriStop2, `Http1BridgeUriStop3,
    `Http1BridgeUriStop5, `Http1BridgeUriStop6, `Http1BridgeStartLine, `Http1BridgeStartLineSpec,
    `Http1BridgeFieldLine, `Http1BridgeFieldCursor, `Http1BridgeFieldListRef, `Http1BridgeFieldList,
    `Http1BridgeFieldMember, `Http1BridgeFieldKnown, `Http1BridgeFieldExpect,
    `Http1BridgeFieldCodings, `Http1BridgeFieldLength, `Http1BridgeFieldTe, `Http1BridgeHead,
    `Http1BridgeDecoder, `Http1BridgeEncoder, `Http1BridgeEncoderBody, `Http1BridgeSend,
    `Http1BridgeSendCursor, `Http1BridgeSendValue, `Http1BridgeSendMedia, `Http1BridgeTargetWord,
    `Http1BridgeTargetWord2, `Http1BridgeTargetWord3, `Http1BridgeStartLineRef,
    `Http1BridgeStartWords, `Http1BridgeHostValue, `Http1BridgeLinesFacts, `Http1BridgeLinesLemmas,
    `Http1BridgeLinesModel, `Http1BridgeRows, `Http1BridgeEncoderHead, `Http1BridgeSendProtocol,
    `Http1BridgeLinesRef,
    `Http1BridgeLinesRefOctet, `Http1BridgeLinesRefWords, `Http1BridgeLinesRefClose,
    `Http1BridgeLinesRefLoop, `Http1BridgeLinesRefAdvance, `Http1BridgeLinesRefJudge,
    `Http1BridgeLinesRefScan, `Http1BridgeLines, `Http1BridgeHeadSection, `Http1BridgeHeadRequest,
    `Http1BridgeHeadResponse, `Http1BridgeUnfold, `Http1BridgeSendRange, `Http1BridgeEncoderField,
    `Http1BridgeEncoderState, `Http1RfcChunkLine, `Http1RfcChunkBytes, `Http1RfcChunkWitness,
    `Http1RfcStart, `Http1RfcStartWitness, `Http1RfcRequestLine, `Http1RfcScheme, `Http1RfcRefute,
    `Http1RfcEncode, `Http1RfcEncodeWitness, `Http1RfcField, `Http1RfcFieldFold,
    `Http1RfcFieldWitness, `Http1RfcFoldWitness, `Http1RfcKnown, `Http1RfcHeadFields,
    `Http1RfcHeadWitness, `Http1RfcHeadVerdict, `Http1BridgeLinesStep, `Http1BridgeLinesScan,
    `Http1RfcLinesServer, `Http1RfcLinesServer2, `Http1RfcLinesServer3, `Http1RfcLinesServer4,
    `Http1RfcLinesServer5, `Http1RfcClList, `Http1RfcCl, `Http1RfcContentLength, `Http1RfcFraming,
    `Http1RfcClose, `Http1RfcChunkExt, `Http1RfcBodyWitness, `Http1BridgeH16, `Http1RfcH16,
    `Http1RfcClass, `Http1DecoderBody, `Http1RfcSendBody, `Http1RfcSendBodyWitness,
    `Http1RfcSendHead, `Http1RfcSendFull, `Http1RfcSendFullWitness, `Http1SendHeadBytes,
    `Http1SendKnowledge, `Http1SendOption, `Http1SendHeadClose, `Http1SendContinue,
    `Http1SendTokenList, `Http1LengthDigits, `Http1DateValue,
    `Http1SendRequestHead, `Http1SendDateCalendar, `Http1SendDateLoops, `Http1SendDate,
    `Http1FeedRuns, `Http1DecoderRun, `Http1ChunkFrame, `Http1DecoderChunks, `Http1TrailerRef,
    `Http1TrailerLines, `Http1DecoderChunked, `Http1RfcHeadAccept, `Http1DecoderHeadBound,
    `Http1DecoderHead, `Http1DecoderHeadRead, `Http1DecoderHeadFeed, `Http1DecoderHeadStep,
    `Http1DecoderHeadRun, `Http1DecoderHeadFacts, `Http1RfcLinesClient, `Http1RfcHeadDecode,
    `Http1DecoderHeadScan, `Http1DecoderRespRead, `Http1DecoderRespLines, `Http1DecoderRespDone,
    `Http1DecoderRespStep, `Http1DecoderHeadTotal, `Http1DecoderRequest,
    `Http1DecoderRequestWitness, `Http1DecoderRequestRfc, `Http1DecoderRespRun,
    `Http1DecoderRespExists, `Http1DecoderResponse, `Http1DecoderResponseWitness,
    `Http1DecoderResponseRfc, `Http1DecoderChunkedEnd, `Http1TrailerOctets, `Http1TrailerScanner,
    `Http1TrailerRuledLine, `Http1TrailerRuled, `Http1TrailerOver, `Http1TrailerVerdict,
    `Http1TrailerEnd, `Http1TrailerStop, `Http1TrailerPart]
  plugins := #[`@fictionet/lintPlugin]

input_file protoHttp1AcceptancePins where
  path := "crates/protocols/http1/verification/acceptance/ProtoHttp1Acceptance.pins"
  text := true

@[default_target] lean_lib protoHttp1Acceptance where
  srcDir := "crates/protocols/http1/verification/acceptance"
  roots := #[`ProtoHttp1Acceptance]
  needs := #[libraries, protoHttp1AcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoHttp2 where
  srcDir := "crates/protocols/http2/verification/generated"

@[default_target] lean_lib FictionetProtoHttp2Pz where
  srcDir := "crates/protocols/http2/verification"
  roots := #[`FictionetProtoHttp2Pz]

@[default_target] lean_lib protoHttp2 where
  srcDir := "crates/protocols/http2/verification/proofs"
  roots := #[`Http2Proofs]
  globs := #[.submodules `Http2Proofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoHttp2AcceptancePins where
  path := "crates/protocols/http2/verification/acceptance/ProtoHttp2Acceptance.pins"
  text := true

@[default_target] lean_lib protoHttp2Acceptance where
  srcDir := "crates/protocols/http2/verification/acceptance"
  roots := #[`ProtoHttp2Acceptance]
  needs := #[libraries, protoHttp2AcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoHttp3 where
  srcDir := "crates/protocols/http3/verification/generated"

@[default_target] lean_lib protoHttp3 where
  srcDir := "crates/protocols/http3/verification/proofs"
  roots := #[`Http3Proofs]
  globs := #[.submodules `Http3Proofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoHttp3AcceptancePins where
  path := "crates/protocols/http3/verification/acceptance/ProtoHttp3Acceptance.pins"
  text := true

@[default_target] lean_lib protoHttp3Acceptance where
  srcDir := "crates/protocols/http3/verification/acceptance"
  roots := #[`ProtoHttp3Acceptance]
  needs := #[libraries, protoHttp3AcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

@[default_target] lean_lib FictionetProtoHttpsig where
  srcDir := "crates/protocols/httpsig/verification/generated"

@[default_target] lean_lib protoHttpsig where
  srcDir := "crates/protocols/httpsig/verification/proofs"
  roots := #[`HttpsigProofs]
  globs := #[.submodules `HttpsigProofs]
  plugins := #[`@fictionet/lintPlugin]

input_file protoHttpsigAcceptancePins where
  path := "crates/protocols/httpsig/verification/acceptance/ProtoHttpsigAcceptance.pins"
  text := true

@[default_target] lean_lib protoHttpsigAcceptance where
  srcDir := "crates/protocols/httpsig/verification/acceptance"
  roots := #[`ProtoHttpsigAcceptance]
  needs := #[libraries, protoHttpsigAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoHuffman where
  srcDir := "crates/protocols/huffman/verification/generated"

@[default_target] lean_lib protoHuffman where
  srcDir := "crates/protocols/huffman/verification/proofs"
  roots := #[`HuffmanProofs]
  globs := #[.submodules `HuffmanProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoHuffmanAcceptancePins where
  path := "crates/protocols/huffman/verification/acceptance/ProtoHuffmanAcceptance.pins"
  text := true

@[default_target] lean_lib protoHuffmanAcceptance where
  srcDir := "crates/protocols/huffman/verification/acceptance"
  roots := #[`ProtoHuffmanAcceptance]
  needs := #[libraries, protoHuffmanAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoIp where
  srcDir := "crates/protocols/ip/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetProtoIpCounted where
  srcDir := "crates/protocols/ip/verification/counted"

@[default_target] lean_lib FictionetProtoIpPz where
  srcDir := "crates/protocols/ip/verification"
  roots := #[`FictionetProtoIpPz]

@[default_target] lean_lib protoIp where
  srcDir := "crates/protocols/ip/verification/proofs"
  roots := #[`IpCodecWire, `Ipv6HeaderRfc, `IcmpHeaderRfc, `Ipv4HeaderRfc,
    `Ipv4Options, `Ipv4Encode, `Ipv4Decode, `Ipv4Write, `Ipv4WriteFrag, `Ipv4Rejoin, `Ipv6Walk,
    `Ipv6Upper, `Ipv6Write, `IcmpChecksum, `IcmpWrite, `IcmpMessage, `IcmpEncoder, `Ipv4SendWalk, `Ipv4PutEmit,
    `Ipv4EncodeComplete, `IpAddress, `Ipv4Fields, `Ipv6Valid, `Ipv4Deliver, `Ipv6Fragment,
    `Ipv4Rows, `Ipv6Carries, `IpAcceptanceFacts, `Ipv6EncodeDefs, `Ipv6EncodeWalk, `Ipv6EncodeSend,
    `Ipv6EncodeInvert, `Ipv6EncodeBytes, `Ipv6EncodeWrite, `Ipv6EncodePut, `Ipv6EncodeRun,
    `Ipv6EncodeOptionsWalk, `Ipv6EncodeOptions, `Ipv6EncodeFacts, `Ipv6EncodeSound,
    `Ipv6FragmentCfg, `Ipv6DecodeStep, `Ipv6DecodeField, `Ipv6FragmentOf, `Ipv6OptionBounds, `Ipv6EncodeChain,
    `Ipv6EncodeWords, `Ipv6EncodeTail, `Ipv6EncodeSpans, `Ipv6EncodeConverses, `Ipv6EncodeComplete,
    `Ipv6EncodeFixed, `Ipv6EncodeValidFragment, `Ipv6EncodeValidHeaders, `Ipv6EncodeValid,
    `Ipv6Encoder, `Ipv6InterfaceLocal, `IcmpExtRecv, `IpExtCodec]
  plugins := #[`@fictionet/lintPlugin]

input_file protoIpAcceptanceCorePins where
  path := "crates/protocols/ip/verification/acceptance/ProtoIpAcceptanceCore.pins"
  text := true

input_file protoIpAcceptancePins where
  path := "crates/protocols/ip/verification/acceptance/ProtoIpAcceptance.pins"
  text := true

@[default_target] lean_lib protoIpAcceptance where
  srcDir := "crates/protocols/ip/verification/acceptance"
  roots := #[`ProtoIpAcceptanceCore, `ProtoIpAcceptance]
  needs := #[libraries, protoIpAcceptanceCorePins, protoIpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoJose where
  srcDir := "crates/protocols/jose/verification/generated"

@[default_target] lean_lib protoJose where
  srcDir := "crates/protocols/jose/verification/proofs"
  roots := #[`JoseProofs]
  globs := #[.submodules `JoseProofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoJoseAcceptancePins where
  path := "crates/protocols/jose/verification/acceptance/ProtoJoseAcceptance.pins"
  text := true

@[default_target] lean_lib protoJoseAcceptance where
  srcDir := "crates/protocols/jose/verification/acceptance"
  roots := #[`ProtoJoseAcceptance]
  needs := #[libraries, protoJoseAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

@[default_target] lean_lib FictionetProtoJson where
  srcDir := "crates/protocols/json/verification/generated"

@[default_target] lean_lib protoJson where
  srcDir := "crates/protocols/json/verification/proofs"
  roots := #[`JsonProofs]
  globs := #[.submodules `JsonProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩, ⟨`weak.fragile.chains, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoJsonAcceptancePins where
  path := "crates/protocols/json/verification/acceptance/ProtoJsonAcceptance.pins"
  text := true

@[default_target] lean_lib protoJsonAcceptance where
  srcDir := "crates/protocols/json/verification/acceptance"
  roots := #[`ProtoJsonAcceptance]
  needs := #[libraries, protoJsonAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoKeys where
  srcDir := "crates/protocols/keys/verification/generated"

@[default_target] lean_lib protoKeys where
  srcDir := "crates/protocols/keys/verification/proofs"
  roots := #[`KeysProofs]
  globs := #[.submodules `KeysProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoKeysAcceptancePins where
  path := "crates/protocols/keys/verification/acceptance/ProtoKeysAcceptance.pins"
  text := true

@[default_target] lean_lib protoKeysAcceptance where
  srcDir := "crates/protocols/keys/verification/acceptance"
  roots := #[`ProtoKeysAcceptance]
  needs := #[libraries, protoKeysAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoLink where
  srcDir := "crates/protocols/link/verification/generated"

@[default_target] lean_lib FictionetProtoLinkPz where
  srcDir := "crates/protocols/link/verification"
  roots := #[`FictionetProtoLinkPz]

@[default_target] lean_lib protoLink where
  srcDir := "crates/protocols/link/verification/proofs"
  roots := #[`LinkPz, `LinkArpHeader, `LinkArpDecode, `LinkWire,
    `LinkArpEncode, `LinkEthTag, `LinkEthRead, `LinkEthDecode, `LinkEthFacts, `LinkEthEncode,
    `LinkEthFcs, `LinkEthDerived, `LinkNdFacts, `LinkNdOptions, `LinkNdFixed, `LinkNdDerived,
    `LinkNdReceiverDerived, `LinkNdChecksum, `LinkNdChecksumFacts, `LinkNdValidate,
    `LinkNdAddressFacts, `LinkNdPrefix, `LinkNdKinds, `LinkNdPrefixFacts, `LinkNdInitial,
    `LinkNdControl, `LinkNdHeaderFacts, `LinkNdHeader, `LinkNdSender, `LinkNdRun, `LinkNdEmitRfc,
    `LinkNdOptionWrites, `LinkNdOptionNew, `LinkNdOptionRfc, `LinkNdModel, `LinkNdOptionRead,
    `LinkNdDrive, `LinkNdDriveHeader, `LinkNdDriveBytes, `LinkNdDriveFound, `LinkNdDriveOptions,
    `LinkNdReceive, `LinkNdEncode, `LinkEthCrc, `LinkEthPort, `LinkArpFrame, `LinkRfc,
    `LinkRfcNotation, `LinkNdOptionInverse, `LinkRowLinkAddr, `LinkRowPrefix, `LinkRowRedirect]
  plugins := #[`@fictionet/lintPlugin]

input_file protoLinkAcceptancePins where
  path := "crates/protocols/link/verification/acceptance/ProtoLinkAcceptance.pins"
  text := true

@[default_target] lean_lib protoLinkAcceptance where
  srcDir := "crates/protocols/link/verification/acceptance"
  roots := #[`ProtoLinkAcceptance]
  needs := #[libraries, protoLinkAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoModbus where
  srcDir := "crates/protocols/modbus/verification/generated"

@[default_target] lean_lib FictionetProtoModbusPz where
  srcDir := "crates/protocols/modbus/verification"
  roots := #[`FictionetProtoModbusPz]

@[default_target] lean_lib protoModbus where
  srcDir := "crates/protocols/modbus/verification/proofs"
  roots := #[`ModbusProofs]
  globs := #[.submodules `ModbusProofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoModbusAcceptancePins where
  path := "crates/protocols/modbus/verification/acceptance/ProtoModbusAcceptance.pins"
  text := true

@[default_target] lean_lib protoModbusAcceptance where
  srcDir := "crates/protocols/modbus/verification/acceptance"
  roots := #[`ProtoModbusAcceptance]
  needs := #[libraries, protoModbusAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

@[default_target] lean_lib FictionetProtoMptcp where
  srcDir := "crates/protocols/mptcp/verification/generated"

@[default_target] lean_lib protoMptcp where
  srcDir := "crates/protocols/mptcp/verification/proofs"
  roots := #[`MptcpProofs]
  globs := #[.submodules `MptcpProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoMptcpAcceptancePins where
  path := "crates/protocols/mptcp/verification/acceptance/ProtoMptcpAcceptance.pins"
  text := true

@[default_target] lean_lib protoMptcpAcceptance where
  srcDir := "crates/protocols/mptcp/verification/acceptance"
  roots := #[`ProtoMptcpAcceptance]
  needs := #[libraries, protoMptcpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoPrefixInt where
  srcDir := "crates/protocols/prefix-int/verification/generated"

@[default_target] lean_lib protoPrefixInt where
  srcDir := "crates/protocols/prefix-int/verification/proofs"
  roots := #[`PrefixIntProofs]
  globs := #[.submodules `PrefixIntProofs]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoPrefixIntAcceptancePins where
  path := "crates/protocols/prefix-int/verification/acceptance/ProtoPrefixIntAcceptance.pins"
  text := true

@[default_target] lean_lib protoPrefixIntAcceptance where
  srcDir := "crates/protocols/prefix-int/verification/acceptance"
  roots := #[`ProtoPrefixIntAcceptance]
  needs := #[libraries, protoPrefixIntAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoQpack where
  srcDir := "crates/protocols/qpack/verification/generated"

@[default_target] lean_lib protoQpack where
  srcDir := "crates/protocols/qpack/verification/proofs"
  roots := #[`QpackProofs]
  globs := #[.submodules `QpackProofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoQpackAcceptancePins where
  path := "crates/protocols/qpack/verification/acceptance/ProtoQpackAcceptance.pins"
  text := true

@[default_target] lean_lib protoQpackAcceptance where
  srcDir := "crates/protocols/qpack/verification/acceptance"
  roots := #[`ProtoQpackAcceptance]
  needs := #[libraries, protoQpackAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

@[default_target] lean_lib FictionetProtoQuic where
  srcDir := "crates/protocols/quic/verification/generated"

@[default_target] lean_lib FictionetProtoQuicPz where
  srcDir := "crates/protocols/quic/verification"
  roots := #[`FictionetProtoQuicPz]

@[default_target] lean_lib protoQuic where
  srcDir := "crates/protocols/quic/verification/proofs"
  roots := #[`QuicProofs]
  globs := #[.submodules `QuicProofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoQuicAcceptancePins where
  path := "crates/protocols/quic/verification/acceptance/ProtoQuicAcceptance.pins"
  text := true

@[default_target] lean_lib protoQuicAcceptance where
  srcDir := "crates/protocols/quic/verification/acceptance"
  roots := #[`ProtoQuicAcceptance]
  needs := #[libraries, protoQuicAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

@[default_target] lean_lib FictionetProtoSsh where
  srcDir := "crates/protocols/ssh/verification/generated"

@[default_target] lean_lib FictionetProtoSshPz where
  srcDir := "crates/protocols/ssh/verification"
  roots := #[`FictionetProtoSshPz]

@[default_target] lean_lib protoSsh where
  srcDir := "crates/protocols/ssh/verification/proofs"
  roots := #[`SshProofs]
  globs := #[.submodules `SshProofs]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩]

input_file protoSshAcceptancePins where
  path := "crates/protocols/ssh/verification/acceptance/ProtoSshAcceptance.pins"
  text := true

@[default_target] lean_lib protoSshAcceptance where
  srcDir := "crates/protocols/ssh/verification/acceptance"
  roots := #[`ProtoSshAcceptance]
  needs := #[libraries, protoSshAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩, ⟨`weak.fragile.strict, true⟩]

@[default_target] lean_lib FictionetProtoTcp where
  srcDir := "crates/protocols/tcp/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetProtoTcpCounted where
  srcDir := "crates/protocols/tcp/verification/counted"

-- The work bounds over the TCP segment codec's counted twins.
@[default_target] lean_lib protoTcpWork where
  srcDir := "crates/protocols/tcp/verification/work"
  roots := #[`ProtoTcpWork]
  globs := #[.andSubmodules `ProtoTcpWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib protoTcp where
  srcDir := "crates/protocols/tcp/verification/proofs"
  roots := #[`TcpSegmentRfc, `TcpSegment, `TcpOptionRfc, `TcpSegmentCheck]
  plugins := #[`@fictionet/lintPlugin]

input_file protoTcpAcceptancePins where
  path := "crates/protocols/tcp/verification/acceptance/ProtoTcpAcceptance.pins"
  text := true

@[default_target] lean_lib protoTcpAcceptance where
  srcDir := "crates/protocols/tcp/verification/acceptance"
  roots := #[`ProtoTcpAcceptance]
  needs := #[libraries, protoTcpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoTls where
  srcDir := "crates/protocols/tls/verification/generated"

@[default_target] lean_lib FictionetProtoTlsPz where
  srcDir := "crates/protocols/tls/verification"
  roots := #[`FictionetProtoTlsPz]

@[default_target] lean_lib protoTls where
  srcDir := "crates/protocols/tls/verification/proofs"
  roots := #[`TlsProofs]
  globs := #[.submodules `TlsProofs]
  plugins := #[`@fictionet/lintPlugin]

input_file protoTlsAcceptanceRecordsPins where
  path := "crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceRecords.pins"
  text := true

input_file protoTlsAcceptanceExtensionsPins where
  path := "crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceExtensions.pins"
  text := true

input_file protoTlsAcceptanceBodiesPins where
  path := "crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceBodies.pins"
  text := true

input_file protoTlsAcceptanceUnparsedPins where
  path := "crates/protocols/tls/verification/acceptance/ProtoTlsAcceptanceUnparsed.pins"
  text := true

input_file protoTlsAcceptancePins where
  path := "crates/protocols/tls/verification/acceptance/ProtoTlsAcceptance.pins"
  text := true

@[default_target] lean_lib protoTlsAcceptance where
  srcDir := "crates/protocols/tls/verification/acceptance"
  roots := #[`ProtoTlsAcceptanceRecords, `ProtoTlsAcceptanceExtensions,
    `ProtoTlsAcceptanceBodies, `ProtoTlsAcceptanceUnparsed, `ProtoTlsAcceptance]
  needs := #[libraries, protoTlsAcceptanceRecordsPins, protoTlsAcceptanceExtensionsPins,
    protoTlsAcceptanceBodiesPins, protoTlsAcceptanceUnparsedPins, protoTlsAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoUdp where
  srcDir := "crates/protocols/udp/verification/generated"

-- Its counted twins (`cargo xtask counted`).
@[default_target] lean_lib FictionetProtoUdpCounted where
  srcDir := "crates/protocols/udp/verification/counted"

@[default_target] lean_lib FictionetProtoUdpPz where
  srcDir := "crates/protocols/udp/verification"
  roots := #[`FictionetProtoUdpPz]

-- The work bounds over UDP's protocol counted twins.
@[default_target] lean_lib protoUdpWork where
  srcDir := "crates/protocols/udp/verification/work"
  roots := #[`ProtoUdpWork]
  globs := #[.andSubmodules `ProtoUdpWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib protoUdp where
  srcDir := "crates/protocols/udp/verification/proofs"
  roots := #[`ProtoUdp, `UdpHeader, `UdpRfc, `UdpDatagram, `UdpContext, `UdpTunnelCodec]
  globs := #[.submodules `ProtoUdp, `UdpHeader, `UdpRfc, `UdpDatagram, `UdpContext, `UdpTunnelCodec]
  leanOptions := #[⟨`weak.fragile.enabled, true⟩, ⟨`weak.fragile.strict, true⟩]
  plugins := #[`@fictionet/lintPlugin]

input_file protoUdpAcceptancePins where
  path := "crates/protocols/udp/verification/acceptance/ProtoUdpAcceptance.pins"
  text := true

@[default_target] lean_lib protoUdpAcceptance where
  srcDir := "crates/protocols/udp/verification/acceptance"
  roots := #[`ProtoUdpAcceptance]
  needs := #[libraries, protoUdpAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetProtoX509 where
  srcDir := "crates/protocols/x509/verification/generated"

@[default_target] lean_lib protoX509 where
  srcDir := "crates/protocols/x509/verification/proofs"
  roots := #[`X509Proofs]
  globs := #[.submodules `X509Proofs]
  plugins := #[`@fictionet/lintPlugin]

input_file protoX509AcceptancePins where
  path := "crates/protocols/x509/verification/acceptance/ProtoX509Acceptance.pins"
  text := true

@[default_target] lean_lib protoX509Acceptance where
  srcDir := "crates/protocols/x509/verification/acceptance"
  roots := #[`ProtoX509Acceptance]
  needs := #[libraries, protoX509AcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `rfc/` -/

@[default_target] lean_lib rfcAauth where
  srcDir := "rfc/aauth"
  roots := #[`AAuth]
  globs := #[`AAuth, .submodules `AAuth]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcAddresses where
  srcDir := "rfc/addresses"
  roots := #[`AddressesRoutes, `StackBoundary, `AddressView]
  globs := #[.andSubmodules `AddressesRoutes, `StackBoundary, `AddressView]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcAsn1 where
  srcDir := "rfc/asn1"
  roots := #[`Asn1.Spec, `Asn1.Facts, `Asn1.Witnesses]
  globs := #[.andSubmodules `Asn1.Spec, .andSubmodules `Asn1.Facts, .andSubmodules `Asn1.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcByteStream where
  srcDir := "rfc/byte-stream"
  roots := #[`ByteStream, `ByteStream.HeldWork, `ByteStream.Satisfiable,
    `ByteStream.ServiceSatisfiable]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcCharsets where
  srcDir := "rfc/charsets"
  roots := #[`Charsets]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcCrypto where
  srcDir := "rfc/crypto"
  roots := #[`CryptoSpec, `CryptoSpec.Examples, `CryptoSpec.SignatureExamples,
    `CryptoSpec.MlKemExamples]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcDhcp where
  srcDir := "rfc/dhcp"
  roots := #[`DhcpProtoSpec, `DhcpBinding, `DhcpBehavior, `DhcpWork, `DhcpObserved,
    `DhcpClientProofs, `DhcpServerProofs, `DhcpWireProofs, `DhcpRun, `DhcpServerRun,
    `DhcpDecodeExact, `DhcpClientImpl, `DhcpClientLiveness, `DhcpLiveRun, `DhcpServerImplCounter,
    `DhcpServerImpl, `DhcpSpecTests, `DhcpCounterexampleWitnesses, `HostDefaults,
    `DhcpConformsCheck]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcDns where
  srcDir := "rfc/dns"
  roots := #[`Dns.Spec, `Dns.Facts, `Dns.Witnesses, `Dns.Observed]
  globs := #[.andSubmodules `Dns.Spec, .andSubmodules `Dns.Facts, .andSubmodules `Dns.Witnesses,
    .andSubmodules `Dns.Observed]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcDnsNames where
  srcDir := "rfc/dns/names"
  roots := #[`DnsNames]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcDomainNames where
  srcDir := "rfc/domain-names"
  roots := #[`DomainNames.Spec, `DomainNames.Facts, `DomainNames.Witnesses]
  globs := #[.andSubmodules `DomainNames.Spec, .andSubmodules `DomainNames.Facts,
    .andSubmodules `DomainNames.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHpack where
  srcDir := "rfc/hpack"
  roots := #[`HpackProtoSpec, `HpackIntEquivalence, `HpackDecodeSpec, `HpackReference,
    `HpackProperties]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHttpSemantics where
  srcDir := "rfc/http-semantics"
  roots := #[`HttpSemantics.Spec, `HttpSemantics.Facts, `HttpSemantics.Witnesses]
  globs := #[.andSubmodules `HttpSemantics.Spec, .andSubmodules `HttpSemantics.Facts,
    .andSubmodules `HttpSemantics.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHttp1 where
  srcDir := "rfc/http1"
  roots := #[`Http1ProtoSpec, `Http1Shared, `Http1Reference, `Http1Decode, `Http1Connection,
    `Http1Tls, `Http1Readers, `Http1Properties]
  globs := #[.andSubmodules `Http1ProtoSpec, `Http1Shared, `Http1Reference, .andSubmodules `Http1Decode, .andSubmodules `Http1Connection,
    `Http1Tls, `Http1Readers, .submodules `Http1Properties]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHttp2 where
  srcDir := "rfc/http2"
  roots := #[`Http2.Spec, `Http2.Facts, `Http2.Witnesses]
  globs := #[.andSubmodules `Http2.Spec, .andSubmodules `Http2.Facts,
    .andSubmodules `Http2.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHttp3 where
  srcDir := "rfc/http3"
  roots := #[`Http3.Spec, `Http3.Facts, `Http3.Witnesses]
  globs := #[.andSubmodules `Http3.Spec, .andSubmodules `Http3.Facts,
    .andSubmodules `Http3.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHttpsig where
  srcDir := "rfc/httpsig"
  roots := #[`StructuredFields, `SignatureBase]
  globs := #[.andSubmodules `StructuredFields, .andSubmodules `SignatureBase]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcHuffman where
  srcDir := "rfc/huffman"
  roots := #[`Huffman.Spec, `Huffman.Facts, `Huffman.Witnesses]
  globs := #[.andSubmodules `Huffman.Spec, .andSubmodules `Huffman.Facts,
    .andSubmodules `Huffman.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcImap where
  srcDir := "rfc/imap"
  roots := #[`ImapConnection, `ImapExtensions, `ImapMailbox, `ImapProtoSpec]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcIp where
  srcDir := "rfc/ip"
  roots := #[`Ip.Spec, `Ip.Facts, `Ip.Witnesses]
  globs := #[.andSubmodules `Ip.Spec, .andSubmodules `Ip.Facts, .andSubmodules `Ip.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcJose where
  srcDir := "rfc/jose"
  roots := #[`Jose.Spec, `Jose.Facts, `Jose.Witnesses]
  globs := #[.andSubmodules `Jose.Spec, .andSubmodules `Jose.Facts, .andSubmodules `Jose.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcJson where
  srcDir := "rfc/json"
  roots := #[`JsonProtoSpec]
  globs := #[.submodules `JsonProtoSpec]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcKeys where
  srcDir := "rfc/keys"
  roots := #[`Keys.Spec, `Keys.Facts, `Keys.Witnesses]
  globs := #[.andSubmodules `Keys.Spec, .andSubmodules `Keys.Facts, .andSubmodules `Keys.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcLink where
  srcDir := "rfc/link"
  roots := #[`Link.Spec, `Link.Facts, `Link.Witnesses]
  globs := #[.andSubmodules `Link.Spec, .andSubmodules `Link.Facts, .andSubmodules `Link.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcMessage where
  srcDir := "rfc/message"
  roots := #[`Message, `Mime]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcModbus where
  srcDir := "rfc/modbus"
  roots := #[`Modbus.Spec, `Modbus.Facts, `Modbus.Witnesses]
  globs := #[.andSubmodules `Modbus.Spec, .andSubmodules `Modbus.Facts,
    .andSubmodules `Modbus.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcMptcp where
  srcDir := "rfc/mptcp"
  roots := #[`Mptcp.Spec, `Mptcp.Facts, `Mptcp.Witnesses]
  globs := #[.andSubmodules `Mptcp.Spec, .andSubmodules `Mptcp.Facts,
    .andSubmodules `Mptcp.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcPop3 where
  srcDir := "rfc/pop3"
  roots := #[`Pop3Connection, `Pop3ProtoSpec]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcPrefixInt where
  srcDir := "rfc/prefix-int"
  roots := #[`PrefixInt.Spec, `PrefixInt.Facts, `PrefixInt.Witnesses]
  globs := #[.andSubmodules `PrefixInt.Spec, .andSubmodules `PrefixInt.Facts,
    .andSubmodules `PrefixInt.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcPrelude where
  srcDir := "rfc/prelude"
  roots := #[`WirePrelude, `WireWork, `WireVarint]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcQpack where
  srcDir := "rfc/qpack"
  roots := #[`Qpack.Spec, `Qpack.Facts, `Qpack.Witnesses]
  globs := #[.andSubmodules `Qpack.Spec, .andSubmodules `Qpack.Facts,
    .andSubmodules `Qpack.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcQuicKeys where
  srcDir := "rfc/quic/keys"
  roots := #[`QuicKeySchedule, `QuicKeyProperties, `QuicPacketSatisfiable, `QuicRetrySatisfiable,
    `QuicIntegrityLimit, `QuicMayNotClose]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcQuic where
  srcDir := "rfc/quic"
  roots := #[`Quic.Spec, `Quic.Facts, `Quic.Witnesses]
  globs := #[.andSubmodules `Quic.Spec, .andSubmodules `Quic.Facts, .andSubmodules `Quic.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcQuicTls where
  srcDir := "rfc/quic/tls"
  roots := #[`QuicTls, `QuicTlsProperties]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcRouter where
  srcDir := "rfc/router"
  roots := #[`Router.Spec, `Router.Facts, `Router.Witnesses]
  globs := #[.andSubmodules `Router.Spec, .andSubmodules `Router.Facts,
    .andSubmodules `Router.Witnesses]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcSasl where
  srcDir := "rfc/sasl"
  roots := #[`Sasl]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcSerial where
  srcDir := "rfc/serial"
  roots := #[`SerialArithmetic, `Satisfiable, `SerialWork]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcSmtp where
  srcDir := "rfc/smtp"
  roots := #[`Smtp, `Session, `Extensions, `Delivery]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcSockets where
  srcDir := "rfc/sockets"
  roots := #[`Sockets.Spec, `Sockets.Witnesses]
  globs := #[.andSubmodules `Sockets.Spec, .andSubmodules `Sockets.Witnesses]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcSsh where
  srcDir := "rfc/ssh"
  roots := #[`SshProtoSpec, `SshProtoSpec.Tail1, `SshProtoSpec.Tail2, `SshProtoSpec.Tail3, `SshProtoSpec.Tail4, `SshProtoSpec.Tail5, `SshProtoSpec.Tail6, `SshObserved, `SshStrictKex, `SshExtInfo, `SshConnection, `SshAnyTime,
    `SshRecommended, `SshWire, `SshDirection, `SshDoNothing, `SshSatisfiable, `SshSatisfiableServer,
    `SshProgress, `SshLiveness, `SshFraming, `SshMessageWire, `SshHandshake, `SshTrustedKex,
    `SshPeerIdent, `SshSignerChoice]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcTcp where
  srcDir := "rfc/tcp"
  roots := #[`TcpWireSpec, `TcpWireSpec.RfcQuotes1, `TcpProtoSpec, `TcpProtoSpec.Core.Segment, `TcpProtoSpec.Core.Options, `TcpProtoSpec.Core.Log, `TcpProtoSpec.Core.Config, `TcpProtoSpec.Core.SendState, `TcpProtoSpec.Core.RecvState, `TcpProtoSpec.Core.TsEcnState, `TcpProtoSpec.Core.RecvAction, `TcpProtoSpec.Core.RecvOk, `TcpProtoSpec.Core.RecvReply, `TcpProtoSpec.Core.SendRules, `TcpProtoSpec.Core.Trace, `TcpProtoSpec.Core.Should, `TcpProtoSpec.Core.Checks, `TcpSerialEquivalence, `TcpProtoSpec.OptionWork,
    `TcpProtoSpec.Endpoint, `TcpProtoSpec.Lookup, `TcpProtoSpec.NewReno, `TcpProtoSpec.HyStart,
    `TcpProtoSpec.SackRecovery,
    `TcpProtoSpec.Cubic, `TcpProtoSpec.Cubic.Witnesses, `TcpProtoSpec.Mathlib, `TcpProtoSpec.Decide, `TcpProtoSpec.Wire,
    `TcpProtoSpec.Satisfiable, `TcpProtoSpec.ZeroWindow, `TcpProtoSpec.FinWindowWitnesses,
    `TcpProtoSpec.Progress,
    `TcpProtoSpec.EndpointSatisfiable, `TcpProtoSpec.WireRoundTrip, `TcpProtoSpec.ResetProgress,
    `TcpProtoSpec.Replies, `TcpProtoSpec.Handshake, `TcpProtoSpec.HandshakeRun,
    `TcpProtoSpec.SendStream, `TcpProtoSpec.Retransmission, `TcpProtoSpec.PeerLog,
    `TcpProtoSpec.Deletion, `TcpProtoSpec.PassiveStall, `TcpProtoSpec.PeerEndpoint,
    `TcpProtoSpec.CallsInRun, `TcpProtoSpec.TcpAuditR3Witnesses, `TcpProtoSpec.SackedSkipWitnesses,
    `TcpProtoSpec.TcpAuditClaudeWitnesses, `TcpProtoSpec.OfferedEdgeWitnesses,
    `TcpProtoSpec.OfferedWindowWitnesses,
    `TcpProtoSpec.R1R2TimeWaitWitnesses, `TcpProtoSpec.RetransmitEntryWitnesses,
    `TcpProtoSpec.RetransmitPartialWitnesses, `TcpProtoSpec.R1SameSegmentWitnesses,
    `TcpProtoSpec.R1ProbeRunWitnesses,
    `TcpProtoSpec.TcpSweepWitnesses, `TcpProtoSpec.SynProbeWitnesses,
    `TcpProtoSpec.ListenSynFinWitnesses, `TcpProtoSpec.MinSendMssWitnesses,
    `TcpProtoSpec.TcpSweepCcWitnesses, `TcpProtoSpec.TcpSpecFinalWitnesses, `TcpProtoSpec.ResetInTimeWaitWitnesses,
    `TcpProtoSpec.ReceiverWindowScaleWitnesses, `TcpProtoSpec.OldAckAfterCloseWitnesses, `TcpProtoSpec.Cookie,
    `TcpProtoSpec.CookieTrace, `TcpProtoSpec.CookieProbeTrace,
    `TcpProtoSpec.UserTimeoutPutOffWitnesses,
    `TcpProtoSpec.UserTimeoutProbeWitnesses,
    `TcpProtoSpec.ProbePutOffWitnesses,
    `TcpProtoSpec.TimerExpiryWitnesses,
    `TcpProtoSpec.PassiveRetryResendWitnesses, `TcpProtoSpec.OldSynWitnesses,
    `TcpProtoSpec.EcnRefusedWitnesses,
    `TcpProtoSpec.SizeRefusalInputWitnesses, `TcpProtoSpec.SizeRefusalLostWitnesses,
    `TcpProtoSpec.ReceiveAfterEndWitnesses, `TcpProtoSpec.FullWindowsWitnesses,
    `TcpTwoEnds.Rules, `TcpTwoEnds.Receiver, `TcpTwoEnds.Sender, `TcpTwoEnds.OnWire, `TcpTwoEnds.Pair,
    `TcpTwoEnds.Between, `TcpTwoEnds.Delivered, `TcpTwoEnds.ByCalls, `TcpTwoEnds.StrayAck]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcTimers where
  srcDir := "rfc/timers"
  roots := #[`TimersSpec]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcTls where
  srcDir := "rfc/tls"
  roots := #[`Tls.Spec, `Tls.Facts, `Tls.Witnesses, `Tls.Observed]
  globs := #[.andSubmodules `Tls.Spec, .andSubmodules `Tls.Facts, .andSubmodules `Tls.Witnesses,
    .andSubmodules `Tls.Observed]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcUdp where
  srcDir := "rfc/udp"
  roots := #[`Udp.Spec, `Udp.Facts, `Udp.Witnesses]
  globs := #[.andSubmodules `Udp.Spec, .andSubmodules `Udp.Facts, .andSubmodules `Udp.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib rfcX509 where
  srcDir := "rfc/x509"
  roots := #[`X509.Spec, `X509.Facts, `X509.Witnesses]
  globs := #[.andSubmodules `X509.Spec, .andSubmodules `X509.Facts, .andSubmodules `X509.Witnesses]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/stack/` -/

@[default_target] lean_lib stackConsequences where
  srcDir := "crates/stack/verification/consequences"
  roots := #[`StackConsequences]
  leanOptions := #[⟨`autoImplicit, false⟩]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FictionetStack where
  srcDir := "crates/stack/verification/generated"

@[default_target] lean_lib stack where
  srcDir := "crates/stack/verification/proofs"
  roots := #[`StackProofs]
  globs := #[.submodules `StackProofs]
  plugins := #[`@fictionet/lintPlugin]

input_file stackAcceptancePins where
  path := "crates/stack/verification/acceptance/StackAcceptance.pins"
  text := true

@[default_target] lean_lib stackAcceptance where
  srcDir := "crates/stack/verification/acceptance"
  roots := #[`StackAcceptance]
  needs := #[libraries, stackAcceptancePins]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `tools/` -/

@[default_target] lean_lib toolsAcceptance where
  srcDir := "tools/lean/acceptance"
  roots := #[`RfcTags, `RfcPins, `RfcPinsStale, `RfcAcceptanceCore, `RfcRefactorTest, `StackShape, `ShapeReport,
    `RfcAcceptance, `RestsOnFoundations, `StatementPin]
  -- A checker, not proofs: it gives each check a heartbeat budget of its own.
  leanOptions := #[⟨`weak.fragile.meta, true⟩]
  plugins := #[`@fictionet/lintPlugin]

/-- The environment linters `cargo xtask verify` runs over the hand-written
libraries (`noAxiom`, `noCompilerTrust`; Batteries' `#lint`). -/
@[default_target] lean_lib toolsEnvLints where
  srcDir := "tools/lean/envlint"
  roots := #[`EnvLints]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib FragileLint where
  srcDir := "tools/lean/lint"
  globs := #[.andSubmodules `FragileLint]
  -- A tool, not proofs: the lint's own meta code reads and sets options.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`weak.fragile.meta, true⟩]

-- The difftest's second judge. It imports smollet's specification, which is
-- outside the repository: `tools/difftest/build.rs` builds it, not `lake build`.
lean_lib DifftestSecondJudge where
  srcDir := "tools/difftest/smollet"
  roots := #[`Departures, `Judge]

lean_lib FictionetLintTest where
  srcDir := "tools/lean/lint/test/generated"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib toolsLintTest where
  srcDir := "tools/lean/lint/test"
  roots := #[`Clean, `DeepProjection, `WideConstructor, `WidePattern, `UnfoldOutsideEffect,
    `LoopOutsideEffect, `NativeLiteral, `WideConjunction, `LimitOverride, `LongFile, `Effect.Unfold,
    `Step.Base, `Step.Import, `ChainedObtain, `GeneratedNames, `ChainedProjection, `ExistsIntro,
    `AndIntro, `OrChain, `SmallChains, `CasesIntro, `NamedProjection,
    `MatchPattern, `CasesAlternatives, `SimpAt, `ExistsWitnesses, `UnfoldByRfl, `Restated, `RflOpaque,
    `MetaLimit]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`weak.fragile.enabled, true⟩,
    ⟨`weak.fragile.strict, true⟩]
  plugins := #[`@fictionet/lintPlugin]

/-- Each library's release theorems, checked to rest on Lean's foundations
alone (`#rests_on_foundations`): one module per library. -/
@[default_target] lean_lib toolsRequired where
  srcDir := "tools/lean/required"
  globs := #[.submodules `Required]
  needs := #[libraries]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib toolsRequirements where
  srcDir := "tools/lean/requirements"
  roots := #[`RfcRequirements]
  globs := #[.andSubmodules `RfcRequirements]
  leanOptions := #[⟨`autoImplicit, false⟩]
  needs := #[libraries]
  plugins := #[`@fictionet/lintPlugin]

/-! ## `crates/wire/` -/

@[default_target] lean_lib FictionetWire where
  srcDir := "crates/wire/verification/generated"

@[default_target] lean_lib wire where
  srcDir := "crates/wire/verification/proofs"
  roots := #[`WireProofs]
  globs := #[.submodules `WireProofs]
  plugins := #[`@fictionet/lintPlugin]

@[default_target] lean_lib wireSpec where
  srcDir := "crates/wire/verification/spec"
  roots := #[`NetworkSpec, `NetworkRuns, `NetworkProgress, `NetworkRefinement, `NetworkMemory,
    `NetworkWork, `NetworkDelivery, `NetworkPath, `NetworkLoss]
  plugins := #[`@fictionet/lintPlugin]

lean_exe charsetsgen where
  srcDir := "rfc/charsets"
  root := `Gen

/-! ## The lemma index -/

/-- The lemma index's reader (`tools/lean/lemmas/LemmaExtract.lean`). -/
lean_exe «lemma-extract» where
  srcDir := "tools/lean/lemmas"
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

/-- One module to read: `<module> <source> <out> <tree|library> <key>`,
tab-separated, as `lemma-extract` reads it. -/
def listLine (mod : Module) (out : FilePath) (inTree : Bool) (key : String) : String :=
  s!"{mod.name}\t{mod.leanFile}\t{out}\t{if inTree then "tree" else "library"}\t{key}\n"

/-- Reads the modules of one library once they are built: those whose key
changed, in one `lemma-extract` run. -/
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

/-- The lemma index `cargo xtask lemmas` searches: `lake build lemmas` writes
the declarations of every module the default libraries build, with every
module they import (not those of the packages Lake cloned), one file per
module: `.lake/build/lemmas/<Module path>.jsonl` for a module of the tree,
`.lake/build/lemmas-library/<Module path>.jsonl` for one of the Aeneas
library. Beside it, `<file>.key` records what the file was made from (the
hashes of the module's `.olean`, of its source and of `lemma-extract`); a
module whose key is unchanged is not read again. The modules of one library
are read together, by one `lemma-extract` process, as soon as they are built. -/
target lemmas : Unit := do
  let exe ← «lemma-extract».fetch
  let root ← getRootPackage
  let top ← treeOf (← IO.FS.realPath root.dir)
  let mut seen : Lean.NameSet := {}
  let mut mods : Array Module := #[]
  for lib in root.leanLibs do
    unless root.defaultTargets.contains lib.name do continue
    for mod in ← (← lib.modules.fetch).await do
      for m in (← (← mod.transImports.fetch).await).push mod do
        if indexed m && !seen.contains m.name then
          seen := seen.insert m.name
          mods := mods.push m
  let mut groups : Std.HashMap String (Array (Module × FilePath) × Bool) := {}
  for mod in mods do
    let dir ← IO.FS.realPath mod.pkg.dir
    let inTree := top.any fun top => inside top dir
    let out := if inTree then mod.filePath (root.buildDir / "lemmas") "jsonl"
      else mod.filePath (root.buildDir / "lemmas-library") "jsonl"
    let group := s!"{mod.pkg.baseName}-{mod.lib.name}"
    let (outs, _) := groups.getD group (#[], inTree)
    groups := groups.insert group (outs.push (mod, out), inTree)
  let mut jobs : Array (Job Unit) := #[]
  for (name, outs, inTree) in groups.toArray do
    let list := root.buildDir / "lemmas-work" / s!"{name}.list"
    jobs := jobs.push (← withRegisterJob s!"{name}:lemmas" (readGroup exe outs inTree list))
  return Job.mixArray jobs "lemmas"

@[default_target] lean_lib FictionetLayerLinkCounted where
  srcDir := "crates/layers/link/verification/counted"

@[default_target] lean_lib FictionetProtoLinkCounted where
  srcDir := "crates/protocols/link/verification/counted"

@[default_target] lean_lib FictionetStackCounted where
  srcDir := "crates/stack/verification/counted"

@[default_target] lean_lib layerLinkWork where
  srcDir := "crates/layers/link/verification/work"
  roots := #[`LinkWork]
  globs := #[.andSubmodules `LinkWork]
  plugins := #[`@fictionet/lintPlugin]
