import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require pzProofs from "../../../pz/verification"
require sharedRttSpec from "../../../core/verification/rtt-spec"

package protoQuic where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoQuic

@[default_target] lean_lib FictionetProtoQuicPz

-- RFC 9002 RTT estimation and probe timers (`src/rtt.rs`) against `RttSpec`.
@[default_target] lean_lib QuicRttFacts

@[default_target] lean_lib QuicRttProofs

@[default_target] lean_lib QuicRttTimers

@[default_target] lean_lib QuicRttAck

@[default_target] lean_lib QuicRttAdapter
