import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require protoTcpSpec from "../tcp"

package protoMptcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib MptcpProtoSpec where
  roots := #[`MptcpProtoSpec, `MptcpProtoSpec.Encode]

@[default_target] lean_lib MptcpProtocolRules

-- The RFC texts the rules are read against, as comments.
@[default_target] lean_lib MptcpRfcText where
  roots := #[`Rfc8684, `Rfc6182]

-- Properties of the rules by themselves: agreement with TCP, a host that
-- meets them, and progress.
@[default_target] lean_lib MptcpProperties where
  roots := #[`MptcpReactions, `MptcpLiveness, `MptcpScenario]
