import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require wirePrelude from "../../codec/verification/prelude"
require protoTcpSpec from "../tcp"

package protoMptcpSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- The RFC texts the rules are read against, as comments.

-- Properties of the rules by themselves: agreement with TCP, a host that
-- meets them, and progress.

@[default_target] lean_lib MptcpSpec where
  globs := #[.andSubmodules `Mptcp.Spec]

@[default_target] lean_lib MptcpFacts where
  globs := #[.andSubmodules `Mptcp.Facts]

@[default_target] lean_lib MptcpWitnesses where
  globs := #[.andSubmodules `Mptcp.Witnesses]
