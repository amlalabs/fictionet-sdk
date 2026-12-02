import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"
require protoTcpSpec from "../tcp"

package protoMptcpSpec
-- The RFC texts the rules are read against, as comments.

-- Properties of the rules by themselves: agreement with TCP, a host that
-- meets them, and progress.

@[default_target] lean_lib MptcpSpec where
  globs := #[.andSubmodules `Mptcp.Spec]

@[default_target] lean_lib MptcpFacts where
  globs := #[.andSubmodules `Mptcp.Facts]

@[default_target] lean_lib MptcpWitnesses where
  globs := #[.andSubmodules `Mptcp.Witnesses]
