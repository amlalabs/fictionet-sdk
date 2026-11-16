import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoUdp from "../../../protocols/udp/verification"

package udpProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

-- The spec is the spec side's file; it uses `if_pos` and `if_neg`, which
-- this Lean marks deprecated, and the bar builds with warnings as errors.
@[default_target] lean_lib Spec where
  leanOptions := #[⟨`linter.deprecated, false⟩]

@[default_target] lean_lib FictionetEngineUdp

@[default_target] lean_lib Refines
