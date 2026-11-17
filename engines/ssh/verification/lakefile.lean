import Lake
open Lake DSL

require aeneas from "/home/souvik/tools/aeneas-xcrate/backends/lean"
require protoSshSpec from "../../../protocols/ssh/verification/spec"

package sshProofs where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib SshEngineSpec

@[default_target] lean_lib SshCapacity

@[default_target] lean_lib SshSatisfiable
