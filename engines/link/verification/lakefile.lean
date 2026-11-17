import Lake
open Lake DSL

require linkSpec from "../../../protocols/link/verification/spec"

package linkEngineSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib LinkEngineSpec

@[default_target] lean_lib Capacity

@[default_target] lean_lib LinkSatisfiable
