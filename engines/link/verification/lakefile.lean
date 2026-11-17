import Lake
open Lake DSL

require linkSpec from "../../../protocols/link/verification/spec"

package linkEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib LinkEngineSpec

@[default_target] lean_lib Capacity

@[default_target] lean_lib LinkSatisfiable
