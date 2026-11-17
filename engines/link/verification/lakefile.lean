import Lake
open Lake DSL

require linkSpec from "../../../protocols/link/verification/spec"

package linkEngineSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib LinkEngineSpec

@[default_target] lean_lib Capacity

@[default_target] lean_lib WorkCapacity

@[default_target] lean_lib TimerCapacity

@[default_target] lean_lib QueueCapacity

@[default_target] lean_lib WireCapacity

@[default_target] lean_lib ReceiveCapacity

@[default_target] lean_lib HistoryCapacity

@[default_target] lean_lib LinkSatisfiable
