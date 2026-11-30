import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package protoModbusSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

-- Properties of the rules by themselves: a server that meets them.

@[default_target] lean_lib ModbusSpec where
  globs := #[.andSubmodules `Modbus.Spec]

@[default_target] lean_lib ModbusFacts where
  globs := #[.andSubmodules `Modbus.Facts]

@[default_target] lean_lib ModbusWitnesses where
  globs := #[.andSubmodules `Modbus.Witnesses]
