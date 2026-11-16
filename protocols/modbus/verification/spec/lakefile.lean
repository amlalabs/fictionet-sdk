import Lake
open Lake DSL

require wirePrelude from "../../../../codec/verification/prelude"

package modbusProtoSpec where
  packagesDir := "/home/souvik/tools/aeneas-xcrate/backends/lean/.lake/packages"

@[default_target] lean_lib ModbusProtoSpec
