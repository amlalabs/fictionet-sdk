import Lake
open Lake DSL

require rfcPrelude from "../prelude"

package rfcModbus
-- Properties of the rules by themselves: a server that meets them.

@[default_target] lean_lib ModbusSpec where
  globs := #[.andSubmodules `Modbus.Spec]

@[default_target] lean_lib ModbusFacts where
  globs := #[.andSubmodules `Modbus.Facts]

@[default_target] lean_lib ModbusWitnesses where
  globs := #[.andSubmodules `Modbus.Witnesses]
