import Lake
open Lake DSL

require modbusProtoSpec from "../../../protocols/modbus/verification/spec"

package modbusEngineSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib ModbusEngineSpec where
  roots := #[`ModbusEngineSpec, `ModbusEngineSpec.Capacity]
