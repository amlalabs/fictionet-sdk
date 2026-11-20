import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require coreProofs from "../../../core/verification"
require admissionSpec from "../../../core/verification/admission-spec"
require protoModbus from "../../../protocols/modbus/verification"
require protoModbusSpec from "../../../protocols/modbus/verification/spec"
require tcpSpec from "../../tcp/verification"

package modbusEngineSpec where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib ModbusEngineSpec where
  roots := #[`ModbusEngineSpec, `ModbusEngineSpec.Reach, `ModbusEngineSpec.Capacity,
    `ModbusEngineSpec.Bounds, `ModbusEngineSpec.Deadlock, `ModbusEngineSpec.Agreement,
    `ModbusEngineSpec.PeerMemory,
    `ModbusEngineSpec.Adapters,
    `ModbusEngineSpec.Raises,
    `ModbusEngineSpec.Work,
    `ModbusEngineSpec.Satisfiable,
    `ModbusEngineSpec.Outbound]

@[default_target] lean_lib FictionetEngineModbus

@[default_target] lean_lib Initial

@[default_target] lean_lib Derived

@[default_target] lean_lib Opened

@[default_target] lean_lib OpenedRefines

@[default_target] lean_lib Closed

@[default_target] lean_lib FreshTid

@[default_target] lean_lib Matching

@[default_target] lean_lib ModbusOpenCapacity

@[default_target] lean_lib ModbusProgress

@[default_target] lean_lib ModbusDriver

-- The opened rule with its freshness premise as written before it used the
-- shared Admission.Unused, and its equivalence with it. Nothing imports it.
@[default_target] lean_lib ModbusIdsEquivalence
