import Lake
open Lake DSL

require wirePrelude from "../../codec/verification/prelude"

package protoModbusSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"

@[default_target] lean_lib ModbusProtoSpec where
  roots := #[`ModbusProtoSpec, `ModbusApplication, `ModbusRaises, `ModbusWork, `ModbusRoundTrip,
    `ModbusReplyRoundTrip]

-- Properties of the rules by themselves: a server that meets them.
@[default_target] lean_lib ModbusProperties where
  roots := #[`ModbusServerWitness, `ModbusClientWitness, `ModbusAduWitness, `ModbusConnectionWitness, `ModbusDevIdStream]
