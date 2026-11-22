import Lake
open Lake DSL

require aeneas from (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean"))
require pzProofs from "../../../pz/verification"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoModbusSpec from "../../../rfc/modbus"

package protoModbus where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib FictionetProtoModbus

@[default_target] lean_lib FictionetProtoModbusPz

@[default_target] lean_lib ModbusRecordRead

@[default_target] lean_lib ModbusHeader

@[default_target] lean_lib ModbusFrame

@[default_target] lean_lib ModbusAdu

@[default_target] lean_lib ModbusException

@[default_target] lean_lib ModbusReadRange

@[default_target] lean_lib ModbusReadSpec

@[default_target] lean_lib ModbusRead

@[default_target] lean_lib ModbusReadEmit

@[default_target] lean_lib ModbusReadResponse

@[default_target] lean_lib ModbusSingleWrite

@[default_target] lean_lib ModbusEmptyRequest

@[default_target] lean_lib ModbusFifoRequest
@[default_target] lean_lib ModbusMeiRequest
@[default_target] lean_lib ModbusDiagnosticRequest

@[default_target] lean_lib ModbusMaskWrite

@[default_target] lean_lib ModbusMultipleSpec

@[default_target] lean_lib ModbusMultipleWrite

@[default_target] lean_lib ModbusReadWrite

@[default_target] lean_lib ModbusMaskSpec

@[default_target] lean_lib ModbusMaskEmit

@[default_target] lean_lib ModbusFileScan

@[default_target] lean_lib ModbusFileLayout

@[default_target] lean_lib ModbusFileRead

@[default_target] lean_lib ModbusFileSpec

@[default_target] lean_lib ModbusFileRequest

@[default_target] lean_lib ModbusRfc

@[default_target] lean_lib ModbusFileWrite

@[default_target] lean_lib ModbusRequest

@[default_target] lean_lib ModbusCoilsEmit

@[default_target] lean_lib ModbusRfcCheck
