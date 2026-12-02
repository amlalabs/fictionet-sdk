import Lake
open Lake DSL

require pzProofs from "../../../pz/verification"
require coreProofs from "../../../core/verification"
require codecProofs from "../../../codec/verification"
require protoModbusSpec from "../../../rfc/modbus"

package protoModbus where
  leanOptions := #[⟨`warningAsError, false⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoModbusModules where
  roots := #[
    `FictionetProtoModbus,
    `FictionetProtoModbusPz,
    `ModbusRecordRead,
    `ModbusHeader,
    `ModbusFrame,
    `ModbusAdu,
    `ModbusException,
    `ModbusReadRange,
    `ModbusReadSpec,
    `ModbusRead,
    `ModbusReadEmit,
    `ModbusReadResponse,
    `ModbusSingleWrite,
    `ModbusEmptyRequest,
    `ModbusFifoRequest,
    `ModbusMeiRequest,
    `ModbusDiagnosticRequest,
    `ModbusMaskWrite,
    `ModbusMultipleSpec,
    `ModbusMultipleWrite,
    `ModbusReadWrite,
    `ModbusMaskSpec,
    `ModbusMaskEmit,
    `ModbusFileScan,
    `ModbusFileLayout,
    `ModbusFileRead,
    `ModbusFileSpec,
    `ModbusFileRequest,
    `ModbusRfc,
    `ModbusFileWrite,
    `ModbusRequest,
    `ModbusCoilsEmit,
    `ModbusRfcCheck]

