import Lake
open Lake DSL

require pz from "../../../base/pz/verification"
require core from "../../../base/core/verification"
require codec from "../../../base/codec/verification"
require rfcModbus from "../../../rfc/modbus"

package protoModbus where
  leanOptions := #[⟨`warningAsError, true⟩]

-- The package's single-module libraries, as one library (one LEAN_SRC_PATH entry).
@[default_target] lean_lib protoModbusModules where
  roots := #[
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

-- The Aeneas translation, written by `cargo xtask aeneas` only.
@[default_target] lean_lib FictionetProtoModbus where
  srcDir := "generated"
