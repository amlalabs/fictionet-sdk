import ModbusAdu
import ModbusException
import ModbusFrame
import ModbusRead
import ModbusReadEmit
import ModbusReadResponse
import ModbusSingleWrite
import ModbusEmptyRequest
import ModbusFifoRequest
import ModbusMeiRequest
import ModbusDiagnosticRequest
import ModbusMaskWrite
import ModbusMaskEmit
import ModbusMultipleWrite
import ModbusReadWrite
import ModbusFileRequest

/-! # The Modbus codec against the RFC spec

The top theorems of `protocols/modbus/src/modbus.rs`, one per public
reader and encoder, each stated in the terms of the Modbus spec
(`rfc/modbus`, `ModbusProtoSpec`) and the translation alone. A reader's
result is written out as the spec value it stands for, field by field, and
compared with the spec's decoder on the same bytes, for every input. An
encoder's emitter is shown to write the spec's encoding in one call to
`emit` with room for it. `Acceptance.lean` checks them. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus

namespace ModbusRfc

/-- An emitter that writes `W` writes all of it in one call with room for
it, and says it is done. -/
theorem one_room {S : Type} {I : emit.Emit S} {e : S} {W : Wire.Bytes}
    (h : CodecMeaning.Writes I e W) :
    ∀ room : Slice U8, W.length ≤ room.length → ∃ (n : Usize) (e' : S) (room' : Slice U8),
      I.emit e room = ok ((n, true), e', room') ∧ room'.val = W ++ room.val.drop W.length := by
  intro room hroom
  obtain ⟨n, done, e', room', h1, h2, h3, h4, -⟩ := h 1 room
  have hn : n.val = W.length := by
    have : room.val.length = room.length := rfl
    omega
  have hd : done = true := h4.mpr hn
  subst hd
  refine ⟨n, e', room', h1, ?_⟩
  rw [h3, hn, List.take_length]

/-! ## The MBAP frame and the ADU ([TCP] 3.1.2-3.1.3) -/

/-- The frame reader agrees with `decodeFrame` on every byte string,
partial and malformed ones included. -/
theorem frame_rfc (sl : Slice U8) :
    ∃ r, modbus.frame sl = ok r ∧
      (match r with
        | .NeedMore => .needMore
        | .LengthTooSmall n => .error (.lengthTooSmall n.val)
        | .LengthTooLarge n => .error (.lengthTooLarge n.val)
        | .Adu h p e => .adu ⟨(core.num.U16.from_be_bytes h.transaction).val,
            (core.num.U16.from_be_bytes h.protocol).val, h.unit,
            (sl.val.drop p.start.val).take (p.end.val - p.start.val)⟩ (sl.val.drop e.val)
        : Modbus.Frame) = Modbus.decodeFrame sl.val :=
  ModbusFrame.frame_spec sl

/-- The ADU encoder refuses exactly the ADUs that are not well formed, and
otherwise writes `encodeAdu`. -/
theorem encode_adu_rfc (t p : U16) (u : U8) (sl : Slice U8) :
    ∃ out, modbus.encode_adu t p u sl = ok out ∧ match out with
      | none => ¬ (⟨t.val, p.val, u, sl.val⟩ : Modbus.Adu).WellFormed
      | some e => (⟨t.val, p.val, u, sl.val⟩ : Modbus.Adu).WellFormed ∧
          ∀ room : Slice U8, (Modbus.encodeAdu ⟨t.val, p.val, u, sl.val⟩).length ≤ room.length →
            ∃ (n : Usize) (e' : parse.Seq (emit.PutArray 7#usize) emit.PutBytes) (room' : Slice U8),
              (parse.Seq.Insts.Fictionet_codecEmitEmit (emit.PutArray.Insts.Fictionet_codecEmitEmit 7#usize)
                emit.PutBytes.Insts.Fictionet_codecEmitEmit).emit e room = ok ((n, true), e', room') ∧
              room'.val = Modbus.encodeAdu ⟨t.val, p.val, u, sl.val⟩ ++
                room.val.drop (Modbus.encodeAdu ⟨t.val, p.val, u, sl.val⟩).length := by
  obtain ⟨out, ho, h⟩ := ModbusAdu.encode_adu_refines t p u sl
  refine ⟨out, ho, ?_⟩
  cases out with
  | none => exact h
  | some e => exact ⟨h.1, one_room h.2⟩

/-- The exception encoder refuses exactly the bytes that are no exception
function code, and otherwise writes the exception PDU of [APP] 4.1. -/
theorem encode_exception_rfc (fc code : U8) :
    ∃ out, modbus.encode_exception fc code = ok out ∧ match out with
      | none => fc.val < 128
      | some e => 128 ≤ fc.val ∧
          ∀ room : Slice U8, 2 ≤ room.length →
            ∃ (n : Usize) (e' : emit.PutArray 2#usize) (room' : Slice U8),
              (emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize).emit e room =
                ok ((n, true), e', room') ∧
              room'.val = [Modbus.exceptionFcByte fc, code] ++ room.val.drop 2 := by
  obtain ⟨out, ho, h⟩ := ModbusException.encode_exception_refines fc code
  refine ⟨out, ho, ?_⟩
  cases out with
  | none => exact h
  | some e => exact ⟨h.1, one_room h.2⟩

/-- For every request function byte, the exception encoder given its
exception function code writes the exception PDU of [APP] 4.1. -/
theorem encode_exception_complete_rfc (fcb code : U8) :
    ∃ e, modbus.encode_exception (Modbus.exceptionFcByte fcb) code = ok (some e) ∧
      ∀ room : Slice U8, 2 ≤ room.length →
        ∃ (n : Usize) (e' : emit.PutArray 2#usize) (room' : Slice U8),
          (emit.PutArray.Insts.Fictionet_codecEmitEmit 2#usize).emit e room =
            ok ((n, true), e', room') ∧
          room'.val = [Modbus.exceptionFcByte fcb, code] ++ room.val.drop 2 := by
  obtain ⟨e, he, hw⟩ := ModbusException.encodeExceptionComplete fcb code
  exact ⟨e, he, one_room hw⟩

/-! ## Request readers ([APP] 4.1, 6) -/

/-- Read Coils, Discrete Inputs, Holding and Input Registers (1-4). -/
theorem read_request_rfc (function : modbus.ReadFunction) (sl : Slice U8) :
    ∃ r, modbus.read_request function sl = ok r ∧
      (match r with
        | .Ok r => .ok (match function with
            | .Coils => .readCoils (core.num.U16.from_be_bytes r.start).val
                (core.num.U16.from_be_bytes r.quantity).val
            | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes r.start).val
                (core.num.U16.from_be_bytes r.quantity).val
            | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes r.start).val
                (core.num.U16.from_be_bytes r.quantity).val
            | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes r.start).val
                (core.num.U16.from_be_bytes r.quantity).val)
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .QuantityOutOfRange => .error .quantityOutOfRange
        | .Err .AddressOutOfRange => .error .addressOutOfRange
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte (match function with
        | .Coils => 1 | .DiscreteInputs => 2 | .HoldingRegisters => 3 | .InputRegisters => 4)
        :: sl.val) := by
  obtain ⟨r, hr, hv⟩ := ModbusRead.read_request_spec function sl
  refine ⟨r, hr, ?_⟩
  cases function <;> exact hv

/-- Write Single Coil and Write Single Register (5, 6). -/
theorem read_single_write_rfc (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_single_write function sl = ok r ∧
      (match r with
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .IllegalCoilValue => .error .illegalCoilValue
        | .Ok (.Coil address on) => .ok (.writeSingleCoil address.val on)
        | .Ok (.Register address value) => .ok (.writeSingleRegister address.val value.val)
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte (match function with | .Coil => 5 | .Register => 6) ::
        sl.val) := by
  obtain ⟨r, hr, hv⟩ := ModbusSingleWrite.read_single_write_spec function sl
  refine ⟨r, hr, ?_⟩
  cases function <;> exact hv

/-- The requests with no data: Read Exception Status, Get Comm Event
Counter, Get Comm Event Log, Report Server ID (7, 11, 12, 17). -/
theorem read_empty_request_rfc (request : modbus.EmptyRequest) (data : Slice U8) :
    ∃ r, modbus.read_empty_request request data = ok r ∧
      (match r with
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Ok .ReadExceptionStatus => .ok .readExceptionStatus
        | .Ok .GetCommEventCounter => .ok .getCommEventCounter
        | .Ok .GetCommEventLog => .ok .getCommEventLog
        | .Ok .ReportServerId => .ok .reportServerId
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte (match request with
        | .ReadExceptionStatus => 7 | .GetCommEventCounter => 11 | .GetCommEventLog => 12
        | .ReportServerId => 17) :: data.val) := by
  obtain ⟨r, hr, hv⟩ := ModbusEmptyRequest.read_empty_request_spec request data
  refine ⟨r, hr, ?_⟩
  cases request <;> exact hv

/-- Read FIFO Queue (24). -/
theorem read_fifo_request_rfc (data : Slice U8) :
    ∃ r, modbus.read_fifo_request data = ok r ∧
      (match r with
        | .Ok pointer => .ok (.readFifoQueue pointer.val)
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte 24 :: data.val) :=
  ModbusFifoRequest.read_fifo_request_spec data

/-- Encapsulated Interface Transport (43): CANopen General Reference and
Read Device Identification. -/
theorem read_mei_request_rfc (data : Slice U8) :
    ∃ r, modbus.read_mei_request data = ok r ∧
      (match r with
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .DevIdLengthMismatch => .error .devIdLengthMismatch
        | .Err .IllegalReadDevIdCode => .error .illegalReadDevIdCode
        | .Err .ReservedMeiType => .error .reservedMeiType
        | .Ok (.Canopen span) =>
            .ok (.canopenGeneralReference ((data.val.drop span.start.val).take
              (span.end.val - span.start.val)))
        | .Ok (.DeviceId code object_id) =>
            .ok (.readDeviceIdentification (match code with
              | .Basic => .basic | .Regular => .regular | .Extended => .extended
              | .Specific => .specific) object_id.val)
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte 43 :: data.val) :=
  ModbusMeiRequest.read_mei_request_spec data

/-- Diagnostics (8), every sub-function. -/
theorem read_diagnostic_request_rfc (data : Slice U8) :
    ∃ result, modbus.read_diagnostic_request data = ok result ∧
      (match result with
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .ReservedSubfunction => .error .reservedSubfunction
        | .Err (.IllegalDiagnosticData sub) => .error (.illegalDiagnosticData (match sub with
            | .ReturnQueryData => .returnQueryData
            | .RestartCommunications => .restartCommunications
            | .ReturnDiagnosticRegister => .returnDiagnosticRegister
            | .ChangeAsciiInputDelimiter => .changeAsciiInputDelimiter
            | .ForceListenOnly => .forceListenOnly
            | .ClearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
            | .Counter counter => .counter (match counter with
                | .BusMessage => .busMessage
                | .BusCommunicationError => .busCommunicationError
                | .BusExceptionError => .busExceptionError
                | .ServerMessage => .serverMessage
                | .ServerNoResponse => .serverNoResponse
                | .ServerNak => .serverNak
                | .ServerBusy => .serverBusy
                | .BusCharacterOverrun => .busCharacterOverrun)
            | .ClearOverrunCounterAndFlag => .clearOverrunCounterAndFlag))
        | .Ok (.ReturnQueryData span) =>
            .ok (.diagnostics (.returnQueryData ((data.val.drop span.start.val).take
              (span.end.val - span.start.val))))
        | .Ok (.RestartCommunications clearLog) =>
            .ok (.diagnostics (.restartCommunications clearLog))
        | .Ok .ReturnDiagnosticRegister => .ok (.diagnostics .returnDiagnosticRegister)
        | .Ok (.ChangeAsciiInputDelimiter character) =>
            .ok (.diagnostics (.changeAsciiInputDelimiter character))
        | .Ok .ForceListenOnly => .ok (.diagnostics .forceListenOnly)
        | .Ok .ClearCountersAndDiagnosticRegister =>
            .ok (.diagnostics .clearCountersAndDiagnosticRegister)
        | .Ok (.Counter counter) => .ok (.diagnostics (.counter (match counter with
            | .BusMessage => .busMessage
            | .BusCommunicationError => .busCommunicationError
            | .BusExceptionError => .busExceptionError
            | .ServerMessage => .serverMessage
            | .ServerNoResponse => .serverNoResponse
            | .ServerNak => .serverNak
            | .ServerBusy => .serverBusy
            | .BusCharacterOverrun => .busCharacterOverrun)))
        | .Ok .ClearOverrunCounterAndFlag =>
            .ok (.diagnostics .clearOverrunCounterAndFlag)
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte 8 :: data.val) := by
  obtain ⟨r, hr, hv⟩ := ModbusDiagnosticRequest.read_diagnostic_request_spec data
  refine ⟨r, hr, ?_⟩
  rw [← hv]
  rcases r with (_ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ | _⟩) |
    (_ | _ | _ | _ | ⟨_ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ | _ | _) <;> rfl

/-- Mask Write Register (22). -/
theorem read_mask_write_rfc (sl : Slice U8) :
    ∃ r, modbus.read_mask_write sl = ok r ∧
      (match r with
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Ok v => .ok (.maskWriteRegister (core.num.U16.from_be_bytes v.address).val
            (core.num.U16.from_be_bytes v.and_mask).val (core.num.U16.from_be_bytes v.or_mask).val)
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte 22 :: sl.val) :=
  ModbusMaskWrite.read_mask_write_spec sl

/-- Write Multiple Coils and Write Multiple Registers (15, 16). -/
theorem read_multiple_write_rfc (function : modbus.MultipleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_multiple_write function sl = ok r ∧
      (match r with
        | .Ok w => .ok (match function with
            | .Coils => .writeMultipleCoils w.start.val ((Modbus.unpackBits
                ((sl.val.drop w.values.start.val).take (w.values.end.val - w.values.start.val))).take
                w.quantity.val)
            | .Registers => .writeMultipleRegisters w.start.val (Wire.words16
                ((sl.val.drop w.values.start.val).take (w.values.end.val - w.values.start.val))))
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .QuantityOutOfRange => .error .quantityOutOfRange
        | .Err .ByteCountMismatch => .error .byteCountMismatch
        | .Err .AddressOutOfRange => .error .addressOutOfRange
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte (match function with | .Coils => 15 | .Registers => 16) ::
        sl.val) := by
  obtain ⟨r, hr, hv⟩ := ModbusMultipleWrite.read_multiple_write_spec function sl
  refine ⟨r, hr, ?_⟩
  cases function <;> rcases r with _ | (_ | _ | _ | _ | _) <;> exact hv

/-- Read/Write Multiple Registers (23). -/
theorem read_read_write_rfc (sl : Slice U8) :
    ∃ r, modbus.read_read_write sl = ok r ∧
      (match r with
        | .Ok w => .ok (.readWriteMultipleRegisters (core.num.U16.from_be_bytes w.read.start).val
            (core.num.U16.from_be_bytes w.read.quantity).val
            (core.num.U16.from_be_bytes w.write.start).val
            (Wire.words16 ((sl.val.drop w.values.start.val).take
              (w.values.end.val - w.values.start.val))))
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .QuantityOutOfRange => .error .quantityOutOfRange
        | .Err .ByteCountMismatch => .error .byteCountMismatch
        | .Err .AddressOutOfRange => .error .addressOutOfRange
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte 23 :: sl.val) :=
  ModbusReadWrite.read_read_write_spec sl

/-- Read File Record (20). -/
theorem read_file_request_rfc (sl : Slice U8) :
    ∃ out, modbus.read_file_request sl = ok out ∧
      (match out with
        | .Ok span => .ok (.readFileRecord ((Modbus.parseReadSubs
            ((sl.val.drop span.start.val).take (span.end.val - span.start.val))).getD []))
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .ByteCountOutOfRange => .error .byteCountOutOfRange
        | .Err .ResponseTooLong => .error .responseTooLong
        | .Err .AddressOutOfRange => .error .addressOutOfRange
        : Except Modbus.RequestError Modbus.Request) =
      Modbus.decodeRequest (Wire.byte 20 :: sl.val) :=
  ModbusFileRequest.read_file_request_spec sl

/-! ## Request encoders -/

/-- The read request encoder (1-4) refuses exactly the requests that have
no encoding, and otherwise writes `encodeRequest`, which decodes to the
request. -/
theorem encode_read_rfc (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ out, modbus.encode_read f range = ok out ∧ match out with
      | none => ¬ ∃ bytes, Modbus.EncodesRequest (match f with
          | .Coils => .readCoils (core.num.U16.from_be_bytes range.start).val
              (core.num.U16.from_be_bytes range.quantity).val
          | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes range.start).val
              (core.num.U16.from_be_bytes range.quantity).val
          | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes range.start).val
              (core.num.U16.from_be_bytes range.quantity).val
          | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes range.start).val
              (core.num.U16.from_be_bytes range.quantity).val) bytes
      | some e =>
          Modbus.EncodesRequest (match f with
            | .Coils => .readCoils (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val
            | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val
            | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val
            | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val)
            (Modbus.encodeRequest (match f with
            | .Coils => .readCoils (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val
            | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val
            | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val
            | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes range.start).val
                (core.num.U16.from_be_bytes range.quantity).val)) ∧
          ∀ room : Slice U8, 5 ≤ room.length →
            ∃ (n : Usize) (e' : emit.PutArray 5#usize) (room' : Slice U8),
              (emit.PutArray.Insts.Fictionet_codecEmitEmit 5#usize).emit e room =
                ok ((n, true), e', room') ∧
              room'.val = Modbus.encodeRequest (match f with
                | .Coils => .readCoils (core.num.U16.from_be_bytes range.start).val
                    (core.num.U16.from_be_bytes range.quantity).val
                | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes range.start).val
                    (core.num.U16.from_be_bytes range.quantity).val
                | .HoldingRegisters => .readHoldingRegisters
                    (core.num.U16.from_be_bytes range.start).val
                    (core.num.U16.from_be_bytes range.quantity).val
                | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes range.start).val
                    (core.num.U16.from_be_bytes range.quantity).val) ++ room.val.drop 5 := by
  cases f <;>
  · obtain ⟨out, ho, h⟩ := ModbusReadEmit.encode_read_refines _ range
    refine ⟨out, ho, ?_⟩
    cases out with
    | none => exact h
    | some e =>
      refine ⟨h.2, fun room hroom => ?_⟩
      obtain ⟨n, e', room', h1, h2⟩ := one_room h.1 room hroom
      exact ⟨n, e', room', h1, h2⟩

/-- The Mask Write Register encoder (22) writes `encodeRequest` of the
request it holds. -/
theorem encode_mask_write_rfc (v : modbus.MaskWrite) :
    ∃ e, modbus.encode_mask_write v = ok (some e) ∧
      ∀ room : Slice U8, 7 ≤ room.length →
        ∃ (n : Usize) (e' : emit.PutArray 7#usize) (room' : Slice U8),
          (emit.PutArray.Insts.Fictionet_codecEmitEmit 7#usize).emit e room =
            ok ((n, true), e', room') ∧
          room'.val = Modbus.encodeRequest (.maskWriteRegister
            (core.num.U16.from_be_bytes v.address).val (core.num.U16.from_be_bytes v.and_mask).val
            (core.num.U16.from_be_bytes v.or_mask).val) ++ room.val.drop 7 := by
  obtain ⟨e, he, hw⟩ := ModbusMaskEmit.encode_mask_write_spec v
  refine ⟨e, he, fun room hroom => ?_⟩
  have hlen : (Modbus.encodeRequest (ModbusMaskEmit.request v)).length = 7 := rfl
  have := one_room hw room (by rw [hlen]; exact hroom)
  rwa [hlen] at this

/-! ## Response reader ([APP] 4.1, 6.1-6.4; [TCP] 4.4.1.3) -/

/-- The response reader for a read request agrees with `decodeResponse` on
every PDU. -/
theorem read_response_rfc (f : modbus.ReadFunction) (range : modbus.ReadRange)
    (bytes : Slice U8) :
    ∃ r, modbus.read_response f range bytes = ok r ∧
      (match r with
        | .Ok (.Exception fc code) => .ok (.exception fc.val code)
        | .Ok (.Normal span) => .ok (.normal (match f with
            | .Coils => .readCoils ((Modbus.unpackBits ((bytes.val.drop span.start.val).take
                (span.end.val - span.start.val))).take (core.num.U16.from_be_bytes range.quantity).val)
            | .DiscreteInputs => .readDiscreteInputs ((Modbus.unpackBits
                ((bytes.val.drop span.start.val).take (span.end.val - span.start.val))).take
                (core.num.U16.from_be_bytes range.quantity).val)
            | .HoldingRegisters => .readHoldingRegisters (Wire.words16
                ((bytes.val.drop span.start.val).take (span.end.val - span.start.val)))
            | .InputRegisters => .readInputRegisters (Wire.words16
                ((bytes.val.drop span.start.val).take (span.end.val - span.start.val)))))
        | .Err .InvalidRequest => .error .invalidRequest
        | .Err .PduTooLong => .error .pduTooLong
        | .Err .UnexpectedFunctionCode => .error .unexpectedFunctionCode
        | .Err .LengthMismatch => .error .lengthMismatch
        | .Err .ByteCountMismatch => .error .byteCountMismatch
        | .Err .PaddingNotZero => .error .paddingNotZero
        | .Err .BadExceptionCode => .error .badExceptionCode
        : Except Modbus.ResponseError Modbus.Response) =
      Modbus.decodeResponse (match f with
        | .Coils => .readCoils (core.num.U16.from_be_bytes range.start).val
            (core.num.U16.from_be_bytes range.quantity).val
        | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes range.start).val
            (core.num.U16.from_be_bytes range.quantity).val
        | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes range.start).val
            (core.num.U16.from_be_bytes range.quantity).val
        | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes range.start).val
            (core.num.U16.from_be_bytes range.quantity).val) bytes.val := by
  obtain ⟨r, hr, hv⟩ := ModbusReadResponse.read_response_spec f range bytes
  refine ⟨r, hr, ?_⟩
  have hreq : ModbusReadEmit.request f range = (match f with
      | .Coils => .readCoils (core.num.U16.from_be_bytes range.start).val
          (core.num.U16.from_be_bytes range.quantity).val
      | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes range.start).val
          (core.num.U16.from_be_bytes range.quantity).val
      | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes range.start).val
          (core.num.U16.from_be_bytes range.quantity).val
      | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes range.start).val
          (core.num.U16.from_be_bytes range.quantity).val : Modbus.Request) := by
    cases f <;> rfl
  clear hreq
  cases f <;> rcases r with (⟨_, _⟩ | _) | (_ | _ | _ | _ | _ | _ | _) <;> exact hv

#print axioms frame_rfc
#print axioms encode_adu_rfc
#print axioms encode_exception_rfc
#print axioms encode_exception_complete_rfc
#print axioms read_request_rfc
#print axioms read_single_write_rfc
#print axioms read_empty_request_rfc
#print axioms read_fifo_request_rfc
#print axioms read_mei_request_rfc
#print axioms read_diagnostic_request_rfc
#print axioms read_mask_write_rfc
#print axioms read_multiple_write_rfc
#print axioms read_read_write_rfc
#print axioms read_file_request_rfc
#print axioms encode_read_rfc
#print axioms encode_mask_write_rfc
#print axioms read_response_rfc

end ModbusRfc
