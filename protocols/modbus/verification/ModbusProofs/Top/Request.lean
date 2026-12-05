import ModbusProofs.Top.Rfc
import ModbusProofs.Lemmas.FileWrite
import ModbusProofs.Effect.Request

/-! # A whole request PDU

`read_pdu` checks the function code ([APP] 4.1) and hands the data after it
to the reader of that code; a code with no public function is user-defined,
reserved or unassigned ([APP] 5, Annex A). Its result, read as the spec's
request, is `Modbus.decodeRequest` of the PDU, for every input slice. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusRequest

/-- What a result of `read_pdu` means, the spans read in `data`, the octets
after the function code. -/
def view (data : Bytes) : core.result.Result modbus.Request modbus.RequestError →
    Except Modbus.RequestError Modbus.Request
  | .Ok (.Read f r) => .ok (match f with
      | .Coils => .readCoils (core.num.U16.from_be_bytes r.start).val
          (core.num.U16.from_be_bytes r.quantity).val
      | .DiscreteInputs => .readDiscreteInputs (core.num.U16.from_be_bytes r.start).val
          (core.num.U16.from_be_bytes r.quantity).val
      | .HoldingRegisters => .readHoldingRegisters (core.num.U16.from_be_bytes r.start).val
          (core.num.U16.from_be_bytes r.quantity).val
      | .InputRegisters => .readInputRegisters (core.num.U16.from_be_bytes r.start).val
          (core.num.U16.from_be_bytes r.quantity).val)
  | .Ok (.SingleWrite (.Coil address on)) => .ok (.writeSingleCoil address.val on)
  | .Ok (.SingleWrite (.Register address value)) =>
      .ok (.writeSingleRegister address.val value.val)
  | .Ok (.Empty .ReadExceptionStatus) => .ok .readExceptionStatus
  | .Ok (.Empty .GetCommEventCounter) => .ok .getCommEventCounter
  | .Ok (.Empty .GetCommEventLog) => .ok .getCommEventLog
  | .Ok (.Empty .ReportServerId) => .ok .reportServerId
  | .Ok (.Diagnostic d) => .ok (.diagnostics (match d with
      | .ReturnQueryData span => .returnQueryData ((data.drop span.start.val).take
          (span.end.val - span.start.val))
      | .RestartCommunications clearLog => .restartCommunications clearLog
      | .ReturnDiagnosticRegister => .returnDiagnosticRegister
      | .ChangeAsciiInputDelimiter character => .changeAsciiInputDelimiter character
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
  | .Ok (.MultipleWrite f w) => .ok (match f with
      | .Coils => .writeMultipleCoils w.start.val ((Modbus.unpackBits
          ((data.drop w.values.start.val).take (w.values.end.val - w.values.start.val))).take
          w.quantity.val)
      | .Registers => .writeMultipleRegisters w.start.val (Wire.words16
          ((data.drop w.values.start.val).take (w.values.end.val - w.values.start.val))))
  | .Ok (.FileRead span) => .ok (.readFileRecord ((Modbus.parseReadSubs
      ((data.drop span.start.val).take (span.end.val - span.start.val))).getD []))
  | .Ok (.FileWrite span) => .ok (.writeFileRecord ((Modbus.parseWriteSubs
      (span.end.val - span.start.val)
      ((data.drop span.start.val).take (span.end.val - span.start.val))).getD []))
  | .Ok (.MaskWrite v) => .ok (.maskWriteRegister (core.num.U16.from_be_bytes v.address).val
      (core.num.U16.from_be_bytes v.and_mask).val (core.num.U16.from_be_bytes v.or_mask).val)
  | .Ok (.ReadWrite w) => .ok (.readWriteMultipleRegisters
      (core.num.U16.from_be_bytes w.read.start).val
      (core.num.U16.from_be_bytes w.read.quantity).val
      (core.num.U16.from_be_bytes w.write.start).val
      (Wire.words16 ((data.drop w.values.start.val).take
        (w.values.end.val - w.values.start.val))))
  | .Ok (.Fifo pointer) => .ok (.readFifoQueue pointer.val)
  | .Ok (.Mei (.Canopen span)) => .ok (.canopenGeneralReference ((data.drop span.start.val).take
      (span.end.val - span.start.val)))
  | .Ok (.Mei (.DeviceId code object_id)) => .ok (.readDeviceIdentification (match code with
      | .Basic => .basic | .Regular => .regular | .Extended => .extended
      | .Specific => .specific) object_id.val)
  | .Ok (.UserDefined fc span) => .ok (.other fc.val ((data.drop span.start.val).take
      (span.end.val - span.start.val)))
  | .Err e => .error (match e with
      | .Empty => .empty
      | .PduTooLong => .pduTooLong
      | .InvalidFunctionCode fc => .invalidFunctionCode fc.val
      | .UnassignedFunctionCode => .unassignedFunctionCode
      | .ReservedFunctionCode => .reservedFunctionCode
      | .LengthMismatch => .lengthMismatch
      | .QuantityOutOfRange => .quantityOutOfRange
      | .AddressOutOfRange => .addressOutOfRange
      | .ByteCountMismatch => .byteCountMismatch
      | .ByteCountOutOfRange => .byteCountOutOfRange
      | .ResponseTooLong => .responseTooLong
      | .IllegalCoilValue => .illegalCoilValue
      | .ReservedSubfunction => .reservedSubfunction
      | .IllegalDiagnosticData sub => .illegalDiagnosticData (match sub with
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
          | .ClearOverrunCounterAndFlag => .clearOverrunCounterAndFlag)
      | .ReservedMeiType => .reservedMeiType
      | .DevIdLengthMismatch => .devIdLengthMismatch
      | .IllegalReadDevIdCode => .illegalReadDevIdCode)

/-! ## The function code ([APP] 4.1, 5, Annex A) -/

/-- The public function codes of [APP] 5 that this codec reads. -/
theorem assigned_iff (k : Nat) : k ∈ Modbus.assignedPublicCodes ↔
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 11 ∨ k = 12 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 43 := by
  simp [Modbus.assignedPublicCodes]

/-- A request function code with no public function goes to `request_other`. -/
theorem read_function_other (fc : U8) (data : Slice U8) (h2 : fc.val < 128)
    (hn : fc.val ∉ Modbus.assignedPublicCodes) :
    modbus.read_function fc data = modbus.request_other fc data := by
  have hfc : fc = Wire.byte fc.val := (byte_val_self fc).symm
  generalize fc.val = k at hfc hn h2
  subst hfc
  interval_cases k <;> first | rfl | (exfalso; simp [Modbus.assignedPublicCodes] at hn)

theorem request_function_spec (fc : U8) :
    modbus.request_function fc = ok (decide (fc.val ≠ 0 ∧ fc.val < 128)) :=
  ModbusEffect.request_function_effect fc

theorem user_defined_spec (fc : U8) :
    modbus.user_defined_function fc =
      ok (decide ((65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110))) :=
  ModbusEffect.user_defined_function_effect fc

theorem reserved_codes_iff (k : Nat) :
    k ∈ Modbus.reservedCodes ↔
      k = 9 ∨ k = 10 ∨ k = 13 ∨ k = 14 ∨ k = 41 ∨ k = 42 ∨
      k = 90 ∨ k = 91 ∨ k = 125 ∨ k = 126 ∨ k = 127 := by
  simp [Modbus.reservedCodes]

theorem reserved_spec (fc : U8) :
    modbus.reserved_function fc = ok (decide (fc.val ∈ Modbus.reservedCodes)) := by
  rw [ModbusEffect.reserved_function_effect]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [reserved_codes_iff]

/-- The spec on a request function code with no public function: [APP] 5's
categories. -/
theorem decode_other (fcb : Wire.Byte) (data : Bytes) (h1 : fcb.val ≠ 0) (h2 : fcb.val < 128)
    (hn : fcb.val ∉ Modbus.assignedPublicCodes) (hl : data.length ≤ 252) :
    Modbus.decodeRequest (fcb :: data) =
      if (65 ≤ fcb.val ∧ fcb.val ≤ 72) ∨ (100 ≤ fcb.val ∧ fcb.val ≤ 110) then
        Except.ok (Modbus.Request.other fcb.val data)
      else if fcb.val ∈ Modbus.reservedCodes then
        Except.error Modbus.RequestError.reservedFunctionCode
      else Except.error Modbus.RequestError.unassignedFunctionCode := by
  have hfields : Modbus.decodeRequestFields (fcb :: data) =
      (if Modbus.category fcb.val = .publicUnassigned then Except.error .unassignedFunctionCode
       else if Modbus.category fcb.val = .reserved then Except.error .reservedFunctionCode
       else Except.ok (Modbus.Request.other fcb.val data)) := by
    unfold Modbus.decodeRequestFields
    simp only [List.length_cons, Modbus.maxPduLength, show ¬ data.length + 1 > 253 by omega,
      ↓reduceIte, h1, show ¬ 0x80 ≤ fcb.val by omega, or_self]
    split <;> first
      | rfl
      | (exfalso; simp_all [Modbus.assignedPublicCodes])
  have hcat : Modbus.category fcb.val =
      (if (65 ≤ fcb.val ∧ fcb.val ≤ 72) ∨ (100 ≤ fcb.val ∧ fcb.val ≤ 110) then
        Modbus.FunctionCodeCategory.userDefined
       else if fcb.val ∈ Modbus.reservedCodes then Modbus.FunctionCodeCategory.reserved
       else Modbus.FunctionCodeCategory.publicUnassigned) := by
    simp only [Modbus.category, hn, ↓reduceIte]
  unfold Modbus.decodeRequest
  rw [hfields, hcat]
  by_cases hu : (65 ≤ fcb.val ∧ fcb.val ≤ 72) ∨ (100 ≤ fcb.val ∧ fcb.val ≤ 110)
  · simp [hu, Modbus.Request.staticAddressOk]
  · by_cases hr : fcb.val ∈ Modbus.reservedCodes
    · simp [hu, hr]
    · simp [hu, hr]

/-! ## The whole PDU -/

theorem read_pdu_spec (sl : Slice U8) :
    ∃ r, modbus.read_pdu sl = ok r ∧ view (sl.val.drop 1) r = Modbus.decodeRequest sl.val := by
  rw [ModbusEffect.read_pdu_effect]
  cases hs : sl.val with
  | nil =>
    exact ⟨_, rfl, rfl⟩
  | cons fcb data =>
    by_cases hl : 253 < (fcb :: data).length
    · refine ⟨.Err .PduTooLong, by simp only [hl, ↓reduceIte], ?_⟩
      simp only [view, Modbus.decodeRequest, Modbus.decodeRequestFields, Modbus.maxPduLength,
        show (fcb :: data).length > 253 from hl, ↓reduceIte]
    simp only [hl, ↓reduceIte]
    have hdl : data.length ≤ 252 := by simp only [List.length_cons] at hl; omega
    by_cases hfc : fcb.val ≠ 0 ∧ fcb.val < 128
    swap
    · refine ⟨.Err (.InvalidFunctionCode fcb), by simp only [hfc, ↓reduceIte], ?_⟩
      have hbad : fcb.val = 0 ∨ 0x80 ≤ fcb.val := by omega
      simp only [view, Modbus.decodeRequest, Modbus.decodeRequestFields, Modbus.maxPduLength,
        List.length_cons, show ¬ data.length + 1 > 253 by omega, ↓reduceIte, hbad]
    simp only [hfc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    obtain ⟨s, hsr, hsv⟩ := rest_spec sl 1#usize
    rw [hsr, bind_ok]
    have hsd : s.val = data := by rw [hsv, hs]; rfl
    have hdrop : (fcb :: data).drop 1 = s.val := by rw [hsd]; rfl
    rw [hdrop, ← hsd]
    have hdl' : s.val.length ≤ 252 := hsd ▸ hdl
    by_cases hasg : fcb.val ∈ Modbus.assignedPublicCodes
    · rw [assigned_iff] at hasg
      rcases hasg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · have hk : fcb = 1#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc .Coils s
        rw [show modbus.read_function 1#u8 s = modbus.request_read .Coils s from rfl,
          ModbusEffect.request_read_effect .Coils s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _) <;> exact hv
      · have hk : fcb = 2#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc .DiscreteInputs s
        rw [show modbus.read_function 2#u8 s = modbus.request_read .DiscreteInputs s from rfl,
          ModbusEffect.request_read_effect .DiscreteInputs s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _) <;> exact hv
      · have hk : fcb = 3#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc .HoldingRegisters s
        rw [show modbus.read_function 3#u8 s = modbus.request_read .HoldingRegisters s from rfl,
          ModbusEffect.request_read_effect .HoldingRegisters s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _) <;> exact hv
      · have hk : fcb = 4#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc .InputRegisters s
        rw [show modbus.read_function 4#u8 s = modbus.request_read .InputRegisters s from rfl,
          ModbusEffect.request_read_effect .InputRegisters s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _) <;> exact hv
      · have hk : fcb = 5#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_single_write_rfc .Coil s
        rw [show modbus.read_function 5#u8 s = modbus.request_single .Coil s from rfl,
          ModbusEffect.request_single_effect .Coil s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _) | (_ | _ | _) <;> exact hv
      · have hk : fcb = 6#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_single_write_rfc .Register s
        rw [show modbus.read_function 6#u8 s = modbus.request_single .Register s from rfl,
          ModbusEffect.request_single_effect .Register s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _) | (_ | _ | _) <;> exact hv
      · have hk : fcb = 7#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc .ReadExceptionStatus s
        rw [show modbus.read_function 7#u8 s = modbus.request_empty .ReadExceptionStatus s from rfl,
          ModbusEffect.request_empty_effect .ReadExceptionStatus s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _ | _ | _) | (_ | _) <;> exact hv
      · have hk : fcb = 8#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_diagnostic_request_rfc s
        rw [show modbus.read_function 8#u8 s = modbus.request_diagnostic s from rfl,
          ModbusEffect.request_diagnostic_effect s r hr]
        refine ⟨_, rfl, ?_⟩
        rcases r with (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _ | _) | _) |
          (_ | _ | _ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _ | _) | _)) <;> exact hv
      · have hk : fcb = 11#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc .GetCommEventCounter s
        rw [show modbus.read_function 11#u8 s = modbus.request_empty .GetCommEventCounter s from rfl,
          ModbusEffect.request_empty_effect .GetCommEventCounter s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _ | _ | _) | (_ | _) <;> exact hv
      · have hk : fcb = 12#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc .GetCommEventLog s
        rw [show modbus.read_function 12#u8 s = modbus.request_empty .GetCommEventLog s from rfl,
          ModbusEffect.request_empty_effect .GetCommEventLog s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _ | _ | _) | (_ | _) <;> exact hv
      · have hk : fcb = 15#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_multiple_write_rfc .Coils s
        rw [show modbus.read_function 15#u8 s = modbus.request_multiple .Coils s from rfl,
          ModbusEffect.request_multiple_effect .Coils s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _ | _) <;> exact hv
      · have hk : fcb = 16#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_multiple_write_rfc .Registers s
        rw [show modbus.read_function 16#u8 s = modbus.request_multiple .Registers s from rfl,
          ModbusEffect.request_multiple_effect .Registers s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _ | _) <;> exact hv
      · have hk : fcb = 17#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc .ReportServerId s
        rw [show modbus.read_function 17#u8 s = modbus.request_empty .ReportServerId s from rfl,
          ModbusEffect.request_empty_effect .ReportServerId s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _ | _ | _) | (_ | _) <;> exact hv
      · have hk : fcb = 20#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_file_request_rfc s
        rw [show modbus.read_function 20#u8 s = modbus.request_file_read s from rfl,
          ModbusEffect.request_file_read_effect s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _ | _) <;> exact hv
      · have hk : fcb = 21#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusFileWrite.read_file_write_spec s
        rw [show modbus.read_function 21#u8 s = modbus.request_file_write s from rfl,
          ModbusEffect.request_file_write_effect s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _) <;> exact hv
      · have hk : fcb = 22#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_mask_write_rfc s
        rw [show modbus.read_function 22#u8 s = modbus.request_mask s from rfl,
          ModbusEffect.request_mask_effect s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _) <;> exact hv
      · have hk : fcb = 23#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_read_write_rfc s
        rw [show modbus.read_function 23#u8 s = modbus.request_read_write s from rfl,
          ModbusEffect.request_read_write_effect s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _ | _ | _ | _) <;> exact hv
      · have hk : fcb = 24#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_fifo_request_rfc s
        rw [show modbus.read_function 24#u8 s = modbus.request_fifo s from rfl,
          ModbusEffect.request_fifo_effect s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with _ | (_ | _) <;> exact hv
      · have hk : fcb = 43#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl); subst hk
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_mei_request_rfc s
        rw [show modbus.read_function 43#u8 s = modbus.request_mei s from rfl,
          ModbusEffect.request_mei_effect s r hr]
        refine ⟨_, rfl, ?_⟩; rcases r with (_ | _) | (_ | _ | _ | _ | _) <;> exact hv
    · rw [read_function_other fcb s hfc.2 hasg, decode_other fcb s.val hfc.1 hfc.2 hasg hdl']
      obtain ⟨r, hr, hout⟩ := ModbusEffect.request_other_effect fcb s
      refine ⟨r, hr, ?_⟩
      cases hout with
      | userDefined span hu hspan =>
        simp [view, hu, hspan.start_eq, hspan.end_eq]
      | reserved hu hres =>
        have hres' : fcb.val ∈ Modbus.reservedCodes := (reserved_codes_iff _).mpr hres
        simp [view, hu, hres']
      | unassigned hu hres =>
        have hres' : fcb.val ∉ Modbus.reservedCodes := fun h => hres ((reserved_codes_iff _).mp h)
        simp [view, hu, hres']

/-! ## The rules on function codes ([APP] 4.1, 5) -/

/-- `read_pdu` up to the reader of the function code: a PDU of at most 253
octets whose first octet `fc` passes `request_function` goes to
`read_function fc` with the octets after it. -/
theorem read_pdu_head (sl : Slice U8) (fc : U8) (data : List U8) (hs : sl.val = fc :: data)
    (hl : sl.val.length ≤ 253) :
    modbus.read_pdu sl = (if fc.val ≠ 0 ∧ fc.val < 128 then
      (do let s ← parse.rest sl 1#usize; modbus.read_function fc s)
      else ok (.Err (.InvalidFunctionCode fc))) := by
  rw [ModbusEffect.read_pdu_effect, hs]
  have hn : ¬ 253 < (fc :: data).length := by rw [← hs]; omega
  simp only [hn, ↓reduceIte]

/-- "Valid codes are in the range of 1 ... 255 decimal (the range 128 - 255 is
reserved and used for exception responses) ... Function code "0" is not
valid" ([APP] 4.1): `read_pdu` accepts a PDU only when its first octet is a
request function code, and refuses a PDU of at most 253 octets whose first
octet is not one with `InvalidFunctionCode`, naming that octet. -/
theorem read_pdu_function_code_rfc (sl : Slice U8) :
    (∀ q, modbus.read_pdu sl = ok (.Ok q) →
      ∃ fc data, sl.val = fc :: data ∧ Modbus.RequestFunctionCode fc.val) ∧
    (∀ fc data, sl.val = fc :: data → sl.val.length ≤ 253 →
      ¬ Modbus.RequestFunctionCode fc.val →
      modbus.read_pdu sl = ok (.Err (.InvalidFunctionCode fc))) := by
  have refuse : ∀ fc data, sl.val = fc :: data → sl.val.length ≤ 253 →
      ¬ Modbus.RequestFunctionCode fc.val →
      modbus.read_pdu sl = ok (.Err (.InvalidFunctionCode fc)) := by
    intro fc data hs hl hbad
    rw [read_pdu_head sl fc data hs hl]
    have hv : ¬ (fc.val ≠ 0 ∧ fc.val < 128) := by
      simp only [Modbus.RequestFunctionCode] at hbad
      omega
    simp only [hv, ↓reduceIte]
  refine ⟨?_, refuse⟩
  intro q hq
  rw [ModbusEffect.read_pdu_effect] at hq
  cases hs : sl.val with
  | nil =>
    simp [hs] at hq
  | cons fc data =>
    refine ⟨fc, data, rfl, ?_⟩
    by_contra hbad
    by_cases hl : sl.val.length ≤ 253
    · rw [← ModbusEffect.read_pdu_effect] at hq
      rw [refuse fc data hs hl hbad] at hq
      simp at hq
    · have hgt : 253 ≤ data.length := by rw [hs] at hl; simp at hl; omega
      simp [hs, hgt] at hq

/-- "there are two ranges of user-defined function codes, i.e. 65 to 72 and
from 100 to 110 decimal" ([APP] 5): `read_pdu` reads a PDU of at most 253
octets whose function code is user-defined as that code with all the octets
after it, and reads no other PDU as a user-defined request. -/
theorem read_pdu_user_defined_rfc (sl : Slice U8) :
    (∀ fc data, sl.val = fc :: data → sl.val.length ≤ 253 → Modbus.UserDefinedCode fc.val →
      ∃ span, modbus.read_pdu sl = ok (.Ok (.UserDefined fc span)) ∧
        span.start.val = 0 ∧ span.«end».val = data.length) ∧
    (∀ f span, modbus.read_pdu sl = ok (.Ok (.UserDefined f span)) →
      Modbus.UserDefinedCode f.val) := by
  constructor
  · intro fc data hs hl hu
    have hu' : (65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110) := hu
    have hv : fc.val ≠ 0 ∧ fc.val < 128 := by omega
    have hn : fc.val ∉ Modbus.assignedPublicCodes := by
      rw [assigned_iff]
      omega
    rw [read_pdu_head sl fc data hs hl, ite_eq_left hv]
    obtain ⟨s, hsr, hsv⟩ := rest_spec sl 1#usize
    rw [hsr, bind_ok, read_function_other fc s hv.2 hn]
    obtain ⟨r, hr, hout⟩ := ModbusEffect.request_other_effect fc s
    cases hout with
    | userDefined span _ hspan =>
      have hsd : s.val = data := by rw [hsv, hs]; rfl
      exact ⟨span, hr, hspan.start_eq, hsd ▸ hspan.end_eq⟩
    | reserved hnot _ => exact absurd hu' hnot
    | unassigned hnot _ => exact absurd hu' hnot
  · intro f span h
    obtain ⟨r, hr, hv⟩ := read_pdu_spec sl
    rw [h, ok.injEq] at hr
    subst hr
    simp only [view] at hv
    exact (Modbus.RoundTrip.decodeRequest_valid hv.symm).1.1

#print axioms read_pdu_spec
#print axioms read_pdu_function_code_rfc
#print axioms read_pdu_user_defined_rfc

end ModbusRequest
