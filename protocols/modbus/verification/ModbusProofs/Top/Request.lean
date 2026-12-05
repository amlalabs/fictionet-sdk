import ModbusProofs.Top.Rfc
import ModbusProofs.Lemmas.FileWrite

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
    modbus.request_function fc = ok (decide (fc.val ≠ 0 ∧ fc.val < 128)) := by
  unfold modbus.request_function
  congr 1

theorem user_defined_spec (fc : U8) :
    modbus.user_defined_function fc =
      ok (decide ((65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110))) := by
  unfold modbus.user_defined_function
  congr 1

theorem reserved_spec (fc : U8) :
    modbus.reserved_function fc = ok (decide (fc.val ∈ Modbus.reservedCodes)) := by
  unfold modbus.reserved_function
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv, Modbus.reservedCodes, or_assoc]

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
    simp only [List.length_cons, Modbus.maxPduLength, show ¬data.length + 1 > 253 by omega,
      ↓reduceIte, h1, show ¬0x80 ≤ fcb.val by omega, or_self]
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

set_option hygiene false in
/-- One reader's result, wrapped by `read_pdu`, read as the reader's own
theorem `hv` reads it. -/
local macro "close_request" : tactic =>
  `(tactic| (rcases r with r | e <;> (try cases r) <;> (try cases e) <;>
    (try simp only [modbus.read_error, modbus.single_error, modbus.diagnostic_error,
      modbus.multiple_error, modbus.file_read_error, modbus.file_write_error,
      modbus.read_write_error, modbus.mei_error, bind_ok]) <;>
    (refine ⟨_, rfl, ?_⟩; exact hv)))

theorem read_pdu_spec (sl : Slice U8) :
    ∃ r, modbus.read_pdu sl = ok r ∧ view (sl.val.drop 1) r = Modbus.decodeRequest sl.val := by
  unfold modbus.read_pdu
  rw [byte_at_spec]
  cases hs : sl.val with
  | nil =>
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_nil, bind_ok]
    exact ⟨_, rfl, rfl⟩
  | cons fcb data =>
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, bind_ok]
    by_cases hl : 253 < sl.val.length
    · have hn : Slice.len sl > modbus.MAX_PDU := by
        rw [show modbus.MAX_PDU = 253#usize by simp [modbus.MAX_PDU]]; exact hl
      refine ⟨.Err .PduTooLong, by simp only [hn, ↓reduceIte], ?_⟩
      have hl' : (fcb :: data).length > 253 := by rw [← hs]; exact hl
      simp only [view, Modbus.decodeRequest, Modbus.decodeRequestFields, Modbus.maxPduLength,
        hl', ↓reduceIte]
    have hn : ¬Slice.len sl > modbus.MAX_PDU := by
      rw [show modbus.MAX_PDU = 253#usize by simp [modbus.MAX_PDU]]; exact hl
    simp only [hn, ↓reduceIte]
    have hdl : data.length ≤ 252 := by
      have := congrArg List.length hs; simp only [List.length_cons] at this; omega
    rw [request_function_spec, bind_ok]
    by_cases hfc : fcb.val ≠ 0 ∧ fcb.val < 128
    swap
    · have hd : decide (fcb.val ≠ 0 ∧ fcb.val < 128) = false := decide_eq_false hfc
      refine ⟨.Err (.InvalidFunctionCode fcb),
        by simp only [hd, Bool.false_eq_true, ↓reduceIte], ?_⟩
      have hbad : fcb.val = 0 ∨ 0x80 ≤ fcb.val := by omega
      simp only [view, Modbus.decodeRequest, Modbus.decodeRequestFields, Modbus.maxPduLength,
        List.length_cons, show ¬data.length + 1 > 253 by omega, ↓reduceIte, hbad]
    have hd : decide (fcb.val ≠ 0 ∧ fcb.val < 128) = true := decide_eq_true hfc
    simp only [hd, ↓reduceIte]
    obtain ⟨s, hsr, hsv⟩ := rest_spec sl 1#usize
    rw [hsr, bind_ok]
    have hsd : s.val = data := by rw [hsv, hs]; rfl
    have hdrop : (fcb :: data).drop 1 = s.val := by rw [hsd]; rfl
    rw [hdrop]
    have hfcb : fcb = Wire.byte fcb.val := (byte_val_self fcb).symm
    rw [← hsd]
    have hdl' : s.val.length ≤ 252 := hsd ▸ hdl
    by_cases hasg : fcb.val ∈ Modbus.assignedPublicCodes
    · rw [assigned_iff] at hasg
      rcases hasg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · have hk : fcb = 1#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 1#u8 s = modbus.request_read (modbus.ReadFunction.Coils) s from rfl]
        unfold modbus.request_read
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc (modbus.ReadFunction.Coils) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 2#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 2#u8 s = modbus.request_read (modbus.ReadFunction.DiscreteInputs) s from rfl]
        unfold modbus.request_read
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc (modbus.ReadFunction.DiscreteInputs) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 3#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 3#u8 s = modbus.request_read (modbus.ReadFunction.HoldingRegisters) s from rfl]
        unfold modbus.request_read
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc (modbus.ReadFunction.HoldingRegisters) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 4#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 4#u8 s = modbus.request_read (modbus.ReadFunction.InputRegisters) s from rfl]
        unfold modbus.request_read
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_request_rfc (modbus.ReadFunction.InputRegisters) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 5#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 5#u8 s = modbus.request_single (modbus.SingleWriteFunction.Coil) s from rfl]
        unfold modbus.request_single
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_single_write_rfc (modbus.SingleWriteFunction.Coil) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 6#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 6#u8 s = modbus.request_single (modbus.SingleWriteFunction.Register) s from rfl]
        unfold modbus.request_single
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_single_write_rfc (modbus.SingleWriteFunction.Register) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 7#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 7#u8 s = modbus.request_empty (modbus.EmptyRequest.ReadExceptionStatus) s from rfl]
        unfold modbus.request_empty
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc (modbus.EmptyRequest.ReadExceptionStatus) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 8#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 8#u8 s = modbus.request_diagnostic s from rfl]
        unfold modbus.request_diagnostic
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_diagnostic_request_rfc s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 11#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 11#u8 s = modbus.request_empty (modbus.EmptyRequest.GetCommEventCounter) s from rfl]
        unfold modbus.request_empty
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc (modbus.EmptyRequest.GetCommEventCounter) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 12#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 12#u8 s = modbus.request_empty (modbus.EmptyRequest.GetCommEventLog) s from rfl]
        unfold modbus.request_empty
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc (modbus.EmptyRequest.GetCommEventLog) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 15#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 15#u8 s = modbus.request_multiple (modbus.MultipleWriteFunction.Coils) s from rfl]
        unfold modbus.request_multiple
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_multiple_write_rfc (modbus.MultipleWriteFunction.Coils) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 16#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 16#u8 s = modbus.request_multiple (modbus.MultipleWriteFunction.Registers) s from rfl]
        unfold modbus.request_multiple
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_multiple_write_rfc (modbus.MultipleWriteFunction.Registers) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 17#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 17#u8 s = modbus.request_empty (modbus.EmptyRequest.ReportServerId) s from rfl]
        unfold modbus.request_empty
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_empty_request_rfc (modbus.EmptyRequest.ReportServerId) s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 20#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 20#u8 s = modbus.request_file_read s from rfl]
        unfold modbus.request_file_read
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_file_request_rfc s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 21#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 21#u8 s = modbus.request_file_write s from rfl]
        unfold modbus.request_file_write
        obtain ⟨r, hr, hv⟩ := ModbusFileWrite.read_file_write_spec s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 22#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 22#u8 s = modbus.request_mask s from rfl]
        unfold modbus.request_mask
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_mask_write_rfc s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 23#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 23#u8 s = modbus.request_read_write s from rfl]
        unfold modbus.request_read_write
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_read_write_rfc s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 24#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 24#u8 s = modbus.request_fifo s from rfl]
        unfold modbus.request_fifo
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_fifo_request_rfc s
        rw [hr, bind_ok]
        close_request
      · have hk : fcb = 43#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        subst hk
        rw [show modbus.read_function 43#u8 s = modbus.request_mei s from rfl]
        unfold modbus.request_mei
        obtain ⟨r, hr, hv⟩ := ModbusRfc.read_mei_request_rfc s
        rw [hr, bind_ok]
        close_request

    · rw [read_function_other fcb s hfc.2 hasg]
      unfold modbus.request_other
      rw [user_defined_spec, bind_ok, decode_other fcb s.val hfc.1 hfc.2 hasg hdl']
      by_cases hu : (65 ≤ fcb.val ∧ fcb.val ≤ 72) ∨ (100 ≤ fcb.val ∧ fcb.val ≤ 110)
      · simp only [hu, decide_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        simp [view]
      · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [reserved_spec, bind_ok]
        by_cases hr : fcb.val ∈ Modbus.reservedCodes
        · simp only [hr, decide_true, ↓reduceIte]
          exact ⟨.Err .ReservedFunctionCode, rfl, rfl⟩
        · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨.Err .UnassignedFunctionCode, rfl, rfl⟩

/-! ## The rules on function codes ([APP] 4.1, 5) -/

/-- `read_pdu` up to the reader of the function code: a PDU of at most 253
octets whose first octet `fc` passes `request_function` goes to
`read_function fc` with the octets after it. -/
theorem read_pdu_head (sl : Slice U8) (fc : U8) (data : List U8) (hs : sl.val = fc :: data)
    (hl : sl.val.length ≤ 253) :
    modbus.read_pdu sl = (if fc.val ≠ 0 ∧ fc.val < 128 then
      (do let s ← parse.rest sl 1#usize; modbus.read_function fc s)
      else ok (.Err (.InvalidFunctionCode fc))) := by
  unfold modbus.read_pdu
  rw [byte_at_spec]
  simp only [show (0#usize).val = 0 from rfl, hs, List.getElem?_cons_zero, bind_ok]
  have hn : ¬Slice.len sl > modbus.MAX_PDU := by
    rw [show modbus.MAX_PDU = 253#usize by simp [modbus.MAX_PDU]]
    exact Nat.not_lt.mpr hl
  simp only [hn, ↓reduceIte]
  rw [request_function_spec, bind_ok]
  simp only [decide_eq_true_eq]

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
    have hv : ¬(fc.val ≠ 0 ∧ fc.val < 128) := by
      simp only [Modbus.RequestFunctionCode] at hbad
      omega
    simp only [hv, ↓reduceIte]
  refine ⟨?_, refuse⟩
  intro q hq
  cases hs : sl.val with
  | nil =>
    exfalso
    unfold modbus.read_pdu at hq
    rw [byte_at_spec] at hq
    simp [show (0#usize).val = 0 from rfl, hs] at hq
  | cons fc data =>
    refine ⟨fc, data, rfl, ?_⟩
    by_contra hbad
    by_cases hl : sl.val.length ≤ 253
    · rw [refuse fc data hs hl hbad] at hq
      simp at hq
    · exfalso
      unfold modbus.read_pdu at hq
      rw [byte_at_spec] at hq
      have hn : Slice.len sl > modbus.MAX_PDU := by
        rw [show modbus.MAX_PDU = 253#usize by simp [modbus.MAX_PDU]]
        exact Nat.lt_of_not_le hl
      simp [show (0#usize).val = 0 from rfl, hs, hn] at hq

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
    unfold modbus.request_other
    rw [user_defined_spec, bind_ok]
    simp only [decide_eq_true hu', ↓reduceIte]
    refine ⟨_, rfl, ?_, ?_⟩
    · rfl
    · have : s.val = data := by rw [hsv, hs]; rfl
      simp [Slice.len, this]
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
