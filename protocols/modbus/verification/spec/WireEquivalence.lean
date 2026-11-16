import ByteEquivalence

namespace ByteComparison

open scoped Modbus

set_option linter.unusedSimpArgs false
set_option maxRecDepth 2048
set_option maxHeartbeats 1600000

def counterTo : OldModbus.DiagCounter → Modbus.DiagCounter
  | .busMessage => .busMessage | .busCommunicationError => .busCommunicationError
  | .busExceptionError => .busExceptionError | .serverMessage => .serverMessage
  | .serverNoResponse => .serverNoResponse | .serverNak => .serverNak
  | .serverBusy => .serverBusy | .busCharacterOverrun => .busCharacterOverrun
def subTo : OldModbus.DiagSub → Modbus.DiagSub
  | .returnQueryData => .returnQueryData | .restartCommunications => .restartCommunications
  | .returnDiagnosticRegister => .returnDiagnosticRegister
  | .changeAsciiInputDelimiter => .changeAsciiInputDelimiter | .forceListenOnly => .forceListenOnly
  | .clearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .counter c => .counter (counterTo c) | .clearOverrunCounterAndFlag => .clearOverrunCounterAndFlag
def diagTo : OldModbus.DiagRequest → Modbus.DiagRequest
  | .returnQueryData d => .returnQueryData (toBytes d)
  | .restartCommunications b => .restartCommunications b
  | .returnDiagnosticRegister => .returnDiagnosticRegister
  | .changeAsciiInputDelimiter c => .changeAsciiInputDelimiter (toByte c)
  | .forceListenOnly => .forceListenOnly
  | .clearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .counter c => .counter (counterTo c)
  | .clearOverrunCounterAndFlag => .clearOverrunCounterAndFlag
def codeTo : OldModbus.ReadDevIdCode → Modbus.ReadDevIdCode
  | .basic => .basic | .regular => .regular | .extended => .extended | .specific => .specific
def reqTo : OldModbus.Request → Modbus.Request
  | .readCoils a n => .readCoils a n
  | .readDiscreteInputs a n => .readDiscreteInputs a n
  | .readHoldingRegisters a n => .readHoldingRegisters a n
  | .readInputRegisters a n => .readInputRegisters a n
  | .writeSingleCoil a b => .writeSingleCoil a b
  | .writeSingleRegister a v => .writeSingleRegister a v
  | .readExceptionStatus => .readExceptionStatus
  | .diagnostics d => .diagnostics (diagTo d)
  | .getCommEventCounter => .getCommEventCounter
  | .getCommEventLog => .getCommEventLog
  | .writeMultipleCoils a vs => .writeMultipleCoils a vs
  | .writeMultipleRegisters a vs => .writeMultipleRegisters a vs
  | .reportServerId => .reportServerId
  | .readFileRecord ss => .readFileRecord (ss.map readTo)
  | .writeFileRecord ss => .writeFileRecord (ss.map writeTo)
  | .maskWriteRegister a n o => .maskWriteRegister a n o
  | .readWriteMultipleRegisters a n w vs => .readWriteMultipleRegisters a n w vs
  | .readFifoQueue a => .readFifoQueue a
  | .canopenGeneralReference d => .canopenGeneralReference (toBytes d)
  | .readDeviceIdentification c o => .readDeviceIdentification (codeTo c) o
  | .other fc d => .other fc (toBytes d)
def reqErrorTo : OldModbus.RequestError → Modbus.RequestError
  | .empty => .empty | .pduTooLong => .pduTooLong | .invalidFunctionCode f => .invalidFunctionCode f
  | .unassignedFunctionCode => .unassignedFunctionCode | .lengthMismatch => .lengthMismatch
  | .quantityOutOfRange => .quantityOutOfRange | .addressOutOfRange => .addressOutOfRange
  | .byteCountMismatch => .byteCountMismatch | .byteCountOutOfRange => .byteCountOutOfRange
  | .illegalCoilValue => .illegalCoilValue | .reservedSubfunction => .reservedSubfunction
  | .illegalDiagnosticData s => .illegalDiagnosticData (subTo s)
  | .reservedMeiType => .reservedMeiType | .illegalReadDevIdCode => .illegalReadDevIdCode
  | .devIdLengthMismatch => .devIdLengthMismatch | .responseTooLong => .responseTooLong
def resultTo : Except OldModbus.RequestError OldModbus.Request →
    Except Modbus.RequestError Modbus.Request
  | .ok q => .ok (reqTo q) | .error e => .error (reqErrorTo e)

def counterFrom : Modbus.DiagCounter → OldModbus.DiagCounter
  | .busMessage => .busMessage | .busCommunicationError => .busCommunicationError
  | .busExceptionError => .busExceptionError | .serverMessage => .serverMessage
  | .serverNoResponse => .serverNoResponse | .serverNak => .serverNak
  | .serverBusy => .serverBusy | .busCharacterOverrun => .busCharacterOverrun
def codeFrom : Modbus.ReadDevIdCode → OldModbus.ReadDevIdCode
  | .basic => .basic | .regular => .regular | .extended => .extended | .specific => .specific
def diagFrom : Modbus.DiagRequest → OldModbus.DiagRequest
  | .returnQueryData d => .returnQueryData (fromBytes d)
  | .restartCommunications b => .restartCommunications b
  | .returnDiagnosticRegister => .returnDiagnosticRegister
  | .changeAsciiInputDelimiter c => .changeAsciiInputDelimiter (fromByte c)
  | .forceListenOnly => .forceListenOnly
  | .clearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .counter c => .counter (counterFrom c)
  | .clearOverrunCounterAndFlag => .clearOverrunCounterAndFlag
def reqFrom : Modbus.Request → OldModbus.Request
  | .readCoils a n => .readCoils a n
  | .readDiscreteInputs a n => .readDiscreteInputs a n
  | .readHoldingRegisters a n => .readHoldingRegisters a n
  | .readInputRegisters a n => .readInputRegisters a n
  | .writeSingleCoil a b => .writeSingleCoil a b
  | .writeSingleRegister a v => .writeSingleRegister a v
  | .readExceptionStatus => .readExceptionStatus
  | .diagnostics d => .diagnostics (diagFrom d)
  | .getCommEventCounter => .getCommEventCounter
  | .getCommEventLog => .getCommEventLog
  | .writeMultipleCoils a vs => .writeMultipleCoils a vs
  | .writeMultipleRegisters a vs => .writeMultipleRegisters a vs
  | .reportServerId => .reportServerId
  | .readFileRecord ss => .readFileRecord (ss.map readFrom)
  | .writeFileRecord ss => .writeFileRecord (ss.map writeFrom)
  | .maskWriteRegister a n o => .maskWriteRegister a n o
  | .readWriteMultipleRegisters a n w vs => .readWriteMultipleRegisters a n w vs
  | .readFifoQueue a => .readFifoQueue a
  | .canopenGeneralReference d => .canopenGeneralReference (fromBytes d)
  | .readDeviceIdentification c o => .readDeviceIdentification (codeFrom c) o
  | .other fc d => .other fc (fromBytes d)

@[simp] theorem counter_from_to (c) : counterFrom (counterTo c) = c := by cases c <;> rfl
@[simp] theorem counter_to_from (c) : counterTo (counterFrom c) = c := by cases c <;> rfl
@[simp] theorem code_from_to (c) : codeFrom (codeTo c) = c := by cases c <;> rfl
@[simp] theorem code_to_from (c) : codeTo (codeFrom c) = c := by cases c <;> rfl
@[simp] theorem diag_from_to (d) : diagFrom (diagTo d) = d := by
  cases d <;> simp [diagFrom, diagTo]
@[simp] theorem diag_to_from (d) : diagTo (diagFrom d) = d := by
  cases d <;> simp [diagFrom, diagTo]
@[simp] theorem req_from_to (q) : reqFrom (reqTo q) = q := by
  cases q <;> simp [reqFrom, reqTo, List.map_map, Function.comp_def]
@[simp] theorem req_to_from (q) : reqTo (reqFrom q) = q := by
  cases q <;> simp [reqFrom, reqTo, List.map_map, Function.comp_def]
@[simp] theorem req_eq (q r) : reqTo q = reqTo r ↔ q = r :=
  ⟨fun h => by simpa using congrArg reqFrom h, congrArg reqTo⟩

@[simp] theorem byte_eq (a b) : toByte a = toByte b ↔ a = b :=
  ⟨fun h => congrArg fromByte h, congrArg toByte⟩
@[simp] theorem bytes_eq (a b) : toBytes a = toBytes b ↔ a = b :=
  ⟨fun h => by simpa using congrArg fromBytes h, congrArg toBytes⟩
@[simp] theorem byte_literal (a n) : toByte a = Wire.byte n ↔ a = UInt8.ofNat n := byte_eq _ _
@[simp] theorem byte_six (a) : toByte a = (6 : Modbus.Byte) ↔ a = 6 := byte_eq _ _
@[simp] theorem byte_six_bool (a) : (toByte a == (6 : Modbus.Byte)) = (a == 6) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, byte_six]

theorem counter_code (c) : (counterTo c).code = c.code := by cases c <;> rfl
theorem sub_code (s) : (subTo s).code = s.code := by
  cases s <;> try rfl
  exact counter_code _
theorem code_nat (c) : (codeTo c).toNat = c.toNat := by cases c <;> rfl
theorem code_level (c) : (codeTo c).level = c.level := by cases c <;> rfl
theorem code_parse (n) : (OldModbus.ReadDevIdCode.ofNat? n).map codeTo = Modbus.ReadDevIdCode.ofNat? n := by
  unfold OldModbus.ReadDevIdCode.ofNat? Modbus.ReadDevIdCode.ofNat?
  split <;> simp_all [codeTo]
theorem sub_parse (n) : (OldModbus.DiagSub.ofCode? n).map subTo = Modbus.DiagSub.ofCode? n := by
  unfold OldModbus.DiagSub.ofCode? Modbus.DiagSub.ofCode?
  split <;> simp_all [subTo, counterTo]
theorem diag_sub (d) : subTo d.sub = (diagTo d).sub := by cases d <;> rfl
theorem diag_data (d) : toBytes d.data = (diagTo d).data := by
  cases d <;> simp [OldModbus.DiagRequest.data, Modbus.DiagRequest.data,
    diagTo, OldModbus.zz, Modbus.zz, toBytes, toByte, Wire.byte]
  all_goals try rfl
  cases ‹Bool› <;> rfl
theorem diag_parse (s bs) : (OldModbus.decodeDiagData s bs).map diagTo =
    Modbus.decodeDiagData (subTo s) (toBytes bs) := by
  cases s <;> simp only [OldModbus.decodeDiagData, Modbus.decodeDiagData, subTo, bytes_length]
  all_goals try
    have zz : Modbus.zz = toBytes OldModbus.zz := rfl
    rw [zz]
    simp only [bytes_eq]
  all_goals try
    have ff : ([0xFF, 0] : Modbus.Bytes) = toBytes [0xFF, 0] := rfl
    rw [ff]
    simp only [bytes_eq]
  case changeAsciiInputDelimiter =>
    match bs with
    | [] | [_] => rfl
    | c :: z :: rest =>
      cases rest with
      | cons => rfl
      | nil =>
        change (if z = 0 then some (.changeAsciiInputDelimiter c) else none).map diagTo =
          if toByte z = toByte 0 then some (.changeAsciiInputDelimiter (toByte c)) else none
        simp only [byte_eq]
        split <;> rfl
  all_goals try (split <;> try rfl)
  case restartCommunications.isFalse =>
    split <;> rfl

theorem req_function (q) : q.functionCode = (reqTo q).functionCode := by cases q <;> rfl
theorem req_files (q : OldModbus.Request) : q.usesFileExceptions = (reqTo q).usesFileExceptions := by
  cases q <;> simp [OldModbus.Request.usesFileExceptions, Modbus.Request.usesFileExceptions,
    reqTo, readTo, writeTo, List.all_map, Function.comp_def]
theorem req_address (q) : q.staticAddressOk = (reqTo q).staticAddressOk := by
  cases q
  all_goals simp only [OldModbus.Request.staticAddressOk, Modbus.Request.staticAddressOk,
    reqTo, List.all_map, Function.comp_def]
  all_goals try dsimp only [readTo, writeTo]
  all_goals simp only [byte_six]
  all_goals congr!

theorem request_encode (q : OldModbus.Request) : toBytes (OldModbus.encodeRequest q) =
    Modbus.encodeRequest (reqTo q) := by
  cases q
  all_goals simp only [OldModbus.encodeRequest, Modbus.encodeRequest, reqTo,
    bytes_append, bytes_cons, bytes_nil, byte_nat, u16, pack, regs_bytes, diag_data,
    diag_sub, sub_code, code_nat, bytes_length, List.length_map]
  all_goals try rfl
  all_goals simp only [toBytes, List.map_flatMap, List.flatMap_map, Function.comp_def,
    List.map_append, List.map_cons, List.map_nil, ← u16]
  all_goals try dsimp only [readTo, writeTo]
  all_goals try simp only [← regs_bytes, toBytes]
  all_goals try simp only [List.length_flatMap, List.length_append, List.length_cons,
    List.length_nil, List.length_map]
  all_goals congr!

  case writeSingleCoil.e'_6 => cases ‹Bool› <;> rfl
  case diagnostics.e'_6 => rw [← diag_sub, sub_code]

end ByteComparison
