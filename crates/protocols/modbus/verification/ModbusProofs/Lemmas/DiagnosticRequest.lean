import ModbusProofs.Lemmas.Read
import ModbusProofs.Effect.Diagnostic

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire
open scoped Modbus

namespace ModbusDiagnosticRequest

def counterView : modbus.DiagnosticCounter → Modbus.DiagCounter
  | .BusMessage => .busMessage
  | .BusCommunicationError => .busCommunicationError
  | .BusExceptionError => .busExceptionError
  | .ServerMessage => .serverMessage
  | .ServerNoResponse => .serverNoResponse
  | .ServerNak => .serverNak
  | .ServerBusy => .serverBusy
  | .BusCharacterOverrun => .busCharacterOverrun

def subView : modbus.DiagnosticSubfunction → Modbus.DiagSub
  | .ReturnQueryData => .returnQueryData
  | .RestartCommunications => .restartCommunications
  | .ReturnDiagnosticRegister => .returnDiagnosticRegister
  | .ChangeAsciiInputDelimiter => .changeAsciiInputDelimiter
  | .ForceListenOnly => .forceListenOnly
  | .ClearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .Counter counter => .counter (counterView counter)
  | .ClearOverrunCounterAndFlag => .clearOverrunCounterAndFlag

def requestView (data : Slice U8) (finish : Usize) :
    modbus.DiagnosticRequest → Option Modbus.DiagRequest
  | .ReturnQueryData span =>
      if span.start = 2#usize ∧ span.end = finish then
        some (.returnQueryData data.val) else none
  | .RestartCommunications clearLog => some (.restartCommunications clearLog)
  | .ReturnDiagnosticRegister => some .returnDiagnosticRegister
  | .ChangeAsciiInputDelimiter character => some (.changeAsciiInputDelimiter character)
  | .ForceListenOnly => some .forceListenOnly
  | .ClearCountersAndDiagnosticRegister => some .clearCountersAndDiagnosticRegister
  | .Counter counter => some (.counter (counterView counter))
  | .ClearOverrunCounterAndFlag => some .clearOverrunCounterAndFlag

def dataView (sub : modbus.DiagnosticSubfunction) (data : Slice U8) (finish : Usize) :
    core.result.Result modbus.DiagnosticRequest modbus.DiagnosticRequestError →
    Except Modbus.RequestError Modbus.DiagRequest
  | .Ok req =>
      match requestView data finish req with
      | some value => .ok value
      | none => .error (.illegalDiagnosticData (subView sub))
  | .Err _ => .error (.illegalDiagnosticData (subView sub))

def dataSpec (sub : modbus.DiagnosticSubfunction) (data : Slice U8) :
    Except Modbus.RequestError Modbus.DiagRequest :=
  match Modbus.decodeDiagData (subView sub) data.val with
  | some request => .ok request
  | none => .error (.illegalDiagnosticData (subView sub))

def view (data : Slice U8) :
    core.result.Result modbus.DiagnosticRequest modbus.DiagnosticRequestError →
    Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .ReservedSubfunction => .error .reservedSubfunction
  | .Err (.IllegalDiagnosticData sub) => .error (.illegalDiagnosticData (subView sub))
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
  | .Ok (.Counter counter) => .ok (.diagnostics (.counter (counterView counter)))
  | .Ok .ClearOverrunCounterAndFlag =>
      .ok (.diagnostics .clearOverrunCounterAndFlag)

@[simp] theorem zeroEq (b : U8) :
    (b = (0 : Modbus.Byte)) ↔ b = 0#u8 := by
  have hz : (0#u8 : U8) = Wire.byte 0 := by
    apply UScalar.eq_of_val_eq
    simp [Wire.byte_val]
  change (b = Wire.byte 0) ↔ b = 0#u8
  simp [hz]

@[simp] theorem ffEq (b : U8) :
    (b = (0xFF : Modbus.Byte)) ↔ b = 255#u8 := by
  have hf : (255#u8 : U8) = Wire.byte 255 := by
    apply UScalar.eq_of_val_eq
    simp [Wire.byte_val]
  change (b = Wire.byte 255) ↔ b = 255#u8
  simp [hf]

theorem diagSubOfCode_map (code : U16) :
    (ModbusEffect.diagSubOfCode code).map subView = Modbus.DiagSub.ofCode? code.val := by
  unfold ModbusEffect.diagSubOfCode Modbus.DiagSub.ofCode?
  split <;> simp_all [subView, counterView]

theorem diagnostic_subfunction_spec (code : U16) :
    ∃ result, modbus.diagnostic_subfunction code = ok result ∧
      result.map subView = Modbus.DiagSub.ofCode? code.val :=
  ⟨ModbusEffect.diagSubOfCode code, ModbusEffect.diagnostic_subfunction_effect code,
    diagSubOfCode_map code⟩

theorem counter_clone (counter : modbus.DiagnosticCounter) :
    modbus.DiagnosticCounter.Insts.CoreCloneClone.clone counter = ok counter := rfl

theorem subfunction_clone (sub : modbus.DiagnosticSubfunction) :
    modbus.DiagnosticSubfunction.Insts.CoreCloneClone.clone sub = ok sub := rfl

theorem request_clone (request : modbus.DiagnosticRequest) :
    modbus.DiagnosticRequest.Insts.CoreCloneClone.clone request = ok request := rfl

theorem error_clone (error : modbus.DiagnosticRequestError) :
    modbus.DiagnosticRequestError.Insts.CoreCloneClone.clone error = ok error := rfl

theorem diagnostic_data_spec (sub : modbus.DiagnosticSubfunction)
    (data : Slice U8) (finish : Usize) :
    ∃ result, modbus.diagnostic_data sub data finish = ok result ∧
      dataView sub data finish result = dataSpec sub data ∧
      (match result with
      | .Err error => error = .IllegalDiagnosticData sub
      | .Ok (.ReturnQueryData span) => span.start = 2#usize ∧ span.end = finish
      | .Ok _ => True) := by
  obtain ⟨result, hrun, hout⟩ := ModbusEffect.diagnostic_data_effect sub data finish
  refine ⟨result, hrun, ?_, ?_⟩
  · cases hout with
    | returnQueryOk span hsub heven hs he =>
      subst hsub
      simp [dataView, requestView, dataSpec, subView, Modbus.decodeDiagData, hs, he, heven]
    | returnQueryErr hsub hodd =>
      subst hsub
      simp [dataView, dataSpec, subView, Modbus.decodeDiagData, hodd]
    | restartOk clearLog hsub hval =>
      subst hsub
      cases clearLog <;>
        simp [dataView, requestView, dataSpec, subView, Modbus.decodeDiagData, Modbus.zz, hval]
    | restartErr hsub h0 hff =>
      subst hsub
      have hz : (0 : Modbus.Byte) = 0#u8 := by decide
      have hf : (0xFF : Modbus.Byte) = 255#u8 := by decide
      have h0' : data.val ≠ [0, 0] := by rwa [hz]
      have hff' : data.val ≠ [0xFF, 0] := by rwa [hz, hf]
      simp [dataView, dataSpec, subView, Modbus.decodeDiagData, Modbus.zz, h0', hff']
    | delimiterOk ch hsub hval =>
      subst hsub
      simp [dataView, requestView, dataSpec, subView, Modbus.decodeDiagData, hval]
    | delimiterErr hsub hne =>
      subst hsub
      match hval : data.val with
      | [a, b] =>
        have hb : b ≠ 0#u8 := fun h => hne a (by rw [hval, h])
        have hb' : b ≠ (0 : Modbus.Byte) := by simpa [zeroEq] using hb
        simp [dataView, dataSpec, subView, Modbus.decodeDiagData, hval, hb']
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp [dataView, dataSpec, subView, Modbus.decodeDiagData, hval]
    | zeroWordOk req hval hcases =>
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [dataView, requestView, dataSpec, subView, counterView, Modbus.decodeDiagData, Modbus.zz, hval]
    | zeroWordErr hval hcases =>
      have hz : (0 : Modbus.Byte) = 0#u8 := by decide
      have h0' : data.val ≠ [0, 0] := by rwa [hz]
      rcases hcases with rfl | rfl | rfl | ⟨c, rfl⟩ | rfl <;>
        simp [dataView, dataSpec, subView, counterView, Modbus.decodeDiagData, Modbus.zz, h0']
  · cases hout with
    | returnQueryOk _ _ _ hs he => exact ⟨hs, he⟩
    | returnQueryErr hsub _ => subst hsub; rfl
    | restartOk _ _ _ => trivial
    | restartErr hsub _ _ => subst hsub; rfl
    | delimiterOk _ _ _ => trivial
    | delimiterErr hsub _ => subst hsub; rfl
    | zeroWordOk _ _ hcases =>
      rcases hcases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> trivial
    | zeroWordErr _ _ => rfl

theorem read_diagnostic_request_spec (data : Slice U8) :
    ∃ result, modbus.read_diagnostic_request data = ok result ∧
      view data result = Modbus.decodeRequest (Wire.byte 8 :: data.val) := by
  rw [ModbusReadSpec.decode_diagnostic, ModbusEffect.read_diagnostic_request_effect]
  by_cases hl : 252 < data.val.length
  · simp [hl, view, ModbusReadSpec.diagnostic]
  · simp only [hl, ↓reduceIte]
    have hdiag : ModbusReadSpec.diagnostic data.val =
        ModbusReadSpec.diagnosticFields data.val := by
      simp [ModbusReadSpec.diagnostic, hl]
    by_cases hs : data.val.length < 2
    · simp only [hs, ↓reduceIte]
      match he : data.val, hs with
      | [], _ | [_], _ =>
        simp [view, ModbusReadSpec.diagnostic, ModbusReadSpec.diagnosticFields, he]
      | _ :: _ :: _, h => simp_all
    · simp only [hs, ↓reduceIte]
      have hlen : 2 ≤ data.val.length := by omega
      obtain ⟨b1, b0, tail, he⟩ : ∃ b1 b0 tail, data.val = b1 :: b0 :: tail := by
        match he : data.val, hlen with
        | b1 :: b0 :: tail, _ => exact ⟨b1, b0, tail, rfl⟩
        | [], h | [_], h => simp_all
      have hv := diagSubOfCode_map (ModbusEffect.word16 (ModbusEffect.arr2 data.val 0))
      have hcode : (ModbusEffect.word16 (ModbusEffect.arr2 data.val 0)).val = Modbus.be16 b1 b0 := by
        change (core.num.U16.from_be_bytes (ModbusHeader.arr2 data.val 0)).val = Modbus.be16 b1 b0
        rw [ModbusRecordRead.from_be_arr2 data.val hlen]
        simp [he, ModbusHeader.field16_val, Modbus.be16]
      rw [hcode] at hv
      cases ho : ModbusEffect.diagSubOfCode (ModbusEffect.word16 (ModbusEffect.arr2 data.val 0)) with
      | none =>
        refine ⟨.Err .ReservedSubfunction, rfl, ?_⟩
        rw [ho] at hv
        have hnone : Modbus.DiagSub.ofCode? (Modbus.be16 b1 b0) = none := by simpa using hv.symm
        rw [hdiag]
        simp [view, ModbusReadSpec.diagnosticFields, he, hnone]
      | some sub =>
        obtain ⟨payload, hrest, hpayload⟩ := rest_spec data 2#usize
        dsimp only
        rw [hrest, bind_ok]
        obtain ⟨result, hdata, hview, hshape⟩ := diagnostic_data_spec sub payload (Slice.len data)
        rw [hdata]
        refine ⟨result, rfl, ?_⟩
        rw [ho] at hv
        have hsome : Modbus.DiagSub.ofCode? (Modbus.be16 b1 b0) = some (subView sub) := by
          simpa using hv.symm
        have htail : payload.val = tail := by simpa [he] using hpayload
        rw [hdiag]
        simp only [ModbusReadSpec.diagnosticFields, he, hsome]
        cases result with
        | Err error =>
          simp only at hshape
          subst error
          cases hdec : Modbus.decodeDiagData (subView sub) tail <;>
            simp [view, dataView, dataSpec, htail, hdec] at hview ⊢
        | Ok request =>
          have hmapped := congrArg (Except.map Modbus.Request.diagnostics) hview
          cases request
          case ReturnQueryData span =>
            obtain ⟨hstart, hend⟩ := hshape
            cases hdec : Modbus.decodeDiagData (subView sub) tail <;>
              simp [view, dataView, dataSpec, requestView, htail,
                hstart, hend, Except.map, hdec, he] at hmapped ⊢
            all_goals exact hmapped
          all_goals
            cases hdec : Modbus.decodeDiagData (subView sub) tail <;>
              simp [view, dataView, dataSpec, requestView, htail,
                Except.map, hdec] at hmapped ⊢
          all_goals exact hmapped

#print axioms diagnostic_subfunction_spec
#print axioms diagnostic_data_spec
#print axioms read_diagnostic_request_spec

end ModbusDiagnosticRequest
