import ModbusRead
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire
open scoped Modbus

namespace ModbusDiagnosticRequest

local notation "UL" => layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
  parse.Be.Insts.Fictionet_codecParseEndian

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

@[simp] theorem valZero (b : U8) : b.val = 0 ↔ b = 0#u8 := by
  constructor
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  · intro h; simpa using congrArg UScalar.val h

@[simp] theorem valFf (b : U8) : b.val = 255 ↔ b = 255#u8 := by
  constructor
  · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  · intro h; simpa using congrArg UScalar.val h

theorem diagnostic_subfunction_spec (code : U16) :
    ∃ result, modbus.diagnostic_subfunction code = ok result ∧
      result.map subView = Modbus.DiagSub.ofCode? code.val := by
  unfold modbus.diagnostic_subfunction
  split
  all_goals simp [subView, counterView, Modbus.DiagSub.ofCode?]; try rfl
  split <;> try rfl
  all_goals first
    | (have : code = 0#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 1#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 2#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 3#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 4#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 10#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 11#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 12#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 13#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 14#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 15#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 16#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 17#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 18#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)
    | (have : code = 20#u16 := UScalar.eq_of_val_eq (by assumption); contradiction)

theorem counter_clone (counter : modbus.DiagnosticCounter) :
    modbus.DiagnosticCounter.Insts.CoreCloneClone.clone counter = ok counter := by
  rfl

theorem subfunction_clone (sub : modbus.DiagnosticSubfunction) :
    modbus.DiagnosticSubfunction.Insts.CoreCloneClone.clone sub = ok sub := by
  rfl

theorem request_clone (request : modbus.DiagnosticRequest) :
    modbus.DiagnosticRequest.Insts.CoreCloneClone.clone request = ok request := by
  rfl

theorem error_clone (error : modbus.DiagnosticRequestError) :
    modbus.DiagnosticRequestError.Insts.CoreCloneClone.clone error = ok error := by
  rfl

theorem diagnostic_data_spec (sub : modbus.DiagnosticSubfunction)
    (data : Slice U8) (finish : Usize) :
    ∃ result, modbus.diagnostic_data sub data finish = ok result ∧
      dataView sub data finish result = dataSpec sub data ∧
      (match result with
      | .Err error => error = .IllegalDiagnosticData sub
      | .Ok (.ReturnQueryData span) => span.start = 2#usize ∧ span.end = finish
      | .Ok _ => True) := by
  cases sub
  · obtain ⟨rem, hr, hval⟩ := Library.ok_of_spec (Usize.rem_spec (Slice.len data)
      (y := 2#usize) (by decide))
    have hv : rem.val = data.val.length % 2 := by simpa using hval
    by_cases hz : rem = 0#usize
    · have hv0 : data.val.length % 2 = 0 := by simpa [hv] using congrArg UScalar.val hz
      refine ⟨.Ok (.ReturnQueryData { start := 2#usize, «end» := finish }), ?_, ?_, by simp⟩
      · simp [modbus.diagnostic_data, hr, hz]
      · simp [dataView, requestView, dataSpec, subView,
          Modbus.decodeDiagData, hv0]
    · have hv0 : data.val.length % 2 ≠ 0 := by
        intro h; exact hz (UScalar.eq_of_val_eq (by simpa [hv] using h))
      refine ⟨.Err (.IllegalDiagnosticData .ReturnQueryData), ?_, ?_, rfl⟩
      · simp [modbus.diagnostic_data, hr, hz]
      · simp [dataView, dataSpec, subView, Modbus.decodeDiagData, hv0]
  all_goals
    match he : data.val with
    | [a, b] =>
      have hlen : Slice.len data = 2#usize := UScalar.eq_of_val_eq (by simp [he])
      simp [modbus.diagnostic_data, dataView, dataSpec, requestView,
        subView, counterView, byte_at_spec, Modbus.decodeDiagData, Modbus.zz,
        he, hlen]
      all_goals by_cases hza : a = 0#u8
      all_goals by_cases hzb : b = 0#u8
      all_goals by_cases hfa : a = 255#u8
      all_goals simp [hza, hzb, hfa, show (0#u8 : U8) ≠ 255#u8 by decide]
    | [] | [_] | _ :: _ :: _ :: _ =>
      simp [modbus.diagnostic_data, dataView, dataSpec, requestView,
        subView, counterView, Modbus.decodeDiagData, Modbus.zz, he]

theorem read_diagnostic_request_spec (data : Slice U8) :
    ∃ result, modbus.read_diagnostic_request data = ok result ∧
      view data result = Modbus.decodeRequest (Wire.byte 8 :: data.val) := by
  rw [ModbusReadSpec.decode_diagnostic]
  unfold modbus.read_diagnostic_request
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hn, hl, view, ModbusReadSpec.diagnostic]
  · have hn : ¬Slice.len data > 252#usize := hl
    simp only [hn, ↓reduceIte]
    have hdiag : ModbusReadSpec.diagnostic data.val =
        ModbusReadSpec.diagnosticFields data.val := by
      simp [ModbusReadSpec.diagnostic, hl]
    by_cases hs : data.val.length < 2
    · have hn2 : Slice.len data < 2#usize := hs
      simp only [hn2, ↓reduceIte]
      match he : data.val, hs with
      | [], _ | [_], _ =>
        simp [view, ModbusReadSpec.diagnostic,
          ModbusReadSpec.diagnosticFields, he]
      | _ :: _ :: _, h => simp_all
    · have hn2 : ¬Slice.len data < 2#usize := hs
      have hlen : 2 ≤ data.val.length := by omega
      simp only [hn2, ↓reduceIte]
      have hp : layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser
          parse.Be.Insts.Fictionet_codecParseEndian = ok ModbusHeader.wordStart :=
        int16_be_parser
      rw [hp, bind_ok]
      have hpiece : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 data =
          ok ⟨data, 0#usize, Slice.len data⟩ := piece_new _ data data (borrowed_as_ref data)
      rw [hpiece, bind_ok]
      have hr := u16_be_reads ModbusHeader.wordStart int16_be_parser
      have hfifo := piece_fifo (fun s : Slice U8 => s)
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun s => borrowed_as_ref s)
      obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser UL).pull_from hr.lawful
        .start _ _ _ hfifo (0#u64) ⟨data, 0#usize, Slice.len data⟩ ⟨by simp, by simp⟩
      have hstep : parse.Uint.Insts.Fictionet_coreSMU8.step
          parse.Be.Insts.Fictionet_codecParseEndian
          U16.Insts.Fictionet_codecParseNumber
          (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
            parse.Borrowed.Insts.CoreConvertAsRefSliceU8)
          ModbusHeader.wordStart 0#u64 ⟨data, 0#usize, Slice.len data⟩ =
          ok (tick, s1, i1) := hpull
      rw [hstep, bind_ok]
      have hheld : pieceHeld (fun s : Slice U8 => s) ⟨data, 0#usize, Slice.len data⟩ = data.val := by
        simp [pieceHeld, List.slice]
      rw [hheld] at hfeed
      have hm := hr.meets data.val
      have hnum : beNat (data.val.take 2) ≤ 65535 := by
        simpa only [List.drop_zero] using ModbusHeader.beNat2 data.val 0
      simp only [uintReads, show (2#usize).val = 2 by rfl,
        show ¬(2 = 0 ∨ 8 < 2) by omega, hlen, hnum, ↓reduceIte] at hm
      obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
      have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
      subst he
      have hnext' : parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next s1 =
          ok (some (.Ok (.Last (ModbusHeader.field16 data.val 0))), s2) := by
        dsimp only [layoutParser] at hnext
        simpa only [ModbusHeader.field16, List.drop_zero] using hnext
      change ∃ result, (do
        let (o, _) ← parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next s1
        match o with
        | none => ok (core.result.Result.Err modbus.DiagnosticRequestError.LengthMismatch)
        | some r =>
            match r with
            | .Ok f =>
                match f with
                | .More _ => ok (core.result.Result.Err modbus.DiagnosticRequestError.LengthMismatch)
                | .Last code => do
                    let o1 ← modbus.diagnostic_subfunction code
                    match o1 with
                    | none => ok (core.result.Result.Err modbus.DiagnosticRequestError.ReservedSubfunction)
                    | some sub => do
                        let s ← parse.rest data 2#usize
                        modbus.diagnostic_data sub s (Slice.len data)
            | .Err _ =>
                ok (core.result.Result.Err modbus.DiagnosticRequestError.LengthMismatch)) = ok result ∧
        view data result = ModbusReadSpec.diagnostic data.val
      rw [hnext', bind_ok]
      change ∃ result, (do
        let o1 ← modbus.diagnostic_subfunction (ModbusHeader.field16 data.val 0)
        match o1 with
        | none => ok (core.result.Result.Err modbus.DiagnosticRequestError.ReservedSubfunction)
        | some sub => do
            let s ← parse.rest data 2#usize
            modbus.diagnostic_data sub s (Slice.len data)) = ok result ∧
        view data result = ModbusReadSpec.diagnostic data.val
      obtain ⟨o, ho, hv⟩ := diagnostic_subfunction_spec (ModbusHeader.field16 data.val 0)
      rw [ho, bind_ok]
      obtain ⟨b1, b0, tail, he⟩ : ∃ b1 b0 tail, data.val = b1 :: b0 :: tail := by
        match he : data.val, hlen with
        | b1 :: b0 :: tail, _ => exact ⟨b1, b0, tail, rfl⟩
        | [], h | [_], h => simp_all
      have hcode : (ModbusHeader.field16 data.val 0).val = Modbus.be16 b1 b0 := by
        simp [he, ModbusHeader.field16_val, Modbus.be16]
      rw [hcode] at hv
      cases o with
      | none =>
        refine ⟨.Err .ReservedSubfunction, rfl, ?_⟩
        have hnone : Modbus.DiagSub.ofCode? (Modbus.be16 b1 b0) = none := by
          simpa using hv.symm
        rw [hdiag]
        simp [view, ModbusReadSpec.diagnosticFields, he, hnone]
      | some sub =>
        obtain ⟨payload, hrest, hpayload⟩ := rest_spec data 2#usize
        change ∃ result, (do
          let s ← parse.rest data 2#usize
          modbus.diagnostic_data sub s (Slice.len data)) = ok result ∧
          view data result = ModbusReadSpec.diagnostic data.val
        rw [hrest, bind_ok]
        obtain ⟨result, hdata, hview, hshape⟩ := diagnostic_data_spec sub payload (Slice.len data)
        rw [hdata]
        refine ⟨result, rfl, ?_⟩
        have hsome : Modbus.DiagSub.ofCode? (Modbus.be16 b1 b0) =
            some (subView sub) := by simpa using hv.symm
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
#print axioms counter_clone
#print axioms subfunction_clone
#print axioms request_clone
#print axioms error_clone

end ModbusDiagnosticRequest
