import ModbusProofs.Lemmas.ReadEmit
import ModbusProofs.Effect.ReadResponse

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusReadResponse

abbrev count := ModbusEffect.readByteCount
abbrev padding := ModbusEffect.readPaddingOk
abbrev codeOk := ModbusEffect.readExceptionCodeOk

def error : modbus.ResponseError → Modbus.ResponseError
  | .InvalidRequest => .invalidRequest
  | .PduTooLong => .pduTooLong
  | .UnexpectedFunctionCode => .unexpectedFunctionCode
  | .LengthMismatch => .lengthMismatch
  | .ByteCountMismatch => .byteCountMismatch
  | .PaddingNotZero => .paddingNotZero
  | .BadExceptionCode => .badExceptionCode

/-- Only field and span projections, including the packed representation
of the values. Validation is performed by the translated decoder. -/
def reply (f : modbus.ReadFunction) (q : U16) (bytes : Bytes) :
    modbus.ReadResponse → Modbus.Response
  | .Exception fc code => .exception fc.val code
  | .Normal span =>
    let data := (bytes.drop span.start.val).take (span.end.val - span.start.val)
    .normal (match f with
      | .Coils => .readCoils ((Modbus.unpackBits data).take q.val)
      | .DiscreteInputs => .readDiscreteInputs ((Modbus.unpackBits data).take q.val)
      | .HoldingRegisters => .readHoldingRegisters (words16 data)
      | .InputRegisters => .readInputRegisters (words16 data))

def view (f : modbus.ReadFunction) (q : U16) (bytes : Bytes) :
    core.result.Result modbus.ReadResponse modbus.ResponseError →
      Except Modbus.ResponseError Modbus.Response
  | .Ok r => .ok (reply f q bytes r)
  | .Err e => .error (error e)

theorem read_bytes_spec (f : modbus.ReadFunction) (q : U16) :
    ∃ n, modbus.read_bytes f q = ok n ∧ n.val = count f q.val :=
  ModbusEffect.read_bytes_effect f q

theorem read_exception_code_spec (code : U8) :
    modbus.read_exception_code code = ok (codeOk code.val) :=
  ModbusEffect.read_exception_code_effect code

/-- The decoder's code check is the spec's: a code of the [APP] 7 table
that a server may give a read (`Modbus.Request.raises`). -/
theorem codeOk_iff (f : modbus.ReadFunction) (range : modbus.ReadRange) (code : U8) :
    codeOk code.val = true ↔ ∃ x, Modbus.ExceptionCode.ofByte? code = some x ∧
      (ModbusReadEmit.request f range).raises x = true := by
  have h5 : (ModbusReadEmit.request f range).raises .acknowledge = false := by cases f <;> rfl
  have h8 : (ModbusReadEmit.request f range).raises .memoryParityError = false := by
    cases f <;> rfl
  constructor
  · intro h
    simp only [codeOk, ModbusEffect.readExceptionCodeOk, decide_eq_true_eq] at h
    rcases h with h | h | h | h | h | h | h
    · exact ⟨.illegalFunction, by simp [Modbus.ExceptionCode.ofByte?, h], by cases f <;> rfl⟩
    · exact ⟨.illegalDataAddress, by simp [Modbus.ExceptionCode.ofByte?, h], by cases f <;> rfl⟩
    · exact ⟨.illegalDataValue, by simp [Modbus.ExceptionCode.ofByte?, h], by cases f <;> rfl⟩
    · exact ⟨.serverDeviceFailure, by simp [Modbus.ExceptionCode.ofByte?, h], by cases f <;> rfl⟩
    · exact ⟨.serverDeviceBusy, by simp [Modbus.ExceptionCode.ofByte?, h], by cases f <;> rfl⟩
    · exact ⟨.gatewayPathUnavailable, by simp [Modbus.ExceptionCode.ofByte?, h],
        by cases f <;> rfl⟩
    · exact ⟨.gatewayTargetDeviceFailedToRespond, by simp [Modbus.ExceptionCode.ofByte?, h],
        by cases f <;> rfl⟩
  · rintro ⟨x, hx, hr⟩
    unfold Modbus.ExceptionCode.ofByte? at hx
    split at hx
    all_goals first
      | (cases hx; done)
      | (simp only [Option.some.injEq] at hx
         subst hx
         simp_all [codeOk, ModbusEffect.readExceptionCodeOk])

theorem read_padding_spec (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    modbus.read_padding f q bytes = ok (padding f q.val bytes.val) :=
  ModbusEffect.read_padding_effect f q bytes

theorem read_normal_spec (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    ∃ r, modbus.read_normal f q bytes = ok r ∧
      view f q bytes.val r =
        (Modbus.decodeNormal (ModbusReadEmit.request f (ModbusEffect.rangeOf 0#u16 q))
          bytes.val (bytes.val.drop 1)).map .normal := by
  have hstart : (ModbusHeader.word (ModbusEffect.rangeOf 0#u16 q).start).val = 0 := by
    rw [ModbusEffect.rangeOf_start]; simp [ModbusHeader.word, ModbusEffect.word16, Pz.be16_from_to]
  have hqty : (ModbusHeader.word (ModbusEffect.rangeOf 0#u16 q).quantity).val = q.val := by
    rw [ModbusEffect.rangeOf_quantity]; simp [ModbusHeader.word, ModbusEffect.word16, Pz.be16_from_to]
  obtain ⟨r, hr, hout⟩ := ModbusEffect.read_normal_effect f q bytes
  refine ⟨r, hr, ?_⟩
  cases hout with
  | tooShort h2 =>
    match hlist : bytes.val, h2 with
    | [], _ | [_], _ =>
      cases f <;> simp [view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode]
  | byteCountMismatch fc bc vals hlist hbc =>
    cases f <;> simp [hlist, view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
      hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
      ModbusEffect.readByteCount] at hbc ⊢
    all_goals first
      | simp [hbc]
      | (have hbc' : bc.val ≠ 2 * q.val := by omega
         simp [hbc'])
  | lengthMismatch fc bc vals hlist hbc hlen =>
    cases f <;> simp [hlist, view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
      hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
      ModbusEffect.readByteCount, hbc, Nat.mul_comm] at hlen ⊢
    all_goals split_ifs; simp_all
  | paddingNotZero fc bc vals hlist hbc hlen hpad =>
    cases f with
    | HoldingRegisters | InputRegisters =>
      simp [ModbusEffect.readPaddingOk] at hpad
    | Coils =>
      have hbits : vals.length = (q.val + 7) / 8 := hlen.trans hbc
      have hspecpad : Modbus.paddingZero vals q.val = false := by
        rw [← ModbusReadSpec.bit_padding_match q.val fc bc vals hbits]
        simp only [ModbusEffect.readPaddingOk, hlist] at hpad
        exact hpad
      simp [hlist, view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
        ModbusEffect.readByteCount, hbits, hbc, hspecpad]
    | DiscreteInputs =>
      have hbits : vals.length = (q.val + 7) / 8 := hlen.trans hbc
      have hspecpad : Modbus.paddingZero vals q.val = false := by
        rw [← ModbusReadSpec.bit_padding_match q.val fc bc vals hbits]
        simp only [ModbusEffect.readPaddingOk, hlist] at hpad
        exact hpad
      simp [hlist, view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
        ModbusEffect.readByteCount, hbits, hbc, hspecpad]
  | normal fc bc vals span hlist hbc hlen hpad hspan =>
    cases f with
    | Coils =>
      have hbits : vals.length = (q.val + 7) / 8 := hlen.trans hbc
      have hspecpad : Modbus.paddingZero vals q.val = true := by
        rw [← ModbusReadSpec.bit_padding_match q.val fc bc vals hbits]
        simp only [ModbusEffect.readPaddingOk, hlist] at hpad
        exact hpad
      have htake : vals.take ((q.val + 7) / 8) = vals := by rw [← hbits]; exact List.take_length
      simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
        ModbusEffect.readByteCount, hspan.start_eq, hspan.end_eq, hlist, hbits, hspecpad, hbc, htake]
    | DiscreteInputs =>
      have hbits : vals.length = (q.val + 7) / 8 := hlen.trans hbc
      have hspecpad : Modbus.paddingZero vals q.val = true := by
        rw [← ModbusReadSpec.bit_padding_match q.val fc bc vals hbits]
        simp only [ModbusEffect.readPaddingOk, hlist] at hpad
        exact hpad
      have htake : vals.take ((q.val + 7) / 8) = vals := by rw [← hbits]; exact List.take_length
      simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
        ModbusEffect.readByteCount, hspan.start_eq, hspan.end_eq, hlist, hbits, hspecpad, hbc, htake]
    | HoldingRegisters =>
      have hbc' : bc.val = 2 * q.val := by simpa only [ModbusEffect.readByteCount, Nat.mul_comm] using hbc
      have hregs : Modbus.regsOf vals = some (words16 vals) :=
        ModbusReadSpec.regs_words vals (by omega)
      have htake : vals.take (2 * q.val) = vals := by
        rw [show 2 * q.val = vals.length by omega]; exact List.take_length
      simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode,
        hspan.start_eq, hspan.end_eq, hlist, hbc', hlen, hregs, htake]
    | InputRegisters =>
      have hbc' : bc.val = 2 * q.val := by simpa only [ModbusEffect.readByteCount, Nat.mul_comm] using hbc
      have hregs : Modbus.regsOf vals = some (words16 vals) :=
        ModbusReadSpec.regs_words vals (by omega)
      have htake : vals.take (2 * q.val) = vals := by
        rw [show 2 * q.val = vals.length by omega]; exact List.take_length
      simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request,
        hstart, hqty, ModbusReadSpec.request, ModbusRead.functionCode,
        hspan.start_eq, hspan.end_eq, hlist, hbc', hlen, hregs, htake]

theorem request_valid (f : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ r, modbus.validate_read f range = ok r ∧
      (match Modbus.decodeRequest (Modbus.encodeRequest (ModbusReadEmit.request f range)) with
        | .ok decoded => decoded == ModbusReadEmit.request f range
        | .error _ => false) = (match r with | .Ok _ => true | .Err _ => false) := by
  obtain ⟨r, hr, hv⟩ := ModbusRead.validate_read_spec f range
  refine ⟨r, hr, ?_⟩
  simp only [ModbusReadEmit.request]
  rw [ModbusReadSpec.decode_encoded _ _ _ (ModbusReadEmit.codes f)
    (by have := (ModbusHeader.word range.start).hmax; scalar_tac)
    (by have := (ModbusHeader.word range.quantity).hmax; scalar_tac)]
  cases r with
  | Err e =>
    cases e <;> simp [ModbusRead.view] at hv ⊢
    all_goals rw [← hv]
  | Ok found =>
    have heq := ModbusReadSpec.fields_result hv.symm
    simp [ModbusRead.view] at hv
    simp [← hv, heq]

private theorem readCodeByte_val (f : modbus.ReadFunction) :
    (ModbusEffect.readCodeByte f).val = (ModbusReadEmit.request f range).functionCode := by
  cases f <;> rfl

theorem read_response_spec (f : modbus.ReadFunction) (range : modbus.ReadRange)
    (bytes : Slice U8) :
    ∃ r, modbus.read_response f range bytes = ok r ∧
      view f (ModbusHeader.word range.quantity) bytes.val r =
        Modbus.decodeResponse (ModbusReadEmit.request f range) bytes.val := by
  obtain ⟨valid, hv, hspecvalid⟩ := request_valid f range
  obtain ⟨r, hr, hout⟩ := ModbusEffect.read_response_effect f range bytes
  refine ⟨r, hr, ?_⟩
  conv in (Modbus.decodeResponse _ _) =>
    change (if !(match Modbus.decodeRequest (Modbus.encodeRequest (ModbusReadEmit.request f range)) with
      | .ok decoded => decoded == ModbusReadEmit.request f range
      | .error _ => false) then Except.error Modbus.ResponseError.invalidRequest else _)
  rw [hspecvalid]
  have hfc : (ModbusReadEmit.request f range).functionCode = ModbusRead.functionCode f := by
    cases f <;> rfl
  have hrc : (ModbusEffect.readCodeByte f).val = ModbusRead.functionCode f := by
    cases f <;> rfl
  cases hout with
  | invalidRequest e herr =>
    have hve : valid = .Err e := by simpa only [ok.injEq] using hv.symm.trans herr
    subst hve
    simp [view, error]
  | empty hok hlist =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    simp [hlist, view, error]
  | pduTooLong code rest hok hlist hlong =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    have hspec : Modbus.maxPduLength ≤ rest.length := by
      rw [hlist] at hlong; simp [Modbus.maxPduLength] at hlong ⊢; omega
    simp [hlist, view, error, hspec]
  | normal code rest _ hok hlist hlong hnorm hrun =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    obtain ⟨r', hr', heq⟩ := read_normal_spec f (ModbusHeader.word range.quantity) bytes
    have hrr : r = r' := by simpa only [ok.injEq] using hrun.symm.trans hr'
    subst hrr
    rw [heq]
    have hstart : (ModbusHeader.word (ModbusEffect.rangeOf 0#u16 (ModbusHeader.word range.quantity)).start).val = 0 := by
      rw [ModbusEffect.rangeOf_start]; simp [ModbusHeader.word, ModbusEffect.word16, Pz.be16_from_to]
    have hqty : (ModbusHeader.word (ModbusEffect.rangeOf 0#u16 (ModbusHeader.word range.quantity)).quantity).val =
        (ModbusHeader.word range.quantity).val := by
      rw [ModbusEffect.rangeOf_quantity]; simp [ModbusHeader.word, ModbusEffect.word16, Pz.be16_from_to]
    have hcodeval : code.val = (ModbusReadEmit.request f range).functionCode := by
      rw [hnorm, hrc, hfc]
    have hrest' : ¬ Modbus.maxPduLength ≤ rest.length := by
      unfold Modbus.maxPduLength; rw [hlist] at hlong; simp at hlong; omega
    simp only [hlist, List.drop_succ_cons, List.drop_zero, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hcodeval]
    simp only [ModbusReadEmit.request, hstart, hqty]
    rw [ModbusReadSpec.normal_address (ModbusRead.functionCode f)
      (ModbusHeader.word range.start).val (ModbusHeader.word range.quantity).val _ _ (ModbusReadEmit.codes f)]
    simp [hrest']
  | exceptionOk code exc hok hlist heval hgood =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    have heval' : code.val = Modbus.exceptionFunctionCode (ModbusReadEmit.request f range).functionCode := by
      rw [heval, hrc, hfc]; rfl
    obtain ⟨x, hx, hraises⟩ := (codeOk_iff f range exc).mp hgood
    simp [hlist, view, reply, heval', hx, hraises, Modbus.exceptionFunctionCode,
      Modbus.maxPduLength]
  | badExceptionCode code exc hok hlist heval hbad =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    have heval' : code.val = Modbus.exceptionFunctionCode (ModbusReadEmit.request f range).functionCode := by
      rw [heval, hrc, hfc]; rfl
    cases hx : Modbus.ExceptionCode.ofByte? exc with
    | none =>
      simp [hlist, view, error, heval', hx, Modbus.exceptionFunctionCode, Modbus.maxPduLength]
    | some x =>
      have hraises : (ModbusReadEmit.request f range).raises x = false := by
        cases hb : (ModbusReadEmit.request f range).raises x with
        | false => rfl
        | true =>
          have hgood : ModbusEffect.readExceptionCodeOk exc.val = true :=
            (codeOk_iff f range exc).mpr ⟨x, hx, hb⟩
          rw [hgood] at hbad; cases hbad
      simp [hlist, view, error, heval', hx, hraises, Modbus.exceptionFunctionCode,
        Modbus.maxPduLength]
  | exceptionBadLen code rest hok hlist hlong heval htwo =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    have heval' : code.val = Modbus.exceptionFunctionCode (ModbusReadEmit.request f range).functionCode := by
      rw [heval, hrc, hfc]; rfl
    cases rest with
    | nil =>
      simp [hlist, view, error, heval', Modbus.exceptionFunctionCode, Modbus.maxPduLength]
    | cons exc tail =>
      cases tail with
      | nil => exact False.elim (htwo rfl)
      | cons x xs =>
        have hspec : ¬ Modbus.maxPduLength ≤ xs.length + 1 + 1 := by
          rw [hlist] at hlong; simp [Modbus.maxPduLength] at hlong ⊢; omega
        simp [hlist, view, error, hspec, heval', Modbus.exceptionFunctionCode]
  | unexpectedFc code rest hok hlist hlong hnorm hne =>
    have hve : valid = .Ok range := by simpa only [ok.injEq] using hv.symm.trans hok
    subst hve
    have hnval : code.val ≠ (ModbusReadEmit.request f range).functionCode := by
      intro h; apply hnorm; apply UScalar.eq_of_val_eq; omega
    have heval : code.val ≠ Modbus.exceptionFunctionCode (ModbusReadEmit.request f range).functionCode := by
      rw [Modbus.exceptionFunctionCode, hfc, ← hrc]; exact hne
    have hspec : ¬ Modbus.maxPduLength ≤ rest.length := by
      rw [hlist] at hlong; simp [Modbus.maxPduLength] at hlong ⊢; omega
    simp [hlist, view, error, hspec, hnval, heval]

theorem response_clone (r : modbus.ReadResponse) :
    modbus.ReadResponse.Insts.CoreCloneClone.clone r = ok r := rfl

theorem error_clone (e : modbus.ResponseError) :
    modbus.ResponseError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_bytes_spec
#print axioms read_exception_code_spec
#print axioms codeOk_iff
#print axioms read_padding_spec
#print axioms read_normal_spec
#print axioms request_valid
#print axioms read_response_spec

end ModbusReadResponse
