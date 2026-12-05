import ModbusProofs.Lemmas.ReadEmit
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusReadResponse

def count (f : modbus.ReadFunction) (q : Nat) : Nat :=
  match f with
  | .Coils | .DiscreteInputs => (q + 7) / 8
  | .HoldingRegisters | .InputRegisters => q * 2

def padding (f : modbus.ReadFunction) (q : Nat) (bytes : Bytes) : Bool :=
  match f with
  | .HoldingRegisters | .InputRegisters => true
  | _ => if q % 8 = 0 then true else
      match bytes.getLast? with
      | none => true
      | some b => decide (b.val / 2 ^ (q % 8) = 0)

def error : modbus.ResponseError → Modbus.ResponseError
  | .InvalidRequest => .invalidRequest
  | .PduTooLong => .pduTooLong
  | .UnexpectedFunctionCode => .unexpectedFunctionCode
  | .LengthMismatch => .lengthMismatch
  | .ByteCountMismatch => .byteCountMismatch
  | .PaddingNotZero => .paddingNotZero
  | .BadExceptionCode => .badExceptionCode

/-- The exception codes a server may give a read of a primary table: the
Error rows of [APP] 6.1-6.4 (01-04), busy ([TCP] 4.4.2.2) and the gateway
codes ([APP] 7). -/
def codeOk (code : Nat) : Bool :=
  decide (code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 6 ∨ code = 10 ∨ code = 11)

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
    ∃ n, modbus.read_bytes f q = ok n ∧ n.val = count f q.val := by
  have hc : (UScalar.cast .Usize q).val = q.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    have := q.hmax
    scalar_tac
  have hq := q.hmax
  cases f <;> unfold modbus.read_bytes <;> simp only [lift, bind_ok]
  all_goals first
    | (obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (core.num.Usize.div_ceil.spec
        (UScalar.cast .Usize q) 8#usize (by decide))
       refine ⟨n, hn, ?_⟩
       rw [hnv, hc, Nat.ceilDiv_eq_add_pred_div]
       rfl)
    | (obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.mul_spec
        (x := UScalar.cast .Usize q) (y := 2#usize) (by rw [hc]; scalar_tac))
       exact ⟨n, hn, by simpa only [count, hc, UScalar.ofNatCore_val_eq] using hnv⟩)

theorem read_exception_code_spec (code : U8) :
    modbus.read_exception_code code = ok (codeOk code.val) := by
  unfold modbus.read_exception_code codeOk
  by_cases hz : code = 0#u8
  · simp [hz]
  · have hzv : code.val ≠ 0 := by intro h; exact hz (UScalar.eq_of_val_eq h)
    simp only [hz, ↓reduceIte]
    by_cases hs : code ≤ 4#u8
    · have hsv : code.val ≤ 4 := hs
      simp only [hs, ↓reduceIte, ok.injEq]
      symm
      apply decide_eq_true
      omega
    · have hsv : ¬code.val ≤ 4 := hs
      simp only [hs, ↓reduceIte, ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | h) <;> have := congrArg UScalar.val h <;> simp_all
      · intro h
        rcases h with h | h | h | h | h | h | h <;> try omega
        · exact Or.inl (Or.inl (UScalar.eq_of_val_eq h))
        · exact Or.inl (Or.inr (UScalar.eq_of_val_eq h))
        · exact Or.inr (UScalar.eq_of_val_eq h)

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
    simp only [codeOk, decide_eq_true_eq] at h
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
         simp_all [codeOk])

theorem read_padding_spec (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    modbus.read_padding f q bytes = ok (padding f q.val bytes.val) := by
  cases f <;> unfold modbus.read_padding padding
  all_goals try rfl
  all_goals
    obtain ⟨used, hu, huv⟩ := Library.ok_of_spec (U16.rem_spec q
      (y := 8#u16) (by decide))
    have huv' : used.val = q.val % 8 := by simpa using huv
    rw [hu]
    simp only [bind_ok]
    by_cases hz : used = 0#u16
    · have hzv : q.val % 8 = 0 := by simpa [huv'] using congrArg UScalar.val hz
      simp [hz, hzv]
    · have hnz : q.val % 8 ≠ 0 := by
        intro h; exact hz (UScalar.eq_of_val_eq (by simpa [huv'] using h))
      simp only [hz, ↓reduceIte, last_byte_spec, bind_ok]
      cases hl : bytes.val.getLast? with
      | none => simp [hnz]
      | some last =>
        have hsmall : used.val < 8 := by rw [huv']; omega
        obtain ⟨shifted, hs, hsv⟩ := Library.ok_of_spec
          (U8.ShiftRight_spec last used hsmall)
        simp only [hnz, ↓reduceIte]
        change (do let i ← last >>> used; ok (decide (i = 0#u8))) = _
        rw [hs]
        have hshift : shifted.val = last.val / 2 ^ (q.val % 8) := by
          rw [hsv.1, Nat.shiftRight_eq_div_pow, huv']
        change Std.bind (ok shifted) (fun i => ok (decide (i = 0#u8))) = _
        rw [bind_ok]
        have hzero : (shifted = 0#u8) ↔ last.val / 2 ^ (q.val % 8) = 0 := by
          constructor
          · intro h; have hv := congrArg UScalar.val h; simpa [hshift] using hv
          · intro h; apply UScalar.eq_of_val_eq; simpa [hshift] using h
        simp only [hzero]

theorem read_normal_spec (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    ∃ r, modbus.read_normal f q bytes = ok r ∧
      view f q bytes.val r =
        (Modbus.decodeNormal (ModbusReadEmit.request f
          ⟨core.num.U16.to_be_bytes 0#u16, core.num.U16.to_be_bytes q⟩)
          bytes.val (bytes.val.drop 1)).map .normal := by
  unfold modbus.read_normal
  rw [byte_at_spec]
  cases hlist : bytes.val with
  | nil =>
    cases f <;> simp [hlist, view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request, Pz.be16_from_to,
      ModbusReadSpec.request, ModbusRead.functionCode]
  | cons fc rest =>
    cases rest with
    | nil =>
      cases f <;> simp [hlist, view, error, Except.map, Modbus.decodeNormal, ModbusReadEmit.request, Pz.be16_from_to,
        ModbusReadSpec.request, ModbusRead.functionCode]
    | cons bc vals =>
      obtain ⟨expected, he, hev⟩ := read_bytes_spec f q
      have hcast : (UScalar.cast .Usize bc).val = bc.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := bc.hmax
        scalar_tac
      have hbound : 2 + bc.val ≤ Usize.max := by
        have := bc.hmax
        scalar_tac
      obtain ⟨total, ht, htv⟩ := Library.ok_of_spec (Usize.add_spec
        (x := 2#usize) (y := UScalar.cast .Usize bc) (by rw [hcast]; exact hbound))
      simp only [bind_ok, lift, he]
      have hbidx : (fc :: bc :: vals)[(1#usize).val]? = some bc := by simp
      rw [hbidx]
      dsimp only
      have hce : (UScalar.cast .Usize bc = expected) ↔ bc.val = count f q.val := by
        constructor
        · intro h; have hv := congrArg UScalar.val h; omega
        · intro h; apply UScalar.eq_of_val_eq; omega
      by_cases hcount : bc.val = count f q.val
      · have hsame : UScalar.cast .Usize bc = expected := hce.mpr hcount
        rw [hsame] at ht
        have hno : (expected != expected) = false := by simp
        simp only [hsame, hno, Bool.false_eq_true, ↓reduceIte]
        rw [ht]
        have hlen : (Slice.len bytes).val = 2 + vals.length := by simp [hlist]; omega
        have htv' : total.val = 2 + bc.val := by
          simpa only [hcast, show (2#usize).val = 2 by rfl] using htv
        simp only [bind_ok]
        by_cases hvalcount : vals.length = bc.val
        · have heq : Slice.len bytes = total := UScalar.eq_of_val_eq (by omega)
          have hcheck : (Slice.len bytes != total) = false := by simp [heq]
          rw [hcheck, read_padding_spec]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          have hdata : (bytes.val.drop 2).take ((Slice.len bytes).val - 2) = vals := by
            rw [hlist]
            simp [hlen]
          cases f with
          | Coils =>
            have hbits : vals.length = (q.val + 7) / 8 := by
              simpa only [count] using hvalcount.trans hcount
            have hpad : padding .Coils q.val bytes.val = Modbus.paddingZero vals q.val := by
              rw [← ModbusReadSpec.bit_padding_match q.val fc bc vals hbits]
              simp only [padding, hlist]
              cases hget : (fc :: bc :: vals).getLast? <;> simp
            cases hp : padding .Coils q.val bytes.val with
            | false =>
              have hspecpad : Modbus.paddingZero vals q.val = false := by
                rw [← hpad]; exact hp
              have hbc : bc.val = (q.val + 7) / 8 := by omega
              refine ⟨.Err .PaddingNotZero, by simp, ?_⟩
              simp [view, error, Except.map, Modbus.decodeNormal,
                ModbusReadEmit.request, Pz.be16_from_to, ModbusReadSpec.request, ModbusRead.functionCode,
                Modbus.ceil8, hbits, hspecpad, hbc]
            | true =>
              have hspecpad : Modbus.paddingZero vals q.val = true := by
                rw [← hpad]; exact hp
              have hbc : bc.val = (q.val + 7) / 8 := by omega
              have htake : vals.take ((q.val + 7) / 8) = vals := by
                rw [← hbits]
                exact List.take_length
              refine ⟨.Ok (.Normal ⟨2#usize, Slice.len bytes⟩), by simp, ?_⟩
              simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request, Pz.be16_from_to,
                ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
                hlist, hbits, hspecpad, hbc, htake]
          | DiscreteInputs =>
            have hbits : vals.length = (q.val + 7) / 8 := by
              simpa only [count] using hvalcount.trans hcount
            have hpad : padding .DiscreteInputs q.val bytes.val = Modbus.paddingZero vals q.val := by
              rw [← ModbusReadSpec.bit_padding_match q.val fc bc vals hbits]
              simp only [padding, hlist]
              cases hget : (fc :: bc :: vals).getLast? <;> simp
            cases hp : padding .DiscreteInputs q.val bytes.val with
            | false =>
              have hspecpad : Modbus.paddingZero vals q.val = false := by
                rw [← hpad]; exact hp
              have hbc : bc.val = (q.val + 7) / 8 := by omega
              refine ⟨.Err .PaddingNotZero, by simp, ?_⟩
              simp [view, error, Except.map, Modbus.decodeNormal,
                ModbusReadEmit.request, Pz.be16_from_to, ModbusReadSpec.request, ModbusRead.functionCode,
                Modbus.ceil8, hbits, hspecpad, hbc]
            | true =>
              have hspecpad : Modbus.paddingZero vals q.val = true := by
                rw [← hpad]; exact hp
              have hbc : bc.val = (q.val + 7) / 8 := by omega
              have htake : vals.take ((q.val + 7) / 8) = vals := by
                rw [← hbits]
                exact List.take_length
              refine ⟨.Ok (.Normal ⟨2#usize, Slice.len bytes⟩), by simp, ?_⟩
              simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request, Pz.be16_from_to,
                ModbusReadSpec.request, ModbusRead.functionCode, Modbus.ceil8,
                hlist, hbits, hspecpad, hbc, htake]
          | HoldingRegisters =>
            have hbc : bc.val = 2 * q.val := by simpa only [count, Nat.mul_comm] using hcount
            have hregs : Modbus.regsOf vals = some (words16 vals) :=
              ModbusReadSpec.regs_words vals (by omega)
            have htake : vals.take (2 * q.val) = vals := by
              rw [show 2 * q.val = vals.length by omega]
              exact List.take_length
            refine ⟨.Ok (.Normal ⟨2#usize, Slice.len bytes⟩), by simp [padding], ?_⟩
            simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request, Pz.be16_from_to,
              ModbusReadSpec.request, ModbusRead.functionCode, hlist, hbc, hvalcount, hregs, htake]
          | InputRegisters =>
            have hbc : bc.val = 2 * q.val := by simpa only [count, Nat.mul_comm] using hcount
            have hregs : Modbus.regsOf vals = some (words16 vals) :=
              ModbusReadSpec.regs_words vals (by omega)
            have htake : vals.take (2 * q.val) = vals := by
              rw [show 2 * q.val = vals.length by omega]
              exact List.take_length
            refine ⟨.Ok (.Normal ⟨2#usize, Slice.len bytes⟩), by simp [padding], ?_⟩
            simp [view, reply, Except.map, Modbus.decodeNormal, ModbusReadEmit.request, Pz.be16_from_to,
              ModbusReadSpec.request, ModbusRead.functionCode, hlist, hbc, hvalcount, hregs, htake]
        · have hneq : Slice.len bytes ≠ total := by
            intro e; have hv := congrArg UScalar.val e; omega
          have hcheck : (Slice.len bytes != total) = true := by simp [hneq]
          rw [hcheck]
          refine ⟨.Err .LengthMismatch, rfl, ?_⟩
          have hvalcount' : vals.length ≠ count f q.val := by omega
          cases f <;> simp [view, error, Except.map, Modbus.decodeNormal,
            ModbusReadEmit.request, Pz.be16_from_to, ModbusReadSpec.request, ModbusRead.functionCode,
            Modbus.ceil8, count, hcount, Nat.mul_comm]
          all_goals split_ifs <;> simp_all [count, Nat.mul_comm]
      · have hdiff : UScalar.cast .Usize bc ≠ expected := fun h => hcount (hce.mp h)
        have hyes : (UScalar.cast .Usize bc != expected) = true := by simp [hdiff]
        simp only [hyes, ↓reduceIte]
        refine ⟨.Err .ByteCountMismatch, rfl, ?_⟩
        cases f <;> simp [view, error, Except.map, Modbus.decodeNormal,
          ModbusReadEmit.request, Pz.be16_from_to, ModbusReadSpec.request, ModbusRead.functionCode,
          Modbus.ceil8, count] at hcount ⊢
        all_goals first
          | simp [hcount]
          | (have hbc : bc.val ≠ 2 * q.val := by omega
             simp [hbc])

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

theorem read_response_spec (f : modbus.ReadFunction) (range : modbus.ReadRange)
    (bytes : Slice U8) :
    ∃ r, modbus.read_response f range bytes = ok r ∧
      view f (ModbusHeader.word range.quantity) bytes.val r =
        Modbus.decodeResponse (ModbusReadEmit.request f range) bytes.val := by
  obtain ⟨valid, hv, hspecvalid⟩ := request_valid f range
  unfold modbus.read_response
  rw [hv, bind_ok]
  conv in (Modbus.decodeResponse _ _) =>
    change (if !(match Modbus.decodeRequest (Modbus.encodeRequest (ModbusReadEmit.request f range)) with
      | .ok decoded => decoded == ModbusReadEmit.request f range
      | .error _ => false) then Except.error Modbus.ResponseError.invalidRequest else _)
  rw [hspecvalid]
  cases valid with
  | Err e =>
    refine ⟨.Err .InvalidRequest, rfl, ?_⟩
    simp [view, error]
  | Ok found =>
    rw [byte_at_spec]
    cases hlist : bytes.val with
    | nil =>
      refine ⟨.Err .LengthMismatch, by simp, ?_⟩
      simp [view, error]
    | cons code rest =>
      simp only [bind_ok, show (code :: rest)[(0#usize).val]? = some code by simp]
      have hlen : (Slice.len bytes).val = 1 + rest.length := by simp [hlist, Nat.add_comm]
      by_cases hlong : 253 < bytes.val.length
      · have hnative : Slice.len bytes > modbus.MAX_PDU := by
          unfold modbus.MAX_PDU
          change (Slice.len bytes).val > 253
          simpa [hlist] using hlong
        simp only [hnative, ↓reduceIte]
        refine ⟨.Err .PduTooLong, rfl, ?_⟩
        have hspec : (code :: rest).length > Modbus.maxPduLength := by
          simpa only [Modbus.maxPduLength, hlist] using hlong
        simp only [view, error]
        simp only [hspec, ↓reduceIte]
        rfl
      · have hnative : ¬ Slice.len bytes > modbus.MAX_PDU := by
          unfold modbus.MAX_PDU
          change ¬ (Slice.len bytes).val > 253
          simpa [hlist] using hlong
        simp only [hnative, ↓reduceIte, ModbusReadEmit.read_code_spec, bind_ok]
        have hspecshort : ¬(code :: rest).length > Modbus.maxPduLength := by
          simpa only [Modbus.maxPduLength, hlist] using hlong
        have hfc : (ModbusReadEmit.request f range).functionCode =
            ModbusRead.functionCode f := by cases f <;> rfl
        have hcode : code = Wire.byte (ModbusRead.functionCode f) ↔
            code.val = (ModbusReadEmit.request f range).functionCode := by
          rw [hfc]
          constructor
          · intro h
            rw [h, Wire.byte_val]
            rcases ModbusReadEmit.codes f with h | h | h | h <;> simp [h]
          · intro h
            apply UScalar.eq_of_val_eq
            rw [Wire.byte_val]
            rcases ModbusReadEmit.codes f with he | he | he | he <;> simp [he] at h ⊢
            all_goals exact h
        by_cases hnormal : code = Wire.byte (ModbusRead.functionCode f)
        · simp only [hnormal, ↓reduceIte, ModbusHeader.get_eq, bind_ok]
          obtain ⟨r, hr, heq⟩ := read_normal_spec f (ModbusHeader.word range.quantity) bytes
          refine ⟨r, hr, ?_⟩
          rw [hlist] at heq
          rw [hnormal] at heq
          rw [heq]
          have hrest : rest.length < 253 := by simp [hlist] at hlong; omega
          have hval : (Wire.byte (ModbusRead.functionCode f)).val = ModbusRead.functionCode f := by
            rw [Wire.byte_val]
            rcases ModbusReadEmit.codes f with h | h | h | h <;> simp [h]
          simp only [hval, hfc, ↓reduceIte]
          simp only [ModbusReadEmit.request, Pz.be16_from_to]
          rw [ModbusReadSpec.normal_address (ModbusRead.functionCode f)
            (ModbusHeader.word range.start).val (ModbusHeader.word range.quantity).val _ _ (ModbusReadEmit.codes f)]
          have hrest' : ¬ Modbus.maxPduLength ≤ rest.length := by
            unfold Modbus.maxPduLength
            omega
          rw [hnormal] at hspecshort
          split_ifs <;> simp_all
        · simp only [hnormal, ↓reduceIte]
          have hval : (Wire.byte (ModbusRead.functionCode f)).val = ModbusRead.functionCode f := by
            rw [Wire.byte_val]
            rcases ModbusReadEmit.codes f with h | h | h | h <;> simp [h]
          obtain ⟨exceptionFc, hadd, haddv⟩ := Library.ok_of_spec (U8.add_spec
            (x := Wire.byte (ModbusRead.functionCode f)) (y := 128#u8)
            (by rw [hval]; rcases ModbusReadEmit.codes f with h | h | h | h <;> rw [h] <;> scalar_tac))
          rw [hadd, bind_ok]
          have hfcval : exceptionFc.val = Modbus.exceptionFunctionCode
              (ModbusReadEmit.request f range).functionCode := by
            simpa only [hval, hfc, Modbus.exceptionFunctionCode,
              show (128#u8).val = 128 by rfl] using haddv
          have hexc : code = exceptionFc ↔ code.val =
              Modbus.exceptionFunctionCode (ModbusReadEmit.request f range).functionCode := by
            constructor
            · intro h; rw [h, hfcval]
            · intro h; apply UScalar.eq_of_val_eq; rw [hfcval]; exact h
          by_cases hexception : code = exceptionFc
          · have hyes : (code != exceptionFc) = false := by simp [hexception]
            rw [hyes]
            have hnval : code.val ≠ (ModbusReadEmit.request f range).functionCode :=
              fun h => hnormal (hcode.mpr h)
            have heval : code.val = Modbus.exceptionFunctionCode
                (ModbusReadEmit.request f range).functionCode := hexc.mp hexception
            by_cases htwo : rest.length = 1
            · cases rest with
              | nil => simp at htwo
              | cons exception tail =>
                cases tail with
                | nil =>
                  have hlen2val : (Slice.len bytes).val = 2 := by simpa using hlen
                  have hlen2 : bytes.len = 2#usize := UScalar.eq_of_val_eq hlen2val
                  have hcheck : (bytes.len != 2#usize) = false := by simp [hlen2]
                  rw [hcheck, byte_at_spec]
                  have hbidx : bytes.val[(1#usize).val]? = some exception := by simp [hlist]
                  simp only [hbidx, bind_ok, read_exception_code_spec]
                  -- [APP] 4.1, 7: a code of the table that a server may give
                  -- this read; any other is an incorrect format.
                  by_cases hgood : codeOk exception.val = true
                  · simp only [hgood, ↓reduceIte]
                    refine ⟨.Ok (.Exception code exception), rfl, ?_⟩
                    obtain ⟨x, hx, hr⟩ := (codeOk_iff f range exception).mp hgood
                    simp [view, reply, heval, hx, hr, Modbus.exceptionFunctionCode,
                      Modbus.maxPduLength]
                  · simp only [hgood]
                    refine ⟨.Err .BadExceptionCode, rfl, ?_⟩
                    cases hx : Modbus.ExceptionCode.ofByte? exception with
                    | none =>
                      simp [view, error, heval, Modbus.exceptionFunctionCode,
                        Modbus.maxPduLength]
                    | some x =>
                      have hr : (ModbusReadEmit.request f range).raises x = false := by
                        cases hb : (ModbusReadEmit.request f range).raises x with
                        | false => rfl
                        | true => exact absurd ((codeOk_iff f range exception).mpr ⟨x, hx, hb⟩) hgood
                      simp [view, error, heval, hr, Modbus.exceptionFunctionCode,
                        Modbus.maxPduLength]
                | cons x xs => simp at htwo
            · have hnative2 : bytes.len ≠ 2#usize := by
                intro h
                have hv' : (Slice.len bytes).val = 2 := by simpa using congrArg UScalar.val h
                omega
              have hcheck : (bytes.len != 2#usize) = true := by simp [hnative2]
              rw [hcheck]
              refine ⟨.Err .LengthMismatch, rfl, ?_⟩
              cases rest with
              | nil =>
                simp only [view, error]
                split_ifs <;> simp_all
              | cons exception tail =>
                cases tail with
                | nil => exact False.elim (htwo rfl)
                | cons x xs =>
                  simp only [view, error]
                  split_ifs <;> simp_all
          · have hyes : (code != exceptionFc) = true := by simp [hexception]
            rw [hyes]
            refine ⟨.Err .UnexpectedFunctionCode, rfl, ?_⟩
            have hnval : code.val ≠ (ModbusReadEmit.request f range).functionCode :=
              fun h => hnormal (hcode.mpr h)
            have heval : code.val ≠ Modbus.exceptionFunctionCode
                (ModbusReadEmit.request f range).functionCode := fun h => hexception (hexc.mpr h)
            simp only [view, error]
            split_ifs <;> simp_all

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
