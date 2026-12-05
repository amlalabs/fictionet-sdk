import ModbusProofs.Effect.EncodeRead

/-! # Effect lemmas for read responses (`read_bytes`, `read_exception_code`,
`read_padding`, `read_normal`, `read_response`) -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusEffect

def readByteCount (f : modbus.ReadFunction) (q : Nat) : Nat :=
  match f with
  | .Coils | .DiscreteInputs => (q + 7) / 8
  | .HoldingRegisters | .InputRegisters => q * 2

def readPaddingOk (f : modbus.ReadFunction) (q : Nat) (bytes : Bytes) : Bool :=
  match f with
  | .HoldingRegisters | .InputRegisters => true
  | _ => if q % 8 = 0 then true else
      match bytes.getLast? with
      | none => true
      | some b => decide (b.val / 2 ^ (q % 8) = 0)

def readExceptionCodeOk (code : Nat) : Bool :=
  decide (code = 1 ∨ code = 2 ∨ code = 3 ∨ code = 4 ∨ code = 6 ∨ code = 10 ∨ code = 11)

theorem read_bytes_effect (f : modbus.ReadFunction) (q : U16) :
    ∃ n, modbus.read_bytes f q = ok n ∧ n.val = readByteCount f q.val := by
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
       exact ⟨n, hn, by simpa only [readByteCount, hc, UScalar.ofNatCore_val_eq] using hnv⟩)

theorem read_exception_code_effect (code : U8) :
    modbus.read_exception_code code = ok (readExceptionCodeOk code.val) := by
  unfold modbus.read_exception_code readExceptionCodeOk
  by_cases hz : code = 0#u8
  · simp [hz]
  · have hzv : code.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
    simp only [hz, ↓reduceIte]
    by_cases hs : code ≤ 4#u8
    · have hsv : code.val ≤ 4 := hs
      simp only [hs, ↓reduceIte, ok.injEq]
      symm
      apply decide_eq_true
      omega
    · have hsv : ¬ code.val ≤ 4 := hs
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

theorem read_padding_effect (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    modbus.read_padding f q bytes = ok (readPaddingOk f q.val bytes.val) := by
  cases f <;> unfold modbus.read_padding readPaddingOk
  all_goals try rfl
  all_goals
    obtain ⟨used, hu, huv⟩ := Library.ok_of_spec (U16.rem_spec q (y := 8#u16) (by decide))
    have huv' : used.val = q.val % 8 := by simpa using huv
    rw [hu]
    simp only [bind_ok]
    by_cases hz : used = 0#u16
    · have hzv : q.val % 8 = 0 := by simpa [huv'] using congrArg UScalar.val hz
      simp [hz, hzv]
    · have hnz : q.val % 8 ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by simpa [huv'] using h))
      simp only [hz, ↓reduceIte, last_byte_spec, bind_ok]
      cases hl : bytes.val.getLast? with
      | none => simp [hnz]
      | some last =>
        have hsmall : used.val < 8 := by rw [huv']; omega
        obtain ⟨shifted, hs, hsv⟩ := Library.ok_of_spec (U8.ShiftRight_spec last used hsmall)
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

/-- Outcome of `modbus.read_normal f q bytes`, describing the normal payload
span by its bounds rather than a native record literal. -/
inductive ReadNormalOutcome (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    core.result.Result modbus.ReadResponse modbus.ResponseError → Prop
  | tooShort :
      bytes.val.length < 2 →
      ReadNormalOutcome f q bytes (.Err .LengthMismatch)
  | byteCountMismatch (fc bc : U8) (vals : Bytes) :
      bytes.val = fc :: bc :: vals →
      bc.val ≠ readByteCount f q.val →
      ReadNormalOutcome f q bytes (.Err .ByteCountMismatch)
  | lengthMismatch (fc bc : U8) (vals : Bytes) :
      bytes.val = fc :: bc :: vals →
      bc.val = readByteCount f q.val →
      vals.length ≠ bc.val →
      ReadNormalOutcome f q bytes (.Err .LengthMismatch)
  | paddingNotZero (fc bc : U8) (vals : Bytes) :
      bytes.val = fc :: bc :: vals →
      bc.val = readByteCount f q.val →
      vals.length = bc.val →
      readPaddingOk f q.val bytes.val = false →
      ReadNormalOutcome f q bytes (.Err .PaddingNotZero)
  | normal (fc bc : U8) (vals : Bytes) (span : parse.Span) :
      bytes.val = fc :: bc :: vals →
      bc.val = readByteCount f q.val →
      vals.length = bc.val →
      readPaddingOk f q.val bytes.val = true →
      SpanIs span 2 bytes.val.length →
      ReadNormalOutcome f q bytes (.Ok (.Normal span))

theorem read_normal_effect (f : modbus.ReadFunction) (q : U16) (bytes : Slice U8) :
    ∃ r, modbus.read_normal f q bytes = ok r ∧ ReadNormalOutcome f q bytes r := by
  unfold modbus.read_normal
  rw [byte_at_spec]
  cases hlist : bytes.val with
  | nil =>
    exact ⟨.Err .LengthMismatch, by simp [hlist], .tooShort (by simp [hlist])⟩
  | cons fc rest =>
    cases rest with
    | nil =>
      exact ⟨.Err .LengthMismatch, by simp [hlist], .tooShort (by simp [hlist])⟩
    | cons bc vals =>
      obtain ⟨expected, he, hev⟩ := read_bytes_effect f q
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
      have hce : (UScalar.cast .Usize bc = expected) ↔ bc.val = readByteCount f q.val := by
        constructor
        · intro h; have hv := congrArg UScalar.val h; omega
        · intro h; apply UScalar.eq_of_val_eq; omega
      by_cases hcount : bc.val = readByteCount f q.val
      · have hsame : UScalar.cast .Usize bc = expected := hce.mpr hcount
        rw [hsame] at ht
        have hno : (expected != expected) = false := by simp
        simp only [hsame, hno, Bool.false_eq_true, ↓reduceIte]
        rw [ht, bind_ok]
        have hlen : (Slice.len bytes).val = 2 + vals.length := by simp [hlist]; omega
        have htv' : total.val = 2 + bc.val := by
          simpa only [hcast, show (2#usize).val = 2 by rfl] using htv
        by_cases hvalcount : vals.length = bc.val
        · have heq : Slice.len bytes = total := UScalar.eq_of_val_eq (by omega)
          have hcheck : (Slice.len bytes != total) = false := by simp [heq]
          rw [hcheck, read_padding_effect]
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          cases hp : readPaddingOk f q.val bytes.val with
          | false =>
            exact ⟨.Err .PaddingNotZero, by simp,
              .paddingNotZero fc bc vals hlist hcount hvalcount hp⟩
          | true =>
            simp only [↓reduceIte]
            exact ⟨_, rfl, .normal fc bc vals _ hlist hcount hvalcount hp ⟨rfl, rfl⟩⟩
        · have hneq : Slice.len bytes ≠ total := by
            intro e; have hv := congrArg UScalar.val e; omega
          have hcheck : (Slice.len bytes != total) = true := by simp [hneq]
          rw [hcheck]
          exact ⟨.Err .LengthMismatch, rfl, .lengthMismatch fc bc vals hlist hcount hvalcount⟩
      · have hdiff : UScalar.cast .Usize bc ≠ expected := fun h => hcount (hce.mp h)
        have hyes : (UScalar.cast .Usize bc != expected) = true := by simp [hdiff]
        simp only [hyes, ↓reduceIte]
        exact ⟨.Err .ByteCountMismatch, rfl, .byteCountMismatch fc bc vals hlist hcount⟩

/-- Outcome of `modbus.read_response f range bytes`. -/
inductive ReadResponseOutcome (f : modbus.ReadFunction) (range : modbus.ReadRange) (bytes : Slice U8) :
    core.result.Result modbus.ReadResponse modbus.ResponseError → Prop
  | invalidRequest (e : modbus.ReadError) :
      modbus.validate_read f range = ok (.Err e) →
      ReadResponseOutcome f range bytes (.Err .InvalidRequest)
  | empty :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = [] →
      ReadResponseOutcome f range bytes (.Err .LengthMismatch)
  | pduTooLong (code : U8) (rest : Bytes) :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = code :: rest →
      253 < bytes.val.length →
      ReadResponseOutcome f range bytes (.Err .PduTooLong)
  | normal (code : U8) (rest : Bytes) (r : core.result.Result modbus.ReadResponse modbus.ResponseError) :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = code :: rest →
      ¬ 253 < bytes.val.length →
      code = readCodeByte f →
      modbus.read_normal f (word16 range.quantity) bytes = ok r →
      ReadResponseOutcome f range bytes r
  | exceptionOk (code exc : U8) :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = [code, exc] →
      code.val = (readCodeByte f).val + 128 →
      readExceptionCodeOk exc.val = true →
      ReadResponseOutcome f range bytes (.Ok (.Exception code exc))
  | badExceptionCode (code exc : U8) :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = [code, exc] →
      code.val = (readCodeByte f).val + 128 →
      readExceptionCodeOk exc.val = false →
      ReadResponseOutcome f range bytes (.Err .BadExceptionCode)
  | exceptionBadLen (code : U8) (rest : Bytes) :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = code :: rest →
      ¬ 253 < bytes.val.length →
      code.val = (readCodeByte f).val + 128 →
      rest.length ≠ 1 →
      ReadResponseOutcome f range bytes (.Err .LengthMismatch)
  | unexpectedFc (code : U8) (rest : Bytes) :
      modbus.validate_read f range = ok (.Ok range) →
      bytes.val = code :: rest →
      ¬ 253 < bytes.val.length →
      code ≠ readCodeByte f →
      code.val ≠ (readCodeByte f).val + 128 →
      ReadResponseOutcome f range bytes (.Err .UnexpectedFunctionCode)

theorem read_response_effect (f : modbus.ReadFunction) (range : modbus.ReadRange) (bytes : Slice U8) :
    ∃ r, modbus.read_response f range bytes = ok r ∧ ReadResponseOutcome f range bytes r := by
  unfold modbus.read_response
  have hval := validate_read_effect f range
  generalize hv : (if (word16 range.quantity).val = 0 then core.result.Result.Err modbus.ReadError.QuantityOutOfRange
    else if (readLimit f).val < (word16 range.quantity).val then .Err .QuantityOutOfRange
    else if 65536 < (word16 range.start).val + (word16 range.quantity).val then .Err .AddressOutOfRange
    else .Ok range) = valid at hval
  rw [hval, bind_ok]
  cases valid with
  | Err e =>
    exact ⟨.Err .InvalidRequest, rfl, .invalidRequest e hval⟩
  | Ok found =>
    have hfound : found = range := by
      by_cases h1 : (word16 range.quantity).val = 0
      · simp [h1] at hv
      by_cases h2 : (readLimit f).val < (word16 range.quantity).val
      · simp [h1, h2] at hv
      by_cases h3 : 65536 < (word16 range.start).val + (word16 range.quantity).val
      · simp [h1, h2, h3] at hv
      simp only [h1, h2, h3, ↓reduceIte, core.result.Result.Ok.injEq] at hv
      exact hv.symm
    subst hfound
    rw [byte_at_spec]
    cases hlist : bytes.val with
    | nil =>
      exact ⟨.Err .LengthMismatch, by simp [hlist], .empty hval hlist⟩
    | cons code rest =>
      simp only [bind_ok, show (code :: rest)[(0#usize).val]? = some code by simp]
      by_cases hlong : 253 < bytes.val.length
      · have hnative : Slice.len bytes > modbus.MAX_PDU := by
          rw [max_pdu_eq]; exact hlong
        exact ⟨.Err .PduTooLong, by simp [hnative], .pduTooLong code rest hval hlist hlong⟩
      have hnative : ¬ Slice.len bytes > modbus.MAX_PDU := by
        rw [max_pdu_eq]; exact hlong
      simp only [hnative, ↓reduceIte, read_code_effect, bind_ok]
      by_cases hnorm : code = readCodeByte f
      · simp only [hnorm, ↓reduceIte, u16_get_eq, bind_ok]
        obtain ⟨r, hr, _⟩ := read_normal_effect f (word16 found.quantity) bytes
        exact ⟨r, hr, .normal code rest r hval hlist hlong hnorm hr⟩
      simp only [hnorm, ↓reduceIte]
      have hrc_small : (readCodeByte f).val ≤ 4 := by cases f <;> decide
      obtain ⟨excFc, hadd, haddv⟩ := Library.ok_of_spec (U8.add_spec
        (x := readCodeByte f) (y := 128#u8) (by scalar_tac))
      rw [hadd, bind_ok]
      have hexcv : excFc.val = (readCodeByte f).val + 128 := by
        simpa only [show (128#u8).val = 128 by rfl] using haddv
      by_cases hexc : code = excFc
      · have hne : (code != excFc) = false := by simp [hexc]
        rw [hne]
        have hcodev : code.val = (readCodeByte f).val + 128 := by rw [hexc, hexcv]
        by_cases htwo : rest.length = 1
        · match rest, htwo with
          | [exc], _ =>
            have hlen2 : Slice.len bytes = 2#usize := UScalar.eq_of_val_eq (by simp [hlist])
            have hcheck : (Slice.len bytes != 2#usize) = false := by simp [hlen2]
            rw [hcheck, byte_at_spec]
            have hbidx : bytes.val[(1#usize).val]? = some exc := by simp [hlist]
            simp only [hbidx, bind_ok, read_exception_code_effect]
            cases hgood : readExceptionCodeOk exc.val with
            | true =>
              exact ⟨.Ok (.Exception code exc), by simp, .exceptionOk code exc hval hlist hcodev hgood⟩
            | false =>
              exact ⟨.Err .BadExceptionCode, by simp, .badExceptionCode code exc hval hlist hcodev hgood⟩
        · have hne2 : Slice.len bytes ≠ 2#usize := by
            intro h; have := congrArg UScalar.val h; simp [hlist] at this; omega
          have hcheck : (Slice.len bytes != 2#usize) = true := by simp [hne2]
          rw [hcheck]
          exact ⟨.Err .LengthMismatch, rfl, .exceptionBadLen code rest hval hlist hlong hcodev htwo⟩
      · have hne : (code != excFc) = true := by simp [hexc]
        rw [hne]
        have hne_val : code.val ≠ (readCodeByte f).val + 128 := fun h =>
          hexc (UScalar.eq_of_val_eq (by omega))
        exact ⟨.Err .UnexpectedFunctionCode, rfl,
          .unexpectedFc code rest hval hlist hlong hnorm hne_val⟩

end ModbusEffect
