import ModbusProofs.Effect.Constants

/-! # Effect lemmas for top-level request PDU dispatch (`read_pdu`,
function-code predicates, and per-function wrappers) -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs

namespace ModbusEffect

theorem request_function_effect (fc : U8) :
    modbus.request_function fc = ok (decide (fc.val ≠ 0 ∧ fc.val < 128)) := by
  unfold modbus.request_function
  congr 1

theorem user_defined_function_effect (fc : U8) :
    modbus.user_defined_function fc =
      ok (decide ((65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110))) := by
  unfold modbus.user_defined_function
  congr 1

theorem reserved_function_effect (fc : U8) :
    modbus.reserved_function fc =
      ok (decide (fc.val = 9 ∨ fc.val = 10 ∨ fc.val = 13 ∨ fc.val = 14 ∨
        fc.val = 41 ∨ fc.val = 42 ∨ fc.val = 90 ∨ fc.val = 91 ∨
        fc.val = 125 ∨ fc.val = 126 ∨ fc.val = 127)) := by
  unfold modbus.reserved_function
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [UScalar.eq_equiv, or_assoc]

theorem read_error_effect (e : modbus.ReadError) :
    modbus.read_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .QuantityOutOfRange => .QuantityOutOfRange
      | .AddressOutOfRange => .AddressOutOfRange) := by
  cases e <;> rfl

theorem single_error_effect (e : modbus.SingleWriteError) :
    modbus.single_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .IllegalCoilValue => .IllegalCoilValue) := by
  cases e <;> rfl

theorem diagnostic_error_effect (e : modbus.DiagnosticRequestError) :
    modbus.diagnostic_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .ReservedSubfunction => .ReservedSubfunction
      | .IllegalDiagnosticData sub => .IllegalDiagnosticData sub) := by
  cases e <;> rfl

theorem multiple_error_effect (e : modbus.MultipleWriteError) :
    modbus.multiple_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .QuantityOutOfRange => .QuantityOutOfRange
      | .ByteCountMismatch => .ByteCountMismatch
      | .AddressOutOfRange => .AddressOutOfRange) := by
  cases e <;> rfl

theorem file_read_error_effect (e : modbus.FileReadError) :
    modbus.file_read_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .ByteCountOutOfRange => .ByteCountOutOfRange
      | .ResponseTooLong => .ResponseTooLong
      | .AddressOutOfRange => .AddressOutOfRange) := by
  cases e <;> rfl

theorem file_write_error_effect (e : modbus.FileWriteError) :
    modbus.file_write_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .ByteCountOutOfRange => .ByteCountOutOfRange
      | .AddressOutOfRange => .AddressOutOfRange) := by
  cases e <;> rfl

theorem read_write_error_effect (e : modbus.ReadWriteError) :
    modbus.read_write_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .QuantityOutOfRange => .QuantityOutOfRange
      | .ByteCountMismatch => .ByteCountMismatch
      | .AddressOutOfRange => .AddressOutOfRange) := by
  cases e <;> rfl

theorem mei_error_effect (e : modbus.MeiRequestError) :
    modbus.mei_error e = ok (match e with
      | .PduTooLong => .PduTooLong
      | .LengthMismatch => .LengthMismatch
      | .DevIdLengthMismatch => .DevIdLengthMismatch
      | .IllegalReadDevIdCode => .IllegalReadDevIdCode
      | .ReservedMeiType => .ReservedMeiType) := by
  cases e <;> rfl

theorem request_read_effect (f : modbus.ReadFunction) (s : Slice U8)
    (r : core.result.Result modbus.ReadRange modbus.ReadError)
    (hr : modbus.read_request f s = ok r) :
    modbus.request_read f s = ok (match r with
      | .Ok v => .Ok (.Read f v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .QuantityOutOfRange => .Err .QuantityOutOfRange
      | .Err .AddressOutOfRange => .Err .AddressOutOfRange) := by
  cases r with
  | Ok v => simp only [modbus.request_read, hr, bind_ok]
  | Err e => simp only [modbus.request_read, hr, bind_ok, read_error_effect]; cases e <;> rfl

theorem request_single_effect (f : modbus.SingleWriteFunction) (s : Slice U8)
    (r : core.result.Result modbus.SingleWriteRequest modbus.SingleWriteError)
    (hr : modbus.read_single_write f s = ok r) :
    modbus.request_single f s = ok (match r with
      | .Ok v => .Ok (.SingleWrite v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .IllegalCoilValue => .Err .IllegalCoilValue) := by
  cases r with
  | Ok v => simp only [modbus.request_single, hr, bind_ok]
  | Err e => simp only [modbus.request_single, hr, bind_ok, single_error_effect]; cases e <;> rfl

theorem request_empty_effect (req : modbus.EmptyRequest) (s : Slice U8)
    (r : core.result.Result modbus.EmptyRequest modbus.EmptyRequestError)
    (hr : modbus.read_empty_request req s = ok r) :
    modbus.request_empty req s = ok (match r with
      | .Ok v => .Ok (.Empty v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch) := by
  cases r with
  | Ok v => simp only [modbus.request_empty, hr, bind_ok]
  | Err e => simp only [modbus.request_empty, hr, bind_ok]; cases e <;> rfl

theorem request_diagnostic_effect (s : Slice U8)
    (r : core.result.Result modbus.DiagnosticRequest modbus.DiagnosticRequestError)
    (hr : modbus.read_diagnostic_request s = ok r) :
    modbus.request_diagnostic s = ok (match r with
      | .Ok v => .Ok (.Diagnostic v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .ReservedSubfunction => .Err .ReservedSubfunction
      | .Err (.IllegalDiagnosticData sub) => .Err (.IllegalDiagnosticData sub)) := by
  cases r with
  | Ok v => simp only [modbus.request_diagnostic, hr, bind_ok]
  | Err e => simp only [modbus.request_diagnostic, hr, bind_ok, diagnostic_error_effect]; cases e <;> rfl

theorem request_multiple_effect (f : modbus.MultipleWriteFunction) (s : Slice U8)
    (r : core.result.Result modbus.MultipleWrite modbus.MultipleWriteError)
    (hr : modbus.read_multiple_write f s = ok r) :
    modbus.request_multiple f s = ok (match r with
      | .Ok v => .Ok (.MultipleWrite f v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .QuantityOutOfRange => .Err .QuantityOutOfRange
      | .Err .ByteCountMismatch => .Err .ByteCountMismatch
      | .Err .AddressOutOfRange => .Err .AddressOutOfRange) := by
  cases r with
  | Ok v => simp only [modbus.request_multiple, hr, bind_ok]
  | Err e => simp only [modbus.request_multiple, hr, bind_ok, multiple_error_effect]; cases e <;> rfl

theorem request_file_read_effect (s : Slice U8)
    (r : core.result.Result parse.Span modbus.FileReadError)
    (hr : modbus.read_file_request s = ok r) :
    modbus.request_file_read s = ok (match r with
      | .Ok v => .Ok (.FileRead v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .ByteCountOutOfRange => .Err .ByteCountOutOfRange
      | .Err .ResponseTooLong => .Err .ResponseTooLong
      | .Err .AddressOutOfRange => .Err .AddressOutOfRange) := by
  cases r with
  | Ok v => simp only [modbus.request_file_read, hr, bind_ok]
  | Err e => simp only [modbus.request_file_read, hr, bind_ok, file_read_error_effect]; cases e <;> rfl

theorem request_file_write_effect (s : Slice U8)
    (r : core.result.Result parse.Span modbus.FileWriteError)
    (hr : modbus.read_file_write s = ok r) :
    modbus.request_file_write s = ok (match r with
      | .Ok v => .Ok (.FileWrite v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .ByteCountOutOfRange => .Err .ByteCountOutOfRange
      | .Err .AddressOutOfRange => .Err .AddressOutOfRange) := by
  cases r with
  | Ok v => simp only [modbus.request_file_write, hr, bind_ok]
  | Err e => simp only [modbus.request_file_write, hr, bind_ok, file_write_error_effect]; cases e <;> rfl

theorem request_mask_effect (s : Slice U8)
    (r : core.result.Result modbus.MaskWrite modbus.MaskWriteError)
    (hr : modbus.read_mask_write s = ok r) :
    modbus.request_mask s = ok (match r with
      | .Ok v => .Ok (.MaskWrite v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch) := by
  cases r with
  | Ok v => simp only [modbus.request_mask, hr, bind_ok]
  | Err e => simp only [modbus.request_mask, hr, bind_ok]; cases e <;> rfl

theorem request_read_write_effect (s : Slice U8)
    (r : core.result.Result modbus.ReadWriteRegisters modbus.ReadWriteError)
    (hr : modbus.read_read_write s = ok r) :
    modbus.request_read_write s = ok (match r with
      | .Ok v => .Ok (.ReadWrite v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .QuantityOutOfRange => .Err .QuantityOutOfRange
      | .Err .ByteCountMismatch => .Err .ByteCountMismatch
      | .Err .AddressOutOfRange => .Err .AddressOutOfRange) := by
  cases r with
  | Ok v => simp only [modbus.request_read_write, hr, bind_ok]
  | Err e => simp only [modbus.request_read_write, hr, bind_ok, read_write_error_effect]; cases e <;> rfl

theorem request_fifo_effect (s : Slice U8)
    (r : core.result.Result U16 modbus.FifoRequestError)
    (hr : modbus.read_fifo_request s = ok r) :
    modbus.request_fifo s = ok (match r with
      | .Ok v => .Ok (.Fifo v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch) := by
  cases r with
  | Ok v => simp only [modbus.request_fifo, hr, bind_ok]
  | Err e => simp only [modbus.request_fifo, hr, bind_ok]; cases e <;> rfl

theorem request_mei_effect (s : Slice U8)
    (r : core.result.Result modbus.MeiRequest modbus.MeiRequestError)
    (hr : modbus.read_mei_request s = ok r) :
    modbus.request_mei s = ok (match r with
      | .Ok v => .Ok (.Mei v)
      | .Err .PduTooLong => .Err .PduTooLong
      | .Err .LengthMismatch => .Err .LengthMismatch
      | .Err .DevIdLengthMismatch => .Err .DevIdLengthMismatch
      | .Err .IllegalReadDevIdCode => .Err .IllegalReadDevIdCode
      | .Err .ReservedMeiType => .Err .ReservedMeiType) := by
  cases r with
  | Ok v => simp only [modbus.request_mei, hr, bind_ok]
  | Err e => simp only [modbus.request_mei, hr, bind_ok, mei_error_effect]; cases e <;> rfl

/-- Outcome of `modbus.request_other fc data`. -/
inductive RequestOtherOutcome (fc : U8) (data : Slice U8) :
    core.result.Result modbus.Request modbus.RequestError → Prop
  | userDefined (span : parse.Span) :
      ((65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110)) →
      SpanIs span 0 data.val.length →
      RequestOtherOutcome fc data (.Ok (.UserDefined fc span))
  | reserved :
      ¬ ((65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110)) →
      (fc.val = 9 ∨ fc.val = 10 ∨ fc.val = 13 ∨ fc.val = 14 ∨
       fc.val = 41 ∨ fc.val = 42 ∨ fc.val = 90 ∨ fc.val = 91 ∨
       fc.val = 125 ∨ fc.val = 126 ∨ fc.val = 127) →
      RequestOtherOutcome fc data (.Err .ReservedFunctionCode)
  | unassigned :
      ¬ ((65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110)) →
      ¬ (fc.val = 9 ∨ fc.val = 10 ∨ fc.val = 13 ∨ fc.val = 14 ∨
         fc.val = 41 ∨ fc.val = 42 ∨ fc.val = 90 ∨ fc.val = 91 ∨
         fc.val = 125 ∨ fc.val = 126 ∨ fc.val = 127) →
      RequestOtherOutcome fc data (.Err .UnassignedFunctionCode)

theorem request_other_effect (fc : U8) (data : Slice U8) :
    ∃ r, modbus.request_other fc data = ok r ∧ RequestOtherOutcome fc data r := by
  unfold modbus.request_other
  rw [user_defined_function_effect, bind_ok]
  by_cases hu : (65 ≤ fc.val ∧ fc.val ≤ 72) ∨ (100 ≤ fc.val ∧ fc.val ≤ 110)
  · simp only [hu, decide_true, ↓reduceIte]
    exact ⟨_, rfl, .userDefined _ hu ⟨rfl, rfl⟩⟩
  · simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [reserved_function_effect, bind_ok]
    by_cases hr : fc.val = 9 ∨ fc.val = 10 ∨ fc.val = 13 ∨ fc.val = 14 ∨
        fc.val = 41 ∨ fc.val = 42 ∨ fc.val = 90 ∨ fc.val = 91 ∨
        fc.val = 125 ∨ fc.val = 126 ∨ fc.val = 127
    · simp only [hr, decide_true, ↓reduceIte]
      exact ⟨.Err .ReservedFunctionCode, rfl, .reserved hu hr⟩
    · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.Err .UnassignedFunctionCode, rfl, .unassigned hu hr⟩

theorem read_pdu_effect (sl : Slice U8) :
    modbus.read_pdu sl =
      match sl.val with
      | [] => ok (.Err .Empty)
      | fcb :: _ =>
        if 253 < sl.val.length then ok (.Err .PduTooLong)
        else if fcb.val ≠ 0 ∧ fcb.val < 128 then
          do let s ← parse.rest sl 1#usize; modbus.read_function fcb s
        else ok (.Err (.InvalidFunctionCode fcb)) := by
  unfold modbus.read_pdu
  rw [byte_at_spec]
  cases hs : sl.val with
  | nil =>
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_nil, bind_ok]
  | cons fcb data =>
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_cons_zero, bind_ok]
    by_cases hl : 253 < (fcb :: data).length
    · have hn : Slice.len sl > modbus.MAX_PDU := by rw [max_pdu_eq]; simpa [hs] using hl
      simp only [hl, hn, ↓reduceIte]
    · have hn : ¬ Slice.len sl > modbus.MAX_PDU := by rw [max_pdu_eq]; simpa [hs] using hl
      simp only [hl, hn, ↓reduceIte]
      rw [request_function_effect, bind_ok]
      simp only [decide_eq_true_eq]

end ModbusEffect
