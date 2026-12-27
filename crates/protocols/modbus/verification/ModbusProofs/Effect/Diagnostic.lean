import ModbusProofs.Effect.FifoRequest

/-! # Effect lemmas for Diagnostics (function 8)

Per-function effects for `diagnostic_subfunction`, `diagnostic_data`, and
`read_diagnostic_request`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs

namespace ModbusEffect

/-- The expected sub-function decoded for a 16-bit code. -/
def diagSubOfCode (code : U16) : Option modbus.DiagnosticSubfunction :=
  match code.val with
  | 0 => some .ReturnQueryData
  | 1 => some .RestartCommunications
  | 2 => some .ReturnDiagnosticRegister
  | 3 => some .ChangeAsciiInputDelimiter
  | 4 => some .ForceListenOnly
  | 10 => some .ClearCountersAndDiagnosticRegister
  | 11 => some (.Counter .BusMessage)
  | 12 => some (.Counter .BusCommunicationError)
  | 13 => some (.Counter .BusExceptionError)
  | 14 => some (.Counter .ServerMessage)
  | 15 => some (.Counter .ServerNoResponse)
  | 16 => some (.Counter .ServerNak)
  | 17 => some (.Counter .ServerBusy)
  | 18 => some (.Counter .BusCharacterOverrun)
  | 20 => some .ClearOverrunCounterAndFlag
  | _ => none

theorem diagnostic_subfunction_effect (code : U16) :
    modbus.diagnostic_subfunction code = ok (diagSubOfCode code) := by
  unfold modbus.diagnostic_subfunction
  split
  all_goals simp [diagSubOfCode]; try rfl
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

/-- Outcome of `modbus.diagnostic_data sub data finish`, describing the
return-query-data span by its bounds rather than a native record literal. -/
inductive DiagnosticDataOutcome (sub : modbus.DiagnosticSubfunction)
    (data : Slice U8) (finish : Usize) :
    core.result.Result modbus.DiagnosticRequest modbus.DiagnosticRequestError → Prop
  | returnQueryOk (span : parse.Span) :
      sub = .ReturnQueryData →
      data.val.length % 2 = 0 →
      span.start = 2#usize →
      span.end = finish →
      DiagnosticDataOutcome sub data finish (.Ok (.ReturnQueryData span))
  | returnQueryErr :
      sub = .ReturnQueryData →
      data.val.length % 2 ≠ 0 →
      DiagnosticDataOutcome sub data finish (.Err (.IllegalDiagnosticData .ReturnQueryData))
  | restartOk (clearLog : Bool) :
      sub = .RestartCommunications →
      data.val = (if clearLog then [255#u8, 0#u8] else [0#u8, 0#u8]) →
      DiagnosticDataOutcome sub data finish (.Ok (.RestartCommunications clearLog))
  | restartErr :
      sub = .RestartCommunications →
      data.val ≠ [0#u8, 0#u8] →
      data.val ≠ [255#u8, 0#u8] →
      DiagnosticDataOutcome sub data finish (.Err (.IllegalDiagnosticData .RestartCommunications))
  | delimiterOk (ch : U8) :
      sub = .ChangeAsciiInputDelimiter →
      data.val = [ch, 0#u8] →
      DiagnosticDataOutcome sub data finish (.Ok (.ChangeAsciiInputDelimiter ch))
  | delimiterErr :
      sub = .ChangeAsciiInputDelimiter →
      (∀ ch, data.val ≠ [ch, 0#u8]) →
      DiagnosticDataOutcome sub data finish (.Err (.IllegalDiagnosticData .ChangeAsciiInputDelimiter))
  | zeroWordOk (req : modbus.DiagnosticRequest) :
      data.val = [0#u8, 0#u8] →
      ((sub = .ReturnDiagnosticRegister ∧ req = .ReturnDiagnosticRegister) ∨
       (sub = .ForceListenOnly ∧ req = .ForceListenOnly) ∨
       (sub = .ClearCountersAndDiagnosticRegister ∧ req = .ClearCountersAndDiagnosticRegister) ∨
       (∃ c, sub = .Counter c ∧ req = .Counter c) ∨
       (sub = .ClearOverrunCounterAndFlag ∧ req = .ClearOverrunCounterAndFlag)) →
      DiagnosticDataOutcome sub data finish (.Ok req)
  | zeroWordErr :
      data.val ≠ [0#u8, 0#u8] →
      (sub = .ReturnDiagnosticRegister ∨
       sub = .ForceListenOnly ∨
       sub = .ClearCountersAndDiagnosticRegister ∨
       (∃ c, sub = .Counter c) ∨
       sub = .ClearOverrunCounterAndFlag) →
      DiagnosticDataOutcome sub data finish (.Err (.IllegalDiagnosticData sub))

theorem diagnostic_data_effect (sub : modbus.DiagnosticSubfunction)
    (data : Slice U8) (finish : Usize) :
    ∃ result, modbus.diagnostic_data sub data finish = ok result ∧
      DiagnosticDataOutcome sub data finish result := by
  cases sub with
  | ReturnQueryData =>
    have hm : core.num.Usize.is_multiple_of (Slice.len data) 2#usize =
        ok (data.val.length % 2 == 0) := by
      simp [core.num.Usize.is_multiple_of, UScalar.is_multiple_of]
    by_cases hv0 : data.val.length % 2 = 0
    · unfold modbus.diagnostic_data
      simp only [hm, hv0, beq_self_eq_true, ↓reduceIte, bind_ok]
      exact ⟨_, rfl, .returnQueryOk _ rfl hv0 rfl rfl⟩
    · unfold modbus.diagnostic_data
      simp only [hm, hv0, beq_iff_eq, ↓reduceIte, bind_ok]
      exact ⟨_, rfl, .returnQueryErr rfl hv0⟩
  | RestartCommunications =>
    match he : data.val with
    | [a, b] =>
      have hlen : Slice.len data = 2#usize := UScalar.eq_of_val_eq (by simp [he])
      unfold modbus.diagnostic_data
      simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, byte_at_spec, he, bind_ok,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      by_cases hzb : b = 0#u8
      · by_cases hza : a = 0#u8
        · subst hza hzb
          exact ⟨_, by simp, .restartOk false rfl he⟩
        · by_cases hfa : a = 255#u8
          · subst hfa hzb
            exact ⟨_, by simp, .restartOk true rfl he⟩
          · refine ⟨_, by simp [hza, hfa], .restartErr rfl ?_ ?_⟩ <;> simp [he, hza, hfa]
      · refine ⟨_, by simp [hzb], .restartErr rfl ?_ ?_⟩ <;> simp [he, hzb]
    | [] | [_] | _ :: _ :: _ :: _ =>
      have hlen : Slice.len data ≠ 2#usize := by
        intro h; have := congrArg UScalar.val h; simp [he] at this
      unfold modbus.diagnostic_data
      simp only [hlen, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, .restartErr rfl ?_ ?_⟩ <;> simp [he]
  | ChangeAsciiInputDelimiter =>
    match he : data.val with
    | [a, b] =>
      have hlen : Slice.len data = 2#usize := UScalar.eq_of_val_eq (by simp [he])
      unfold modbus.diagnostic_data
      simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, byte_at_spec, he, bind_ok,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      by_cases hzb : b = 0#u8
      · subst hzb
        exact ⟨_, by simp, .delimiterOk a rfl he⟩
      · refine ⟨_, by simp [hzb], .delimiterErr rfl ?_⟩
        intro ch; simp [he, hzb]
    | [] | [_] | _ :: _ :: _ :: _ =>
      have hlen : Slice.len data ≠ 2#usize := by
        intro h; have := congrArg UScalar.val h; simp [he] at this
      unfold modbus.diagnostic_data
      simp only [hlen, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, .delimiterErr rfl ?_⟩
      intro ch; simp [he]
  | ReturnDiagnosticRegister | ForceListenOnly | ClearCountersAndDiagnosticRegister
  | Counter _ | ClearOverrunCounterAndFlag =>
    match he : data.val with
    | [a, b] =>
      have hlen : Slice.len data = 2#usize := UScalar.eq_of_val_eq (by simp [he])
      unfold modbus.diagnostic_data
      simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, byte_at_spec, he, bind_ok,
        show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      by_cases hza : a = 0#u8
      · by_cases hzb : b = 0#u8
        · subst hza hzb
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, .zeroWordOk _ he (by simp)⟩
        · exact ⟨_, by simp [hza, hzb], .zeroWordErr (by simp [he, hzb]) (by simp)⟩
      · exact ⟨_, by simp [hza], .zeroWordErr (by simp [he, hza]) (by simp)⟩
    | [] | [_] | _ :: _ :: _ :: _ =>
      have hlen : Slice.len data ≠ 2#usize := by
        intro h; have := congrArg UScalar.val h; simp [he] at this
      unfold modbus.diagnostic_data
      simp only [hlen, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, .zeroWordErr (by simp [he]) (by simp)⟩

theorem read_diagnostic_request_effect (data : Slice U8) :
    modbus.read_diagnostic_request data =
      if 252 < data.val.length then ok (.Err .PduTooLong)
      else if data.val.length < 2 then ok (.Err .LengthMismatch)
      else match diagSubOfCode (word16 (arr2 data.val 0)) with
        | none => ok (.Err .ReservedSubfunction)
        | some sub =>
            (do
              let s ← parse.rest data 2#usize
              modbus.diagnostic_data sub s (Slice.len data)) := by
  unfold modbus.read_diagnostic_request
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hl, hn]
  · have hn : ¬ Slice.len data > 252#usize := hl
    simp only [hl, hn, ↓reduceIte]
    by_cases hs : data.val.length < 2
    · have hn2 : Slice.len data < 2#usize := hs
      simp [hs, hn2]
    · have hn2 : ¬ Slice.len data < 2#usize := hs
      simp only [hs, hn2, ↓reduceIte, split2_effect data (by omega), bind_ok, u16_get_eq]
      change (do
        let o1 ← modbus.diagnostic_subfunction (word16 (arr2 data.val 0))
        match o1 with
        | none => ok (core.result.Result.Err modbus.DiagnosticRequestError.ReservedSubfunction)
        | some sub => do
          let s ← parse.rest data 2#usize
          modbus.diagnostic_data sub s (Slice.len data)) = _
      rw [diagnostic_subfunction_effect]
      simp only [bind_tc_ok]
      rfl

end ModbusEffect
