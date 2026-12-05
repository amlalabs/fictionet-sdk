import ModbusProofs.Effect.Constants

/-! # Effect lemmas for Encapsulated Interface Transport (function 43)

Per-function effects for `modbus.read_mei_request` and `DeviceIdCode::eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs

namespace ModbusEffect

/-- Outcome of `modbus.read_mei_request data`. -/
inductive MeiOutcome (data : Slice U8) :
    core.result.Result modbus.MeiRequest modbus.MeiRequestError → Prop
  | pduTooLong :
      252 < data.val.length →
      MeiOutcome data (.Err .PduTooLong)
  | empty :
      data.val = [] →
      MeiOutcome data (.Err .LengthMismatch)
  | canopen (rest : List U8) (span : parse.Span) :
      data.val = 13#u8 :: rest →
      ¬ 252 < data.val.length →
      SpanIs span 1 data.val.length →
      MeiOutcome data (.Ok (.Canopen span))
  | devIdBadLen (rest : List U8) :
      data.val = 14#u8 :: rest →
      ¬ 252 < data.val.length →
      rest.length ≠ 2 →
      MeiOutcome data (.Err .DevIdLengthMismatch)
  | devIdOk (code obj : U8) (dc : modbus.DeviceIdCode) :
      data.val = [14#u8, code, obj] →
      ¬ 252 < data.val.length →
      ((code = 1#u8 ∧ dc = .Basic) ∨
       (code = 2#u8 ∧ dc = .Regular) ∨
       (code = 3#u8 ∧ dc = .Extended) ∨
       (code = 4#u8 ∧ dc = .Specific)) →
      MeiOutcome data (.Ok (.DeviceId dc obj))
  | devIdBadCode (code obj : U8) :
      data.val = [14#u8, code, obj] →
      ¬ 252 < data.val.length →
      code.val ≠ 1 → code.val ≠ 2 → code.val ≠ 3 → code.val ≠ 4 →
      MeiOutcome data (.Err .IllegalReadDevIdCode)
  | reservedMei (mei : U8) (rest : List U8) :
      data.val = mei :: rest →
      ¬ 252 < data.val.length →
      mei.val ≠ 13 → mei.val ≠ 14 →
      MeiOutcome data (.Err .ReservedMeiType)

theorem read_mei_request_effect (data : Slice U8) :
    ∃ r, modbus.read_mei_request data = ok r ∧ MeiOutcome data r := by
  unfold modbus.read_mei_request
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], .pduTooLong hl⟩
  have hn : ¬ Slice.len data > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  cases he : data.val with
  | nil =>
    exact ⟨.Err .LengthMismatch, by simp, .empty he⟩
  | cons mei rest =>
    simp only [show (0#usize).val = 0 by rfl, List.getElem?_cons_zero]
    by_cases h13 : mei.val = 13
    · have hc : mei = 13#u8 := UScalar.eq_of_val_eq h13
      subst hc
      simp only [↓reduceIte]
      exact ⟨_, rfl, .canopen rest _ he hl ⟨rfl, rfl⟩⟩
    · have hc : mei ≠ 13#u8 := fun h => h13 (by simpa using congrArg UScalar.val h)
      simp only [hc, ↓reduceIte]
      by_cases h14 : mei.val = 14
      · have hc14 : mei = 14#u8 := UScalar.eq_of_val_eq h14
        subst hc14
        simp only [↓reduceIte]
        match rest with
        | [code, obj] =>
          have hlen3 : Slice.len data = 3#usize := UScalar.eq_of_val_eq (by simp [he])
          simp only [hlen3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            show (1#usize).val = 1 from rfl, show (2#usize).val = 2 from rfl,
            List.getElem?_cons_succ, List.getElem?_cons_zero]
          by_cases h1 : code.val = 1
          · have hc1 : code = 1#u8 := UScalar.eq_of_val_eq h1
            subst hc1
            exact ⟨_, rfl, .devIdOk 1#u8 obj .Basic he hl (Or.inl ⟨rfl, rfl⟩)⟩
          by_cases h2 : code.val = 2
          · have hc2 : code = 2#u8 := UScalar.eq_of_val_eq h2
            subst hc2
            exact ⟨_, rfl, .devIdOk 2#u8 obj .Regular he hl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          by_cases h3 : code.val = 3
          · have hc3 : code = 3#u8 := UScalar.eq_of_val_eq h3
            subst hc3
            exact ⟨_, rfl, .devIdOk 3#u8 obj .Extended he hl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
          by_cases h4 : code.val = 4
          · have hc4 : code = 4#u8 := UScalar.eq_of_val_eq h4
            subst hc4
            exact ⟨_, rfl, .devIdOk 4#u8 obj .Specific he hl (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
          refine ⟨.Err .IllegalReadDevIdCode, ?_, .devIdBadCode code obj he hl h1 h2 h3 h4⟩
          split
          · exact False.elim (h1 rfl)
          · exact False.elim (h2 rfl)
          · exact False.elim (h3 rfl)
          · exact False.elim (h4 rfl)
          · rfl
        | [] | [_] | _ :: _ :: _ :: _ =>
          have hlenne : Slice.len data ≠ 3#usize := by
            intro h; have := congrArg UScalar.val h; simp [he] at this
          simp only [hlenne, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
          exact ⟨.Err .DevIdLengthMismatch, rfl, .devIdBadLen _ he hl (by simp)⟩
      · have hc14 : mei ≠ 14#u8 := fun h => h14 (by simpa using congrArg UScalar.val h)
        simp only [hc14, ↓reduceIte]
        exact ⟨.Err .ReservedMeiType, rfl, .reservedMei mei rest he hl h13 h14⟩

open Classical in
theorem device_id_code_eq_effect (a b : modbus.DeviceIdCode) :
    modbus.DeviceIdCode.Insts.CoreCmpPartialEqDeviceIdCode.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [modbus.DeviceIdCode.Insts.CoreCmpPartialEqDeviceIdCode.eq,
      modbus.DeviceIdCode.read_discriminant]

end ModbusEffect
