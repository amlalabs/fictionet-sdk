import ModbusReadRange
import ModbusReadSpec
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusRead

local notation "RF" => modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "RL" => modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw

def functionCode : modbus.ReadFunction → Nat
  | .Coils => 1
  | .DiscreteInputs => 2
  | .HoldingRegisters => 3
  | .InputRegisters => 4

def view (function : modbus.ReadFunction) :
    core.result.Result modbus.ReadRange modbus.ReadError → Except Modbus.RequestError Modbus.Request
  | .Ok r => .ok (ModbusReadSpec.request (functionCode function) r.start.val r.quantity.val)
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .QuantityOutOfRange => .error .quantityOutOfRange
  | .Err .AddressOutOfRange => .error .addressOutOfRange

def limit : modbus.ReadFunction → U16
  | .Coils => 2000#u16
  | .DiscreteInputs => 2000#u16
  | .HoldingRegisters => 125#u16
  | .InputRegisters => 125#u16

theorem read_limit_spec (function : modbus.ReadFunction) :
    modbus.read_limit function = ok (limit function) := by cases function <;> rfl

theorem validate_read_spec (function : modbus.ReadFunction) (range : modbus.ReadRange) :
    ∃ r, modbus.validate_read function range = ok r ∧
      view function r = ModbusReadSpec.fields (functionCode function) range.start.val range.quantity.val := by
  have hmv : (limit function).val = if functionCode function ≤ 2 then 2000 else 125 := by
    cases function <;> rfl
  unfold modbus.validate_read
  rw [read_limit_spec, bind_ok]
  by_cases hz : range.quantity = 0#u16
  · simp only [hz, ↓reduceIte]
    exact ⟨_, rfl, by simp [view, ModbusReadSpec.fields]⟩
  · have hzv : range.quantity.val ≠ 0 := by
      intro h; exact hz (UScalar.eq_of_val_eq h)
    simp only [hz, ↓reduceIte]
    by_cases hq : range.quantity > limit function
    · simp only [hq, ↓reduceIte]
      have hqnat : (limit function).val < range.quantity.val := hq
      exact ⟨_, rfl, by simp [view, ModbusReadSpec.fields, hzv, ←hmv, hqnat]⟩
    · simp only [hq, ↓reduceIte]
      have hqnat : ¬(limit function).val < range.quantity.val := hq
      have ha : (UScalar.cast .U32 range.start).val = range.start.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := range.start.hmax
        scalar_tac
      have hqv : (UScalar.cast .U32 range.quantity).val = range.quantity.val := by
        rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
        have := range.quantity.hmax
        scalar_tac
      obtain ⟨sum, hs, hv⟩ := Library.ok_of_spec (U32.add_spec
        (x := UScalar.cast .U32 range.start) (y := UScalar.cast .U32 range.quantity)
        (by rw [ha, hqv]; have := range.start.hmax; have := range.quantity.hmax; scalar_tac))
      simp only [lift, bind_ok, hs]
      have hsv : sum.val = range.start.val + range.quantity.val := by simpa only [ha, hqv] using hv
      by_cases hadd : sum > 65536#u32
      · simp only [hadd, ↓reduceIte]
        have haddv : 65536 < sum.val := hadd
        rw [hsv] at haddv
        exact ⟨_, rfl, by simp [view, ModbusReadSpec.fields, hzv, ←hmv, hqnat, haddv]⟩
      · simp only [hadd, ↓reduceIte]
        have haddv : ¬65536 < sum.val := hadd
        rw [hsv] at haddv
        exact ⟨_, rfl, by simp [view, ModbusReadSpec.fields, hzv, ←hmv, hqnat, haddv]⟩

theorem read_request_reads (function : modbus.ReadFunction) (sl : Slice U8) :
    modbus.read_request function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else modbus.validate_read function (ModbusReadRange.rangeValue sl.val) := by
  unfold modbus.read_request
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hh : Slice.len sl > 252#usize := hl
    simp [hl, hh]
  · have hh : ¬Slice.len sl > 252#usize := hl
    simp only [hl, hh, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · have hh : Slice.len sl ≠ 4#usize := by intro h; exact hn (congrArg UScalar.val h)
      simp [hn, hh]
    · have h4 : sl.val.length = 4 := by omega
      have hh : Slice.len sl = 4#usize := UScalar.eq_of_val_eq h4
      simp only [hn, hh, ↓reduceIte]
      obtain ⟨s, hs⟩ := ModbusReadRange.range_start
      have hs' : modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.parser = ok s := hs
      rw [hs', bind_ok]
      have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
          ok ⟨sl, 0#usize, Slice.len sl⟩ := by
        simp [fictionet_core.piece.Piece.new, parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref]
      rw [hp, bind_ok]
      have hr := ModbusReadRange.range_reads s hs
      have hfifo := piece_fifo (fun s : Slice U8 => s)
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun _ => rfl)
      obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser RL).pull_from hr.lawful
        .start _ _ _ hfifo (0#u64) ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
      have hstep : layout.Record.Insts.Fictionet_coreSMU8.step RF
          (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
            parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64
            ⟨sl, 0#usize, Slice.len sl⟩ = ok (tick, s1, i1) := hpull
      rw [hstep, bind_ok]
      have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
        simp [pieceHeld, List.slice]
      rw [hheld] at hfeed
      have hm := hr.meets sl.val
      simp only [ModbusReadRange.rangeReads, h4, Nat.le_refl, ↓reduceIte] at hm
      obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
      have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
      subst he
      have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next RF s1 =
          ok (some (.Ok (.Last (ModbusReadRange.rangeValue sl.val))), s2) := hnext
      simp [hnext']

/-- All inputs, including malformed and oversized bodies, agree with the
request spec for each of the four primary-table read functions. -/
theorem read_request_spec (function : modbus.ReadFunction) (sl : Slice U8) :
    ∃ r, modbus.read_request function sl = ok r ∧
      view function r = Modbus.decodeRequest (Wire.byte (functionCode function) :: sl.val) := by
  have hfc : (Wire.byte (functionCode function)).val = functionCode function := by
    cases function <;> decide
  have hcodes : (Wire.byte (functionCode function)).val = 1 ∨
      (Wire.byte (functionCode function)).val = 2 ∨
      (Wire.byte (functionCode function)).val = 3 ∨
      (Wire.byte (functionCode function)).val = 4 := by
    rw [hfc]; cases function <;> simp [functionCode]
  rw [ModbusReadSpec.decode_read _ hcodes, hfc, read_request_reads]
  by_cases hl : 252 < sl.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.read, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.read, hl, ↓reduceIte]
      match sl.val, hn with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
          rfl
    · simp only [hn, ↓reduceIte]
      obtain ⟨r, hr, hv⟩ := validate_read_spec function (ModbusReadRange.rangeValue sl.val)
      refine ⟨r, hr, ?_⟩
      obtain ⟨a1, a0, q1, q0, he⟩ : ∃ a1 a0 q1 q0, sl.val = [a1, a0, q1, q0] := by
        match he : sl.val, hn with
        | [a1, a0, q1, q0], _ => exact ⟨_, _, _, _, rfl⟩
        | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h =>
            simp_all
      simpa only [ModbusReadSpec.read, he, List.length_cons, List.length_nil,
        show ¬(4 > 252) by omega, ↓reduceIte,
        ModbusReadRange.rangeValue, ModbusHeader.field16_val, List.drop, List.take] using hv

theorem function_clone (v : modbus.ReadFunction) :
    modbus.ReadFunction.Insts.CoreCloneClone.clone v = ok v := rfl
theorem error_clone (v : modbus.ReadError) :
    modbus.ReadError.Insts.CoreCloneClone.clone v = ok v := rfl

#print axioms validate_read_spec
#print axioms read_request_reads
#print axioms read_request_spec

end ModbusRead
