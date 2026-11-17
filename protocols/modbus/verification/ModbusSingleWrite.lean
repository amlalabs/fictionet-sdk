import ModbusRead
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusSingleWrite

local notation "RF" => modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "RL" => modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw

def view (_function : modbus.SingleWriteFunction) :
    core.result.Result modbus.SingleWriteRequest modbus.SingleWriteError →
      Except Modbus.RequestError Modbus.Request
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .IllegalCoilValue => .error .illegalCoilValue
  | .Ok (.Coil address on) => .ok (.writeSingleCoil address.val on)
  | .Ok (.Register address value) => .ok (.writeSingleRegister address.val value.val)

def functionCode : modbus.SingleWriteFunction → Nat
  | .Coil => 5
  | .Register => 6

def decoded (function : modbus.SingleWriteFunction) (v : modbus.ReadRange) :
    core.result.Result modbus.SingleWriteRequest modbus.SingleWriteError :=
  match function with
  | .Coil =>
    if v.quantity = 65280#u16 then .Ok (.Coil v.start true)
    else if v.quantity = 0#u16 then .Ok (.Coil v.start false)
    else .Err .IllegalCoilValue
  | .Register => .Ok (.Register v.start v.quantity)

theorem read_single_write_reads (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    modbus.read_single_write function sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 4 then ok (.Err .LengthMismatch)
      else ok (decoded function (ModbusReadRange.rangeValue sl.val)) := by
  unfold modbus.read_single_write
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
      have hcheck : (Slice.len sl != 4#usize) = false := by simp [hh]
      simp only [hn, hcheck, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s, hs⟩ := ModbusReadRange.range_start
      have hs' : modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.parser = ok s := hs
      rw [hs', bind_ok]
      have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
          ok ⟨sl, 0#usize, Slice.len sl⟩ := piece_new _ sl sl (borrowed_as_ref sl)
      rw [hp, bind_ok]
      have hr := ModbusReadRange.range_reads s hs
      have hfifo := piece_fifo (fun s : Slice U8 => s)
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun s => borrowed_as_ref s)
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
      cases function <;> simp [decoded]
      split_ifs <;> rfl

theorem read_single_write_spec (function : modbus.SingleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_single_write function sl = ok r ∧
      view function r =
        Modbus.decodeRequest (Wire.byte (functionCode function) :: sl.val) := by
  have hfc : functionCode function = 5 ∨ functionCode function = 6 := by
    cases function <;> simp [functionCode]
  rw [ModbusReadSpec.decode_single _ hfc, read_single_write_reads]
  by_cases hl : 252 < sl.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.single, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 4
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.single, hl, ↓reduceIte]
      match sl.val, hn with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | _ :: _ :: _ :: _ :: _ :: _, _ =>
        simp [ModbusReadSpec.singleFields]
    · have h4 : sl.val.length = 4 := by omega
      obtain ⟨a1, a0, v1, v0, he⟩ : ∃ a1 a0 v1 v0, sl.val = [a1, a0, v1, v0] := by
        match he : sl.val, hn with
        | [a1, a0, v1, v0], _ => exact ⟨_, _, _, _, rfl⟩
        | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h =>
          simp_all
      simp only [he]
      have ha : (ModbusReadRange.rangeValue [a1, a0, v1, v0]).start.val =
          Modbus.be16 a1 a0 := by
        simp [ModbusReadRange.rangeValue, ModbusHeader.field16_val, Modbus.be16]
      have hv : (ModbusReadRange.rangeValue [a1, a0, v1, v0]).quantity.val =
          Modbus.be16 v1 v0 := by
        simp [ModbusReadRange.rangeValue, ModbusHeader.field16_val, Modbus.be16]
      cases function with
      | Register =>
        refine ⟨.Ok (.Register (ModbusReadRange.rangeValue [a1, a0, v1, v0]).start
          (ModbusReadRange.rangeValue [a1, a0, v1, v0]).quantity), ?_, ?_⟩
        · rfl
        · simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
            functionCode, ha, hv]
      | Coil =>
        let w := ModbusReadRange.rangeValue [a1, a0, v1, v0]
        have hff : w.quantity = 65280#u16 ↔ Modbus.be16 v1 v0 = 65280 := by
          constructor
          · intro h; have hc := congrArg UScalar.val h; simpa [w, hv] using hc
          · intro h; apply UScalar.eq_of_val_eq; simpa [w, hv] using h
        have hz : w.quantity = 0#u16 ↔ Modbus.be16 v1 v0 = 0 := by
          constructor
          · intro h; have hc := congrArg UScalar.val h; simpa [w, hv] using hc
          · intro h; apply UScalar.eq_of_val_eq; simpa [w, hv] using h
        by_cases hf : w.quantity = 65280#u16
        · refine ⟨.Ok (.Coil w.start true), by simp [decoded, w, hf], ?_⟩
          simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
            functionCode, w, ha, hff.mp hf]
        · by_cases hzero : w.quantity = 0#u16
          · refine ⟨.Ok (.Coil w.start false), by simp [decoded, w, hzero], ?_⟩
            have hnff : Modbus.be16 v1 v0 ≠ 65280 := fun h => hf (hff.mpr h)
            simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
              functionCode, w, ha, hz.mp hzero]
          · refine ⟨.Err .IllegalCoilValue, by simp [decoded, w, hf, hzero], ?_⟩
            have hnff : Modbus.be16 v1 v0 ≠ 65280 := fun h => hf (hff.mpr h)
            have hnz : Modbus.be16 v1 v0 ≠ 0 := fun h => hzero (hz.mpr h)
            simp [view, ModbusReadSpec.single, ModbusReadSpec.singleFields,
              functionCode, hnff, hnz]

theorem function_clone (f : modbus.SingleWriteFunction) :
    modbus.SingleWriteFunction.Insts.CoreCloneClone.clone f = ok f := rfl

theorem request_clone (r : modbus.SingleWriteRequest) :
    modbus.SingleWriteRequest.Insts.CoreCloneClone.clone r = ok r := rfl

theorem error_clone (e : modbus.SingleWriteError) :
    modbus.SingleWriteError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_single_write_reads
#print axioms read_single_write_spec
#print axioms function_clone
#print axioms request_clone
#print axioms error_clone

end ModbusSingleWrite
