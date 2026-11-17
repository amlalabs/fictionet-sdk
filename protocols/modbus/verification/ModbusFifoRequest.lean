import ModbusRead
import CodecMeaning.Uint
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFifoRequest

local notation "UL" => layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
  parse.Be.Insts.Fictionet_codecParseEndian

def view : core.result.Result U16 modbus.FifoRequestError →
    Except Modbus.RequestError Modbus.Request
  | .Ok pointer => .ok (.readFifoQueue pointer.val)
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch

theorem read_fifo_request_reads (data : Slice U8) :
    modbus.read_fifo_request data =
      if 252 < data.val.length then ok (.Err .PduTooLong)
      else if data.val.length ≠ 2 then ok (.Err .LengthMismatch)
      else ok (.Ok (ModbusHeader.field16 data.val 0)) := by
  unfold modbus.read_fifo_request
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < data.val.length
  · have hn : Slice.len data > 252#usize := hl
    simp [hl, hn]
  · have hn : ¬Slice.len data > 252#usize := hl
    simp only [hl, hn, ↓reduceIte]
    by_cases htwo : data.val.length ≠ 2
    · have hc : Slice.len data ≠ 2#usize := by
        intro h; exact htwo (by simpa using congrArg UScalar.val h)
      simp [htwo, hc]
    · have h2 : data.val.length = 2 := by omega
      have hc : Slice.len data = 2#usize := UScalar.eq_of_val_eq h2
      have hcheck : (Slice.len data != 2#usize) = false := by simp [hc]
      simp only [htwo, hcheck, Bool.false_eq_true, ↓reduceIte]
      have hs : layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError.parser
          parse.Be.Insts.Fictionet_codecParseEndian = ok ModbusHeader.wordStart :=
        int16_be_parser
      rw [hs, bind_ok]
      have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 data =
          ok ⟨data, 0#usize, Slice.len data⟩ := piece_new _ data data (borrowed_as_ref data)
      rw [hp, bind_ok]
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
        show ¬(2 = 0 ∨ 8 < 2) by omega, h2, hnum, ↓reduceIte] at hm
      obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
      have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
      subst he
      have hnext' : parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next s1 =
          ok (some (.Ok (.Last (ModbusHeader.field16 data.val 0))), s2) := by
        dsimp only [layoutParser] at hnext
        simpa only [ModbusHeader.field16, List.drop_zero] using hnext
      simp [hnext']

theorem read_fifo_request_spec (data : Slice U8) :
    ∃ r, modbus.read_fifo_request data = ok r ∧
      view r = Modbus.decodeRequest (Wire.byte 24 :: data.val) := by
  rw [ModbusReadSpec.decode_fifo, read_fifo_request_reads]
  by_cases hl : 252 < data.val.length
  · exact ⟨.Err .PduTooLong, by simp [hl], by simp [view, ModbusReadSpec.fifo, hl]⟩
  · simp only [hl, ↓reduceIte]
    by_cases hn : data.val.length ≠ 2
    · refine ⟨.Err .LengthMismatch, by simp [hn], ?_⟩
      simp only [view, ModbusReadSpec.fifo, hl, ↓reduceIte]
      match data.val, hn with
      | [], _ | [_], _ | _ :: _ :: _ :: _, _ => simp [ModbusReadSpec.fifoFields]
    · have h2 : data.val.length = 2 := by omega
      obtain ⟨p1, p0, he⟩ : ∃ p1 p0, data.val = [p1, p0] := by
        match he : data.val, hn with
        | [p1, p0], _ => exact ⟨_, _, rfl⟩
        | [], h | [_], h | _ :: _ :: _ :: _, h => simp_all
      refine ⟨.Ok (ModbusHeader.field16 data.val 0), by simp [hn], ?_⟩
      simp [view, ModbusReadSpec.fifo, ModbusReadSpec.fifoFields,
        he, ModbusHeader.field16_val, Modbus.be16]

theorem error_clone (e : modbus.FifoRequestError) :
    modbus.FifoRequestError.Insts.CoreCloneClone.clone e = ok e := rfl

#print axioms read_fifo_request_reads
#print axioms read_fifo_request_spec

end ModbusFifoRequest
