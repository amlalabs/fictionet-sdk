import ModbusFileRead
import ModbusMultipleWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

namespace ModbusFileRequest

local notation "FL" => modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw
local notation "BI" => modbus.FileReadScan.Insts.Fictionet_codecParseBytewise

/-- Numeric fields of the complete records in the returned input range.
The projection performs no protocol validation. -/
def view (data : Bytes) : core.result.Result parse.Span modbus.FileReadError →
    Except Modbus.RequestError Modbus.Request
  | .Ok span => .ok (.readFileRecord (ModbusFileSpec.records
      ((data.drop span.start.val).take (span.end.val - span.start.val))))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .ByteCountOutOfRange => .error .byteCountOutOfRange
  | .Err .ResponseTooLong => .error .responseTooLong
  | .Err .AddressOutOfRange => .error .addressOutOfRange

theorem error_clone (e : modbus.FileReadError) :
    modbus.FileReadError.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

theorem read_file_request_spec (sl : Slice U8) :
    ∃ out, modbus.read_file_request sl = ok out ∧
      view sl.val out = Modbus.decodeRequest (byte 20 :: sl.val) := by
  rw [ModbusFileSpec.decode_file]
  unfold modbus.read_file_request
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], by simp [view, ModbusFileSpec.read, hl]⟩
  have hn : ¬Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  cases hs : sl.val with
  | nil =>
    refine ⟨.Err .LengthMismatch, by simp, ?_⟩
    simp [view, ModbusFileSpec.read]
  | cons bc body =>
    have hbound : (bc :: body).length ≤ 252 := by rw [← hs]; omega
    have hsmall : ¬252 < (bc :: body).length := by omega
    simp only [show (0#usize).val = 0 from rfl, List.getElem?_cons_zero]
    by_cases hmin : bc.val < 7
    · have hc : bc < 7#u8 := hmin
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc],
        by simp only [view, ModbusFileSpec.read, hsmall, hmin, ↓reduceIte]⟩
    have hcmin : ¬bc < 7#u8 := hmin
    simp only [hcmin, ↓reduceIte]
    by_cases hmax : 245 < bc.val
    · have hc : bc > 245#u8 := hmax
      exact ⟨.Err .ByteCountOutOfRange, by simp [hc],
        by simp only [view, ModbusFileSpec.read, hsmall, hmin, hmax, ↓reduceIte]⟩
    have hcmax : ¬bc > 245#u8 := hmax
    simp only [hcmax, ↓reduceIte, lift, bind_ok]
    obtain ⟨total, ht, hv⟩ := Library.ok_of_spec (Usize.add_spec
      (x := 1#usize) (y := UScalar.cast .Usize bc)
      (by rw [ModbusMultipleWrite.cast_usize]; have := bc.hmax; scalar_tac))
    have htotal : total.val = 1 + bc.val := by
      simpa only [ModbusMultipleWrite.cast_usize, show (1#usize).val = 1 from rfl] using hv
    rw [ht, bind_ok]
    by_cases hlen : sl.val.length = 1 + bc.val
    · have ht' : Slice.len sl = total := UScalar.eq_of_val_eq (by rw [htotal]; exact hlen)
      simp only [ht', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hbody : body.length = bc.val := by simp only [hs, List.length_cons] at hlen; omega
      have hbodyLen : (bc :: body).length = 1 + bc.val := by simp [hbody, Nat.add_comm]
      obtain ⟨rem, hrem, hremv⟩ := Library.ok_of_spec (U8.rem_spec bc (y := 7#u8) (by decide))
      have hremval : rem.val = bc.val % 7 := by simpa using hremv
      rw [hrem, bind_ok]
      by_cases hdiv : bc.val % 7 = 0
      · have hz : rem = 0#u8 := UScalar.eq_of_val_eq (by rw [hremval, hdiv]; rfl)
        simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hp : modbus.FileReadSub.Insts.Fictionet_codecLayoutLayoutAFileReadSubFlawRecordFileReadSubFlawSeenPartsSeqPutUintBe1SeqPutUintBe2SeqPutUintBe2PutUintBe2Flaw.parser =
            ok ModbusFileLayout.start := ModbusFileLayout.parser_start
        rw [hp, bind_ok]
        obtain ⟨bytes, hrest, hbytes⟩ := rest_spec sl 1#usize
        have hbytes' : bytes.val = body := by
          simpa only [hs, show (1#usize).val = 1 from rfl,
            List.drop_succ_cons, List.drop_zero] using hbytes
        rw [hrest, bind_ok]
        have hpiece := piece_new parse.Borrowed.Insts.CoreConvertAsRefSliceU8
          bytes bytes (borrowed_as_ref bytes)
        rw [hpiece, bind_ok]
        let start : modbus.FileReadScan :=
          ⟨ModbusFileLayout.start, UScalar.cast .Usize bc, 245#u16, false, true, true⟩
        have hi : ModbusFileRead.Inv start :=
          ⟨[], by simp, ModbusFileRead.partAt_nil.symm⟩
        obtain ⟨tick, t, input, hpull, _, hf⟩ := ModbusFileRead.pull_spec start hi bytes
        have hdiv' : body.length % 7 = 0 := by rw [hbody]; exact hdiv
        obtain ⟨subs, hparse⟩ := ModbusFileSpec.parse_exists body hdiv'
        obtain ⟨final, hfeed, _, _, hlayout, hbudget, haddress⟩ :=
          ModbusFileRead.feed_subs body subs hparse start 0 rfl
            (by dsimp only [start]; rw [ModbusMultipleWrite.cast_usize, hbody])
            ⟨rfl, by intro _; rfl⟩
        rw [hbytes'] at hf
        have he : t = final := (congrArg Prod.fst (hf.symm.trans hfeed))
        subst t
        rw [hpull, bind_ok]
        simp only [uncurry_apply_pair]
        have hlay : final.layout_ok = true := hlayout
        have hlong : final.response_too_long = decide (245 < ModbusFileSpec.charge subs) :=
          by simpa only [Nat.zero_add] using hbudget.1
        have hadr : final.address_ok = (Modbus.Request.readFileRecord subs).staticAddressOk :=
          by simpa only [start, Bool.true_and] using haddress
        simp only [hlay, hlong, hadr, ↓reduceIte, decide_eq_true_eq]
        have hspec : ModbusFileSpec.read (bc :: body) =
            (if 245 < ModbusFileSpec.charge subs then .error .responseTooLong
              else if (Modbus.Request.readFileRecord subs).staticAddressOk then
                .ok (.readFileRecord subs) else .error .addressOutOfRange) := by
          simp only [ModbusFileSpec.read, hmin, hmax, hbodyLen,
            show ¬252 < 1 + bc.val by omega,
            hdiv', ne_eq, not_true_eq_false, ↓reduceIte, hparse]
        rw [hspec]
        by_cases hcost : 245 < ModbusFileSpec.charge subs
        · exact ⟨.Err .ResponseTooLong, by simp [hcost], by simp [view, hcost]⟩
        simp only [hcost, ↓reduceIte]
        by_cases haddr : (Modbus.Request.readFileRecord subs).staticAddressOk = true
        · refine ⟨.Ok ⟨1#usize, total⟩, by simp [haddr], ?_⟩
          simp only [view, haddr, ↓reduceIte]
          congr 2
          have hspan : ((bc :: body).drop 1).take (total.val - 1) = body := by
            simp [htotal, ← hbody]
          change ModbusFileSpec.records (((bc :: body).drop 1).take (total.val - 1)) = subs
          rw [hspan]
          exact ModbusFileSpec.records_parse body subs hparse
        · exact ⟨.Err .AddressOutOfRange, by simp [haddr], by simp [view, haddr]⟩
      · have hz : rem ≠ 0#u8 := by
          intro he
          have hv := congrArg UScalar.val he
          simp only [show (0#u8).val = 0 from rfl, hremval] at hv
          exact hdiv hv
        refine ⟨.Err .ByteCountOutOfRange, by simp [hz], ?_⟩
        have hdiv' : body.length % 7 ≠ 0 := by rw [hbody]; exact hdiv
        simp only [view, ModbusFileSpec.read, hmin, hmax, hbodyLen,
          show ¬252 < 1 + bc.val by omega,
          hdiv', ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
    · have ht' : Slice.len sl ≠ total := by
        intro he
        have he' := congrArg UScalar.val he
        exact hlen (he'.trans htotal)
      have hne : (bc :: body).length ≠ 1 + bc.val := by rw [← hs]; exact hlen
      refine ⟨.Err .LengthMismatch, by simp [ht'], ?_⟩
      simp only [view, ModbusFileSpec.read, hsmall, hmin, hmax, ↓reduceIte]
      split
      · rfl
      · rename_i h
        exact False.elim (h hne)

#print axioms read_file_request_spec
#print axioms error_clone

end ModbusFileRequest
