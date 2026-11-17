import ModbusRead
import ModbusMultipleSpec
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

/-! Write Multiple Coils (15) and Write Multiple Registers (16) request
decoding, proved against `Modbus.decodeRequest` for every input slice. -/

namespace ModbusMultipleWrite

local notation "RF" => modbus.ReadRange.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "RL" => modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw

def functionCode : modbus.MultipleWriteFunction → Nat
  | .Coils => 15
  | .Registers => 16

/-- What a reader result means: the request, with its values read from the
returned span of the data. -/
def view (function : modbus.MultipleWriteFunction) (data : Bytes) :
    core.result.Result modbus.MultipleWrite modbus.MultipleWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Ok w => .ok (ModbusMultipleSpec.request (functionCode function) w.start.val w.quantity.val
      ((data.drop w.values.start.val).take (w.values.end.val - w.values.start.val)))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .QuantityOutOfRange => .error .quantityOutOfRange
  | .Err .ByteCountMismatch => .error .byteCountMismatch
  | .Err .AddressOutOfRange => .error .addressOutOfRange

def limit : modbus.MultipleWriteFunction → U16
  | .Coils => 1968#u16
  | .Registers => 123#u16

theorem multiple_limit_spec (function : modbus.MultipleWriteFunction) :
    modbus.multiple_limit function = ok (limit function) := by cases function <;> rfl

theorem limit_val (function : modbus.MultipleWriteFunction) :
    (limit function).val = ModbusMultipleSpec.limit (functionCode function) := by
  cases function <;> rfl

theorem multiple_bytes_spec (function : modbus.MultipleWriteFunction) (q : U16) :
    ∃ n, modbus.multiple_bytes function q = ok n ∧
      n.val = ModbusMultipleSpec.count (functionCode function) q.val := by
  have hc : (UScalar.cast .Usize q).val = q.val := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    have := q.hmax
    scalar_tac
  have hq := q.hmax
  cases function <;> unfold modbus.multiple_bytes <;> simp only [lift, bind_ok]
  · obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec (Usize.add_spec
      (x := UScalar.cast .Usize q) (y := 7#usize) (by rw [hc]; scalar_tac))
    obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.div_spec s (y := 8#usize) (by decide))
    refine ⟨n, by rw [hs, bind_ok, hn], ?_⟩
    simp only [ModbusMultipleSpec.count, functionCode, ↓reduceIte, Modbus.ceil8]
    rw [hnv, hsv, hc]
    rfl
  · obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.mul_spec
      (x := UScalar.cast .Usize q) (y := 2#usize) (by rw [hc]; scalar_tac))
    refine ⟨n, hn, ?_⟩
    simp only [ModbusMultipleSpec.count, functionCode, show ¬ (16 = 15) by decide, ↓reduceIte]
    rw [hnv, hc]
    simp only [UScalar.ofNatCore_val_eq]
    omega

/-- The start address and quantity at the head of a slice: the first four
bytes when there are four, otherwise nothing. -/
theorem read_range_spec (sl : Slice U8) :
    modbus.read_range sl = ok (if 4 ≤ sl.val.length
      then some (ModbusReadRange.rangeValue sl.val) else none) := by
  unfold modbus.read_range
  obtain ⟨s, hs⟩ := ModbusReadRange.range_start
  have hs' : modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.parser = ok s := hs
  have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
      ok ⟨sl, 0#usize, Slice.len sl⟩ := piece_new _ sl sl (borrowed_as_ref sl)
  have hr := ModbusReadRange.range_reads s hs
  have hfifo := piece_fifo (fun s : Slice U8 => s)
    parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun s => borrowed_as_ref s)
  obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser RL).pull_from hr.lawful
    .start _ _ _ hfifo (0#u64) ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
  have hstep : layout.Record.Insts.Fictionet_coreSMU8.step RF
      (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64
        ⟨sl, 0#usize, Slice.len sl⟩ = ok (tick, s1, i1) := hpull
  have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
    simp [pieceHeld, List.slice]
  rw [hheld] at hfeed
  have hm := hr.meets sl.val
  simp only [hs', hp, hstep, bind_ok, uncurry_apply_pair]
  by_cases h4 : 4 ≤ sl.val.length
  · simp only [ModbusReadRange.rangeReads, h4, ↓reduceIte] at hm
    obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
    have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
    subst he
    have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next RF s1 =
        ok (some (.Ok (.Last (ModbusReadRange.rangeValue sl.val))), s2) := hnext
    simp only [hnext', bind_ok, uncurry_apply_pair, h4, ↓reduceIte]
  · simp only [ModbusReadRange.rangeReads, h4, ↓reduceIte] at hm
    obtain ⟨s1', hf', -, hnext, -⟩ := hm
    have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
    subst he
    have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next RF s1 =
        ok (none, s1) := hnext
    simp only [hnext', bind_ok, uncurry_apply_pair, h4, ↓reduceIte]

theorem cast_usize (b : U8) : (UScalar.cast .Usize b).val = b.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have := b.hmax
  scalar_tac

theorem cast_u32 (b : U16) : (UScalar.cast .U32 b).val = b.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
  have := b.hmax
  scalar_tac

/-- Every input slice, including short, oversized and malformed ones,
agrees with the request decoder for functions 15 and 16. -/
theorem read_multiple_write_spec (function : modbus.MultipleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_multiple_write function sl = ok r ∧
      view function sl.val r = Modbus.decodeRequest (Wire.byte (functionCode function) :: sl.val) := by
  rw [ModbusMultipleSpec.decode_multiple _ (by cases function <;> simp [functionCode])]
  unfold modbus.read_multiple_write
  have hsub : modbus.MAX_PDU - 1#usize = ok 252#usize := by
    have h := Library.ok_of_spec (Usize.sub_spec (x := 253#usize) (y := 1#usize) (by decide))
    obtain ⟨n, hn, hv⟩ := h
    have he : n = 252#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa only [modbus.MAX_PDU, he] using hn
  rw [hsub, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hn : Slice.len sl > 252#usize := hl
    exact ⟨.Err .PduTooLong, by simp [hn], by simp [view, ModbusMultipleSpec.multiple, hl]⟩
  have hn : ¬Slice.len sl > 252#usize := hl
  simp only [hn, ↓reduceIte, byte_at_spec, bind_ok]
  by_cases h5 : sl.val.length < 5
  · have hnone : sl.val[4]? = none := List.getElem?_eq_none (by omega)
    refine ⟨.Err .LengthMismatch, by simp [hnone], ?_⟩
    simp only [view, ModbusMultipleSpec.multiple, hl, ↓reduceIte]
    match sl.val, h5 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega
  obtain ⟨a1, a0, q1, q0, bc, vals, he⟩ :
      ∃ a1 a0 q1 q0 bc vals, sl.val = a1 :: a0 :: q1 :: q0 :: bc :: vals := by
    match hv : sl.val, h5 with
    | a1 :: a0 :: q1 :: q0 :: bc :: vals, _ => exact ⟨_, _, _, _, _, _, rfl⟩
    | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h => simp only [List.length_cons, List.length_nil] at h; omega
  have hbc : sl.val[(4#usize).val]? = some bc := by rw [he]; rfl
  rw [hbc]
  dsimp only
  have h4 : 4 ≤ sl.val.length := by rw [he]; simp
  simp only [read_range_spec, h4, ↓reduceIte, bind_ok]
  have hrs : (ModbusReadRange.rangeValue sl.val).start.val = Modbus.be16 a1 a0 := by
    simp [ModbusReadRange.rangeValue, ModbusHeader.field16_val, he]
  have hrq : (ModbusReadRange.rangeValue sl.val).quantity.val = Modbus.be16 q1 q0 := by
    simp [ModbusReadRange.rangeValue, ModbusHeader.field16_val, he]
  generalize ModbusReadRange.rangeValue sl.val = r at hrs hrq
  have hlen : sl.val.length = vals.length + 5 := by rw [he]; simp
  have hspec : ModbusMultipleSpec.multiple (functionCode function) sl.val =
      (let a := Modbus.be16 a1 a0
       let q := Modbus.be16 q1 q0
       if q = 0 then .error .quantityOutOfRange
       else if q > ModbusMultipleSpec.limit (functionCode function) then .error .quantityOutOfRange
       else if bc.val ≠ ModbusMultipleSpec.count (functionCode function) q then
         .error .byteCountMismatch
       else if sl.val.length ≠ 5 + bc.val then .error .lengthMismatch
       else if a + q > 65536 then .error .addressOutOfRange
       else .ok (ModbusMultipleSpec.request (functionCode function) a q vals)) := by
    simp only [ModbusMultipleSpec.multiple, hl, ↓reduceIte]
    rw [he]
  rw [hspec]
  dsimp only
  by_cases hq0 : Modbus.be16 q1 q0 = 0
  · have hz : r.quantity = 0#u16 := UScalar.eq_of_val_eq (by rw [hrq, hq0]; rfl)
    exact ⟨.Err .QuantityOutOfRange, by simp [hz], by simp [view, hq0]⟩
  have hz : r.quantity ≠ 0#u16 := by
    intro h; exact hq0 (by rw [← hrq, h]; rfl)
  simp only [hz, ↓reduceIte, multiple_limit_spec, bind_ok, hq0]
  by_cases hql : Modbus.be16 q1 q0 > ModbusMultipleSpec.limit (functionCode function)
  · have hgt : r.quantity > limit function := by
      show (limit function).val < r.quantity.val
      rw [limit_val, hrq]; exact hql
    exact ⟨.Err .QuantityOutOfRange, by simp [hgt], by simp [view, hql]⟩
  have hgt : ¬r.quantity > limit function := by
    show ¬(limit function).val < r.quantity.val
    rw [limit_val, hrq]; exact hql
  simp only [hgt, ↓reduceIte, hql, lift, bind_ok]
  obtain ⟨expected, hex, hexv⟩ := multiple_bytes_spec function r.quantity
  rw [hex, bind_ok]
  by_cases hc : bc.val ≠ ModbusMultipleSpec.count (functionCode function) (Modbus.be16 q1 q0)
  · have hne : (UScalar.cast .Usize bc != expected) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hc
      have hv := congrArg UScalar.val h
      rw [cast_usize, hexv, hrq] at hv
      exact hv
    exact ⟨.Err .ByteCountMismatch, by simp [hne], by simp [view, hc]⟩
  have hceq : UScalar.cast .Usize bc = expected :=
    UScalar.eq_of_val_eq (by rw [cast_usize, hexv, hrq]; omega)
  have hbne : (UScalar.cast .Usize bc != expected) = false := by simp [hceq]
  simp only [hbne, Bool.false_eq_true, ↓reduceIte, hc]
  obtain ⟨total, ht, htv⟩ := Library.ok_of_spec (Usize.add_spec
    (x := 5#usize) (y := UScalar.cast .Usize bc)
    (by rw [cast_usize]; have := bc.hmax; scalar_tac))
  rw [ht, bind_ok]
  have htv' : total.val = 5 + bc.val := by
    simpa only [cast_usize, show (5#usize).val = 5 by rfl] using htv
  by_cases hn5 : sl.val.length ≠ 5 + bc.val
  · have hne : (Slice.len sl != total) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      apply hn5
      have hv := congrArg UScalar.val h
      simpa [htv'] using hv
    exact ⟨.Err .LengthMismatch, by simp [hne], by simp [view, hn5]⟩
  have hteq : Slice.len sl = total := UScalar.eq_of_val_eq (show sl.val.length = total.val by rw [htv']; omega)
  have hlne : (Slice.len sl != total) = false := by simp [hteq]
  simp only [hlne, Bool.false_eq_true, ↓reduceIte, hn5]
  obtain ⟨sum, hsum, hsumv⟩ := Library.ok_of_spec (U32.add_spec
    (x := UScalar.cast .U32 r.start) (y := UScalar.cast .U32 r.quantity)
    (by rw [cast_u32, cast_u32]; have := r.start.hmax; have := r.quantity.hmax; scalar_tac))
  rw [hsum, bind_ok]
  have hsumv' : sum.val = Modbus.be16 a1 a0 + Modbus.be16 q1 q0 := by
    rw [hsumv, cast_u32, cast_u32, hrs, hrq]
  by_cases hadd : Modbus.be16 a1 a0 + Modbus.be16 q1 q0 > 65536
  · have hgt : sum > 65536#u32 := by
      show (65536#u32).val < sum.val
      rw [hsumv']; exact hadd
    exact ⟨.Err .AddressOutOfRange, by simp [hgt], by simp [view, hadd]⟩
  have hgt : ¬sum > 65536#u32 := by
    show ¬(65536#u32).val < sum.val
    rw [hsumv']; exact hadd
  refine ⟨.Ok ⟨r.start, r.quantity, ⟨5#usize, Slice.len sl⟩⟩, by simp [hgt], ?_⟩
  have hvals : (sl.val.drop 5).take ((Slice.len sl).val - 5) = vals := by
    show (sl.val.drop 5).take (sl.val.length - 5) = vals
    rw [hlen, he]
    simp
  simp only [view, hadd, ↓reduceIte, hrs, hrq, show (5#usize).val = 5 by rfl, hvals]

theorem function_clone (f : modbus.MultipleWriteFunction) :
    modbus.MultipleWriteFunction.Insts.CoreCloneClone.clone f = ok f := by cases f <;> rfl
theorem write_clone (w : modbus.MultipleWrite) :
    modbus.MultipleWrite.Insts.CoreCloneClone.clone w = ok w := rfl
theorem error_clone (e : modbus.MultipleWriteError) :
    modbus.MultipleWriteError.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

#print axioms multiple_bytes_spec
#print axioms read_range_spec
#print axioms read_multiple_write_spec

end ModbusMultipleWrite
