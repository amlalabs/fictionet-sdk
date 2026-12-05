import ModbusProofs.Effect.Header

/-! # Effect lemmas for Mask Write Register (function 22)

Field-level specifications for `MaskWrite::ofBytes`, `MaskWrite::read_from_prefix`,
`MaskWrite::bytes`, `modbus.read_mask_write`, and `modbus.encode_mask_write`,
without constructing native record literals. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

namespace ModbusEffect

abbrev MaskEmitter := emit.PutArray 7#usize

def maskEmitter : emit.Emit MaskEmitter := emit.PutArray.Insts.Fictionet_codecEmitEmit 7#usize

/-- The three words parsed from the first 6 octets of `l`. -/
def maskParsed (l : List U8) : modbus.MaskWrite :=
  modbus.MaskWrite.ofBytes
    (Std.Array.make 6#usize [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!])

/-- A `MaskWrite` constructed from three 16-bit values via `ofBytes`. -/
def maskOf (a n o : U16) : modbus.MaskWrite :=
  maskParsed ((core.num.U16.to_be_bytes a).val ++
    (core.num.U16.to_be_bytes n).val ++ (core.num.U16.to_be_bytes o).val)

/-- The three fields of a `MaskWrite`. -/
structure MaskWriteFields (v : modbus.MaskWrite)
    (a n o : fictionet_pz.byteorder.U16) : Prop where
  address : v.address = a
  and_mask : v.and_mask = n
  or_mask : v.or_mask = o

theorem maskParsed_fields (l : List U8) :
    MaskWriteFields (maskParsed l) (arr2 l 0) (arr2 l 2) (arr2 l 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [maskParsed, modbus.MaskWrite.ofBytes, arr2]

theorem maskOf_fields (a n o : U16) :
    MaskWriteFields (maskOf a n o)
      (core.num.U16.to_be_bytes a) (core.num.U16.to_be_bytes n) (core.num.U16.to_be_bytes o) := by
  have ha := (core.num.U16.to_be_bytes a).property
  have hn := (core.num.U16.to_be_bytes n).property
  have ho := (core.num.U16.to_be_bytes o).property
  match h1 : (core.num.U16.to_be_bytes a).val, ha,
        h2 : (core.num.U16.to_be_bytes n).val, hn,
        h3 : (core.num.U16.to_be_bytes o).val, ho with
  | [a1, a0], _, [n1, n0], _, [o1, o0], _ =>
    have hf := maskParsed_fields ((core.num.U16.to_be_bytes a).val ++
      (core.num.U16.to_be_bytes n).val ++ (core.num.U16.to_be_bytes o).val)
    refine ⟨?_, ?_, ?_⟩
    · rw [maskOf, hf.address]; apply Std.Array.ext; simp [arr2, h1, h2, h3]
    · rw [maskOf, hf.and_mask]; apply Std.Array.ext; simp [arr2, h1, h2, h3]
    · rw [maskOf, hf.or_mask]; apply Std.Array.ext; simp [arr2, h1, h2, h3]

theorem mask_ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (6#usize).val) :
    modbus.MaskWrite.ofBytes (Pz.headOf 6#usize s h) = maskParsed s.val := by
  simp [maskParsed, modbus.MaskWrite.ofBytes, Pz.headOf_val]

theorem mask_write_read_effect (s : Slice U8) :
    modbus.MaskWrite.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 6 then .Err () else .Ok (maskParsed s.val, s.drop 6#usize)) := by
  rw [modbus.MaskWrite.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h6 : s.val.length < 6
  · simp [h6]
  · have h6' : ¬ s.length < (6#usize).val := by simpa [Slice.length] using h6
    simp only [h6', ↓reduceDIte, h6, ↓reduceIte, mask_ofBytes_headOf]

theorem mask_write_bytes_effect (v : modbus.MaskWrite) :
    modbus.MaskWrite.bytes v = v.address.val ++ (v.and_mask.val ++ v.or_mask.val) := by
  simp only [modbus.MaskWrite.bytes]

theorem read_mask_write_effect (sl : Slice U8) :
    modbus.read_mask_write sl =
      if 252 < sl.val.length then ok (.Err .PduTooLong)
      else if sl.val.length ≠ 6 then ok (.Err .LengthMismatch)
      else ok (.Ok (maskParsed sl.val)) := by
  unfold modbus.read_mask_write
  rw [max_pdu_sub_one, bind_ok]
  by_cases hl : 252 < sl.val.length
  · have hh : Slice.len sl > 252#usize := hl
    simp [hl, hh]
  · have hh : ¬ Slice.len sl > 252#usize := hl
    simp only [hl, hh, ↓reduceIte]
    by_cases hn : sl.val.length ≠ 6
    · have hh' : Slice.len sl ≠ 6#usize := by intro h; exact hn (congrArg UScalar.val h)
      simp [hn, hh']
    · have h6 : sl.val.length = 6 := by omega
      have hh' : Slice.len sl = 6#usize := UScalar.eq_of_val_eq h6
      have hcheck : (Slice.len sl != 6#usize) = false := by simp [hh']
      simp only [hn, hcheck, Bool.false_eq_true, ↓reduceIte]
      simp only [mask_write_read_effect, show ¬ sl.val.length < 6 by omega, ↓reduceIte, bind_ok]
      rfl

theorem encode_mask_write_effect (v : modbus.MaskWrite) :
    ∃ e, modbus.encode_mask_write v = ok (some e) ∧
      Writes maskEmitter e (22#u8 :: (v.address.val ++ (v.and_mask.val ++ v.or_mask.val))) := by
  unfold modbus.encode_mask_write
  rw [modbus.MaskWrite.pz_write_eq, bind_ok]
  have ha : ∃ a1 a0, v.address.val = [a1, a0] := by
    match v.address.val, v.address.property with | [a, b], _ => exact ⟨a, b, rfl⟩
  have hn : ∃ n1 n0, v.and_mask.val = [n1, n0] := by
    match v.and_mask.val, v.and_mask.property with | [a, b], _ => exact ⟨a, b, rfl⟩
  have ho : ∃ o1 o0, v.or_mask.val = [o1, o0] := by
    match v.or_mask.val, v.or_mask.property with | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨a1, a0, ha⟩ := ha
  obtain ⟨n1, n0, hn⟩ := hn
  obtain ⟨o1, o0, ho⟩ := ho
  have hb : (modbus.MaskWrite.toBytes v).val = [a1, a0, n1, n0, o1, o0] := by
    rw [modbus.MaskWrite.toBytes_val, mask_write_bytes_effect, ha, hn, ho]
    rfl
  simp only [Pz.arr_index _ _ (by decide : (0#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (1#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (2#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (3#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (4#usize).val < (6#usize).val),
    Pz.arr_index _ _ (by decide : (5#usize).val < (6#usize).val), hb, bind_ok]
  apply putArray_some_writes
  simp [Std.Array.make, ha, hn, ho]

end ModbusEffect
