import ModbusProofs.Lemmas.Read
import ModbusProofs.Lemmas.MultipleSpec
import ModbusProofs.Effect.MultipleWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning CodecInputProofs Wire

/-! Write Multiple Coils (15) and Write Multiple Registers (16) request
decoding, proved against `Modbus.decodeRequest` for every input slice. -/

namespace ModbusMultipleWrite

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

abbrev limit : modbus.MultipleWriteFunction → U16 := ModbusEffect.multipleLimit

theorem multiple_limit_spec (function : modbus.MultipleWriteFunction) :
    modbus.multiple_limit function = ok (limit function) :=
  ModbusEffect.multiple_limit_effect function

theorem limit_val (function : modbus.MultipleWriteFunction) :
    (limit function).val = ModbusMultipleSpec.limit (functionCode function) := by
  cases function <;> rfl

theorem byteCount_eq (function : modbus.MultipleWriteFunction) (q : Nat) :
    ModbusEffect.multipleByteCount function q = ModbusMultipleSpec.count (functionCode function) q := by
  cases function <;> rfl

theorem multiple_bytes_spec (function : modbus.MultipleWriteFunction) (q : U16) :
    ∃ n, modbus.multiple_bytes function q = ok n ∧
      n.val = ModbusMultipleSpec.count (functionCode function) q.val := by
  obtain ⟨n, hn, hv⟩ := ModbusEffect.multiple_bytes_effect function q
  exact ⟨n, hn, hv.trans (byteCount_eq function q.val)⟩

theorem read_range_spec (sl : Slice U8) :
    modbus.read_range sl = ok (if 4 ≤ sl.val.length
      then some (ModbusReadRange.rangeValue sl.val) else none) :=
  ModbusEffect.read_range_effect sl

theorem cast_usize (b : U8) : (UScalar.cast .Usize b).val = b.val :=
  ModbusEffect.cast_u8_usize b

theorem cast_u32 (b : U16) : (UScalar.cast .U32 b).val = b.val :=
  ModbusEffect.cast_u16_u32 b

private structure FiveHead (bs : Bytes) where
  a1 : U8
  a0 : U8
  q1 : U8
  q0 : U8
  bc : U8
  vals : Bytes
  eq : bs = a1 :: a0 :: q1 :: q0 :: bc :: vals

private def splitFive (bs : Bytes) (bc : U8) (h : bs[4]? = some bc) : FiveHead bs :=
  match hbs : bs with
  | a1 :: a0 :: q1 :: q0 :: b :: vals => { a1, a0, q1, q0, bc := b, vals, eq := rfl }
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] =>
      False.elim (by simp at h)

private theorem fiveHead_fields {sl : Slice U8} {bc : U8} (h : sl.val[4]? = some bc)
    (f5 : FiveHead sl.val) :
    f5.bc = bc ∧
      (ModbusEffect.word16 (ModbusEffect.rangeValue sl.val).start).val = Modbus.be16 f5.a1 f5.a0 ∧
      (ModbusEffect.word16 (ModbusEffect.rangeValue sl.val).quantity).val = Modbus.be16 f5.q1 f5.q0 := by
  have hf := f5.eq
  have hbc : f5.bc = bc := by
    rw [hf] at h; simpa using h
  refine ⟨hbc, ?_, ?_⟩
  · rw [ModbusEffect.rangeValue_start]
    simp [ModbusEffect.arr2, hf, Pz.be16_val, beNat, Modbus.be16]
  · rw [ModbusEffect.rangeValue_quantity]
    simp [ModbusEffect.arr2, hf, Pz.be16_val, beNat, Modbus.be16]

/-- Every input slice, including short, oversized and malformed ones,
agrees with the request decoder for functions 15 and 16. -/
theorem read_multiple_write_spec (function : modbus.MultipleWriteFunction) (sl : Slice U8) :
    ∃ r, modbus.read_multiple_write function sl = ok r ∧
      view function sl.val r = Modbus.decodeRequest (Wire.byte (functionCode function) :: sl.val) := by
  rw [ModbusMultipleSpec.decode_multiple _ (by cases function <;> simp [functionCode])]
  obtain ⟨r, hr, hout⟩ := ModbusEffect.read_multiple_write_effect function sl
  refine ⟨r, hr, ?_⟩
  cases hout with
  | pduTooLong hl =>
    simp [view, ModbusMultipleSpec.multiple, hl]
  | tooShort hl h5 =>
    simp only [view, ModbusMultipleSpec.multiple, hl, ↓reduceIte]
    match sl.val, h5 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _, h => simp only [List.length_cons] at h; omega
  | quantityZero bc hl hbc hq0 =>
    have f5 := splitFive sl.val bc hbc
    obtain ⟨_, _, hrq⟩ := fiveHead_fields hbc f5
    have hvals_len : ¬ 248 ≤ f5.vals.length := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; omega
    rw [hrq] at hq0
    simp [view, ModbusMultipleSpec.multiple, f5.eq, hvals_len, hq0]
  | quantityTooLarge bc hl hbc hq0 hql =>
    have f5 := splitFive sl.val bc hbc
    obtain ⟨_, _, hrq⟩ := fiveHead_fields hbc f5
    have hvals_len : ¬ 248 ≤ f5.vals.length := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; omega
    rw [hrq] at hq0
    rw [hrq, limit_val] at hql
    simp [view, ModbusMultipleSpec.multiple, f5.eq, hvals_len, hq0, hql]
  | byteCountMismatch bc hl hbc hq0 hql hbc_ne =>
    have f5 := splitFive sl.val bc hbc
    obtain ⟨hfbc, _, hrq⟩ := fiveHead_fields hbc f5
    have hvals_len : ¬ 248 ≤ f5.vals.length := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; omega
    rw [hrq] at hq0
    rw [hrq, limit_val] at hql
    rw [hrq, byteCount_eq, ← hfbc] at hbc_ne
    simp [view, ModbusMultipleSpec.multiple, f5.eq, hvals_len, hq0, hql, hbc_ne]
  | lengthMismatch bc hl hbc hq0 hql hbc_eq hlen =>
    have f5 := splitFive sl.val bc hbc
    obtain ⟨hfbc, _, hrq⟩ := fiveHead_fields hbc f5
    have hvals_len : ¬ 248 ≤ f5.vals.length := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; omega
    rw [hrq] at hq0
    rw [hrq, limit_val] at hql
    rw [hrq, byteCount_eq, ← hfbc] at hbc_eq
    have hvlen : f5.vals.length + 5 ≠ 5 + f5.bc.val := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; rw [hfbc]; omega
    simp [view, ModbusMultipleSpec.multiple, f5.eq, hvals_len, hq0, hql, hbc_eq]
    intro heq; omega
  | addressOutOfRange bc hl hbc hq0 hql hbc_eq hlen hadd =>
    have f5 := splitFive sl.val bc hbc
    obtain ⟨hfbc, hrs, hrq⟩ := fiveHead_fields hbc f5
    rw [hrq] at hq0
    rw [hrq, limit_val] at hql
    rw [hrq, byteCount_eq, ← hfbc] at hbc_eq
    rw [hrs, hrq] at hadd
    have hvlen : f5.vals.length + 1 + 1 + 1 + 1 + 1 = 5 + f5.bc.val := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; rw [hfbc]; omega
    have hbound : 5 + ModbusMultipleSpec.count (functionCode function) (Modbus.be16 f5.q1 f5.q0) ≤ 252 := by
      rw [← hbc_eq, hfbc]; omega
    simp [view, ModbusMultipleSpec.multiple, f5.eq, hq0, hql, hbc_eq, hvlen, hadd, hbound]
  | valid bc w hl hbc hq0 hql hbc_eq hlen hadd hfields =>
    have f5 := splitFive sl.val bc hbc
    obtain ⟨hfbc, hrs, hrq⟩ := fiveHead_fields hbc f5
    rw [hrq] at hq0
    rw [hrq, limit_val] at hql
    rw [hrq, byteCount_eq, ← hfbc] at hbc_eq
    rw [hrs, hrq] at hadd
    have hvlen : f5.vals.length + 1 + 1 + 1 + 1 + 1 = 5 + f5.bc.val := by
      have := congrArg List.length f5.eq; simp only [List.length_cons] at this; rw [hfbc]; omega
    have hbound : 5 + ModbusMultipleSpec.count (functionCode function) (Modbus.be16 f5.q1 f5.q0) ≤ 252 := by
      rw [← hbc_eq, hfbc]; omega
    have hvals : (sl.val.drop 5).take (sl.val.length - 5) = f5.vals := by
      have h := congrArg (fun l => (l.drop 5).take (l.length - 5)) f5.eq
      simpa using h
    rw [view, hfields.start_eq, hfields.quantity_eq, hfields.values_span.start_eq,
      hfields.values_span.end_eq, hrs, hrq, hvals]
    simp [ModbusMultipleSpec.multiple, f5.eq, hq0, hql, hbc_eq, hvlen, hadd, hbound]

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
