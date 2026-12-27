import ModbusProofs.Lemmas.MultipleWrite
import ModbusProofs.Effect.ReadWrite

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecMeaning Wire

/-! Read/Write Multiple Registers (23) request decoding, proved against
`Modbus.decodeRequest` for every input slice. -/

namespace ModbusReadWrite

/-- What a reader result means: the request, with the written words read
from the returned span of the data. -/
def view (data : Bytes) :
    core.result.Result modbus.ReadWriteRegisters modbus.ReadWriteError →
    Except Modbus.RequestError Modbus.Request
  | .Ok w => .ok (.readWriteMultipleRegisters (ModbusHeader.word w.read.start).val (ModbusHeader.word w.read.quantity).val
      (ModbusHeader.word w.write.start).val
      (Wire.words16 ((data.drop w.values.start.val).take (w.values.end.val - w.values.start.val))))
  | .Err .PduTooLong => .error .pduTooLong
  | .Err .LengthMismatch => .error .lengthMismatch
  | .Err .QuantityOutOfRange => .error .quantityOutOfRange
  | .Err .ByteCountMismatch => .error .byteCountMismatch
  | .Err .AddressOutOfRange => .error .addressOutOfRange

private structure NineHead where
  r1 : U8
  r0 : U8
  rq1 : U8
  rq0 : U8
  w1 : U8
  w0 : U8
  wq1 : U8
  wq0 : U8
  bc : U8
  vals : Bytes

private def NineHead.toBytes (f : NineHead) : Bytes :=
  f.r1 :: f.r0 :: f.rq1 :: f.rq0 :: f.w1 :: f.w0 :: f.wq1 :: f.wq0 :: f.bc :: f.vals

private def splitNine (bs : Bytes) (bc : U8) (h : bs[8]? = some bc) :
    { f : NineHead // bs = f.toBytes } :=
  match hbs : bs with
  | r1 :: r0 :: rq1 :: rq0 :: w1 :: w0 :: wq1 :: wq0 :: b :: vals =>
      ⟨{ r1, r0, rq1, rq0, w1, w0, wq1, wq0, bc := b, vals }, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] =>
      False.elim (by simp at h)

private structure NineFields (bs : Bytes) (bc : U8) (f : NineHead) : Prop where
  bc_eq : f.bc = bc
  rstart : (ModbusEffect.word16 (ModbusEffect.rangeValue bs).start).val = Modbus.be16 f.r1 f.r0
  rqty : (ModbusEffect.word16 (ModbusEffect.rangeValue bs).quantity).val = Modbus.be16 f.rq1 f.rq0
  wstart : (ModbusEffect.word16 (ModbusEffect.rangeValue (bs.drop 4)).start).val =
    Modbus.be16 f.w1 f.w0
  wqty : (ModbusEffect.word16 (ModbusEffect.rangeValue (bs.drop 4)).quantity).val =
    Modbus.be16 f.wq1 f.wq0

private theorem nineFields {bs : Bytes} {bc : U8} (h : bs[8]? = some bc) (f : NineHead)
    (heq : bs = f.toBytes) : NineFields bs bc f := by
  have hbc : f.bc = bc := by rw [heq] at h; simpa [NineHead.toBytes] using h
  have h4 : 4 ≤ bs.length := by rw [heq]; simp [NineHead.toBytes]
  have hdrop : bs.drop 4 = f.w1 :: f.w0 :: f.wq1 :: f.wq0 :: f.bc :: f.vals := by
    rw [heq]; rfl
  have h4' : 4 ≤ (bs.drop 4).length := by rw [hdrop]; simp
  refine {
    bc_eq := hbc
    rstart := by
      have hs := ModbusReadRange.start_val bs h4
      rw [hs, heq]; rfl
    rqty := by
      have hs := ModbusReadRange.quantity_val bs h4
      rw [hs, heq]; rfl
    wstart := by
      have hs := ModbusReadRange.start_val (bs.drop 4) h4'
      rw [hs, hdrop]; rfl
    wqty := by
      have hs := ModbusReadRange.quantity_val (bs.drop 4) h4'
      rw [hs, hdrop]; rfl
  }

/-- Every input slice, including short, oversized and malformed ones,
agrees with the request decoder for function 23. -/
theorem read_read_write_spec (sl : Slice U8) :
    ∃ r, modbus.read_read_write sl = ok r ∧
      view sl.val r = Modbus.decodeRequest (Wire.byte 23 :: sl.val) := by
  rw [ModbusMultipleSpec.decode_read_write]
  obtain ⟨r, hr, hout⟩ := ModbusEffect.read_read_write_effect sl
  refine ⟨r, hr, ?_⟩
  cases hout with
  | pduTooLong hl =>
    simp [view, ModbusMultipleSpec.readWrite, hl]
  | tooShort hl h9 =>
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    match sl.val, h9 with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
      | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ | [_, _, _, _, _, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
        simp only [List.length_cons] at h; omega
  | readQtyBad bc hl hbc hbad =>
    obtain ⟨f9, heq⟩ := splitNine sl.val bc hbc
    have nf := nineFields hbc f9 heq
    rw [nf.rqty] at hbad
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    rw [heq, NineHead.toBytes]
    rcases hbad with h0 | h125
    · simp [h0]
    · simp [h125]
  | writeQtyBad bc hl hbc hr0 hr125 hbad =>
    obtain ⟨f9, heq⟩ := splitNine sl.val bc hbc
    have nf := nineFields hbc f9 heq
    rw [nf.rqty] at hr0 hr125
    rw [nf.wqty] at hbad
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    rw [heq, NineHead.toBytes]
    rcases hbad with h0 | h121
    · simp [hr0, hr125, h0]
    · simp [hr0, hr125, h121]
  | byteCountMismatch bc hl hbc hr0 hr125 hw0 hw121 hbc_ne =>
    obtain ⟨f9, heq⟩ := splitNine sl.val bc hbc
    have nf := nineFields hbc f9 heq
    rw [nf.rqty] at hr0 hr125
    rw [nf.wqty] at hw0 hw121
    rw [nf.wqty, ← nf.bc_eq] at hbc_ne
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    rw [heq, NineHead.toBytes]
    simp [hr0, hr125, hw0, hw121, hbc_ne]
  | lengthMismatch bc hl hbc hr0 hr125 hw0 hw121 hbc_eq hlen =>
    obtain ⟨f9, heq⟩ := splitNine sl.val bc hbc
    have nf := nineFields hbc f9 heq
    rw [nf.rqty] at hr0 hr125
    rw [nf.wqty] at hw0 hw121
    rw [nf.wqty, ← nf.bc_eq] at hbc_eq
    have hvlen : f9.vals.length + 9 ≠ 9 + f9.bc.val := by
      have := congrArg List.length heq; simp [NineHead.toBytes] at this; rw [nf.bc_eq]; omega
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    rw [heq, NineHead.toBytes]
    simp [hr0, hr125, hw0, hw121, hbc_eq]
    intro he; omega
  | addressOutOfRange bc hl hbc hr0 hr125 hw0 hw121 hbc_eq hlen hadd =>
    obtain ⟨f9, heq⟩ := splitNine sl.val bc hbc
    have nf := nineFields hbc f9 heq
    rw [nf.rqty] at hr0 hr125
    rw [nf.wqty] at hw0 hw121
    rw [nf.wqty, ← nf.bc_eq] at hbc_eq
    rw [nf.rstart, nf.rqty, nf.wstart, nf.wqty] at hadd
    have hvlen : f9.vals.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9 + f9.bc.val := by
      have := congrArg List.length heq; simp [NineHead.toBytes] at this; rw [nf.bc_eq]; omega
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte]
    rw [heq, NineHead.toBytes]
    rcases hadd with hra | hwa
    · simp [hr0, hr125, hw0, hw121, hbc_eq, hvlen, hra]
    · simp [hr0, hr125, hw0, hw121, hbc_eq, hvlen, hwa]
  | valid bc w hl hbc hr0 hr125 hw0 hw121 hbc_eq hlen hra hwa hfields =>
    obtain ⟨f9, heq⟩ := splitNine sl.val bc hbc
    have nf := nineFields hbc f9 heq
    rw [nf.rqty] at hr0 hr125
    rw [nf.wqty] at hw0 hw121
    rw [nf.wqty, ← nf.bc_eq] at hbc_eq
    rw [nf.rstart, nf.rqty] at hra
    rw [nf.wstart, nf.wqty] at hwa
    have hvlen : f9.vals.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9 + f9.bc.val := by
      have := congrArg List.length heq; simp [NineHead.toBytes] at this; rw [nf.bc_eq]; omega
    have hvals : (sl.val.drop 9).take (sl.val.length - 9) = f9.vals := by
      rw [heq]; simp [NineHead.toBytes]
    simp only [view, ModbusMultipleSpec.readWrite, hl, ↓reduceIte,
      hfields.read_eq, hfields.write_eq, hfields.values_span.start_eq,
      hfields.values_span.end_eq, nf.rstart, nf.rqty, nf.wstart, hvals]
    rw [heq, NineHead.toBytes]
    simp [hr0, hr125, hw0, hw121, hbc_eq, hvlen, hra, hwa]

theorem registers_clone (w : modbus.ReadWriteRegisters) :
    modbus.ReadWriteRegisters.Insts.CoreCloneClone.clone w = ok w := rfl
theorem error_clone (e : modbus.ReadWriteError) :
    modbus.ReadWriteError.Insts.CoreCloneClone.clone e = ok e := by cases e <;> rfl

#print axioms read_read_write_spec

end ModbusReadWrite
