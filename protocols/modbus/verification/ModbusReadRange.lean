import CodecMeaning.Command
import ModbusRecordRead
import ModbusHeader

/-! # The primary-table read range

`layout_record` proves from `layout!`'s field list (`protocols/modbus/src/modbus.rs`)
what the parser, `Layout::read` and the emitter do: the starting address, then the
quantity, both big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning

namespace ModbusReadRange

def rangeValue (l : Bytes) : modbus.ReadRange :=
  ⟨ModbusHeader.field16 l 0, ModbusHeader.field16 l 2⟩

def rangeReads (l : Bytes) : Verdict modbus.ReadRange error.Flaw :=
  if 4 ≤ l.length then .last (rangeValue l) 4
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record range : modbus.ReadRange reads rangeReads {
  start: u16 be,
  quantity: u16 be,
}

local notation "RW" => modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple
local notation "RWFromValues" => modbus.ReadRange.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BeTupleFlawSeenPartsPairU16PairU16Tuple.from_values

local notation "RangeEmpty" =>
  modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.EMPTY

open ModbusRecordRead in
/-- On four bytes or more, the slice read gives the range. -/
theorem range_read_some (bytes : Slice U8) (h : 4 ≤ bytes.val.length) :
    GivesSome ((RangeLayout).read bytes) := by
  show GivesSome (modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes)
  unfold modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read
  rw [range_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of RW RangeEmpty
    ((RangeEmpty).start, (RangeEmpty).quantity, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _) wires_unit_size))
  rw [show modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.size
      RangeEmpty = layout.record_size RW RangeEmpty
      from rfl, hsz, bind_ok]
  split
  · rename_i hlt
    have hv := (UScalar.lt_equiv _ _).mp hlt
    simp only [core.num.Usize.saturating_add_val_eq] at hv
    simp at hv
    scalar_tac
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨w, hw⟩ :=
    pair_read_some _ _ (fun _ _ => rfl) bytes 0#usize 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a0 h0 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a0 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a1 _ =>
    tuple_read_some bytes a1
  rcases w with ⟨⟨v0, v1, ⟨⟩⟩, e⟩
  rw [ModbusRecordRead.pair_read_proj, hw, bind_ok]
  change GivesSome (Std.bind (RWFromValues (v0, v1, ())) (fun h => ok (some (h, e))))
  rw [show RWFromValues (v0, v1, ()) = ok (⟨v0, v1⟩ : modbus.ReadRange) from rfl, bind_ok]
  exact ⟨_, rfl⟩

/-- On four bytes or more, the slice read gives the range the parser reads,
and its four bytes. -/
theorem range_read_eq (bytes : Slice U8) (h : 4 ≤ bytes.val.length) :
    modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes =
      ok (some (rangeValue bytes.val, 4#usize)) := by
  obtain ⟨v, n, hw, hd⟩ := ModbusRecordRead.read_of_some range_read_sound bytes
    (range_read_some bytes h)
  simp only [rangeReads, h, ↓reduceIte, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 4#usize from UScalar.eq_of_val_eq hn.symm] at hw
  exact hw

/-- On fewer than four bytes, it gives nothing. -/
theorem range_read_short (bytes : Slice U8) (h : bytes.val.length < 4) :
    modbus.ReadRange.Insts.Fictionet_codecLayoutLayoutAReadRangeFlawRecordReadRangeFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.read bytes = ok none :=
  ModbusRecordRead.read_none range_read_sound bytes (by
    intro v n
    simp [rangeReads, show ¬ 4 ≤ bytes.val.length by omega])

#print axioms range_read_eq
#print axioms range_read_short

theorem range_start : ∃ s, (RangeLayout).parser = ok s := by
  exact range_shape.new_total

theorem range_emitter (v : modbus.ReadRange) (bytes : Slice U8) :
    EmitsAs (RangeLayout).emitEmitInst ((RangeLayout).emitter v bytes)
      (.Ok (beBytes 2 v.start.val ++ beBytes 2 v.quantity.val)) :=
  range_emits v bytes

theorem range_clone (v : modbus.ReadRange) : modbus.ReadRange.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) : modbus.ReadRange.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem range_assert_fields (v : modbus.ReadRange) :
    modbus.ReadRange.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl
theorem range_eq (v w : modbus.ReadRange) :
    ∃ r, modbus.ReadRange.Insts.CoreCmpPartialEqReadRange.eq v w = ok r ∧ (r = true ↔ v = w) := by
  obtain ⟨a, q⟩ := v
  obtain ⟨a', q'⟩ := w
  by_cases ha : a = a' <;>
    simp [modbus.ReadRange.Insts.CoreCmpPartialEqReadRange.eq, ha, modbus.ReadRange.mk.injEq]

#print axioms range_read_sound
#print axioms range_reads
#print axioms range_emitter

end ModbusReadRange
