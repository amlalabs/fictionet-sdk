import CodecMeaning.Command
import ModbusRecordRead
import FictionetProtoModbus

/-! # The MBAP header

`layout_record` proves from `layout!`'s field list (`protocols/modbus/src/modbus.rs`)
what the parser, `Layout::read` and the emitter do: the transaction, protocol and
length words, big-endian, then the unit byte. The facts about places and words
here are shared with the other Modbus records' proofs. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_modbus CodecInputProofs Wire CodecMeaning

namespace ModbusHeader

def wordStart : parse.Uint parse.Be U16 2#usize :=
  ⟨0#u64, 0#usize, false, none, ()⟩
def byteStart : parse.Uint parse.Be U8 1#usize :=
  ⟨0#u64, 0#usize, false, none, ()⟩

theorem place0 : IScalar.hcast .Usize 0#isize = 0#usize := UScalar.eq_of_val_eq (by simp)
theorem place1 : IScalar.hcast .Usize 1#isize = 1#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place2 : IScalar.hcast .Usize 2#isize = 2#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])
theorem place3 : IScalar.hcast .Usize 3#isize = 3#usize := UScalar.eq_of_val_eq (by
  rcases System.Platform.numBits_eq with h | h <;> simp [h])

def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))
def headerValue (l : Bytes) : modbus.Header :=
  ⟨field16 l 0, field16 l 2, field16 l 4, uintOf .U8 (beNat ((l.drop 6).take 1))⟩

def headerReads (l : Bytes) : Verdict modbus.Header error.Flaw :=
  if 7 ≤ l.length then .last (headerValue l) 7
  else .short (if l = [] then .nothing else .refuse .Cut)

theorem beNat2 (l : Bytes) (k : Nat) : beNat ((l.drop k).take 2) ≤ 65535 := by
  have hn := beNat_lt ((l.drop k).take 2)
  have h2 : ((l.drop k).take 2).length ≤ 2 := by simp
  have : 256 ^ ((l.drop k).take 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by omega) h2
  omega

theorem field16_val (l : Bytes) (k : Nat) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have := beNat2 l k
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

layout_record header : modbus.Header reads headerReads {
  transaction: u16 be,
  protocol: u16 be,
  length: u16 be,
  unit: u8,
}

local notation "HW" => modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple
local notation "HWFromValues" => modbus.Header.Insts.Fictionet_codecLayoutWritesPairIntU16BePairIntU16BePairIntU16BePairU8TupleFlawSeenPartsPairU16PairU16PairU16PairU8Tuple.from_values

local notation "HeaderEmpty" =>
  modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.EMPTY

open ModbusRecordRead in
/-- On seven bytes or more, the slice read gives the header. -/
theorem header_read_some (bytes : Slice U8) (h : 7 ≤ bytes.val.length) :
    GivesSome ((HeaderLayout).read bytes) := by
  show GivesSome (modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes)
  unfold modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read
  rw [header_opens, bind_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsz := record_size_of HW HeaderEmpty
    ((HeaderEmpty).transaction, (HeaderEmpty).protocol, (HeaderEmpty).length, (HeaderEmpty).unit, ()) _ rfl
    (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (int16_size _ _)
      (wires_pair_size _ _ _ _ _ _ (u8_size (HeaderEmpty).unit).1 wires_unit_size))))
  rw [show modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.size
      HeaderEmpty = layout.record_size HW HeaderEmpty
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
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a1 h1 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a1 2#usize
      (fun s hs => u16_be_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a2 h2 =>
    pair_read_some _ _ (fun _ _ => rfl) bytes a2 1#usize
      (fun s hs => u8_read_some s (by rw [hs, List.length_drop]; scalar_tac)) (by scalar_tac) fun a3 _ =>
    tuple_read_some bytes a3
  rcases w with ⟨⟨v0, v1, v2, v3, ⟨⟩⟩, e⟩
  rw [ModbusRecordRead.pair_read_proj, hw, bind_ok]
  change GivesSome (Std.bind (HWFromValues (v0, v1, v2, v3, ())) (fun h => ok (some (h, e))))
  rw [show HWFromValues (v0, v1, v2, v3, ()) = ok (⟨v0, v1, v2, v3⟩ : modbus.Header) from rfl, bind_ok]
  exact ⟨_, rfl⟩

/-- On seven bytes or more, the slice read gives the header the parser
reads, and its seven bytes. -/
theorem header_read_eq (bytes : Slice U8) (h : 7 ≤ bytes.val.length) :
    modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes =
      ok (some (headerValue bytes.val, 7#usize)) := by
  obtain ⟨v, n, hw, hd⟩ := ModbusRecordRead.read_of_some header_read_sound bytes
    (header_read_some bytes h)
  simp only [headerReads, h, ↓reduceIte, Verdict.last.injEq] at hd
  obtain ⟨rfl, hn⟩ := hd
  rw [show n = 7#usize from UScalar.eq_of_val_eq hn.symm] at hw
  exact hw

/-- On fewer than seven bytes, it gives nothing. -/
theorem header_read_short (bytes : Slice U8) (h : bytes.val.length < 7) :
    modbus.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe2PutUintBe1Flaw.read bytes = ok none :=
  ModbusRecordRead.read_none header_read_sound bytes (by
    intro v n
    simp [headerReads, show ¬ 7 ≤ bytes.val.length by omega])

#print axioms header_read_eq
#print axioms header_read_short

theorem header_emitter (v : modbus.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter v bytes)
      (.Ok (beBytes 2 v.transaction.val ++ (beBytes 2 v.protocol.val ++
        (beBytes 2 v.length.val ++ beBytes 1 v.unit.val)))) :=
  header_emits v bytes

theorem header_clone (v : modbus.Header) : modbus.Header.Insts.CoreCloneClone.clone v = ok v := rfl
theorem seen_clone (v : Seen) : modbus.Header.CODEC.Seen.Insts.CoreCloneClone.clone v = ok v := rfl
theorem header_assert_fields (v : modbus.Header) :
    modbus.Header.Insts.CoreCmpEq.assert_fields_are_eq v = ok () := rfl

theorem header_eq (v w : modbus.Header) :
    ∃ r, modbus.Header.Insts.CoreCmpPartialEqHeader.eq v w = ok r ∧ (r = true ↔ v = w) := by
  obtain ⟨t, p, l, u⟩ := v
  obtain ⟨t', p', l', u'⟩ := w
  by_cases ht : t = t' <;> by_cases hp : p = p' <;> by_cases hl : l = l' <;>
    simp [modbus.Header.Insts.CoreCmpPartialEqHeader.eq, ht, hp, hl, modbus.Header.mk.injEq]

#print axioms header_read_sound
#print axioms header_reads
#print axioms header_emitter

end ModbusHeader
