import CodecMeaning.Command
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
