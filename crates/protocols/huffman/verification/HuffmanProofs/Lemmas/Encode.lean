module

public import HuffmanProofs.Effect.Encode
public import HuffmanProofs.Lemmas.Length
import all FictionetProtoHuffman.Groups.huffman_CODES

@[expose] public section

open Aeneas Aeneas.Std Result Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open HuffmanProofs.Effect

namespace HuffmanRefines

/-- Bits of emitted octets, in transmission order. -/
def outBits (l : List U8) : Bits := octetsBits (l.map oct)

theorem outBits_append (a b : List U8) : outBits (a ++ b) = outBits a ++ outBits b := by
  simp [outBits, octetsBits_append]

theorem outBits_single (x : U8) : outBits [x] = bitsOf x.val 8 := by
  simp [outBits, octetsBits, byteBits, oct_toNat]

theorem outBits_eq_bytesBits (l : List U8) : outBits l = bytesBits l := by
  induction l with
  | nil => simp [outBits, bytesBits, octetsBits]
  | cons x xs ih =>
    simp only [outBits, List.map_cons, octetsBits_cons, byteBits, oct_toNat, bytesBits,
      List.flatMap_cons] at ih ⊢
    rw [ih]
    rfl

def plainOf (s : Slice U8) : List UInt8 := s.val.map oct

/-- Already emitted bits, pending low bits, and the codewords still to read. -/
def Coded (before : Bits) (whole : List UInt8) (rest : Slice U8) (p n : Nat) : Prop :=
  before ++ bitsOf p n ++ huffBits (plainOf rest) = huffBits whole

def Ended (before : Bits) (whole : List UInt8) (rest : Slice U8) (n : Nat) : Prop :=
  rest.length = 0 ∧ n = 0 ∧ before = target whole

def EncState (before : Bits) (whole : List UInt8) (rest : Slice U8) (p n : Nat) : Prop :=
  (Coded before whole rest p n ∧ n < 32) ∨ Ended before whole rest n

theorem codes_match : ∀ n : Fin 256,
    (huffman.CODES.val[n.val]'(by simp)).val =
      (codeTable.getD n.val (0, 0)).1 := by decide +kernel

theorem tableCode_eq (x : U8) : tableCode x = (code (octetSym (oct x))).1 := by
  have he : code (octetSym (oct x)) = codeTable.getD x.val (0, 0) := by
    simp only [code, octetSym, oct_toNat]
  rw [he]
  exact codes_match ⟨x.val, u8_lt x⟩

theorem tableCode_lt (b : U8) : tableCode b < 2 ^ tableLen b := by
  rw [tableCode_eq, tableLen_eq]
  have hc : code (octetSym (oct b)) = codeTable.getD b.val (0, 0) := by
    simp only [code, octetSym, oct_toNat]
  rw [hc]
  have h : ∀ n : Fin 256,
      (codeTable.getD n.val (0, 0)).1 < 2 ^ (codeTable.getD n.val (0, 0)).2 := by decide +kernel
  exact h ⟨b.val, u8_lt b⟩

theorem tableBits_eq_huffBits (l : List U8) : tableBits l = huffBits (l.map oct) := by
  induction l with
  | nil => simp [tableBits, huffBits, symsBits]
  | cons x xs ih =>
    simp only [tableBits, List.flatMap_cons, List.map_cons, huffBits, symsBits_cons,
      tableSymBits, symBits] at ih ⊢
    rw [tableCode_eq x, tableLen_eq x, ih]
    rfl

theorem paddedBits_huffBits (whole : List UInt8) : paddedBits (huffBits whole) = target whole := by
  unfold paddedBits Facts.target padLen
  have hk : (8 - (huffBits whole).length % 8) % 8 ≤ 8 := by omega
  rw [eos_take _ hk]
  rfl

theorem encCoded_iff (before : Bits) (whole : List UInt8) (rest : Slice U8) (p n : Nat) :
    EncCoded before (huffBits whole) rest p n ↔ Coded before whole rest p n := by
  unfold EncCoded Coded plainOf
  rw [tableBits_eq_huffBits]
  rfl

theorem encEnded_iff (before : Bits) (whole : List UInt8) (rest : Slice U8) (n : Nat) :
    EncEnded before (huffBits whole) rest n ↔ Ended before whole rest n := by
  unfold EncEnded Ended
  rw [paddedBits_huffBits]

theorem encLoopState_iff (before : Bits) (whole : List UInt8) (rest : Slice U8) (p n : Nat) :
    EncLoopState before (huffBits whole) rest p n ↔ EncState before whole rest p n := by
  unfold EncLoopState EncState
  rw [encCoded_iff, encEnded_iff]

theorem codes_at (x : U8) :
    ∃ c, Array.index_usize huffman.CODES (UScalar.cast .Usize x) = ok c ∧
      c.val = (code (octetSym (oct x))).1 := by
  obtain ⟨c, hc, hcv⟩ := code_index_effect x
  exact ⟨c, hc, hcv.trans (tableCode_eq x)⟩

theorem length_bounds (x : U8) : 5 ≤ (code (octetSym (oct x))).2 ∧
    (code (octetSym (oct x))).2 ≤ 30 := by
  rw [← tableLen_eq x]
  exact tableLen_bounds x

theorem encode_new_spec (plain : Slice U8) :
    huffman.Encode.new plain = ok (huffman.Encode.mk plain 0#u64 0#u32) :=
  encode_new_effect plain

theorem new_coded (plain : Slice U8) :
    Coded [] (plainOf plain) plain (0#u64).val (0#u32).val := by
  simp [Coded, bitsOf]

/-- Named outcome of `Encode::emit` against the RFC encoding invariant. -/
structure EmitSpecOutcome (before : Bits) (whole : List UInt8) (e : huffman.Encode) (out : Slice U8) where
  w : Usize
  done : Bool
  enc : huffman.Encode
  out' : Slice U8
  call : huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = ok ((w, done), enc, out')
  outLen : out'.length = out.length
  writtenLe : w.val ≤ out.length
  state : EncState (before ++ outBits (out'.val.take w.val)) whole enc.rest enc.pending.val enc.bits.val
  doneIff : done = true ↔ enc.rest.length = 0 ∧ enc.bits.val = 0
  fullWhenNotDone : done = false → w.val = out.length

theorem emit_outcome (before : Bits) (hb8 : before.length % 8 = 0) (whole : List UInt8)
    (e : huffman.Encode) (out : Slice U8)
    (hi : EncState before whole e.rest e.pending.val e.bits.val) :
    Nonempty (EmitSpecOutcome before whole e out) := by
  obtain ⟨em⟩ := emit_effect tableLen_bounds tableCode_lt before hb8 (huffBits whole) e out
    ((encLoopState_iff ..).2 hi)
  exact ⟨{
    w := em.w
    done := em.done
    enc := em.enc
    out' := em.out'
    call := em.call
    outLen := em.outLen
    writtenLe := em.writtenLe
    state := by
      have hs := (encLoopState_iff ..).1 em.state
      rwa [outBits_eq_bytesBits]
    doneIff := em.doneIff
    fullWhenNotDone := em.fullWhenNotDone
  }⟩

/-- Every buffer size, including no room: emission returns normally, preserves
the encoding invariant, and fills the buffer whenever more output remains. -/
theorem emit_spec (before : Bits) (hb8 : before.length % 8 = 0) (whole : List UInt8)
    (e : huffman.Encode) (out : Slice U8)
    (hi : EncState before whole e.rest e.pending.val e.bits.val) :
    ∃ w done e' out', huffman.Encode.Insts.Fictionet_codecEmitEmit.emit e out = ok ((w, done), e', out') ∧
      out'.length = out.length ∧ w.val ≤ out.length ∧
      EncState (before ++ outBits (out'.val.take w.val)) whole e'.rest e'.pending.val e'.bits.val ∧
      (done = true ↔ e'.rest.length = 0 ∧ e'.bits.val = 0) ∧
      (done = false → w.val = out.length) := by
  obtain ⟨em⟩ := emit_outcome before hb8 whole e out hi
  exists em.w, em.done, em.enc, em.out'
  refine ⟨em.call, em.outLen, em.writtenLe, ?_⟩
  exact ⟨em.state, em.doneIff, em.fullWhenNotDone⟩

#print axioms emit_outcome
#print axioms emit_spec

end HuffmanRefines
