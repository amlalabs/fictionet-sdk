module

public import HuffmanProofs.Effect.Length
public import HuffmanProofs.Lemmas.Decode
import all FictionetProtoHuffman.Groups.huffman_LENGTHS

@[expose] public section

open Aeneas Aeneas.Std Result Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open HuffmanProofs.Effect

namespace HuffmanRefines

def lengthPlain (s : Slice U8) : List UInt8 := s.val.map oct

theorem lengths_match : ∀ n : Fin 256,
    (huffman.LENGTHS.val[n.val]'(by simp; omega)).val =
      (codeTable.getD n.val (0, 0)).2 := by decide +kernel

theorem tableLen_eq (x : U8) : tableLen x = (code (octetSym (oct x))).2 := by
  have hc : code (octetSym (oct x)) = codeTable.getD x.val (0, 0) := by
    simp only [code, octetSym, oct_toNat]
  rw [hc]
  exact lengths_match ⟨x.val, u8_lt x⟩

theorem tableLen_bounds (b : U8) : 5 ≤ tableLen b ∧ tableLen b ≤ 30 := by
  rw [tableLen_eq]
  have hc : code (octetSym (oct b)) = codeTable.getD b.val (0, 0) := by
    simp only [code, octetSym, oct_toNat]
  rw [hc]
  have h : ∀ n : Fin 256,
      5 ≤ (codeTable.getD n.val (0, 0)).2 ∧ (codeTable.getD n.val (0, 0)).2 ≤ 30 := by decide +kernel
  exact h ⟨b.val, u8_lt b⟩

theorem sumTableLens_eq (l : List U8) :
    sumTableLens l = (huffBits (l.map oct)).length := by
  induction l with
  | nil => simp [sumTableLens, huffBits, symsBits]
  | cons x xs ih =>
    simp [sumTableLens, huffBits, symsBits_cons, symBits, length_bitsOf, tableLen_eq, ih]

theorem length_at (x : U8) :
    ∃ n, Array.index_usize huffman.LENGTHS (UScalar.cast .Usize x) = ok n ∧
      n.val = (code (octetSym (oct x))).2 := by
  obtain ⟨n, hn, hnv⟩ := length_index_effect x
  exact ⟨n, hn, hnv.trans (tableLen_eq x)⟩

theorem length_usize_lt : Usize.max < 2 ^ 64 := HuffmanProofs.Effect.length_usize_lt
theorem length_u128_max : U128.max = 2 ^ 128 - 1 := HuffmanProofs.Effect.length_u128_max
theorem length_usize_min : 255 ≤ Usize.max := HuffmanProofs.Effect.length_usize_min

/-- Exact bit counting on every translated slice, then saturation of the
octet count only. No prefix of the input is discarded on overflow. -/
theorem long_length_spec (plain : Slice U8) :
    ∃ n, huffman.long_len plain = ok n ∧
      n.val = min (((huffBits (lengthPlain plain)).length + 7) / 8) Usize.max := by
  obtain ⟨n, hn, hnv⟩ := long_len_effect tableLen_bounds plain
  exact ⟨n, hn, by rw [hnv, sumTableLens_eq]; rfl⟩

theorem short_length_spec (plain : Slice U8) (short : plain.length ≤ Usize.max / 32) :
    ∃ n, huffman.short_len plain = ok n ∧
      n.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
  obtain ⟨n, hn, hnv⟩ := short_len_effect tableLen_bounds plain short
  exact ⟨n, hn, by rw [hnv, sumTableLens_eq]; rfl⟩

theorem encoded_length_spec (plain : Slice U8) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = min (((huffBits (lengthPlain plain)).length + 7) / 8) Usize.max := by
  obtain ⟨n, hn, hnv⟩ := encoded_len_effect tableLen_bounds plain
  exact ⟨n, hn, by rw [hnv, sumTableLens_eq]; rfl⟩

theorem encoded_length_exact (plain : Slice U8)
    (fits : ((huffBits (lengthPlain plain)).length + 7) / 8 ≤ Usize.max) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
  obtain ⟨n, hn, hnv⟩ := encoded_length_spec plain
  exact ⟨n, hn, hnv.trans (Nat.min_eq_left fits)⟩

theorem encoded_length_bounded (plain : Slice U8) (bound : plain.length ≤ Usize.max / 4) :
    ∃ n, huffman.encoded_len plain = ok n ∧
      n.val = ((huffBits (lengthPlain plain)).length + 7) / 8 := by
  apply encoded_length_exact
  have hle := huffBits_length_le (lengthPlain plain)
  have hsl : (lengthPlain plain).length = plain.length := by simp [lengthPlain]
  have hm := length_usize_min
  omega

#print axioms encoded_length_spec
#print axioms encoded_length_exact
#print axioms encoded_length_bounded

end HuffmanRefines
