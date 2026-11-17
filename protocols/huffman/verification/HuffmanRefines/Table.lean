module

public import FictionetProtoHuffman.Groups.huffman_DECODE
public import HuffmanFacts
public import Library

@[expose] public section

/-! # The decoder's transition table against Appendix B

`huffman.DECODE` is the Rust table. `tableCheck_true` checks, by evaluation, every
row against the bits of the states (`statePrefix` in `HuffmanFacts`) and the
codes of Appendix B: a row either completes EOS, or completes one octet's
code and leaves the rest as the next state's bits, or only extends the bits.
The translated row lookup is proved in `HuffmanRefines.Decode`.
-/

open Aeneas Aeneas.Std Result
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- The row for state `s` and nibble `n`, as a number: 16 bits of the word
`DECODE[4 * s + n / 4]`. -/
def row (s n : Nat) : Nat :=
  ((huffman.DECODE.val.getD (s * 4 + n / 4) 0#u64).val >>> (n % 4 * 16)) % 65536

/-- What a row must say about state `s` and nibble `n`: 65535 when the bits
complete EOS; otherwise the next state in the low octet, and when that state
is below 15, the symbol completed in the high octet. -/
def rowOk (s n r : Nat) : Bool :=
  if r = 65535 then (symBits eos).isPrefixOf (pre s ++ bitsOf n 4)
  else if r % 256 < 15 then
    symBits ⟨r / 256 % 256, by omega⟩ ++ pre (r % 256) == pre s ++ bitsOf n 4
  else pre (r % 256) == pre s ++ bitsOf n 4

def tableCheck : Bool :=
  (List.range 4096).all fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))

theorem tableCheck_true : tableCheck = true := by decide +kernel

theorem row_ok (s n : Nat) (hs : s < 256) (hn : n < 16) : rowOk s n (row s n) = true := by
  have h := tableCheck_true
  simp only [tableCheck, List.all_eq_true, List.mem_range] at h
  have := h (s * 16 + n) (by omega)
  rwa [show (s * 16 + n) / 16 = s by omega, show (s * 16 + n) % 16 = n by omega] at this

/-- An octet's bits are its high nibble's then its low nibble's. -/
theorem byteBits_nibbles (b : UInt8) : byteBits b = bitsOf (b.toNat / 16) 4 ++ bitsOf (b.toNat % 16) 4 := by
  have h : (List.range 256).all (fun v => bitsOf v 8 == bitsOf (v / 16) 4 ++ bitsOf (v % 16) 4) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h b.toNat b.toNat_lt

/-- Reading one nibble from state `s` after the symbols `out`: EOS, or the
symbols and state the row gives. -/
inductive Nibble (out : List UInt8) (s n : Nat) : Prop where
  | eos (r : Bits) : row s n = 65535 → pre s ++ bitsOf n 4 = symBits eos ++ r → Nibble out s n
  | emit : row s n ≠ 65535 → row s n % 256 < 15 →
      huffBits out ++ pre s ++ bitsOf n 4 =
        huffBits (out ++ [UInt8.ofNat (row s n / 256 % 256)]) ++ pre (row s n % 256) →
      Nibble out s n
  | more : row s n ≠ 65535 → ¬ row s n % 256 < 15 →
      huffBits out ++ pre s ++ bitsOf n 4 = huffBits out ++ pre (row s n % 256) →
      Nibble out s n

theorem nibble (out : List UInt8) (s n : Nat) (hs : s < 256) (hn : n < 16) : Nibble out s n := by
  have h := row_ok s n hs hn
  unfold rowOk at h
  by_cases hf : row s n = 65535
  · simp only [hf, ↓reduceIte, List.isPrefixOf_iff_prefix] at h
    obtain ⟨r, hr⟩ := h
    exact .eos r hf hr.symm
  · by_cases he : row s n % 256 < 15
    · simp only [hf, he, ↓reduceIte, beq_iff_eq] at h
      refine .emit hf he ?_
      have hsym : octetSym (UInt8.ofNat (row s n / 256 % 256)) = ⟨row s n / 256 % 256, by omega⟩ := by
        apply Fin.ext
        simp [octetSym]
      rw [huffBits_append, List.append_assoc, ← h]
      simp [huffBits, symsBits, hsym, List.append_assoc]
    · simp only [hf, he, ↓reduceIte, beq_iff_eq] at h
      exact .more hf he (by rw [List.append_assoc, h])

/-- The symbol a row (not 65535) completed, if any. -/
def emitted (r : Nat) : List UInt8 := if r % 256 < 15 then [UInt8.ofNat (r / 256 % 256)] else []

theorem nibble_go (out : List UInt8) (s n : Nat) (hs : s < 256) (hn : n < 16) (hne : row s n ≠ 65535) :
    huffBits out ++ pre s ++ bitsOf n 4 = huffBits (out ++ emitted (row s n)) ++ pre (row s n % 256) := by
  rcases nibble out s n hs hn with ⟨r, hr, _⟩ | ⟨_, he, h⟩ | ⟨_, he, h⟩
  · exact absurd hr hne
  · simp only [emitted, he, ↓reduceIte]; exact h
  · simp only [emitted, he, ↓reduceIte, List.append_nil]; exact h

theorem nibble_eos (out : List UInt8) (s n : Nat) (hs : s < 256) (hn : n < 16) (h : row s n = 65535) :
    ∃ r, pre s ++ bitsOf n 4 = symBits eos ++ r := by
  rcases nibble out s n hs hn with ⟨r, _, hr⟩ | ⟨hne, _, _⟩ | ⟨hne, _, _⟩
  · exact ⟨r, hr⟩
  · exact absurd h hne
  · exact absurd h hne

end HuffmanRefines
