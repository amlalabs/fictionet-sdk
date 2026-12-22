module

public import FictionetProtoHuffman.Groups.huffman_DECODE
public import HuffmanProofs.Lemmas.Facts
public import Library
import all FictionetProtoHuffman.Groups.huffman_DECODE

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

/-- A check over `List.range' 0 (k * b)` holds when it holds on each block of `b`. -/
theorem tableCheck_true_blocks (f : Nat → Bool) (b : Nat) :
    ∀ k, (∀ j < k, (List.range' (j * b) b).all f = true) → (List.range' 0 (k * b)).all f = true
  | 0, _ => by simp
  | k + 1, h => by
    rw [Nat.succ_mul, ← List.range'_append_1, List.all_append,
      tableCheck_true_blocks f b k (fun j hj => h j (by omega)), Nat.zero_add, h k (by omega),
      Bool.and_self]

/-- The same, for a list of `n = k * b` entries. -/
theorem tableCheck_true_blocks_of (f : Nat → Bool) (b k n : Nat) (size : k * b = n)
    (blocks : ∀ j < k, (List.range' (j * b) b).all f = true) : (List.range' 0 n).all f = true := by
  subst size
  exact tableCheck_true_blocks f b k blocks

/-- Rows of states 0 to 7. -/
theorem tableCheck_true_part0 :
    (List.range' (0 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 8 to 15. -/
theorem tableCheck_true_part1 :
    (List.range' (1 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 16 to 23. -/
theorem tableCheck_true_part2 :
    (List.range' (2 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 24 to 31. -/
theorem tableCheck_true_part3 :
    (List.range' (3 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 32 to 39. -/
theorem tableCheck_true_part4 :
    (List.range' (4 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 40 to 47. -/
theorem tableCheck_true_part5 :
    (List.range' (5 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 48 to 55. -/
theorem tableCheck_true_part6 :
    (List.range' (6 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 56 to 63. -/
theorem tableCheck_true_part7 :
    (List.range' (7 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 64 to 71. -/
theorem tableCheck_true_part8 :
    (List.range' (8 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 72 to 79. -/
theorem tableCheck_true_part9 :
    (List.range' (9 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 80 to 87. -/
theorem tableCheck_true_part10 :
    (List.range' (10 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 88 to 95. -/
theorem tableCheck_true_part11 :
    (List.range' (11 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 96 to 103. -/
theorem tableCheck_true_part12 :
    (List.range' (12 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 104 to 111. -/
theorem tableCheck_true_part13 :
    (List.range' (13 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 112 to 119. -/
theorem tableCheck_true_part14 :
    (List.range' (14 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 120 to 127. -/
theorem tableCheck_true_part15 :
    (List.range' (15 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 128 to 135. -/
theorem tableCheck_true_part16 :
    (List.range' (16 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 136 to 143. -/
theorem tableCheck_true_part17 :
    (List.range' (17 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 144 to 151. -/
theorem tableCheck_true_part18 :
    (List.range' (18 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 152 to 159. -/
theorem tableCheck_true_part19 :
    (List.range' (19 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 160 to 167. -/
theorem tableCheck_true_part20 :
    (List.range' (20 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 168 to 175. -/
theorem tableCheck_true_part21 :
    (List.range' (21 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 176 to 183. -/
theorem tableCheck_true_part22 :
    (List.range' (22 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 184 to 191. -/
theorem tableCheck_true_part23 :
    (List.range' (23 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 192 to 199. -/
theorem tableCheck_true_part24 :
    (List.range' (24 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 200 to 207. -/
theorem tableCheck_true_part25 :
    (List.range' (25 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 208 to 215. -/
theorem tableCheck_true_part26 :
    (List.range' (26 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 216 to 223. -/
theorem tableCheck_true_part27 :
    (List.range' (27 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 224 to 231. -/
theorem tableCheck_true_part28 :
    (List.range' (28 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 232 to 239. -/
theorem tableCheck_true_part29 :
    (List.range' (29 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 240 to 247. -/
theorem tableCheck_true_part30 :
    (List.range' (30 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Rows of states 248 to 255. -/
theorem tableCheck_true_part31 :
    (List.range' (31 * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true := by
  decide +kernel

/-- Each block of 128 rows (8 states) passes. -/
theorem tableCheck_true_parts :
    ∀ j < 32, (List.range' (j * 128) 128).all (fun i => rowOk (i / 16) (i % 16) (row (i / 16) (i % 16))) = true
  | 0, _ => tableCheck_true_part0
  | 1, _ => tableCheck_true_part1
  | 2, _ => tableCheck_true_part2
  | 3, _ => tableCheck_true_part3
  | 4, _ => tableCheck_true_part4
  | 5, _ => tableCheck_true_part5
  | 6, _ => tableCheck_true_part6
  | 7, _ => tableCheck_true_part7
  | 8, _ => tableCheck_true_part8
  | 9, _ => tableCheck_true_part9
  | 10, _ => tableCheck_true_part10
  | 11, _ => tableCheck_true_part11
  | 12, _ => tableCheck_true_part12
  | 13, _ => tableCheck_true_part13
  | 14, _ => tableCheck_true_part14
  | 15, _ => tableCheck_true_part15
  | 16, _ => tableCheck_true_part16
  | 17, _ => tableCheck_true_part17
  | 18, _ => tableCheck_true_part18
  | 19, _ => tableCheck_true_part19
  | 20, _ => tableCheck_true_part20
  | 21, _ => tableCheck_true_part21
  | 22, _ => tableCheck_true_part22
  | 23, _ => tableCheck_true_part23
  | 24, _ => tableCheck_true_part24
  | 25, _ => tableCheck_true_part25
  | 26, _ => tableCheck_true_part26
  | 27, _ => tableCheck_true_part27
  | 28, _ => tableCheck_true_part28
  | 29, _ => tableCheck_true_part29
  | 30, _ => tableCheck_true_part30
  | 31, _ => tableCheck_true_part31
  | _ + 32, h => absurd h (by omega)

theorem tableCheck_true : tableCheck = true := by
  unfold tableCheck
  rw [List.range_eq_range']
  exact tableCheck_true_blocks_of _ 128 32 4096 rfl tableCheck_true_parts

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
