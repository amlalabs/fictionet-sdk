module

public import Huffman.Facts.ProtoSpec
public import Qpack.Spec.ProtoSpec

section

@[expose] public section

namespace Qpack
/-- Appendix A has 99 entries, indices 0 to 98. -/
theorem staticTable_length : staticTable.length = 99 := by decide +kernel

theorem huffmanCode_length : huffmanCode.length = 257 := Fictionet.Spec.Huffman.codeTable_length

/-- RFC 7541 Appendix B, used by RFC 9204 section 4.1.2: every character
code has at most thirty bits. This bound derives parser storage from advertised
decoded capacity, rather than imposing an unrelated string limit on the peer. -/
theorem symbolBits_bound (byte : UInt8) : (symbolBits byte).length ≤ 30 := by
  have table : (List.finRange 257).all
      (fun s => decide ((Fictionet.Spec.Huffman.code s).2 ≤ 30)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at table
  simp only [symbolBits, Fictionet.Spec.Huffman.symBits, Fictionet.Spec.Huffman.length_bitsOf]
  exact table _

theorem bitsToOctets_length : ∀ bits : List Bool,
    (Fictionet.Spec.Huffman.bitsToOctets bits).length ≤ bits.length
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => by
    have tail := bitsToOctets_length rest
    simp only [Fictionet.Spec.Huffman.bitsToOctets, List.length_cons] at tail ⊢
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] => by simp [Fictionet.Spec.Huffman.bitsToOctets]

theorem packBits_bound (bits : List Bool) : (packBits bits).length ≤ bits.length :=
  bitsToOctets_length bits

/-- A conservative byte bound, sufficient for capacity-compatible parsing.
The proof deliberately includes padding and works for the empty string. No
compression ratio or shortest encoding is assumed. -/
theorem huffmanEncode_bound (bytes : Bytes) :
    (huffmanEncode bytes).length ≤ 30 * bytes.length + 7 := by
  have symbols : (Fictionet.Spec.Huffman.huffBits bytes).length ≤ 30 * bytes.length := by
    induction bytes with
    | nil => simp [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits]
    | cons byte rest ih =>
      have one := symbolBits_bound byte
      simp only [symbolBits] at one
      simp only [Fictionet.Spec.Huffman.huffBits, Fictionet.Spec.Huffman.symsBits, List.map_cons,
        List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  have padding := Nat.mod_lt (8 - (Fictionet.Spec.Huffman.huffBits bytes).length % 8)
    (by decide : 0 < 8)
  unfold huffmanEncode Fictionet.Spec.Huffman.encodeHuffman
  apply Nat.le_trans (packBits_bound _)
  simp only [List.length_append, List.length_take, Fictionet.Spec.Huffman.padLen]
  omega

theorem huffmanDecode_sound (d s : Bytes) (h : huffmanDecode d = some s) :
    huffmanEncode s = d :=
  Fictionet.Spec.Huffman.huffmanDecode_sound d s h

/-! ### The reference decoder decides the shared relation

`huffmanDecode` reads codes greedily and accepts the candidate only if the
shared encoder writes exactly the data back. Because the code is prefix-free
and no octet's code is a prefix of valid padding, the greedy reading finds
the decoded string whenever there is one, so the decoder accepts exactly the
data the Huffman spec's relation allows (RFC 7541 Section 5.2). The proofs
are the Huffman spec's. -/

/- RFC 7541 §5.2, verbatim:

   Header field names and header field values can be represented as
   string literals.  A string literal is encoded as a sequence of
   octets, either by directly encoding the string literal's octets or by
   using a Huffman code (see [HUFFMAN]).

     0   1   2   3   4   5   6   7
   +---+---+---+---+---+---+---+---+
   | H |    String Length (7+)     |
   +---+---------------------------+
   |  String Data (Length octets)  |
   +-------------------------------+

                  Figure 4: String Literal Representation

   A string literal representation contains the following fields:

   H: A one-bit flag, H, indicating whether or not the octets of the
      string are Huffman encoded.

   String Length:  The number of octets used to encode the string
      literal, encoded as an integer with a 7-bit prefix (see
      Section 5.1).

   String Data:  The encoded data of the string literal.  If H is '0',
      then the encoded data is the raw octets of the string literal.  If
      H is '1', then the encoded data is the Huffman encoding of the
      string literal.

   String literals that use Huffman encoding are encoded with the
   Huffman code defined in Appendix B (see examples for requests in
   Appendix C.4 and for responses in Appendix C.6).  The encoded data is
   the bitwise concatenation of the codes corresponding to each octet of
   the string literal.

   As the Huffman-encoded data doesn't always end at an octet boundary,
   some padding is inserted after it, up to the next octet boundary.  To
   prevent this padding from being misinterpreted as part of the string
   literal, the most significant bits of the code corresponding to the
   EOS (end-of-string) symbol are used.

   Upon decoding, an incomplete code at the end of the encoded data is
   to be considered as padding and discarded.  A padding strictly longer
   than 7 bits MUST be treated as a decoding error.  A padding not
   corresponding to the most significant bits of the code for the EOS
   symbol MUST be treated as a decoding error.  A Huffman-encoded string
   literal containing the EOS symbol MUST be treated as a decoding
   error.
-/


/-- An octet's code followed by any bits reads as that octet. -/
theorem matchSymbol_code (b : UInt8) (rest : List Bool) :
    matchSymbol (symbolBits b ++ rest) = some (b, rest) :=
  Fictionet.Spec.Huffman.matchOctet_code b rest

/-- Valid padding starts with no octet's code. -/
theorem matchSymbol_padding {p : List Bool} (hp : Fictionet.Spec.Huffman.ValidPadding p) :
    matchSymbol p = none :=
  Fictionet.Spec.Huffman.matchOctet_padding hp

/-- The codes of an octet string followed by valid padding read back as the
string. -/
theorem readSymbols_huffBits (s : Bytes) (p : List Bool) (fuel : Nat)
    (hp : Fictionet.Spec.Huffman.ValidPadding p) (hs : s.length ≤ fuel) :
    readSymbols fuel (Fictionet.Spec.Huffman.huffBits s ++ p) = s :=
  Fictionet.Spec.Huffman.readOctets_huffBits s p fuel hp hs

/-- RFC 7541 Section 5.2: the reference decoder accepts exactly the data the
shared relation allows, and returns its decoded octets. -/
theorem huffmanDecode_iff (d s : Bytes) : huffmanDecode d = some s ↔ HuffmanDecodes d s :=
  Fictionet.Spec.Huffman.huffmanDecode_iff d s

/-- With `hi` above the prefix, `intEncode` is the prefix-int RFC encoder
with flag bits `hi / 2^n`. -/
theorem intEncode_rfcEncode (N : PrefixInt.PrefixSize) (hi v : Nat) (aligned : hi % 2 ^ N.n = 0) :
    intEncode N.n hi v = PrefixInt.rfcEncode N (hi / 2 ^ N.n) v := by
  unfold intEncode PrefixInt.rfcEncode PrefixInt.PrefixSize.maxPrefix
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)]

theorem Limits.string_budget (limits : Limits) (budget : Nat) :
    budget ≤ (limits.withStringBudget budget).maxStringLength := Nat.le_max_right _ _

theorem Limits.string_budget_covers (limits : Limits) (budget : Nat) :
    (limits.withStringBudget budget).CoversField budget := limits.string_budget budget

theorem Limits.huffman_budget (limits : Limits) {capacity : Nat} {bytes : Bytes}
    (fits : bytes.length ≤ capacity) :
    (huffmanEncode bytes).length ≤ (limits.withStringBudget (30 * capacity + 7)).maxStringLength := by
  have encoded := huffmanEncode_bound bytes
  have budget := limits.string_budget (30 * capacity + 7)
  omega

theorem readIntCont_nil (lim : Limits) (u : IntUse) (acc m count : Nat) :
    readIntCont lim u acc m count [] = .error .truncated := rfl

/-- One continuation octet, as the RFC 7541 Section 5.1 pseudocode reads it. -/
theorem readIntCont_cons (lim : Limits) (u : IntUse) (acc m count : Nat) (b : UInt8) (bs : Bytes) :
    readIntCont lim u acc m count (b :: bs) =
      let count := count + 1
      let acc := acc + (b.toNat % 128) * 2 ^ m
      if count > lim.maxOctets u ∨ acc > lim.maxValue u then .error .overLimit
      else if b.toNat ≥ 128 then readIntCont lim u acc (m + 7) count bs
      else .ok (acc, bs) := by
  rw [readIntCont, PrefixInt.readCont_cons]
  dsimp only
  by_cases over : lim.maxOctets u + 1 < count + 1 + 1 ∨
      lim.maxValue u < acc + b.toNat % 128 * 2 ^ m
  · have shared : (lim.forUse u).maxOctets < count + 1 + 1 ∨
        (lim.forUse u).maxValue < acc + PrefixInt.contBits b * 2 ^ m := over
    have here : count + 1 > lim.maxOctets u ∨ acc + b.toNat % 128 * 2 ^ m > lim.maxValue u := by
      omega
    rw [ite_eq_left shared, ite_eq_left here]
  · have shared : ¬ ((lim.forUse u).maxOctets < count + 1 + 1 ∨
        (lim.forUse u).maxValue < acc + PrefixInt.contBits b * 2 ^ m) := over
    have here : ¬ (count + 1 > lim.maxOctets u ∨
        acc + b.toNat % 128 * 2 ^ m > lim.maxValue u) := by
      omega
    rw [ite_eq_right shared, ite_eq_right here]
    by_cases flag : b.toNat ≥ 128
    · have flag' : PrefixInt.contFlag b = true := by simpa [PrefixInt.contFlag] using flag
      rw [ite_eq_left flag', ite_eq_left flag]
      rfl
    · have flag' : ¬ PrefixInt.contFlag b = true := by simpa [PrefixInt.contFlag] using flag
      rw [ite_eq_right flag', ite_eq_right flag]
      rfl

end Qpack

end
