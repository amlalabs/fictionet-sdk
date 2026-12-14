module

public import Huffman.Spec.ProtoSpec
public import Huffman.Spec.ProtoSpec.Strings
public import PrefixInt.Facts.ProtoSpec

section

@[expose] public section

namespace Fictionet.Spec.Huffman
theorem length_bitsOf (v len : Nat) : (bitsOf v len).length = len := by
  simp [bitsOf]

/-! ### Checks on the table

These are facts about Appendix B. They are checked by evaluation, so a
mistyped row breaks the build. -/

/-- Appendix B has 257 rows, symbols 0 to 256. -/
theorem codeTable_length : codeTable.length = 257 := by decide +kernel

/-- Every code value fits in its length, and lengths run from 5 to 30 bits
(the shortest and longest "len in bits" in Appendix B). -/
theorem codeTable_wellFormed :
    codeTable.all (fun (c, l) => 5 ≤ l && l ≤ 30 && c < 2 ^ l) = true := by decide +kernel

/-- EOS is 30 one bits. RFC 7541 Appendix B, row
`EOS (256) |11111111|11111111|11111111|111111 3fffffff [30]`. -/
theorem eos_code : code eos = (0x3fffffff, 30) := by decide +kernel

/-- Every symbol's code value fits in its length. -/
theorem code_lt (s : Sym) : (code s).1 < 2 ^ (code s).2 := by
  have h : (List.finRange 257).all (fun s => decide ((code s).1 < 2 ^ (code s).2)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h s

/-- Bit `i` of `bitsOf v len`, counted from the most significant end, is bit
`len - 1 - i` of `v`. -/
theorem getElem_bitsOf (v len i : Nat) (hi : i < (bitsOf v len).length) :
    (bitsOf v len)[i] = v.testBit (len - 1 - i) := by
  simp [bitsOf, List.getElem_map, List.getElem_reverse, List.getElem_range]

/-- One code is a prefix of another exactly when the longer one, shifted
right by the difference in lengths, equals the shorter one. -/
theorem bitsOf_prefix {c1 l1 c2 l2 : Nat} (h1 : c1 < 2 ^ l1) (h2 : c2 < 2 ^ l2)
    (h : bitsOf c1 l1 <+: bitsOf c2 l2) : l1 ≤ l2 ∧ c2 >>> (l2 - l1) = c1 := by
  have hle : l1 ≤ l2 := by
    have := h.length_le
    rwa [length_bitsOf, length_bitsOf] at this
  refine ⟨hle, Nat.eq_of_testBit_eq fun j => ?_⟩
  rw [Nat.testBit_shiftRight]
  by_cases hj : j < l1
  · have hi : l1 - 1 - j < (bitsOf c1 l1).length := by rw [length_bitsOf]; omega
    have hi2 : l1 - 1 - j < (bitsOf c2 l2).length := by rw [length_bitsOf]; omega
    have he := h.getElem hi
    rw [getElem_bitsOf, getElem_bitsOf] at he
    have e1 : l1 - 1 - (l1 - 1 - j) = j := by omega
    have e2 : l2 - 1 - (l1 - 1 - j) = l2 - l1 + j := by omega
    rw [e1, e2] at he
    exact he.symm
  · have a1 : c1 < 2 ^ j := Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have a2 : c2 < 2 ^ (l2 - l1 + j) :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow a1, Nat.testBit_lt_two_pow a2]

theorem prefixFreeCheck_true : prefixFreeCheck = true := by decide +kernel

/-- The code is prefix-free: no symbol's code is a prefix of another's. This is
what makes "the bitwise concatenation of the codes" decodable (RFC 7541
Section 5.2, "using a Huffman code"). RFC 7541 Appendix B: "a canonical Huffman
code". -/
theorem prefix_free (a b : Sym) (h : symBits a <+: symBits b) : a = b := by
  have hc := prefixFreeCheck_true
  simp only [prefixFreeCheck, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hc
  obtain ⟨hle, hsh⟩ := bitsOf_prefix (code_lt a) (code_lt b) h
  rcases hc a b with h1 | h1 | h1
  · exact h1
  · exact absurd hle h1
  · exact absurd hsh (by simpa using h1)

/-- The code is complete: the Kraft sum of the 257 codes is exactly 1
(measured in units of 2^-30). So every bit string is a sequence of whole codes
followed by an incomplete code, which is the reading Section 5.2 relies on
("an incomplete code at the end of the encoded data is to be considered as
padding"). -/
theorem kraft_complete :
    (codeTable.map (fun (_, l) => 2 ^ (30 - l))).sum = 2 ^ 30 := by decide +kernel

/-! ## Agreement of the encoder and decoder rules

With H = 1, the padding rules of Section 5.2 leave the encoder no choice: the
data that decodes to `s` is exactly the data a Huffman encoder must produce for
`s`. -/

theorem length_octetsBits (bs : List Byte) : (octetsBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => simp [octetsBits]
  | cons b bs ih =>
      simp only [octetsBits, List.flatMap_cons, List.length_append] at ih ⊢
      rw [ih, byteBits, length_bitsOf, List.length_cons]
      omega

theorem huffmanDecodesTo_iff_encodes (data s : List Byte) :
    HuffmanDecodesTo data s ↔ HuffmanEncodes s data := by
  have heos : (symBits eos).length = 30 := by decide +kernel
  constructor
  · rintro ⟨p, hbits, hlen, hpre⟩
    have hl := congrArg List.length hbits
    rw [length_octetsBits, List.length_append] at hl
    have hp : p.length = padLen (huffBits s).length := by
      unfold padLen; omega
    rw [List.prefix_iff_eq_take, hp] at hpre
    unfold HuffmanEncodes
    rw [hbits, ← hpre]
  · intro h
    refine ⟨_, h, ?_, List.take_prefix _ _⟩
    rw [List.length_take, heos]
    unfold padLen
    omega

/-! ### The reference encoder, over octets

`HuffmanEncodes` and `HuffmanDecodesTo` are stated on bit strings. The
reference encoder writes octets. On every octet string they agree: data
decodes to `s` exactly when it is the reference encoder's output for `s`. A
spec that accepts Huffman data by re-encoding (QPACK) therefore accepts
exactly the data Section 5.2 allows, valid EOS-prefix padding included. -/

/-- Every symbol's code is at least five bits long (Appendix B). -/
theorem code_length_ge (s : Sym) : 5 ≤ (code s).2 := by
  have h : (List.finRange 257).all (fun s => decide (5 ≤ (code s).2)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h s

theorem byteBits_eq (b : Byte) : byteBits b =
    [b.toNat.testBit 7, b.toNat.testBit 6, b.toNat.testBit 5, b.toNat.testBit 4,
      b.toNat.testBit 3, b.toNat.testBit 2, b.toNat.testBit 1, b.toNat.testBit 0] := rfl

/-- Eight bits read back as the octet they make. -/
theorem byteBits_bitsVal : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    byteBits (UInt8.ofNat (bitsVal [b0, b1, b2, b3, b4, b5, b6, b7])) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide +kernel

/-- An octet's eight bits make the octet again. -/
theorem bitsVal_byteBits (b : Byte) : UInt8.ofNat (bitsVal (byteBits b)) = b := by
  have h : (List.range 256).all
      (fun n => (UInt8.ofNat (bitsVal (byteBits (UInt8.ofNat n)))).toNat == n) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hb := h b.toNat b.toNat_lt
  rw [UInt8.ofNat_toNat] at hb
  exact UInt8.toNat_inj.mp hb

/-- Whole octets of bits, cut into octets, give the same bits back. -/
theorem octetsBits_bitsToOctets : ∀ bits : Bits, bits.length % 8 = 0 →
    octetsBits (bitsToOctets bits) = bits
  | [], _ => rfl
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | a :: b :: c :: d :: e :: f :: g :: h :: rest, hl => by
    have hrest : rest.length % 8 = 0 := by
      simp only [List.length_cons] at hl
      omega
    simp only [bitsToOctets, octetsBits, List.flatMap_cons]
    rw [byteBits_bitsVal]
    change [a, b, c, d, e, f, g, h] ++ octetsBits (bitsToOctets rest) =
      a :: b :: c :: d :: e :: f :: g :: h :: rest
    rw [octetsBits_bitsToOctets rest hrest]
    rfl

/-- The bits of octets, cut into octets, give the same octets back. -/
theorem bitsToOctets_octetsBits : ∀ data : List Byte, bitsToOctets (octetsBits data) = data
  | [] => rfl
  | b :: data => by
    have e : octetsBits (b :: data) = byteBits b ++ octetsBits data := by
      simp [octetsBits]
    rw [e, byteBits_eq]
    simp only [List.cons_append, List.nil_append, bitsToOctets]
    rw [← byteBits_eq, bitsVal_byteBits, bitsToOctets_octetsBits data]

/-- The reference encoder writes the one encoding Section 5.2 allows. -/
theorem encodeHuffman_encodes (s : List Byte) : HuffmanEncodes s (encodeHuffman s) := by
  have heos : (symBits eos).length = 30 := by decide +kernel
  unfold HuffmanEncodes encodeHuffman
  apply octetsBits_bitsToOctets
  have hpad : padLen (huffBits s).length < 8 := by unfold padLen; omega
  rw [List.length_append, List.length_take, heos, Nat.min_eq_left (by omega)]
  unfold padLen
  omega

/-- Section 5.2 allows exactly the reference encoder's output. -/
theorem encodes_iff_encodeHuffman (s data : List Byte) :
    HuffmanEncodes s data ↔ encodeHuffman s = data := by
  constructor
  · intro h
    unfold encodeHuffman
    unfold HuffmanEncodes at h
    rw [← h, bitsToOctets_octetsBits]
  · rintro rfl
    exact encodeHuffman_encodes s

/-- Huffman-encoded data decodes to `s` exactly when it is the reference
encoder's output for `s` (RFC 7541 Section 5.2). -/
theorem huffmanDecodesTo_iff_encodeHuffman (data s : List Byte) :
    HuffmanDecodesTo data s ↔ encodeHuffman s = data :=
  (huffmanDecodesTo_iff_encodes data s).trans (encodes_iff_encodeHuffman s data)

theorem huffmanDecode_sound (d s : List Byte) (h : huffmanDecode d = some s) :
    encodeHuffman s = d := by
  unfold huffmanDecode at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    exact hc
  · cases h

section Decoder

/-- What `matchOctet` tries for one symbol number. -/
def tryCode (bits : Bits) (s : Nat) : Option (Byte × Bits) :=
  match codeTable[s]? with
  | some (c, l) =>
    let cb := bitsOf c l
    if cb.isPrefixOf bits then some (s.toUInt8, bits.drop l) else none
  | none => none

theorem matchOctet_tryCode (bits : Bits) :
    matchOctet bits = (List.range 256).findSome? (tryCode bits) := rfl

theorem codeTable_get (s : Nat) (h : s < 256) :
    codeTable[s]? = some ((code ⟨s, by omega⟩).1, (code ⟨s, by omega⟩).2) := by
  have hl : s < codeTable.length := by
    rw [codeTable_length]
    omega
  simp only [code, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

theorem tryCode_lt (bits : Bits) (s : Nat) (h : s < 256) :
    tryCode bits s =
      if (symBits ⟨s, by omega⟩).isPrefixOf bits then
        some (s.toUInt8, bits.drop (symBits ⟨s, by omega⟩).length)
      else none := by
  unfold tryCode
  rw [codeTable_get s h, symBits, length_bitsOf]

theorem octetSym_toUInt8 (s : Nat) (h : s < 256) :
    octetSym s.toUInt8 = ⟨s, by omega⟩ := by
  apply Fin.ext
  simp only [octetSym]
  exact UInt8.toNat_ofNat_of_lt' h

theorem octetSym_injective {a b : Byte} (h : octetSym a = octetSym b) : a = b := by
  have := congrArg Fin.val h
  exact UInt8.toNat_inj.mp this

/-- What `matchOctet` reports is one octet's code and the bits after it. -/
theorem matchOctet_some {bits rest : Bits} {b : Byte}
    (h : matchOctet bits = some (b, rest)) : octetBits b ++ rest = bits := by
  rw [matchOctet_tryCode] at h
  obtain ⟨s, hs, hf⟩ := List.exists_of_findSome?_eq_some h
  have hs' := List.mem_range.mp hs
  rw [tryCode_lt bits s hs'] at hf
  split at hf
  · rename_i hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hpre := List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp hp)
    simp only [octetBits, octetSym_toUInt8 s hs']
    exact hpre
  · cases hf

/-- `matchOctet` reports nothing exactly when no octet's code starts the
bits. -/
theorem matchOctet_none (bits : Bits) :
    matchOctet bits = none ↔ ∀ b : Byte, ¬ octetBits b <+: bits := by
  rw [matchOctet_tryCode, List.findSome?_eq_none_iff]
  constructor
  · intro h b hb
    have hf := h b.toNat (List.mem_range.mpr b.toNat_lt)
    rw [tryCode_lt bits b.toNat b.toNat_lt] at hf
    have hp : (symBits ⟨b.toNat, by have := b.toNat_lt; omega⟩).isPrefixOf bits = true :=
      List.isPrefixOf_iff_prefix.mpr hb
    rw [ite_eq_left hp] at hf
    cases hf
  · intro h s hs
    have hs' := List.mem_range.mp hs
    rw [tryCode_lt bits s hs']
    apply ite_eq_right
    intro hp
    apply h s.toUInt8
    simp only [octetBits, octetSym_toUInt8 s hs']
    exact List.isPrefixOf_iff_prefix.mp hp

/-- An octet's code followed by any bits reads as that octet. -/
theorem matchOctet_code (b : Byte) (rest : Bits) :
    matchOctet (octetBits b ++ rest) = some (b, rest) := by
  cases h : matchOctet (octetBits b ++ rest) with
  | none => exact absurd (List.prefix_append _ _) ((matchOctet_none _).mp h b)
  | some found =>
    obtain ⟨b', rest'⟩ := found
    have he := matchOctet_some h
    have hsym : octetSym b' = octetSym b := by
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append (octetBits b') rest')
          (he ▸ List.prefix_append (octetBits b) rest) with hp | hp
      · exact prefix_free _ _ hp
      · exact (prefix_free _ _ hp).symm
    have hb := octetSym_injective hsym
    subst hb
    rw [List.append_cancel_left he]

/-- Valid padding starts with no octet's code. -/
theorem matchOctet_padding {p : Bits} (hp : ValidPadding p) : matchOctet p = none := by
  rw [matchOctet_none]
  intro b hb
  have he := prefix_free _ _ (hb.trans hp.2)
  have := congrArg Fin.val he
  have hb' := b.toNat_lt
  simp only [octetSym, eos] at this
  omega

theorem huffBits_cons (b : Byte) (t : List Byte) :
    huffBits (b :: t) = octetBits b ++ huffBits t := by
  simp [huffBits, symsBits, octetBits]

theorem length_le_huffBits : ∀ s : List Byte, s.length ≤ (huffBits s).length
  | [] => by simp [huffBits, symsBits]
  | b :: t => by
    rw [huffBits_cons, List.length_append, List.length_cons]
    have := length_le_huffBits t
    have hc := code_length_ge (octetSym b)
    simp only [octetBits, symBits, length_bitsOf]
    omega

/-- The codes of an octet string followed by valid padding read back as the
string. -/
theorem readOctets_huffBits : ∀ (s : List Byte) (p : Bits) (fuel : Nat), ValidPadding p →
    s.length ≤ fuel → readOctets fuel (huffBits s ++ p) = s
  | [], _, 0, _, _ => rfl
  | [], p, _ + 1, hp, _ => by
    simp only [huffBits, symsBits, List.map_nil, List.flatMap_nil, List.nil_append, readOctets,
      matchOctet_padding hp]
  | _ :: _, _, 0, _, h => absurd h (by simp)
  | b :: t, p, fuel + 1, hp, h => by
    rw [huffBits_cons, List.append_assoc]
    simp only [readOctets, matchOctet_code]
    rw [readOctets_huffBits t p fuel hp (by simp only [List.length_cons] at h; omega)]

/-- RFC 7541 Section 5.2: the reference decoder accepts exactly the data the
relation allows, and returns its decoded octets. -/
theorem huffmanDecode_iff (d s : List Byte) : huffmanDecode d = some s ↔ HuffmanDecodesTo d s := by
  constructor
  · intro h
    exact (huffmanDecodesTo_iff_encodeHuffman d s).mpr (huffmanDecode_sound d s h)
  · intro h
    have henc : encodeHuffman s = d := (huffmanDecodesTo_iff_encodeHuffman d s).mp h
    obtain ⟨p, hbits, hp⟩ := h
    have fuel : s.length ≤ (huffBits s ++ p).length := by
      rw [List.length_append]
      have := length_le_huffBits s
      omega
    unfold huffmanDecode
    dsimp only
    rw [hbits, readOctets_huffBits s p _ hp fuel, ite_eq_left henc]

/-- Data decodes to at most one octet string. -/
theorem huffmanDecodesTo_unique {d s t : List Byte} (hs : HuffmanDecodesTo d s)
    (ht : HuffmanDecodesTo d t) : s = t := by
  have a := (huffmanDecode_iff d s).mpr hs
  have b := (huffmanDecode_iff d t).mpr ht
  rw [a] at b
  exact Option.some.inj b

end Decoder
end Fictionet.Spec.Huffman

end
