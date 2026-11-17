import Http2EngineSpec.Hpack
import Http3Fields

/-! Integer and Huffman wire contracts at the header-compression boundary.
The statements quantify over wire representations, including nonminimal
integers. Decoded octets remain opaque until HTTP field validation. -/

namespace CompressionAgreement

open Fictionet.Spec

theorem continuation_shape (bytes : List UInt8) :
    Hpack.ContShape bytes ↔ PrefixInt.isContList bytes = true := by
  induction bytes with
  | nil => simp [Hpack.ContShape, PrefixInt.isContList]
  | cons b bytes ih =>
      cases bytes with
      | nil => simp [Hpack.ContShape, PrefixInt.isContList, PrefixInt.contFlag]
      | cons c rest =>
          simp only [Hpack.ContShape, PrefixInt.isContList, Bool.and_eq_true, PrefixInt.contFlag,
            decide_eq_true_eq]
          exact and_congr_right (fun _ => ih)

/-- Every HPACK integer is a prefix-int representation of the same value. -/
theorem hpack_integer (width : PrefixInt.PrefixSize) (flags value : Nat) (bytes : List UInt8)
    (wire : Hpack.IntWire width.n flags value bytes) : PrefixInt.Represents width bytes value := by
  cases bytes with
  | nil => exact False.elim wire
  | cons b rest =>
      change b.toNat / 2 ^ width.n = flags ∧ _ at wire
      by_cases small : value < 2 ^ width.n - 1
      · have w := (ite_eq_left small ▸ wire.2)
        rcases w with ⟨prefixValue, rfl⟩
        have smallPrefix : PrefixInt.prefixBits width b < width.maxPrefix := by
          simpa only [PrefixInt.prefixBits, PrefixInt.PrefixSize.maxPrefix, prefixValue] using small
        have represented := PrefixInt.Represents.inPrefix b smallPrefix
        simpa only [PrefixInt.prefixBits, prefixValue] using represented
      · have w := (ite_eq_right small ▸ wire.2)
        rcases w with ⟨prefixValue, shape, valueEq⟩
        have full : PrefixInt.prefixBits width b = width.maxPrefix := prefixValue
        have represented := PrefixInt.Represents.extended b rest full ((continuation_shape rest).mp shape)
        have eq : width.maxPrefix + PrefixInt.contValue rest = value := by
          change 2 ^ width.n - 1 + Hpack.contValue rest = value
          omega
        exact eq ▸ represented

/-- The reverse direction retains the caller's flag bits. -/
theorem prefix_integer {width : PrefixInt.PrefixSize} {bytes : List UInt8} {value : Nat}
    (wire : PrefixInt.Represents width bytes value) :
    Hpack.IntWire width.n (PrefixInt.flagBits width (bytes.headD 0)) value bytes := by
  cases wire with
  | inPrefix b small =>
      simp only [List.headD_cons, PrefixInt.flagBits, Hpack.IntWire, PrefixInt.prefixBits]
      have fits : b.toNat % 2 ^ width.n < 2 ^ width.n - 1 := small
      simp [fits]
  | extended b rest full shape =>
      have large : ¬ width.maxPrefix + PrefixInt.contValue rest < 2 ^ width.n - 1 := by
        unfold PrefixInt.PrefixSize.maxPrefix
        omega
      simp only [List.headD_cons, PrefixInt.flagBits, Hpack.IntWire, large, ite_false]
      refine ⟨trivial, full, (continuation_shape rest).mpr shape, ?_⟩
      change PrefixInt.contValue rest = (2 ^ width.n - 1 + PrefixInt.contValue rest) - (2 ^ width.n - 1)
      omega

/-- HPACK's string rule accepts exactly the shared Huffman encoder's wire
contract, including the EOS-prefix padding rule. -/
theorem hpack_huffman (data plain : List UInt8) :
    Hpack.HuffDecodes data plain ↔ Huffman.HuffmanEncodes plain data :=
  Huffman.huffmanDecodesTo_iff_encodes data plain

theorem prefix_encoder_hpack (width : PrefixInt.PrefixSize) (flags value : Nat)
    (fits : PrefixInt.FlagsFit width flags) :
    Hpack.IntWire width.n flags value (PrefixInt.rfcEncode width flags value) := by
  obtain ⟨⟨represented, first, rest, bytes, flag⟩, _⟩ := PrefixInt.rfcEncode_allowed width flags value fits
  have wire := prefix_integer represented
  rw [bytes, List.headD_cons, flag] at wire
  simpa only [← bytes] using wire

theorem hpack_huffman_string (plain header data : List UInt8)
    (lengthWire : Hpack.IntWire 7 1 data.length header)
    (encoded : Huffman.HuffmanEncodes plain data) :
    Hpack.StrWire Hpack.anyInt plain (header ++ data) := by
  exact ⟨true, data.length, header, data, rfl, ⟨lengthWire, trivial⟩, rfl,
    (hpack_huffman data plain).mpr encoded⟩

/-- The HPACK instruction processor retains every decoded name, value and
never-indexed flag in the order required by the codec. -/
theorem hpack_never_indexed (context : Hpack.Ctx) (fieldName value : List UInt8) :
    Hpack.step context (.literal .neverIndexed (.literal fieldName) value) =
      some (some ⟨⟨fieldName, value⟩, true⟩, context) := by
  simp [Hpack.step]

/-- QPACK's HTTP/3 field adapter keeps occurrence protection and names even
when the HTTP semantics layer trims a value. -/
theorem qpack_field_metadata (fields : List Qpack.FieldLine) :
    (Http3Spec.Fields.normalize fields).map (fun f => (f.name, f.neverIndex)) =
      fields.map (fun f => (f.name, f.neverIndex)) :=
  Http3Spec.Fields.normalize_metadata fields

theorem qpack_code_bits (code length : Nat) : Qpack.codeBits code length = Huffman.bitsOf code length := by
  apply List.ext_getElem
  · simp [Qpack.codeBits, Huffman.length_bitsOf]
  · intro i hi hj
    simp only [Qpack.codeBits, Huffman.bitsOf, List.getElem_map,
      List.length_range, List.getElem_reverse, List.getElem_range, Nat.testBit_eq_decide_div_mod_eq]
    apply Bool.eq_iff_iff.mpr
    simp

theorem qpack_symbol_bits (byte : UInt8) : Qpack.symbolBits byte = Huffman.symBits (Huffman.octetSym byte) := by
  have table : Qpack.huffmanCode = Huffman.codeTable := rfl
  have index : byte.toNat < Huffman.codeTable.length := by
    rw [Huffman.codeTable_length]
    have bound := byte.toNat_lt
    omega

  simp only [Qpack.symbolBits, table, Huffman.symBits, Huffman.code, Huffman.octetSym,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem index, Option.getD_some]
  exact qpack_code_bits _ _

theorem qpack_pack_go (fuel : Nat) (bits : List Bool) (enough : bits.length ≤ fuel)
    (aligned : bits.length % 8 = 0) : Qpack.packBits.go fuel bits = Huffman.bitsToOctets bits := by
  induction fuel generalizing bits with
  | zero =>
      have empty : bits = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst empty
      rfl
  | succ fuel ih =>
      rcases bits with _ | ⟨b0, tail⟩
      · rfl
      rcases tail with _ | ⟨b1, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b2, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b3, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b4, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b5, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b6, tail⟩
      · simp at aligned
      rcases tail with _ | ⟨b7, tail⟩
      · simp at aligned
      change Qpack.bitsToByte [b0,b1,b2,b3,b4,b5,b6,b7] :: Qpack.packBits.go fuel tail =
        UInt8.ofNat (Huffman.bitsVal [b0,b1,b2,b3,b4,b5,b6,b7]) :: Huffman.bitsToOctets tail
      congr 1
      exact ih tail (by simp only [List.length_cons] at enough; omega)
        (by simp only [List.length_cons] at aligned; omega)

/-- QPACK and HPACK produce identical Huffman bytes for every octet string. -/
theorem qpack_huffman_encoding (plain : List UInt8) :
    Qpack.huffmanEncode plain = Huffman.encodeHuffman plain := by
  have symbols : plain.flatMap Qpack.symbolBits = Huffman.huffBits plain := by
    simp only [Huffman.huffBits, Huffman.symsBits, List.flatMap_map]
    congr 1
    funext byte
    exact qpack_symbol_bits byte
  have eos : Qpack.eosBits = Huffman.symBits Huffman.eos := by
    rw [Qpack.eosBits, qpack_code_bits]
    rfl
  unfold Qpack.huffmanEncode Huffman.encodeHuffman
  rw [symbols, eos]
  apply qpack_pack_go
  · exact Nat.le_refl _
  · have eosLength : (Huffman.symBits Huffman.eos).length = 30 := by decide
    simp only [List.length_append, List.length_take, eosLength]
    have padding := Nat.mod_lt (8 - (Huffman.huffBits plain).length % 8) (by decide : 0 < 8)
    omega

theorem qpack_huffman_decodes (data plain : List UInt8) :
    Qpack.HuffmanDecodes data plain ↔ Huffman.encodeHuffman plain = data := by
  rw [Qpack.HuffmanDecodes, qpack_huffman_encoding]

theorem qpack_decoder_output (data plain : List UInt8) (decoded : Qpack.huffmanDecode data = some plain) :
    Huffman.encodeHuffman plain = data := by
  rw [← qpack_huffman_encoding]
  exact Qpack.huffmanDecode_sound data plain decoded

#print axioms hpack_integer
#print axioms prefix_integer
#print axioms prefix_encoder_hpack
#print axioms hpack_huffman
#print axioms hpack_huffman_string
#print axioms hpack_never_indexed
#print axioms qpack_field_metadata
#print axioms qpack_huffman_encoding
#print axioms qpack_decoder_output

end CompressionAgreement
