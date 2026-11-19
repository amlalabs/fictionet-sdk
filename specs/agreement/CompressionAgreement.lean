import Http2EngineSpec.Hpack
import Http3Fields
import QpackCodecEquivalence

/-! Integer and Huffman wire contracts at the header-compression boundary.
The statements quantify over wire representations, including nonminimal
integers. Decoded octets remain opaque until HTTP field validation. -/

namespace CompressionAgreement

open Fictionet.Spec

theorem continuation_shape (bytes : List UInt8) :
    Hpack.ContShape bytes ↔ PrefixInt.isContList bytes = true := Iff.rfl

/-- Every HPACK integer is a prefix-int representation of the same value. -/
theorem hpack_integer (width : PrefixInt.PrefixSize) (flags value : Nat) (bytes : List UInt8)
    (wire : Hpack.IntWire width.n flags value bytes) : PrefixInt.Represents width bytes value :=
  ((PrefixInt.encoderMayAt_iff width flags value bytes).mp wire).1

/-- The reverse direction retains the caller's flag bits. -/
theorem prefix_integer {width : PrefixInt.PrefixSize} {bytes : List UInt8} {value : Nat}
    (wire : PrefixInt.Represents width bytes value) :
    Hpack.IntWire width.n (PrefixInt.flagBits width (bytes.headD 0)) value bytes := by
  cases bytes with
  | nil => cases wire
  | cons b rest =>
    exact (PrefixInt.encoderMayAt_iff width _ value _).mpr ⟨wire, b, rest, rfl, rfl⟩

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

theorem qpack_code_bits (code length : Nat) : Qpack.codeBits code length = Huffman.bitsOf code length :=
  rfl

theorem qpack_symbol_bits (byte : UInt8) : Qpack.symbolBits byte = Huffman.symBits (Huffman.octetSym byte) :=
  rfl

/-- The bit packing QPACK used before it took the Huffman spec's is that
packing on whole octets (`Qpack.CodecEquivalence.packBits_go_eq`). -/
theorem qpack_pack_go (fuel : Nat) (bits : List Bool) (enough : bits.length ≤ fuel)
    (aligned : bits.length % 8 = 0) : Qpack.Before.packBits.go fuel bits = Huffman.bitsToOctets bits :=
  Qpack.CodecEquivalence.packBits_go_eq fuel bits enough aligned

/-- QPACK and HPACK produce identical Huffman bytes for every octet string. -/
theorem qpack_huffman_encoding (plain : List UInt8) :
    Qpack.huffmanEncode plain = Huffman.encodeHuffman plain := rfl

theorem qpack_huffman_decodes (data plain : List UInt8) :
    Qpack.HuffmanDecodes data plain ↔ Huffman.encodeHuffman plain = data :=
  Huffman.huffmanDecodesTo_iff_encodeHuffman data plain

theorem qpack_decoder_output (data plain : List UInt8) (decoded : Qpack.huffmanDecode data = some plain) :
    Huffman.encodeHuffman plain = data :=
  Qpack.huffmanDecode_sound data plain decoded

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
