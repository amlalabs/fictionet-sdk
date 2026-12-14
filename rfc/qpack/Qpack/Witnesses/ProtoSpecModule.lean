module

public import Qpack.Facts.DecodeTable
public import Qpack.Spec.DecodeState
public import Qpack.Spec.DecodeState.DecoderRules
public import Qpack.Spec.DecodeState.Encoder
public import Qpack.Spec.DecodeState.Histories

section

@[expose] public section

namespace Qpack
example : parseEncoderInstr ({ floorLimits with maxStringLength := 0 }.withStringBudget 34)
    [0x41, 120, 1, 121] = .ok (.insertLiteral [120] [121], []) := by decide +kernel

example : parseEncoderInstr { floorLimits with maxStringLength := 0 }
    [0x41, 120, 1, 121] = .error .overLimit := by decide +kernel

example : (huffmanEncode [255, 0, 255]).length ≤ 30 * 3 + 7 := huffmanEncode_bound _

/-! ### Checks -/

/-- RFC 9204 Appendix B.1: the section is the prefix with Required Insert
Count 0 and Base 0, then one literal with static name reference 1. -/
example : readSection floorLimits
    [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] =
    .ok (⟨0, false, 0⟩, [.literalRef false (.static 1) (ascii "/index.html")]) := by
  decide +kernel

/-- The B.1 section is one the writer may produce for maximum capacity 0,
Required Insert Count 0 and Base 0. -/
example : SectionOctets 0 0 0 [.literalRef false (.static 1) (ascii "/index.html")]
    [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] := by
  refine ⟨[0x00, 0x00], [0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d,
    0x6c], ⟨floorLimits, 0x00, [0x00], 0, [0x00], 0x00, [], 0, ?_⟩, ?_, rfl⟩
  · refine ⟨rfl, by decide, by decide, rfl, by decide, by decide⟩
  · have h := RepsOctets.cons (r := .literalRef false (.static 1) (ascii "/index.html"))
      (bytes := [0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c])
      ⟨floorLimits, by decide +kernel⟩ RepsOctets.nil
    simpa using h

end Qpack

end

section

@[expose] public section

namespace Qpack
/-- RFC 7541 Appendix C.1: 10 with a 5-bit prefix, 1337 with a 5-bit prefix,
42 at an octet boundary. -/
example : intEncode 5 0 10 = [0x0a] := by decide +kernel
example : intEncode 5 0 1337 = [0x1f, 0x9a, 0x0a] := by decide +kernel
example : intEncode 8 0 42 = [0x2a] := by decide +kernel
example : readInt floorLimits .capacity 5 0x1f [0x9a, 0x0a] = .ok (1337, []) := by decide +kernel

/-- RFC 7541 Appendix C.4.1: "www.example.com" Huffman encoded. -/
example : huffmanEncode (ascii "www.example.com") =
    [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] := by decide +kernel
example : huffmanDecode [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
    some (ascii "www.example.com") := by decide +kernel
/-- RFC 7541 Appendix C.4.2: "no-cache". -/
example : huffmanEncode (ascii "no-cache") = [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] := by decide +kernel
/-- Padding of eight ones (a full octet of EOS prefix) is rejected. -/
example : huffmanDecode [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf, 0xff] = none := by decide +kernel
/-- Padding that is not all ones is rejected: "no-cache" with its last
padding bit cleared. -/
example : huffmanDecode [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbe] = none := by decide +kernel

example :
    encodePrefix 0 0 0 ++ (Rep.literalRef false (.static 1) (ascii "/index.html")).encode false false =
    [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] := by
  decide +kernel

example : EncoderStreamOctets
    [.setCapacity 220, .insertNameRef (.static 0) (ascii "www.example.com"),
     .insertNameRef (.static 1) (ascii "/sample/path")] b2Encoder := by
  apply EncoderStreamOctets.cons (bytes := [0x3f, 0xbd, 0x01])
  · exact ⟨floorLimits, by decide +kernel⟩
  · apply EncoderStreamOctets.cons
      (bytes := (EncoderInstr.insertNameRef (.static 0) (ascii "www.example.com")).encode false false)
    · exact ⟨floorLimits, by decide +kernel⟩
    · apply EncoderStreamOctets.cons
        (bytes := (EncoderInstr.insertNameRef (.static 1) (ascii "/sample/path")).encode false false)
        (rest := [])
      · exact ⟨floorLimits, by decide +kernel⟩
      · exact EncoderStreamOctets.nil

/-- Appendix B.2, decoder stream: Section Acknowledgment for stream 4, which
raises the Known Received Count to 2. -/
example : parseDecoderInstr floorLimits [0x84] = .ok (.sectionAck 4, []) := by decide +kernel
/-- Section 2.1: the same name and value, also given as a separate field line
without the N bit, may be inserted. -/
example :
    EncoderMayInsertField
      ({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table } : EncoderState)
      ⟨ascii "custom-key", ascii "custom-value", false⟩
      (.insertLiteral (ascii "custom-key") (ascii "custom-value")) := by
  refine ⟨rfl, rfl, by decide, ⟨ascii "custom-key", ascii "custom-value"⟩, rfl, by decide, ?_⟩
  intro a ha
  have : b2Table.evictedFor
      (b2Table.capacity - Entry.size ⟨ascii "custom-key", ascii "custom-value"⟩) = [] := by
    decide +kernel
  simp [this] at ha

example : parseDecoderInstr floorLimits [0x01] = .ok (.insertCountIncrement 1, []) := by decide +kernel
example : parseDecoderInstr floorLimits [0x48] = .ok (.streamCancel 8, []) := by decide +kernel

example : b4Table.evictedFor (220 - Entry.size ⟨ascii "custom-key", ascii "custom-value2"⟩) = [0] := by
  decide +kernel

/-- Section 4.5.1.1's example: a 100-byte table encodes the Required Insert
Count modulo 6; after 10 inserts, an encoded value of 4 means 9. -/
example : decodeRequiredInsertCount 100 10 4 = some 9 := by decide +kernel
example : encodeRequiredInsertCount 100 9 = 4 := by decide +kernel
/-- Section 4.5.1.2's example: RIC 9, Sign 1, Delta Base 2 gives Base 6. -/
example : decodeBase 9 true 2 = some 6 := by decide +kernel
/-- Sign 1 with RIC ≤ Delta Base is invalid. -/
example : decodeBase 2 true 2 = none := by decide +kernel
/-- An encoded RIC above 2 * MaxEntries is an error; so is any non-zero one
when MaxEntries is zero. -/
example : decodeRequiredInsertCount 100 10 7 = none := by decide +kernel
example : decodeRequiredInsertCount 0 0 1 = none := by decide +kernel
/-- Ten continuation octets exceed the nine-octet floor limit. -/
example : readInt floorLimits .capacity 5 0x3f [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00] =
    .error .overLimit := by decide +kernel

/-- Sections 4.1.1, 4.3 and 4.4; RFC 7541 Section 5.1: extra zero groups
are valid encodings, subject to the receiving implementation's limits. -/
example : EncoderInstrOctets (.setCapacity 31) [0x3f, 0x80, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩
example : DecoderInstrOctets (.insertCountIncrement 63) [0x3f, 0x80, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩
example : RepOctets (.indexed (.static 63)) [0xff, 0x80, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩
example : RepOctets (.literalRef false (.static 15) []) [0x5f, 0x80, 0x00, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩

/-- Sections 4.5.4 and 7.1.3: no encoder history can waive the N bit on the
actual occurrence being inserted, even if equal unprotected lines exist. -/
example (st : EncoderState) (name value : Bytes) (i : EncoderInstr) :
    ¬ EncoderMayInsertField st ⟨name, value, true⟩ i := by
  intro h
  exact Bool.noConfusion h.1

/-- RFC 9114 Section 8 permits escalation, not downgrading a required
connection error or reporting the abstract scope `either`. -/
example : QpackError.allows ⟨.decompressionFailed, .stream⟩ dfConnection := by
  simp [QpackError.allows, dfConnection]
example : ¬ dfConnection.allows ⟨.decompressionFailed, .stream⟩ := by
  simp [QpackError.allows, dfConnection]
example : ¬ dfEither.allows dfEither := by simp [QpackError.allows, dfEither]

namespace Examples
end Examples
end Qpack

end
