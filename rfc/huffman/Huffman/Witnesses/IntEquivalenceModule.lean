module

public import Huffman.Facts.IntEquivalence

section

@[expose] public section

namespace Fictionet.Spec.Huffman
section Decoder
end Decoder
/-- Appendix C.1.1: 10 with a 5-bit prefix is the single octet `01010`. -/
example : IntRep 5 10 0x0a [] := by decide +kernel
example : decodeInt ⟨1000, 4⟩ 5 [0x0a] = .ok (10, []) := by decide +kernel
example : encodeInt 5 10 0 = [0x0a] := by decide +kernel

/-- Appendix C.1.2: 1337 with a 5-bit prefix is `11111 10011010 00001010`. -/
example : IntRep 5 1337 0x1f [0x9a, 0x0a] := by decide +kernel
example : decodeInt ⟨2000, 4⟩ 5 [0x1f, 0x9a, 0x0a] = .ok (1337, []) := by decide +kernel
example : encodeInt 5 1337 0 = [0x1f, 0x9a, 0x0a] := by decide +kernel
/-- The same integer over the limits is rejected. -/
example : decodeInt ⟨1000, 4⟩ 5 [0x1f, 0x9a, 0x0a] = .error .exceedsLimit := by decide +kernel
example : decodeInt ⟨2000, 2⟩ 5 [0x1f, 0x9a, 0x0a] = .error .exceedsLimit := by decide +kernel
example : decodeInt ⟨2000, 4⟩ 5 [0x1f, 0x9a] = .error .incomplete := by decide +kernel

/-- Appendix C.1.3: 42 starting at an octet boundary (8-bit prefix). -/
example : IntRep 8 42 0x2a [] := by decide +kernel
example : decodeInt ⟨1000, 4⟩ 8 [0x2a] = .ok (42, []) := by decide +kernel

/-- Prefix sizes outside 1 to 8 give no representation. -/
example : ¬ IntRep 0 0 0x00 [] := by decide +kernel
example : ¬ IntRep 9 1 0x01 [] := by decide +kernel

/-- Section 5.2: a declared string length cannot consume missing octets. -/
example : decodeString ⟨4096, 4⟩ [0x83, 0x9b, 0xd9] =
    .error .incomplete := by decide +kernel

end Fictionet.Spec.Huffman

end

section

@[expose] public section

namespace Fictionet.Spec.Huffman.Before
open Fictionet.Spec.Huffman
end Fictionet.Spec.Huffman.Before
namespace Fictionet.Spec.Huffman.IntEquivalence
open Fictionet.Spec.Huffman
#print axioms intRep_iff
#print axioms withinLimits_iff
#print axioms intEncodes_iff
#print axioms intRepMinimal_iff
#print axioms intEncoderCorrect_iff
#print axioms intErrorApplies_iff
#print axioms intDecoderCorrect_iff
#print axioms stringRep_iff
#print axioms stringErrorApplies_iff
#print axioms stringDecoderCorrect_iff
#print axioms stringEncodes_iff
#print axioms stringEncoderCorrect_iff
#print axioms decodeInt_eq
#print axioms encodeInt_eq
#print axioms decodeString_eq
#print axioms encodeString_eq
#print axioms encodeInt_rfcEncode

end Fictionet.Spec.Huffman.IntEquivalence

end
