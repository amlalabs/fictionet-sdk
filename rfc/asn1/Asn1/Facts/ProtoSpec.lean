import Asn1.Spec.ProtoSpec
import Asn1.Spec.ProtoSpec.Tail2
import Charsets.Iso2022
import Charsets.Repertoire

section

namespace Asn1Spec
/-- T.61 3.3.3.4: SHS without a parameter value (`9B 20 4B`) and with
parameter value 0 (`9B 30 20 4B`) are the same TeletexString value, of SIZE
1, and each is a DER encoding. No clause of X.690, X.680, ISO/IEC 6429 or
T.61 leaves only one of them. -/
theorem teletex_spellings_encode :
    let s := Schema.string .teletex ⟨1, some 1⟩
    let omitted := Value.teletex [.controlSequence 107 [] [0x20] 0x4B]
    let written := Value.teletex [.controlSequence 107 [0x30] [0x20] 0x4B]
    SameValue s omitted written ∧
      Encodes s omitted [0x14, 3, 0x9B, 0x20, 0x4B] ∧
      Encodes s written [0x14, 4, 0x9B, 0x30, 0x20, 0x4B] := by
  have h := Charsets.Iso2022.teletex_shs_spellings
  refine ⟨SameValue.teletex h.2.2.1, ?_, ?_⟩
  · refine ⟨.prim (Tag.univ 20) [0x9B, 0x20, 0x4B], ?_, ?_, rfl⟩
    · simp only [Schema.closed]
      exact Enc.prim (k := .string .teletex) rfl (by simp [Schema.IsNamedBits])
        ⟨_, h.1, rfl⟩ (by simp [Schema.SizeOk, SizeRange.Contains]) (by simp [Schema.ValueOk])
    · exact LengthsOk.prim (by simp [LengthEncodable, base256])
  · refine ⟨.prim (Tag.univ 20) [0x9B, 0x30, 0x20, 0x4B], ?_, ?_, rfl⟩
    · simp only [Schema.closed]
      exact Enc.prim (k := .string .teletex) rfl (by simp [Schema.IsNamedBits])
        ⟨_, h.2.1, rfl⟩ (by simp [Schema.SizeOk, SizeRange.Contains]) (by simp [Schema.ValueOk])
    · exact LengthsOk.prim (by simp [LengthEncodable, base256])

end Asn1Spec

end
