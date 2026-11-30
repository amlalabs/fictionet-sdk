import Mptcp.Facts.Encode
import Mptcp.Witnesses.Fixtures

section

namespace MptcpSpec
/-! Boundary examples evaluate the encoder itself; the universal theorems above
establish the behavior for all values, keys, addresses and checksums. -/
example : optionBytes (.capable (.synV1 1 ⟨true, false, 1⟩)) = [30, 4, 1, 129] := rfl
example : optionBytes (.joinSyn false 2 0x01020304 0x05060708) =
    [30, 12, 16, 2, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
example : (optionBytes (.dss ⟨some (.long 0), some ⟨.long 0, 0, 1, some 0⟩, true⟩)).length = 28 := rfl
example : (optionBytes (.addAddr ⟨false, 1, .v6 (List.replicate 16 0), some 80, some 0⟩)).length = 30 := rfl
example : (optionBytes (.removeAddr (List.replicate 27 0))).length + 10 = 40 := rfl
example : (optionBytes (.removeAddr (List.replicate 28 0))).length + 10 = 41 := rfl

#print axioms encodes_optionBytes
#print axioms encode_sound
#print axioms encodesOptions_optionBytes

end MptcpSpec

end
