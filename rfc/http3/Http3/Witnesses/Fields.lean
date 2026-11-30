import Http3.Witnesses.Fixtures
import HttpSemantics.Witnesses.Fixtures

section

namespace Http3Spec.Fields
example : repairContentLength [lengthLine " 05, 5 " false, lengthLine "5" true] =
    [lengthLine "05" true] := by decide +kernel

example : repairContentLength [lengthLine "5, 05" false, lengthLine "5" true] =
    [lengthLine "5" true] := by decide +kernel

example : repairContentLength [lengthLine "5,,5" true] = [lengthLine "5,,5" true] ∧
    repairContentLength [lengthLine "5,6" false] = [lengthLine "5,6" false] ∧
    repairContentLength [lengthLine "5," true] = [lengthLine "5," true] := by decide +kernel

/-- Invalid uppercase names and a late pseudo-header survive unchanged, so
later mandatory message validation cannot be bypassed by requesting repair. -/
example :
    repairContentLength [lengthLine "5" false, ⟨Qpack.ascii "Content-Length", Qpack.ascii "5", true⟩] =
      [lengthLine "5" false, ⟨Qpack.ascii "Content-Length", Qpack.ascii "5", true⟩] ∧
    repairContentLength [lengthLine "5, 5" false, ⟨Qpack.ascii ":method", Qpack.ascii "GET", false⟩] =
      [lengthLine "5, 5" false, ⟨Qpack.ascii ":method", Qpack.ascii "GET", false⟩] := by decide +kernel

example : normalize [⟨Qpack.ascii ":path", Qpack.ascii " / ", true⟩,
    ⟨Qpack.ascii "x-value", Qpack.ascii " a ", true⟩] =
    [⟨Qpack.ascii ":path", Qpack.ascii " / ", true⟩,
      ⟨Qpack.ascii "x-value", Qpack.ascii "a", true⟩] := by decide +kernel

#print axioms normalize_metadata
#print axioms normalize_size
#print axioms repair_count
#print axioms replaceFirst_others
#print axioms replaceRepeated_protection
#print axioms replaceFirst_target
#print axioms firstLengthValue_meaning
#print axioms repeated_forward_length
#print axioms invalid_length_not_repaired

end Http3Spec.Fields

end
