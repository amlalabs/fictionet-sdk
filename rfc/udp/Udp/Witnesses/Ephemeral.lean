import Udp.Witnesses.Fixtures

section

namespace Udp.Ephemeral
/-- With 1024 taken, the zero-valued Algorithm 3 selects 1025. -/
example : select exFacts (fun p => p != 1024) = some (some 1025) := by decide

/-- With every port taken, it ends in ERROR. -/
example : select exFacts (fun _ => false) = some none := by decide

#print axioms candidates_length
#print axioms candidates_in_range
#print axioms selects_some
#print axioms selects_none
#print axioms simple_not_selected
#print axioms hashPorts_eq_after
#print axioms doubleHashPorts_eq_after
#print axioms after_none
#print axioms select_selects
#print axioms select_some

end Udp.Ephemeral

end
