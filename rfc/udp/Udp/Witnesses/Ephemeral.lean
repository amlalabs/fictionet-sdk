import Udp.Witnesses.Fixtures

section

namespace Udp.Ephemeral
/-- With 1024 taken, the zero-valued Algorithm 3 selects 1025. -/
example : select exFacts (fun p => p != 1024) = some (some 1025) := by decide

/-- With every port taken, it ends in ERROR. -/
example : select exFacts (fun _ => false) = some none := by decide

end Udp.Ephemeral

end
