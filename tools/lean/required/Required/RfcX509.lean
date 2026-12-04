import RestsOnFoundations
import X509.Facts.ProtoSpec

/-! The release theorems of the library `rfcX509`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  X509Spec.NameMatching.valueMatch_trans
