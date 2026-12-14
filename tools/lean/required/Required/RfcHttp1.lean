import RestsOnFoundations
import Http1Reference.Target

import Http1Reference.Target.Theorems
/-! The release theorems of the library `rfcHttp1`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  Http1Spec.Ref.parseTarget_sound
