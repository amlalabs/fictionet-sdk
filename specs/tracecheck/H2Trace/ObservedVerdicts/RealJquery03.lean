import H2Trace.Observed
import H2Trace.Traces.RealJquery03

set_option maxRecDepth 200000

/-!
curl 8.22.0 / nghttp2 1.70.0 to code.jquery.com: RST_STREAM on a closed stream
(`OBSERVED.md`, `Relaxation.resetAfterClose`). `Traces/RealJquery03.lean` keeps
the RFC verdict (`jquery03_rejected : ¬ ClientConforms`, and `jquery03_failure`
naming `SendRule.stateForbids`). Here the capture is accepted by the Observed
relation with exactly that relaxation, and with no relaxation it is still
rejected.
-/

namespace H2Trace.ObservedVerdicts.RealJquery03
open H2Trace.Traces

theorem jquery03_observed :
    ObservedConforms [.resetAfterClose] RealJquery03.jquery03 :=
  checkObserved_sound _ _ _ (by decide +kernel)

theorem jquery03_needs_relaxation : ¬ ObservedConforms [] RealJquery03.jquery03 :=
  fun h => RealJquery03.jquery03_rejected ((observedConforms_nil _).mp h)

end H2Trace.ObservedVerdicts.RealJquery03
