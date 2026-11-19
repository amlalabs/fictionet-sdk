import H2Trace.Observed
import H2Trace.Traces.RealCrates03

set_option maxRecDepth 200000

/-!
curl 8.22.0 / nghttp2 1.70.0 to static.crates.io: RST_STREAM on a closed stream
(`OBSERVED.md`, `Relaxation.resetAfterClose`). `Traces/RealCrates03.lean` keeps
the RFC verdict (`crates03_rejected : ¬ ClientConforms`, and `crates03_failure`
naming `SendRule.stateForbids`). Here the capture is accepted by the Observed
relation with exactly that relaxation, and with no relaxation it is still
rejected.
-/

namespace H2Trace.ObservedVerdicts.RealCrates03
open H2Trace.Traces

theorem crates03_observed :
    ObservedConforms [.resetAfterClose] RealCrates03.crates03 :=
  checkObserved_sound _ _ _ (by decide +kernel)

theorem crates03_needs_relaxation : ¬ ObservedConforms [] RealCrates03.crates03 :=
  fun h => RealCrates03.crates03_rejected ((observedConforms_nil _).mp h)

end H2Trace.ObservedVerdicts.RealCrates03
