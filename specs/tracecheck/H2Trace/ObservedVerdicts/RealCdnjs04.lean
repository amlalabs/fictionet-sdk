import H2Trace.Observed
import H2Trace.Traces.RealCdnjs04

set_option maxRecDepth 200000

/-!
curl 8.22.0 / nghttp2 1.70.0 to cdnjs.cloudflare.com: RST_STREAM on a closed stream
(`OBSERVED.md`, `Relaxation.resetAfterClose`). `Traces/RealCdnjs04.lean` keeps
the RFC verdict (`cdnjs04_rejected : ¬ ClientConforms`, and `cdnjs04_failure`
naming `SendRule.stateForbids`). Here the capture is accepted by the Observed
relation with exactly that relaxation, and with no relaxation it is still
rejected.
-/

namespace H2Trace.ObservedVerdicts.RealCdnjs04
open H2Trace.Traces

theorem cdnjs04_observed :
    ObservedConforms [.resetAfterClose] RealCdnjs04.cdnjs04 :=
  checkObserved_sound _ _ _ (by decide +kernel)

theorem cdnjs04_needs_relaxation : ¬ ObservedConforms [] RealCdnjs04.cdnjs04 :=
  fun h => RealCdnjs04.cdnjs04_rejected ((observedConforms_nil _).mp h)

end H2Trace.ObservedVerdicts.RealCdnjs04
