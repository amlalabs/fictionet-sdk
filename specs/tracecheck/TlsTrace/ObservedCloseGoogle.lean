import TlsTrace.Traces.Public.Google
import TlsTrace.Traces.Public.GoogleApex
import TlsTrace.Traces.Public.Googleapis
import TlsTrace.Traces.Public.Youtube
import TlsTrace.Observed

/-! Captures that `Conforms` rejects only because the server closed without
close_notify (RFC 8446 6.1; OBSERVED.md, closeWithoutNotify). Each one's
`_verdict` and `_failures` theorems show the rejection; here each is
accepted with that one relaxation. -/

namespace TlsTrace.ObservedCloseGoogle
open TlsObserved

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

section
open TlsTrace.Traces.Public.Google
theorem googleKeep_observed :
    ObservedConforms [.closeWithoutNotify] googleKeep := by decide +kernel
theorem googleHrr_observed :
    ObservedConforms [.closeWithoutNotify] googleHrr := by decide +kernel
theorem googleResume_observed :
    ObservedConforms [.closeWithoutNotify] googleResume := by decide +kernel
theorem googleKeyupdate_observed :
    ObservedConforms [.closeWithoutNotify] googleKeyupdate := by decide +kernel
theorem googleH2_observed :
    ObservedConforms [.closeWithoutNotify] googleH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.GoogleApex
theorem googleApexKeep_observed :
    ObservedConforms [.closeWithoutNotify] googleApexKeep := by decide +kernel
end

section
open TlsTrace.Traces.Public.Googleapis
theorem googleapisKeep_observed :
    ObservedConforms [.closeWithoutNotify] googleapisKeep := by decide +kernel
theorem googleapisHrr_observed :
    ObservedConforms [.closeWithoutNotify] googleapisHrr := by decide +kernel
theorem googleapisResume_observed :
    ObservedConforms [.closeWithoutNotify] googleapisResume := by decide +kernel
theorem googleapisKeyupdate_observed :
    ObservedConforms [.closeWithoutNotify] googleapisKeyupdate := by decide +kernel
theorem googleapisH2_observed :
    ObservedConforms [.closeWithoutNotify] googleapisH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Youtube
theorem youtubeKeep_observed :
    ObservedConforms [.closeWithoutNotify] youtubeKeep := by decide +kernel
theorem youtubeHrr_observed :
    ObservedConforms [.closeWithoutNotify] youtubeHrr := by decide +kernel
theorem youtubeResume_observed :
    ObservedConforms [.closeWithoutNotify] youtubeResume := by decide +kernel
theorem youtubeKeyupdate_observed :
    ObservedConforms [.closeWithoutNotify] youtubeKeyupdate := by decide +kernel
theorem youtubeH2_observed :
    ObservedConforms [.closeWithoutNotify] youtubeH2 := by decide +kernel
end

end TlsTrace.ObservedCloseGoogle
