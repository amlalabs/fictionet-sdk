import TlsTrace.Traces.Public.Openssl
import TlsTrace.Traces.Public.Facebook
import TlsTrace.Traces.Public.Instagram
import TlsTrace.Traces.Public.Amazon
import TlsTrace.Traces.Public.Cdnjs
import TlsTrace.Traces.Public.Cloudflare
import TlsTrace.Traces.Public.Duckduckgo
import TlsTrace.Traces.Public.ExampleCom
import TlsTrace.Traces.Public.Ietf
import TlsTrace.Traces.Public.Jsdelivr
import TlsTrace.Traces.Public.Linkedin
import TlsTrace.Traces.Public.Stackoverflow
import TlsTrace.Observed

/-! Captures that `Conforms` rejects only because the server closed without
close_notify (RFC 8446 6.1; OBSERVED.md, closeWithoutNotify). Each one's
`_verdict` and `_failures` theorems show the rejection; here each is
accepted with that one relaxation. -/

namespace TlsTrace.ObservedCloseOther
open TlsObserved

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

section
open TlsTrace.Traces.Public.Openssl
theorem opensslKeep_observed :
    ObservedConforms [.closeWithoutNotify] opensslKeep := by decide +kernel
theorem opensslHrr_observed :
    ObservedConforms [.closeWithoutNotify] opensslHrr := by decide +kernel
theorem opensslResume_observed :
    ObservedConforms [.closeWithoutNotify] opensslResume := by decide +kernel
theorem opensslKeyupdate_observed :
    ObservedConforms [.closeWithoutNotify] opensslKeyupdate := by decide +kernel
theorem opensslH2_observed :
    ObservedConforms [.closeWithoutNotify] opensslH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Facebook
theorem facebookKeep_observed :
    ObservedConforms [.closeWithoutNotify] facebookKeep := by decide +kernel
end

section
open TlsTrace.Traces.Public.Instagram
theorem instagramKeep_observed :
    ObservedConforms [.closeWithoutNotify] instagramKeep := by decide +kernel
end

section
open TlsTrace.Traces.Public.Amazon
theorem amazonH2_observed :
    ObservedConforms [.closeWithoutNotify] amazonH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Cdnjs
theorem cdnjsH2_observed :
    ObservedConforms [.closeWithoutNotify] cdnjsH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Cloudflare
theorem cloudflareH2_observed :
    ObservedConforms [.closeWithoutNotify] cloudflareH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Duckduckgo
theorem duckduckgoH2_observed :
    ObservedConforms [.closeWithoutNotify] duckduckgoH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.ExampleCom
theorem exampleComH2_observed :
    ObservedConforms [.closeWithoutNotify] exampleComH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Ietf
theorem ietfH2_observed :
    ObservedConforms [.closeWithoutNotify] ietfH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Jsdelivr
theorem jsdelivrH2_observed :
    ObservedConforms [.closeWithoutNotify] jsdelivrH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Linkedin
theorem linkedinH2_observed :
    ObservedConforms [.closeWithoutNotify] linkedinH2 := by decide +kernel
end

section
open TlsTrace.Traces.Public.Stackoverflow
theorem stackoverflowH2_observed :
    ObservedConforms [.closeWithoutNotify] stackoverflowH2 := by decide +kernel
end

end TlsTrace.ObservedCloseOther
