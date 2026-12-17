import StackProofs.Top.Glue.PollNetTraceReplay

/-! # What the settings of a reached state leave to UDP -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The addresses a reached state copies to the sockets are ones UDP can have, with `any_ip` on or off. -/
theorem PublicLowerReached.sourcesValid {s : p.Iface} {m : PublicModel p} (lower : PublicLowerReached p s m) :
    StackUdpSourcesValid s.stack := lower.sources

#print axioms PublicLowerReached.sourcesValid

end StackGlue.Poll
