import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollPublicUdpLifecycleAddLegacy
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore

/-! # Public UDP handle allocation (`add_udp`), removal (`remove_udp`), and generation reuse

Exports the exact native retaining close and allocation proofs and the
compatibility readers for the settled and no-Leaving domains. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section AddAndRemoveOperations

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The legacy immediate-Free projection applies when the actual selected row
is already settled. Use `socketSet_remove_udp_native_exact` for both native
close outcomes and for a row whose queue is still live. -/
abbrev socketSet_remove_udp_spec := @socketSet_remove_udp_settled_spec

end AddAndRemoveOperations

#print axioms socketSet_add_udp_spec
#print axioms socketSet_remove_udp_spec
#print axioms socketSet_reuse_generation_rejects_stale

end StackGlue.Poll
