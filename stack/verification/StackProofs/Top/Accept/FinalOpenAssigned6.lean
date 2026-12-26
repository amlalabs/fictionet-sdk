import LinkLayer.Top.WaitsOnRecord6
import StackProofs.Top.Glue.PollNetTraceReached

/-! # OPEN: an IPv6 address assigned at IP is assigned at Link

NOT PROVED: `PublicReached.assigned6`. IP gains an IPv6 address only by Link's report that it is assigned, and both lose
it in the same call. -/

open Aeneas.Std IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicReached.assigned6 {p : PublicProfile} {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    {view : IpHostView} (reads : IpReads (StackEffect.Tx.ipMem p.R p.MB) state.ifaceState.stack.ip view) {address : U128}
    (held : view.holds6 address = true) : ¬ LinkLayerTop.NoneAssigned6 state.ifaceState.stack.link := sorry

end StackGlue.Poll
