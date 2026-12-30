import StackProofs.Top.Glue.PollNativeUnifiedIpOwnMessage
import StackProofs.Top.Glue.PollNetTraceReached

/-! # A long message that IP offers comes from a packet, in a reached state -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- In a reached state, a message of more than 76 octets that IP offers says that the link gave IP a packet. -/
theorem PublicReached.long_offer {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {now : U64} (clock : state.ifaceState.stack.ip.host.now.val ≤ callTime now)
    {unit : layer.Header (fictionet_interface_packets.Frame U32)} {ip : StackDriven.IpState p.ip}
    (run : (ipTakes p.ip).LayerInst.prepare state.ifaceState.stack.ip now = ok (some unit, ip))
    (long : 76 < unit.len.val) : ∃ packet, .below (.Packet packet) ∈ m.ipEvents := by
  exact ipNativeUnifiedRel_long_offer (reached.lower.lower.elim (·.ip) (·.ip)) clock run long

end StackGlue.Poll
