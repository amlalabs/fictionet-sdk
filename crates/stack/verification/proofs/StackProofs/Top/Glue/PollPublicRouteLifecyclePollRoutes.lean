import StackProofs.Top.Glue.PollPublicReachedSettingsIpEgress
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollEgressSteps

/-! # The egress loop keeps the installed routes -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

theorem egress_loop_keeps_installed_routes {isIp udpEmpty : Bool}
    {driver : device.Device D} {now : fictionet_core.Time}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState lm im D TM UM TE UE B G C O U P Rows Addr} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    SameSettled start.ifaceState.stack.ip out.ifaceState.stack.ip ∧
      out.ifaceState.cx = start.ifaceState.cx ∧ out.ifaceState.changed = start.ifaceState.changed :=
  (egress_loop_keeps_ip_property (settledKeeper _).toIpQuietKeeper (fun _ _ _ _ _ ran kept =>
    kept.trans (SameFitted.of (IpLayerTop.deferred_for_reads StackDriven.ipMem_laws ran)).settled) run).imp_left (· (.refl _))

#print axioms egress_loop_keeps_installed_routes
end StackGlue.Poll
