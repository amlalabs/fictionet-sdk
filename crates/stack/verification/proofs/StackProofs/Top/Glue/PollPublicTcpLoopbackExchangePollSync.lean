import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeOpen
import StackProofs.Top.Glue.PollBareIpLoopbackConfiguredQuiet

/-! # The configured stack of the TCP loopback fixture is quiet -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : _root_.Ip.Calls.IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

theorem bare_ip_loopback_configured_quiet
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {stamp : fictionet_core.Time} {id : U32} {tcpKey udpKey : Array U8 32#usize}
    (f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids stamp id tcpKey udpKey)
    (hZeroMs : (stamp.micros.val / 1000) = 0) :
    BareIpLoopbackStackQuiet f.iface1.stack ∧
    f.iface1.now = stamp ∧
    f.iface1.changed = false :=
  bare_ip_loopback_configured_interface_quiet sources ports ipv4Ids stamp f.iface0 f.iface1
    f.ifaceNew f.ifaceSetIpAddrs f.deviceMtu f.mediumIp f.sources4 f.stackSizes f.v4Head f.v4Len hZeroMs

#print axioms bare_ip_loopback_configured_quiet

end StackGlue.Poll
