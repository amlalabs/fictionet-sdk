import StackProofs.Top.Glue.PollTcpPublicEgressRetry
import StackProofs.Top.Glue.PollUdpPublicPollDeviceHistory
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressTcpFrame

/-! # The `.Retry` case of the transport turn

The indexed public poll state and the fresh route cache are kept by a native
TCP `.Retry`, with no Link entry and no device frame. This is
`EgressTransportLinkDeviceLaws.tcpStep` for that answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
variable {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

theorem IndexedPublicPollEgressAt.tcp_step_retry {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {c₀ : Cfg} {facts : Udp.Host.Facts} {n : Usize} {history : ColdWildcardEgressHistory}
    {ll : List E} {il : List IpNativeRoutedEv} {ih : List IpEv} {now : time.Instant}
    (wants : isIp = false → LinkStagedWant laws)
    {start : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}
    {ifaceOut : iface.InterfaceOf R MB} {devOut : D}
    {setOut : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {lh : List PollLinkEv}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp start.ifaceState now start.dev start.sockets =
      ok (.Retry, ifaceOut, devOut, setOut))
    (live : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih start lh ∧
      IpLast6FreshAtPollClock start.ifaceState.stack) :
    setOut.udp = start.sockets.udp ∧
    (IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
        ⟨ifaceOut, devOut, setOut⟩ lh ∧ IpLast6FreshAtPollClock ifaceOut.stack) ∧
    LinkDeviceTransmitTrace driver now start.dev devOut [] [] ∧
    EgressLinkDeviceReached driver now
      (fun state h => IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
        state h ∧ IpLast6FreshAtPollClock state.ifaceState.stack)
      start ⟨ifaceOut, devOut, setOut⟩ lh := by
  obtain ⟨⟨⟨target, le, ie, ihe, lower⟩, ready, valid, sockets⟩, cache⟩ := live
  obtain ⟨_, _, le', _, _, returned, reached, _, set, same, trace⟩ :=
    tcp_step_retry_lower_at_of_run wants step lower ready valid cache
  have kept : setOut.udp = start.sockets.udp := by rw [set]
  have udpHistory : history.Reaches udp c₀ facts n setOut := by
    obtain ⟨current, added, atStart, grown⟩ := sockets
    refine ⟨current, added, ?_, grown⟩
    unfold ColdWildcardEgressHistory.At at *
    rw [kept]
    exact atStart
  have final : IndexedPublicPollEgressAt udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts n history ll il ih
      ⟨ifaceOut, devOut, setOut⟩ lh :=
    ⟨⟨target, le ++ le', ie, ihe, by rw [← List.append_assoc]; exact reached⟩, returned.ready, returned.sources,
      udpHistory⟩
  exact ⟨kept, ⟨final, returned.cache⟩, trace, .withoutFrames same ⟨final, returned.cache⟩⟩

#print axioms IndexedPublicPollEgressAt.tcp_step_retry

end StackGlue.Poll
