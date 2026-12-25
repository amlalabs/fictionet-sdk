import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedFullRange
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets

/-! # Full `68..65535` empty-route public poll headlines -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ClosedFullRangeHeadlines

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Successful public poll sequences with native transmit across the full native MTU range. -/
theorem public_full_range_empty_routes_poll_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew (fun _ _ _ _ => ipNativeLowMtuPacketObligation) seq

/-- The first successful public poll after construction with native transmit across the full native MTU range. -/
theorem public_full_range_empty_routes_poll_first_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) :=
  closed_full_range_poll_first_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew (fun _ _ _ _ => ipNativeLowMtuPacketObligation) returned

/-- A successful public poll after an interleaved configure and poll sequence with native transmit across the full native MTU range. -/
theorem public_full_range_empty_routes_interleaved_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (prefixSeq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  closed_full_range_interleaved_then_poll_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew (fun _ _ _ _ => ipNativeLowMtuPacketObligation) prefixSeq returned

/-- Successful public poll sequences with exact transmit across the full native MTU range. -/
theorem public_full_range_empty_routes_poll_sequence_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_exact_tx tcpLaws udpLaws entries udpAddresses exactTx
    ifaceNew startTcp installed onDevice startUdp sockNew (fun _ _ _ _ => ipNativeLowMtuPacketObligation) seq

/-- The first successful public poll after construction with exact transmit across the full native MTU range. -/
theorem public_full_range_empty_routes_poll_first_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (returned : iface.InterfaceOf.poll driver tcp udp s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver tcp udp ⟨s, dev', ss⟩ out timestamp) :=
  closed_full_range_poll_first_exact_tx tcpLaws udpLaws entries udpAddresses exactTx
    ifaceNew startTcp installed onDevice startUdp sockNew (fun _ _ _ _ => ipNativeLowMtuPacketObligation) returned

/-- A successful public poll after an interleaved configure and poll sequence with exact transmit across the full native MTU range. -/
theorem public_full_range_empty_routes_interleaved_then_poll_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (prefixSeq : EmptySixFitPublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver tcp udp mid out timestamp answer ∧
        PollStepTrace driver tcp udp mid out timestamp) :=
  closed_full_range_interleaved_then_poll_exact_tx tcpLaws udpLaws entries udpAddresses exactTx
    ifaceNew startTcp installed onDevice startUdp sockNew (fun _ _ _ _ => ipNativeLowMtuPacketObligation) prefixSeq returned

end ClosedFullRangeHeadlines

#print axioms public_full_range_empty_routes_poll_sequence_native_tx
#print axioms public_full_range_empty_routes_poll_first_native_tx
#print axioms public_full_range_empty_routes_interleaved_then_poll_native_tx
#print axioms public_full_range_empty_routes_poll_sequence_exact_tx
#print axioms public_full_range_empty_routes_poll_first_exact_tx
#print axioms public_full_range_empty_routes_interleaved_then_poll_exact_tx

end StackGlue.Poll
