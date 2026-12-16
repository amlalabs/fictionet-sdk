import StackProofs.Top.Glue.PollPublicUdpBorrowedExchangeHeadline

/-! # Full-range UDP lifecycle retained-source discharges and standard-arena corollary

Specializes `public_full_range_udp_lifecycle_then_poll` to discharge
`RetainedSyncExclusionObligation` under the three verified retained-source
disciplines (empty-sending, explicit-source plus host retention, and preserved
primary defaults plus host retention), and provides the standard-arena
(`R = 7172#usize, MB = 6000#usize`) borrowed-storage corollary across all three
media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section FullRangeRetainedDischarges

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- Full `68..65535` zero-packet-arrival public UDP lifecycle headline with
`RetainedSyncExclusionObligation` discharged under the empty-sending discipline. -/
theorem public_full_range_udp_lifecycle_then_poll_empty_sending
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (hEmpty : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      ∀ {s₁ : iface.InterfaceOf R MB} {ss₁ ss₁' : Socks}
        {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
        LowerStackReady s₁.stack → PrefixUdp.socketReady udp ss₁ → StackUdpSourcesValid s₁.stack →
        UdpConfiguredStable Udp c facts n ss₁.udp.udp log history q tagged →
        SyncSocketsSlowSteps tcp udp s₁ ss₁ ss₁' addrs uPre uSized uDrained uChecked tMtu →
        UdpConfiguredRel Udp c facts n uDrained log' history' q' pending →
        (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
        UdpEmptySending q'.res.udp)
    (prefixSeq : SixFitPublicUdpLifecycleSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  public_full_range_udp_lifecycle_then_poll tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun c facts n hF hStart =>
      (retainedExclusion_of_empty_sending_discipline udpLaws (hEmpty c facts n hF hStart)).1)
    prefixSeq returned

/-- Full `68..65535` zero-packet-arrival public UDP lifecycle headline with
`RetainedSyncExclusionObligation` discharged under the explicit-source plus
host-address retention discipline. -/
theorem public_full_range_udp_lifecycle_then_poll_explicit_source
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (hExplicit : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      ∀ {s₁ : iface.InterfaceOf R MB} {ss₁ ss₁' : Socks}
        {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
        LowerStackReady s₁.stack → PrefixUdp.socketReady udp ss₁ → StackUdpSourcesValid s₁.stack →
        UdpConfiguredStable Udp c facts n ss₁.udp.udp log history q tagged →
        SyncSocketsSlowSteps tcp udp s₁ ss₁ ss₁' addrs uPre uSized uDrained uChecked tMtu →
        UdpConfiguredRel Udp c facts n uDrained log' history' q' pending →
        (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
        UdpExplicitSourceOnly q'.res.udp)
    (hRetain : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      ∀ {s₁ : iface.InterfaceOf R MB} {ss₁ ss₁' : Socks}
        {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
        LowerStackReady s₁.stack → PrefixUdp.socketReady udp ss₁ → StackUdpSourcesValid s₁.stack →
        UdpConfiguredStable Udp c facts n ss₁.udp.udp log history q tagged →
        SyncSocketsSlowSteps tcp udp s₁ ss₁ ss₁' addrs uPre uSized uDrained uChecked tMtu →
        UdpConfiguredRel Udp c facts n uDrained log' history' q' pending →
        (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
        UdpSourcesHeldIn
          (fun a => a ∈ hostAddressesOf (nativeUdpSourceTarget s₁.stack (cfgWithLive c q'.live)))
          q'.res.udp)
    (prefixSeq : SixFitPublicUdpLifecycleSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  public_full_range_udp_lifecycle_then_poll tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun c facts n hF hStart =>
      (retainedExclusion_of_explicit_source_and_host_retention udpLaws
        (hExplicit c facts n hF hStart) (hRetain c facts n hF hStart)).1)
    prefixSeq returned

/-- Full `68..65535` zero-packet-arrival public UDP lifecycle headline with
`RetainedSyncExclusionObligation` discharged under preserved primary defaults
and host-address retention. -/
theorem public_full_range_udp_lifecycle_then_poll_same_defaults
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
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
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (hDefaults : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      ∀ {s₁ : iface.InterfaceOf R MB} {ss₁ ss₁' : Socks}
        {log history q tagged addrs uPre uSized uDrained uChecked tMtu log' history' q' pending},
        LowerStackReady s₁.stack → PrefixUdp.socketReady udp ss₁ → StackUdpSourcesValid s₁.stack →
        UdpConfiguredStable Udp c facts n ss₁.udp.udp log history q tagged →
        SyncSocketsSlowSteps tcp udp s₁ ss₁ ss₁' addrs uPre uSized uDrained uChecked tMtu →
        UdpConfiguredRel Udp c facts n uDrained log' history' q' pending →
        let cOld := cfgWithLive c q'.live
        let cNew := nativeUdpSourceTarget s₁.stack cOld
        cNew.s4 = cOld.s4 ∧ cNew.s6 = cOld.s6 ∧
        ∀ a, a ∈ hostAddressesOf cOld → a ∈ hostAddressesOf cNew)
    (prefixSeq : SixFitPublicUdpLifecycleSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) :=
  public_full_range_udp_lifecycle_then_poll tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    (fun c facts n hF hStart =>
      (retainedExclusion_of_host_retention_and_same_defaults udpLaws
        (hDefaults c facts n hF hStart)).1)
    prefixSeq returned

end FullRangeRetainedDischarges

section StandardArenaFullRangeBorrowed

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- Standard-arena (`R = 7172#usize, MB = 6000#usize`) borrowed-storage
zero-packet-arrival full-range public UDP lifecycle and poll headline across
all three media (`LinkConfigRel`, `DisabledV6EthConfigRel`, `BareIpConfigRel`). -/
theorem standard_arenas_full_range_borrowed_udp_lifecycle_then_poll
    {D : Type} {driver : device.Device D}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets}
    {mid out : AppBorrowState R0 MB0 D} {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory .Off) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R0) (MB := MB0) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory .Off) c facts n)
    (prefixSeq : SixFitPublicUdpLifecycleSequence driver borrowTcpSocketsMemory
      (borrowUdpSocketsMemory .Off) ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    let obs :=
      PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        mid out timestamp answer ∧
      GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        mid out timestamp
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedFullRangeUdpLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out LinkConfigRel obs) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedFullRangeUdpLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out DisabledV6EthConfigRel obs) ∧
    (s.stack.link.medium = .Ip →
      AdmittedFullRangeUdpLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out BareIpConfigRel obs) := by
  have hBase := public_full_range_udp_lifecycle_then_poll
    borrowTcpStorageLaws (borrowUdpStorageLaws .Off) (borrowUdpEntriesLawful .Off)
    (borrowUdpSocketsMemory_addressesLawful .Off)
    ifaceNew startTcp installed onDevice startUdp sockNew retainedExclusion prefixSeq returned
  exact ⟨fun hE h1280 => hBase.of_eth_v6 hE h1280,
    fun hE hLt => hBase.of_eth_disabled_v6 hE hLt,
    fun hIp => hBase.of_bare_ip hIp⟩

end StandardArenaFullRangeBorrowed

#print axioms public_full_range_udp_lifecycle_then_poll_empty_sending
#print axioms public_full_range_udp_lifecycle_then_poll_explicit_source
#print axioms public_full_range_udp_lifecycle_then_poll_same_defaults
#print axioms standard_arenas_full_range_borrowed_udp_lifecycle_then_poll

end StackGlue.Poll
