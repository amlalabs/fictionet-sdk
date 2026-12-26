import StackProofs.Top.Glue.PollLayerLiveHistory
import StackProofs.Top.Glue.PollTransportIdleSpec

/-! Every state the open calls reach from the constructors has the four layers' histories, joined by
their rules. The calls include the one that starts the wait of the text TCP holds back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The layers' histories of a state reached from the constructors, joined by their rules. -/
theorem open_poll_reach_joined
    {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (linkCfg : fictionet_layer_link.memory.Config) (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium) (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources) (deviceMtu : Std.U32)
    (hA4 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      (ipMem R MB).coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      (ipMem R MB).coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Routes4SliceRoute4Inst
      (ipMem R MB).coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_Routes6SliceRoute6Inst
      (ipMem R MB).coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst
      (ipMem R MB).coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst
      (ipMem R MB).coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_MessagesSliceMessageInst
      (ipMem R MB).coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_MessageBytesSliceU8Inst
      (ipMem R MB).coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (hP4 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_PathMtu4SlicePathMtu4Inst
      (ipMem R MB).coreconvertAsMutSelf_PathMtu4SlicePathMtu4Inst)
    (hP6 : Machines.Storage.SliceLawful (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst
      (ipMem R MB).coreconvertAsMutSelf_PathMtu6SlicePmtu6Inst)
    (ipCfg : fictionet_layer_ip.Config) (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : StackEffect.StackIpArenas R MB)
    (addrs4 : Slice fictionet_layer_ip.Cidr4) (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32) (groups6 : Slice U128)
    (hTBuf : Machines.Storage.SliceLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hTOwed : Machines.Storage.SliceLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_OwedSliceOwedInst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (hUM : Machines.Storage.SliceLawful
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config) (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    {initial final : Joined R MB TM UM B G C O U P Rows Addr}
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some initial.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build (ipMem R MB) ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some initial.lower.upper))
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey
      tcp.fictionet_layer_tcpmemoryMemoryInst tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu
      tcp.fictionet_layer_tcpmemoryMemoryInst tcp₁ deviceMtu = ok initial.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some initial.upper.second))
    (run : PollReach tcp udp (openPollTransportIdleApi tcp udp deviceMtu) initial final) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          arrayLinkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := UdpLayerTop.udpPullForm
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_key
        (Udp.Host.udpSlotCount udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Machines.Calls.Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpLayerTopJoin.tcpReadingWithSettle
        r₄ UdpLayerTop.udpPullReading ipUpRouted final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, _, _, _, bundle, _, _⟩ :=
    openLayerLive_of_constructors tcp udp linkCfg linkArenas medium linkAddr linkSources deviceMtu
      hA4 hA6 hR4 hR6 hSl hRe hMs hMb hP4 hP6 ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey cookieKey hUM hUP hURows udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp
  obtain ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, _, _, _, _, lower, upper⟩ :=
    (layerStatesLive_of_reach_transport_idle_schedule (bundle := bundle) run).unpacked
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, lower, upper⟩

#print axioms open_poll_reach_joined

end StackGlue.Poll
