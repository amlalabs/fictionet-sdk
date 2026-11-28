import StackHeadlineJoinCore
import LinkLayerNdBridge

/-! # Headline whole-stack join over all four real layer theorems

Plugs `LinkLayerNdBridge.link_meets_rfc` into `StackHeadlineJoinCore`'s
verified `Machines.Calls.iface_reach_joined` and `Machines.Calls.stack_reach_joined`
combinators alongside `IpLayerTop.ip_meets_rfc`, `UdpLayerTop.udp_meets_rfc`,
`TcpLayerTop.tcp_meets_rfc`, and `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackHeadlineJoin

section Unconditional

open scoped TcpLayerTop

/-- **Headline Theorem (interface shape, unconditional)**:
Applies `Machines.Calls.iface_reach_joined` directly to the four unconditional
real layer theorems (`LinkLayerNdBridge.link_meets_rfc`, `IpLayerTop.ip_meets_rfc`,
`TcpLayerTop.tcp_meets_rfc`, and `UdpLayerTop.udp_meets_rfc`) over
`Chain (Chain Link Ip) (Pair Tcp Udp)`. -/
theorem iface_reach_joined_real
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSeed : U64)
    {MI A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow Secret : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN tcpMem)
    (hTcpRows : rowsOkN tcpMem.fictionet_corelayerRowsSelf_RowsConnInst)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSeed = ok (some s₀.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    (hTcpLen : s₀.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.upper.first.owed = ok places →
      s₀.upper.first.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hTcpRep : s₀.upper.first.reports_owed = false)
    (hTcpDef : s₀.upper.first.deferred_mask = 0#u8)
    (hTcpN : tcpMem.fictionet_corelayerRowsSelf_RowsConnInst.count s₀.upper.first.rows = ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      tcpMem.fictionet_corelayerRowsSelf_RowsConnInst.row s₀.upper.first.rows i = ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (chainT (ipTakes ipMem) linkTakes))
      (chainApi
        (L := layer.Chain ArrayLink (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb)
          (fictionet_interface_frames.Wire (Slice U8))
          (fictionet_interface_packets.ToIp (Slice U8))
          fictionet_interface_frames.Device
          fictionet_interface_packets.Taken
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_frames.Device
          fictionet_interface_datagrams.SendRefusal
          Unit
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (layer.PairRefusal
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable
              (fictionet_interface_datagrams.Datagram (Slice U8))))
          (fictionet_interface_datagrams.IpSend U32 Unit)
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_datagrams.SendRefusal
          (Option fictionet_layer_ip.Refused)
          (fictionet_interface_datagrams.IpSend U32 Unit))
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (pairApi (Api.none (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)) (udpApi udpMem)))
      (pairBackUp (fun _ _ => False) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSeed
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        fictionet_layer_link.nd.REACHABLE_TIME_MS)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let ad := Udp.Host.readOr
      (udpMem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref udpArenas.addresses)
      fictionet_layer_udp.memory.Addresses.NONE
    let s4 := Udp.Host.readOr (fictionet_layer_udp.source4_of udpHost.source4 ad) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 ad.v4.val ad.v6.val
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_seed
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ tcpReadingN r₄ Udp.Host.udpReading
        ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  iface_reach_joined_of_link_real
    medium linkAddr linkSeed
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem cfgOf secret tolPpm tcpCfg nTcp hOwed hTcpRows
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    (LinkLayerNdBridge.link_meets_rfc linkCfg linkArenas medium linkAddr linkSeed
      s₀.lower.lower startLink)
    startIp hTcpLen hTcpCap hTcpRep hTcpDef hTcpN hTcpClosed startUdp run

/-- **Headline Theorem (right-nested stack shape, unconditional)**:
Applies `Machines.Calls.stack_reach_joined` directly to the four unconditional
real layer theorems over `Chain Link (Chain Ip (Pair Tcp Udp))`. -/
theorem stack_reach_joined_real
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSeed : U64)
    {MI A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow Secret : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (tcpCfg : TcpProtoSpec.EndpointConfig) (nTcp : Usize)
    (hOwed : lawfulOwedN tcpMem)
    (hTcpRows : rowsOkN tcpMem.fictionet_corelayerRowsSelf_RowsConnInst)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSeed = ok (some s₀.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    (hTcpLen : s₀.upper.upper.first.owed_len = 0#usize)
    (hTcpCap : ∀ places,
      tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.upper.upper.first.owed = ok places →
      s₀.upper.upper.first.owed_start.val < places.length ∧
      places.length + places.length ≤ Usize.max)
    (hTcpRep : s₀.upper.upper.first.reports_owed = false)
    (hTcpDef : s₀.upper.upper.first.deferred_mask = 0#u8)
    (hTcpN : tcpMem.fictionet_corelayerRowsSelf_RowsConnInst.count s₀.upper.upper.first.rows =
      ok nTcp)
    (hTcpClosed : ∀ i row, i.val < nTcp.val →
      tcpMem.fictionet_corelayerRowsSelf_RowsConnInst.row s₀.upper.upper.first.rows i =
        ok (some row) →
      row.state = .Closed ∧ row.owes = false ∧ row.timers.wake = fictionet_layer_tcp.seq.FAR)
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (chainT (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (ipTakes ipMem)) linkTakes)
      (chainApi
        (L := ArrayLink)
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (chainApi
          (L := fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb)
          (Bl := fictionet_interface_packets.ToIp (Slice U8))
          (Rf := fictionet_interface_packets.Taken)
          (Rd := fictionet_interface_packets.Frame U32)
          (pairApi (Api.none (fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow)) (udpApi udpMem))))
      (pairBackUp (fun _ _ => False) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSeed
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        fictionet_layer_link.nd.REACHABLE_TIME_MS)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage
      cfgOf secret tolPpm tcpCfg
    let ad := Udp.Host.readOr
      (udpMem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref udpArenas.addresses)
      fictionet_layer_udp.memory.Addresses.NONE
    let s4 := Udp.Host.readOr (fictionet_layer_udp.source4_of udpHost.source4 ad) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 ad.v4.val ad.v6.val
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_seed
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ tcpReadingN r₄ Udp.Host.udpReading
        ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  stack_reach_joined_of_link_real
    medium linkAddr linkSeed
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem cfgOf secret tolPpm tcpCfg nTcp hOwed hTcpRows
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    (LinkLayerNdBridge.link_meets_rfc linkCfg linkArenas medium linkAddr linkSeed
      s₀.lower startLink)
    startIp hTcpLen hTcpCap hTcpRep hTcpDef hTcpN hTcpClosed startUdp run

end Unconditional

section OpenApi

/-- **Headline Theorem (interface shape, open-API TCP)**:
Applies `Machines.Calls.iface_reach_joined` directly to
`LinkLayerNdBridge.link_meets_rfc`, `IpLayerTop.ip_meets_rfc`,
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`, and `UdpLayerTop.udp_meets_rfc`. -/
theorem iface_reach_joined_open_api
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSeed : U64)
    {MI A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (hTBuf : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst
      tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_RunsSliceRunInst
      tcpMem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful tcpMem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hTOwed : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst
      tcpMem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    (dataQuietLeaf : TcpLayerTopDataArriveQuietResidual.DataQuietGoLeafResidual)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinLeaf : TcpLayerTopCloseArrivePeerFinResidual.PeerFinGoLeafResidual)
    (tickResidual : ∀ {s : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow}
          {cs : Nat → List (TcpProtoSpec.HostForm.Inc TcpLayerTopInv.Msg)}
          {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)} {h : List TcpLayerTopInv.LayerEv}
          (now : U64) {i : Usize} {row : fictionet_layer_tcp.conn.Conn Bf Rn},
          TcpLayerTopRowsInvPlus.TcpTopInvPlus tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey s l h →
          TcpProtoSpec.HostForm.HostReads (TcpProtoSpec.HostCalls.tcpLocalConfigOf tcpCfg.receive_bytes) tcpKey 0
            TcpProtoSpec.HostCalls.tcpEndpointConfig (TcpProtoSpec.HostCalls.toHostLog l) cs →
          TcpLayerTopRowsInvPlus.RowsInvPlus tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey s cs l →
          TcpLayerTopInv.SlotSome tcpMem s i row →
          TcpLayerTopTimersTickRecordInputs.TickRecordCoreResidual ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ cs i row
            (TcpLayerTopTimersChosen.effNow s now))
    (rowEmitMinimal : TcpLayerTopAssemblyDischarges.RowEmitMinimalPlusResidual tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey)
    (matchedArriveRecords : TcpLayerTopAssemblyDischarges.ArriveMatchedRecords tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSeed = ok (some s₀.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpCfg tcpArenas tcpKey =
      ok (some s₀.upper.first))
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (chainT (ipTakes ipMem) linkTakes))
      (chainApi
        (L := layer.Chain ArrayLink (fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb)
          (fictionet_interface_frames.Wire (Slice U8))
          (fictionet_interface_packets.ToIp (Slice U8))
          fictionet_interface_frames.Device
          fictionet_interface_packets.Taken
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_frames.Device
          fictionet_interface_datagrams.SendRefusal
          Unit
          (fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          (layer.PairRefusal
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            (fictionet_interface_datagrams.PortUnreachable
              (fictionet_interface_datagrams.Datagram (Slice U8))))
          (fictionet_interface_datagrams.IpSend U32 Unit)
          (fictionet_interface_packets.Frame U32)
          fictionet_interface_datagrams.SendRefusal
          (Option fictionet_layer_ip.Refused)
          (fictionet_interface_datagrams.IpSend U32 Unit))
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (pairApi (tcpHostApi tcpMem) (udpApi udpMem)))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSeed
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        fictionet_layer_link.nd.REACHABLE_TIME_MS)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.tcpHostForm tcpCfg.receive_bytes tcpKey
    let ad := Udp.Host.readOr
      (udpMem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref udpArenas.addresses)
      fictionet_layer_udp.memory.Addresses.NONE
    let s4 := Udp.Host.readOr (fictionet_layer_udp.source4_of udpHost.source4 ad) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 ad.v4.val ad.v6.val
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_seed
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpReading
        ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  iface_reach_joined_of_link_open_api
    medium linkAddr linkSeed
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey
    synRecvGoInputs dataQuietLeaf closeGoInputs peerFinLeaf tickResidual rowEmitMinimal
    matchedArriveRecords
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    (LinkLayerNdBridge.link_meets_rfc linkCfg linkArenas medium linkAddr linkSeed
      s₀.lower.lower startLink)
    startIp startTcp startUdp run

/-- **Headline Theorem (right-nested stack shape, open-API TCP)**:
Applies `Machines.Calls.stack_reach_joined` directly to
`LinkLayerNdBridge.link_meets_rfc`, `IpLayerTop.ip_meets_rfc`,
`TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged`, and `UdpLayerTop.udp_meets_rfc`. -/
theorem stack_reach_joined_open_api
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : ArrayLinkArenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSeed : U64)
    {MI A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (ipMem : fictionet_layer_ip.memory.Memory MI A4 A6 R4 R6 Sl Re Ms Mb)
    (hA4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst
      ipMem.coreconvertAsMutSelf_Addresses4SliceCidr4Inst)
    (hA6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst
      ipMem.coreconvertAsMutSelf_Addresses6SliceCidr6Inst)
    (hR4 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes4SliceRoute4Inst
      ipMem.coreconvertAsMutSelf_Routes4SliceRoute4Inst)
    (hR6 : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_Routes6SliceRoute6Inst
      ipMem.coreconvertAsMutSelf_Routes6SliceRoute6Inst)
    (hSl : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_SlotsSliceSlotInst
      ipMem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      ipMem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hMs : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessagesSliceMessageInst
      ipMem.coreconvertAsMutSelf_MessagesSliceMessageInst)
    (hMb : Machines.Storage.SliceLawful ipMem.coreconvertAsRefSelf_MessageBytesSliceU8Inst
      ipMem.coreconvertAsMutSelf_MessageBytesSliceU8Inst)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas MI A4 A6 R4 R6 Sl Re Ms Mb)
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    {MT Bf Rn Rw Ow : Type}
    (tcpMem : fictionet_layer_tcp.memory.Memory MT Bf Rn Rw Ow)
    (hTBuf : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_BufferSliceU8Inst
      tcpMem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hTRuns : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_RunsSliceRunInst
      tcpMem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hTRows : Machines.Storage.RowsLawful tcpMem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hTOwed : Machines.Storage.SliceLawful tcpMem.coreconvertAsRefSelf_OwedSliceOwedInst
      tcpMem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas MT Bf Rn Rw Ow)
    (tcpKey : Std.Array U8 32#usize)
    (synRecvGoInputs : TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs)
    (dataQuietLeaf : TcpLayerTopDataArriveQuietResidual.DataQuietGoLeafResidual)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinLeaf : TcpLayerTopCloseArrivePeerFinResidual.PeerFinGoLeafResidual)
    (tickResidual : ∀ {s : fictionet_layer_tcp.Tcp MT Bf Rn Rw Ow}
          {cs : Nat → List (TcpProtoSpec.HostForm.Inc TcpLayerTopInv.Msg)}
          {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)} {h : List TcpLayerTopInv.LayerEv}
          (now : U64) {i : Usize} {row : fictionet_layer_tcp.conn.Conn Bf Rn},
          TcpLayerTopRowsInvPlus.TcpTopInvPlus tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey s l h →
          TcpProtoSpec.HostForm.HostReads (TcpProtoSpec.HostCalls.tcpLocalConfigOf tcpCfg.receive_bytes) tcpKey 0
            TcpProtoSpec.HostCalls.tcpEndpointConfig (TcpProtoSpec.HostCalls.toHostLog l) cs →
          TcpLayerTopRowsInvPlus.RowsInvPlus tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey s cs l →
          TcpLayerTopInv.SlotSome tcpMem s i row →
          TcpLayerTopTimersTickRecordInputs.TickRecordCoreResidual ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ cs i row
            (TcpLayerTopTimersChosen.effNow s now))
    (rowEmitMinimal : TcpLayerTopAssemblyDischarges.RowEmitMinimalPlusResidual tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey)
    (matchedArriveRecords : TcpLayerTopAssemblyDischarges.ArriveMatchedRecords tcpMem ⟨hTBuf, hTRuns, hTRows, hTOwed⟩ tcpCfg tcpKey)
    {XU MU PU RU ADU : Type}
    (udpMem : fictionet_layer_udp.memory.Memory XU MU PU RU ADU)
    (hUM : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_MetaSliceMetaInst
      udpMem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hUP : Machines.Storage.SliceLawful udpMem.coreconvertAsRefSelf_PayloadSliceU8Inst
      udpMem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hURows : Machines.Storage.RowsLawful udpMem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas XU MU PU RU ADU)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new arrayLinkMem linkCfg linkArenas medium linkAddr
      linkSeed = ok (some s₀.lower))
    (startIp : fictionet_layer_ip.Ip.build ipMem ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    (startTcp : fictionet_layer_tcp.Tcp.new tcpMem tcpCfg tcpArenas tcpKey =
      ok (some s₀.upper.upper.first))
    (startUdp : fictionet_layer_udp.Udp.new udpMem udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (chainT (chainT (pairT ipUpRouted (udpTakes udpMem) (tcpTakes tcpMem))
        (ipTakes ipMem)) linkTakes)
      (chainApi
        (L := ArrayLink)
        (Bl := fictionet_interface_frames.Wire (Slice U8))
        (Rf := fictionet_interface_frames.Device)
        (Rd := fictionet_interface_frames.Device)
        (chainApi
          (L := fictionet_layer_ip.Ip MI A4 A6 R4 R6 Sl Re Ms Mb)
          (Bl := fictionet_interface_packets.ToIp (Slice U8))
          (Rf := fictionet_interface_packets.Taken)
          (Rd := fictionet_interface_packets.Frame U32)
          (pairApi (tcpHostApi tcpMem) (udpApi udpMem))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSeed
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        fictionet_layer_link.nd.REACHABLE_TIME_MS)
    let r₂ := FictionetSpec.Ip.Host.Whole.whole
      (RfcFormIpReading.ipHostOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val)
      RfcFormIpReading.ipHostChoices
    let r₃ := TcpProtoSpec.HostCalls.tcpHostForm tcpCfg.receive_bytes tcpKey
    let ad := Udp.Host.readOr
      (udpMem.coreconvertAsRefSelf_AddressesAddressesInst.as_ref udpArenas.addresses)
      fictionet_layer_udp.memory.Addresses.NONE
    let s4 := Udp.Host.readOr (fictionet_layer_udp.source4_of udpHost.source4 ad) udpHost.source4
    let r₄ := Udp.Host.form fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 ad.v4.val ad.v6.val
        udpHost.size4_max udpHost.size6_max
        udpCfg.payload_bytes udpHost.ephemeral_seed
        (Udp.Host.udpSlotCount udpMem.fictionet_corelayerRowsSelf_RowsSocketInst udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPair r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpReading
        ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H :=
  stack_reach_joined_of_link_open_api
    medium linkAddr linkSeed
    ipMem hA4 hA6 hR4 hR6 hSl hRe hMs hMb ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
    tcpMem hTBuf hTRuns hTRows hTOwed tcpCfg tcpArenas tcpKey
    synRecvGoInputs dataQuietLeaf closeGoInputs peerFinLeaf tickResidual rowEmitMinimal
    matchedArriveRecords
    udpMem hUM hUP hURows udpCfg udpHost udpArenas
    (LinkLayerNdBridge.link_meets_rfc linkCfg linkArenas medium linkAddr linkSeed
      s₀.lower startLink)
    startIp startTcp startUdp run

end OpenApi

#print axioms StackHeadlineJoin.iface_reach_joined_real
#print axioms StackHeadlineJoin.stack_reach_joined_real
#print axioms StackHeadlineJoin.iface_reach_joined_open_api
#print axioms StackHeadlineJoin.stack_reach_joined_open_api

end StackHeadlineJoin
