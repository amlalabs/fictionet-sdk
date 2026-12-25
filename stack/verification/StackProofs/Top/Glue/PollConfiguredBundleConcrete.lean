import StackProofs.Top.Glue.PollConfiguredBundleOfNew

/-! # Concrete all-three-media and borrowed / `Vec` storage bundle factories

Specializes `PollConfiguredBundleOfNew` to:
1. All three supported media (IPv6-capable Ethernet over evolving
   `LinkConfigRel c₀`, IPv6-disabled Ethernet over `DisabledV6EthRel c₀`, and
   bare IP over `BareIpRel c₀`) for arbitrary `now : time.Instant`.
2. Standard borrowed (`&mut [T]`) and owned (`Vec<T>`) socket-set storage
   adapters (`borrowTcpSocketsMemory`/`borrowUdpSocketsMemory` and
   `vecTcpSocketsMemory`/`vecUdpSocketsMemory`), discharging all TCP and UDP
   storage laws automatically. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin StackEffect.StorageSliceVec
open StackEffect.Tx (linkMem)
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section AllThreeMedia

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Concrete instantiation for IPv6-capable Ethernet (evolving `LinkConfigRel c₀`,
static IP and UDP, arbitrary `now`). -/
theorem configured_eth_v6_static_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp) (udpLaws : UdpStorageLaws Udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss)) :
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu LinkConfigEv)
      (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpLayerTop.UdpPullEvent),
      linkPack.r₁ = linkConfigRfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack := by
  obtain ⟨_, _, _, _, ipPack, -, -, -⟩ := staticIpBundlePack_of_new ifaceNew (by omega)
  obtain ⟨_, _, udpPack, -, -⟩ := staticUdpBundlePack_of_new udpLaws startUdp
  obtain ⟨c₀, link0, linkPack, hr₁, hRel₁, seed⟩ :=
    configured_eth_v6_init_seed_of_new tcpLaws ifaceNew hEth h1280 startTcp installed onDevice
      sockNew ipPack udpPack
  exact ⟨c₀, link0, linkPack, ipPack, (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack,
    hr₁, hRel₁, seed⟩

/-- Concrete instantiation for IPv6-disabled Ethernet (`DisabledV6EthRel c₀`,
static IP and UDP, arbitrary `now`, under RFC 791 `576 ≤ device_ip_mtu < 1280`). -/
theorem configured_eth_disabled_v6_static_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp) (udpLaws : UdpStorageLaws Udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet)
    (hMtuLo : 576 ≤ s.cx.device_ip_mtu.val) (hlt : s.cx.device_ip_mtu.val < 1280)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss)) :
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu _root_.Link.Calls.Ev)
      (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpLayerTop.UdpPullEvent),
      linkPack.r₁ = _root_.Link.Calls.rfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkLayerDisabledV6Eth.DisabledV6EthRel c₀) ∧
      ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack := by
  have fIface := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, medium, linkAddr, _, larenas, link0, _, _, _,
      _, _, _, hLinkNew, hLinkEq, hLinkZero, _⟩ := fIface.readback
  have hMed : medium = .Ethernet := by
    have hm : s.stack.link.medium = medium := by
      rw [hLinkEq]
      match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
          larenas medium linkAddr linkSources s.cx.device_ip_mtu (some link0) hLinkNew with
      | .created (fields := lf) .. => exact lf.mediumEq
    exact hm.symm.trans hEth
  obtain ⟨linkPack, hr₁, hRel₁, hAdv⟩ := disabledV6LinkBundlePack_of_new
    fictionet_layer_link.memory.Config.DEFAULT larenas medium linkAddr linkSources
    s.cx.device_ip_mtu link0 hMed hlt hLinkNew
  let c₀ := _root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd false
    fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
    fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
    fictionet_layer_link.memory.Config.DEFAULT.upward_notices
    fictionet_layer_link.nd.REACHABLE_TIME_MS
    (_root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6)
    s.cx.device_ip_mtu
  have hAdvPack : ∃ es, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now es := by
    rw [hr₁, hRel₁]; exact hAdv s.stack.last_now
  obtain ⟨_, _, _, _, ipPack, -, -, -⟩ := staticIpBundlePack_of_new ifaceNew hMtuLo
  obtain ⟨_, _, udpPack, -, -⟩ := staticUdpBundlePack_of_new udpLaws startUdp
  exact ⟨c₀, link0, linkPack, ipPack, (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack,
    hr₁, hRel₁,
    configured_init_seed_of_new tcpLaws ifaceNew hLinkEq hLinkZero startTcp installed onDevice
      sockNew linkPack hAdvPack ipPack udpPack⟩

/-- Concrete instantiation for bare IP (`BareIpRel c₀`, static IP and UDP,
arbitrary `now`, under RFC 791 `576 ≤ device_ip_mtu`). -/
theorem configured_bare_ip_static_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp) (udpLaws : UdpStorageLaws Udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hIp : s.stack.link.medium = .Ip) (hMtuLo : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss)) :
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu _root_.Link.Calls.Ev)
      (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev)
      (udpPack : UdpBundlePack Udp ss.udp.udp UdpLayerTop.UdpPullEvent),
      linkPack.r₁ = _root_.Link.Calls.rfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkLayerBareIp.BareIpRel c₀) ∧
      ConfiguredInitSeed R MB tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack := by
  have fIface := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, medium, linkAddr, _, larenas, link0, _, _, _,
      _, _, _, hLinkNew, hLinkEq, hLinkZero, _⟩ := fIface.readback
  have hMed : medium = .Ip := by
    have hm : s.stack.link.medium = medium := by
      rw [hLinkEq]
      match LinkEffect.link_new_to_run linkMem fictionet_layer_link.memory.Config.DEFAULT
          larenas medium linkAddr linkSources s.cx.device_ip_mtu (some link0) hLinkNew with
      | .created (fields := lf) .. => exact lf.mediumEq
    exact hm.symm.trans hIp
  obtain ⟨linkPack, hr₁, hRel₁, hAdv⟩ := bareIpLinkBundlePack_of_new
    fictionet_layer_link.memory.Config.DEFAULT larenas medium linkAddr linkSources
    s.cx.device_ip_mtu link0 hMed hLinkNew
  let c₀ := _root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd true
    fictionet_layer_link.nd.sample_from fictionet_layer_link.KEEP_MS
    fictionet_layer_link.memory.Config.DEFAULT.unreachable_ms
    fictionet_layer_link.memory.Config.DEFAULT.upward_notices
    fictionet_layer_link.nd.REACHABLE_TIME_MS
    (_root_.Link.Calls.linkRouterPlaces
      linkMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst larenas.routers6)
    s.cx.device_ip_mtu
  have hAdvPack : ∃ es, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now es := by
    rw [hr₁, hRel₁]; exact hAdv s.stack.last_now
  obtain ⟨_, _, _, _, ipPack, -, -, -⟩ := staticIpBundlePack_of_new ifaceNew hMtuLo
  obtain ⟨_, _, udpPack, -, -⟩ := staticUdpBundlePack_of_new udpLaws startUdp
  exact ⟨c₀, link0, linkPack, ipPack, (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack,
    hr₁, hRel₁,
    configured_init_seed_of_new tcpLaws ifaceNew hLinkEq hLinkZero startTcp installed onDevice
      sockNew linkPack hAdvPack ipPack udpPack⟩

end AllThreeMedia

section StandardStorage

variable {R MB : Usize} {D : Type} {driver : device.Device D}

private abbrev BorrowTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

private abbrev BorrowTcpHost :=
  fictionet_layer_tcp.Tcp Unit (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

private abbrev BorrowUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev BorrowUdpState :=
  fictionet_layer_udp.Udp Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev BorrowSockets :=
  sockets.SocketSet Unit Unit (Slice sockets.TcpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed) (Slice sockets.UdpEntry)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

private abbrev VecTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

private abbrev VecTcpHost :=
  fictionet_layer_tcp.Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

private abbrev VecUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (alloc.vec.Vec fictionet_layer_udp.Meta)
    (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

private abbrev VecUdpState :=
  fictionet_layer_udp.Udp Unit (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

private abbrev VecSockets :=
  sockets.SocketSet Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Borrowed `&mut [T]` specialization of `configured_joined_bundle_of_new`
(zero storage-law premises). -/
theorem configured_joined_bundle_of_new_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : BorrowTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : BorrowTcpHost} {tcpEntries : Slice sockets.TcpEntry}
    {udpState : BorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : BorrowSockets} {E₁ E₂ E₄ : Type}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (linkPack : LinkBundlePack s.stack.link s.cx.device_ip_mtu E₁)
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack (borrowUdpMemory boot) udpState E₄) :
    ParametricJoinedBundle R MB borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      (TcpLayerTopJoin.tcpHostApiWithSettleOn borrowTcpMemory s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull (borrowUdpMemory boot) (StackDriven.udpApi (borrowUdpMemory boot)))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipPack.r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipPack.Rel₂ (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle borrowTcpMemory borrowTcpStorageLaws tcpCfg
        tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (joinedView s ss initControl) ∧
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      (∀ {st l h},
        TcpLayerTopJoin.OpenResolutionRelWithSettle borrowTcpMemory borrowTcpStorageLaws tcpCfg
          tcpKey cookieKey s.cx.device_ip_mtu st l h → st.device_mtu = s.cx.device_ip_mtu) :=
  configured_joined_bundle_of_new borrowTcpStorageLaws ifaceNew startTcp installed onDevice
    sockNew linkPack ipPack udpPack

/-- Owned `Vec<T>` specialization of `configured_joined_bundle_of_new`
(zero storage-law premises). -/
theorem configured_joined_bundle_of_new_vec (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : VecTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : VecTcpHost} {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpState : VecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : VecSockets} {E₁ E₂ E₄ : Type}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (linkPack : LinkBundlePack s.stack.link s.cx.device_ip_mtu E₁)
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack (vecUdpMemory boot) udpState E₄) :
    ParametricJoinedBundle R MB vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      (TcpLayerTopJoin.tcpHostApiWithSettleOn vecTcpMemory s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull (vecUdpMemory boot) (StackDriven.udpApi (vecUdpMemory boot)))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipPack.r₂ RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipPack.Rel₂ (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle vecTcpMemory vecTcpStorageLaws tcpCfg
        tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (joinedView s ss initControl) ∧
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      (∀ {st l h},
        TcpLayerTopJoin.OpenResolutionRelWithSettle vecTcpMemory vecTcpStorageLaws tcpCfg
          tcpKey cookieKey s.cx.device_ip_mtu st l h → st.device_mtu = s.cx.device_ip_mtu) :=
  configured_joined_bundle_of_new vecTcpStorageLaws ifaceNew startTcp installed onDevice
    sockNew linkPack ipPack udpPack

/-- Borrowed `&mut [T]` IPv6-capable Ethernet evolving-Link factory for
arbitrary `now` (zero storage-law premises). -/
theorem configured_eth_v6_init_seed_of_new_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : BorrowTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : BorrowTcpHost} {tcpEntries : Slice sockets.TcpEntry}
    {udpState : BorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : BorrowSockets} {E₂ E₄ : Type}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack (borrowUdpMemory boot) udpState E₄) :
    let udpPack' : UdpBundlePack (borrowUdpMemory boot) ss.udp.udp E₄ :=
      (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu LinkConfigEv),
      linkPack.r₁ = linkConfigRfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ConfiguredInitSeed R MB borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack' :=
  configured_eth_v6_init_seed_of_new borrowTcpStorageLaws ifaceNew hEth h1280 startTcp installed
    onDevice sockNew ipPack udpPack

/-- Owned `Vec<T>` IPv6-capable Ethernet evolving-Link factory for arbitrary
`now` (zero storage-law premises). -/
theorem configured_eth_v6_init_seed_of_new_vec (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : VecTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : VecTcpHost} {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpState : VecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : VecSockets} {E₂ E₄ : Type}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu E₂)
    (udpPack : UdpBundlePack (vecUdpMemory boot) udpState E₄) :
    let udpPack' : UdpBundlePack (vecUdpMemory boot) ss.udp.udp E₄ :=
      (socket_set_new_fields sockNew).udpLayerEq.symm ▸ udpPack
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu LinkConfigEv),
      linkPack.r₁ = linkConfigRfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ConfiguredInitSeed R MB vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack' :=
  configured_eth_v6_init_seed_of_new vecTcpStorageLaws ifaceNew hEth h1280 startTcp installed
    onDevice sockNew ipPack udpPack

/-- Borrowed `&mut [T]` end-to-end IPv6-capable Ethernet instantiation with
evolving `LinkConfigRel c₀`, static IP and UDP, arbitrary `now`, and zero
storage-law premises. -/
theorem configured_eth_v6_static_seed_of_new_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : BorrowTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : BorrowTcpHost} {tcpEntries : Slice sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : BorrowUdpArenas} {udpState : BorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : BorrowSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu LinkConfigEv)
      (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev)
      (udpPack : UdpBundlePack (borrowUdpMemory boot) ss.udp.udp UdpLayerTop.UdpPullEvent),
      linkPack.r₁ = linkConfigRfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ConfiguredInitSeed R MB borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack :=
  configured_eth_v6_static_seed_of_new borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    ifaceNew hEth h1280 startTcp installed onDevice startUdp sockNew

/-- Owned `Vec<T>` end-to-end IPv6-capable Ethernet instantiation with evolving
`LinkConfigRel c₀`, static IP and UDP, arbitrary `now`, and zero storage-law
premises. -/
theorem configured_eth_v6_static_seed_of_new_vec (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : VecTcpArenas} {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : VecTcpHost} {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config} {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : VecUdpArenas} {udpState : VecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : VecSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    ∃ (c₀ : _root_.Link.Calls.Config) (link0 : StackDriven.LinkState)
      (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu LinkConfigEv)
      (ipPack : IpBundlePack R MB s.stack.ip s.cx.device_ip_mtu FictionetSpec.Ip.Host.Whole.Ev)
      (udpPack : UdpBundlePack (vecUdpMemory boot) ss.udp.udp UdpLayerTop.UdpPullEvent),
      linkPack.r₁ = linkConfigRfc c₀ ∧
      linkPack.Rel₁ = Unlimited (LinkConfigRel c₀) ∧
      ConfiguredInitSeed R MB vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss
        link0 linkPack ipPack udpPack :=
  configured_eth_v6_static_seed_of_new vecTcpStorageLaws (vecUdpStorageLaws boot)
    ifaceNew hEth h1280 startTcp installed onDevice startUdp sockNew

end StandardStorage

#print axioms configured_eth_v6_static_seed_of_new
#print axioms configured_eth_disabled_v6_static_seed_of_new
#print axioms configured_bare_ip_static_seed_of_new
#print axioms configured_joined_bundle_of_new_borrowed
#print axioms configured_joined_bundle_of_new_vec
#print axioms configured_eth_v6_init_seed_of_new_borrowed
#print axioms configured_eth_v6_init_seed_of_new_vec
#print axioms configured_eth_v6_static_seed_of_new_borrowed
#print axioms configured_eth_v6_static_seed_of_new_vec

end StackGlue.Poll
