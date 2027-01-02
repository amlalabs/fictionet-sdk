import StackProofs.Top.HeadlineJoin
import StackProofs.Lemmas.StackStorageSliceVec

/-! # Concrete borrowed (`&mut [T]`) and owned (`Vec<T>`) headline stack joins

Specializes `StackHeadlineJoin.iface_reach_joined_open_api` and
`StackHeadlineJoin.stack_reach_joined_open_api` to borrowed mutable slices
(`borrowIpMemory`, `borrowTcpMemory`, `borrowUdpMemory`) and owned vectors
(`vecIpMemory`, `vecTcpMemory`, `vecUdpMemory`), discharging all seventeen
IP, TCP, and UDP storage-law hypotheses via `StackEffect.StorageSliceVec`. -/

open Aeneas Aeneas.Std Result
open fictionet_core
open Machines Machines.Calls
open StackIpTold StackIpLessons
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackHeadlineJoin

open scoped TcpLayerTop

/-- Borrowed `&mut [T]` headline theorem (interface shape, open TCP API) with
every IP, TCP, and UDP storage-law hypothesis discharged. -/
theorem iface_reach_joined_open_api_borrowed
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas Unit
      (Slice fictionet_layer_ip.Cidr4) (Slice fictionet_layer_ip.Cidr6)
      (Slice fictionet_layer_ip.routes.Route4) (Slice fictionet_layer_ip.routes.Route6)
      (Slice fictionet_layer_ip.reasm.Slot) (Slice U8)
      (Slice fictionet_layer_ip.icmp.Message) (Slice U8)
      (Slice fictionet_layer_ip.PathMtu4) (Slice fictionet_layer_ip.Pmtu6))
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas Unit
      (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed))
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (boot : fictionet_layer_udp.Bootstrap)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas Unit
      (Slice fictionet_layer_udp.Meta) (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build borrowIpMemory ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    {tcp₀ tcp₁}
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ deviceMtu = ok s₀.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (ifaceShapeT lm borrowIpMemory borrowTcpMemory (borrowUdpMemory boot))
      (chainApi (pairApi (tcpHostApiOn borrowTcpMemory deviceMtu) (udpApi (borrowUdpMemory boot))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm (TcpProtoSpec.HostCalls.tcpHostConfig borrowTcpMemory tcpCfg tcpArenas.rows) deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (borrowUdpMemory boot).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (borrowUdpMemory boot).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (borrowUdpMemory boot).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.ephemeral_key (UdpLayerTop.socketsMade (borrowUdpMemory boot) udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp, _⟩ :=
    iface_reach_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
      borrowIpMemory
      borrowIpStorageLaws.addrs4 borrowIpStorageLaws.addrs6
      borrowIpStorageLaws.routes4 borrowIpStorageLaws.routes6
      borrowIpStorageLaws.slots borrowIpStorageLaws.reasm
      borrowIpStorageLaws.msgs borrowIpStorageLaws.msgBytes ⟨false, rfl, nofun⟩
      borrowIpStorageLaws.pmtu4 borrowIpStorageLaws.pmtu6
      ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      borrowTcpMemory
      borrowTcpStorageLaws
      tcpCfg tcpArenas tcpKey cookieKey
      (borrowUdpMemory boot)
      (borrowUdpStorageLaws boot).metas (borrowUdpStorageLaws boot).payload
      (borrowUdpStorageLaws boot).rows
      udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp run
  rw [RfcFormIpReading.ipHostsOf_never_grows (grows := borrowIpMemory.MESSAGE_BYTES_GROW) rfl] at j jp
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

/-- Borrowed `&mut [T]` headline theorem (stack shape, open TCP API) with
every IP, TCP, and UDP storage-law hypothesis discharged. -/
theorem stack_reach_joined_open_api_borrowed
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas Unit
      (Slice fictionet_layer_ip.Cidr4) (Slice fictionet_layer_ip.Cidr6)
      (Slice fictionet_layer_ip.routes.Route4) (Slice fictionet_layer_ip.routes.Route6)
      (Slice fictionet_layer_ip.reasm.Slot) (Slice U8)
      (Slice fictionet_layer_ip.icmp.Message) (Slice U8)
      (Slice fictionet_layer_ip.PathMtu4) (Slice fictionet_layer_ip.Pmtu6))
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas Unit
      (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
      (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
      (Slice fictionet_layer_tcp.Owed))
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (boot : fictionet_layer_udp.Bootstrap)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas Unit
      (Slice fictionet_layer_udp.Meta) (Slice U8)
      (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8)))
      UdpAddresses)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower))
    (startIp : fictionet_layer_ip.Ip.build borrowIpMemory ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    {tcp₀ tcp₁}
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ deviceMtu = ok s₀.upper.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (stackShapeT lm borrowIpMemory borrowTcpMemory (borrowUdpMemory boot))
      (chainApi (chainApi (pairApi (tcpHostApiOn borrowTcpMemory deviceMtu) (udpApi (borrowUdpMemory boot)))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm (TcpProtoSpec.HostCalls.tcpHostConfig borrowTcpMemory tcpCfg tcpArenas.rows) deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (borrowUdpMemory boot).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (borrowUdpMemory boot).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (borrowUdpMemory boot).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.ephemeral_key (UdpLayerTop.socketsMade (borrowUdpMemory boot) udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp, _⟩ :=
    stack_reach_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
      borrowIpMemory
      borrowIpStorageLaws.addrs4 borrowIpStorageLaws.addrs6
      borrowIpStorageLaws.routes4 borrowIpStorageLaws.routes6
      borrowIpStorageLaws.slots borrowIpStorageLaws.reasm
      borrowIpStorageLaws.msgs borrowIpStorageLaws.msgBytes ⟨false, rfl, nofun⟩
      borrowIpStorageLaws.pmtu4 borrowIpStorageLaws.pmtu6
      ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      borrowTcpMemory
      borrowTcpStorageLaws
      tcpCfg tcpArenas tcpKey cookieKey
      (borrowUdpMemory boot)
      (borrowUdpStorageLaws boot).metas (borrowUdpStorageLaws boot).payload
      (borrowUdpStorageLaws boot).rows
      udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp run
  rw [RfcFormIpReading.ipHostsOf_never_grows (grows := borrowIpMemory.MESSAGE_BYTES_GROW) rfl] at j jp
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

/-- Owned `Vec<T>` headline theorem (interface shape, open TCP API) with
every IP, TCP, and UDP storage-law hypothesis discharged. -/
theorem iface_reach_joined_open_api_vec
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas Unit
      (alloc.vec.Vec fictionet_layer_ip.Cidr4) (alloc.vec.Vec fictionet_layer_ip.Cidr6)
      (alloc.vec.Vec fictionet_layer_ip.routes.Route4) (alloc.vec.Vec fictionet_layer_ip.routes.Route6)
      (alloc.vec.Vec fictionet_layer_ip.reasm.Slot) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_ip.icmp.Message) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_ip.PathMtu4) (alloc.vec.Vec fictionet_layer_ip.Pmtu6))
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas Unit
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (boot : fictionet_layer_udp.Bootstrap)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)))
      UdpAddresses)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower.lower))
    (startIp : fictionet_layer_ip.Ip.build vecIpMemory ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.lower.upper))
    {tcp₀ tcp₁}
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ deviceMtu = ok s₀.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some s₀.upper.second))
    (run : Reach (ifaceShapeT lm vecIpMemory vecTcpMemory (vecUdpMemory boot))
      (chainApi (pairApi (tcpHostApiOn vecTcpMemory deviceMtu) (udpApi (vecUdpMemory boot))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm (TcpProtoSpec.HostCalls.tcpHostConfig vecTcpMemory tcpCfg tcpArenas.rows) deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (vecUdpMemory boot).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (vecUdpMemory boot).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (vecUdpMemory boot).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.ephemeral_key (UdpLayerTop.socketsMade (vecUdpMemory boot) udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp, _⟩ :=
    iface_reach_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
      vecIpMemory
      vecIpStorageLaws.addrs4 vecIpStorageLaws.addrs6
      vecIpStorageLaws.routes4 vecIpStorageLaws.routes6
      vecIpStorageLaws.slots vecIpStorageLaws.reasm
      vecIpStorageLaws.msgs vecIpStorageLaws.msgBytes ⟨false, rfl, nofun⟩
      vecIpStorageLaws.pmtu4 vecIpStorageLaws.pmtu6
      ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      vecTcpMemory
      vecTcpStorageLaws
      tcpCfg tcpArenas tcpKey cookieKey
      (vecUdpMemory boot)
      (vecUdpStorageLaws boot).metas (vecUdpStorageLaws boot).payload
      (vecUdpStorageLaws boot).rows
      udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp run
  rw [RfcFormIpReading.ipHostsOf_never_grows (grows := vecIpMemory.MESSAGE_BYTES_GROW) rfl] at j jp
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

/-- Owned `Vec<T>` headline theorem (stack shape, open TCP API) with
every IP, TCP, and UDP storage-law hypothesis discharged. -/
theorem stack_reach_joined_open_api_vec
    (linkCfg : fictionet_layer_link.memory.Config)
    (linkArenas : lm.Arenas)
    (medium : fictionet_layer_link.Medium)
    (linkAddr : Std.Array U8 6#usize)
    (linkSources : fictionet_layer_link.Sources)
    (deviceMtu : Std.U32)
    (ipCfg : fictionet_layer_ip.Config)
    (ipLimits : fictionet_layer_ip.memory.Limits)
    (ipArenas : fictionet_layer_ip.memory.Arenas Unit
      (alloc.vec.Vec fictionet_layer_ip.Cidr4) (alloc.vec.Vec fictionet_layer_ip.Cidr6)
      (alloc.vec.Vec fictionet_layer_ip.routes.Route4) (alloc.vec.Vec fictionet_layer_ip.routes.Route6)
      (alloc.vec.Vec fictionet_layer_ip.reasm.Slot) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_ip.icmp.Message) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_ip.PathMtu4) (alloc.vec.Vec fictionet_layer_ip.Pmtu6))
    (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6)
    (groups4 : Slice U32)
    (groups6 : Slice U128)
    (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas Unit
      (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
      (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
      (alloc.vec.Vec fictionet_layer_tcp.Owed))
    (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (boot : fictionet_layer_udp.Bootstrap)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas Unit
      (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
      (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)))
      UdpAddresses)
    {s₀ s}
    (startLink : fictionet_layer_link.Link.new lm.mem linkCfg linkArenas medium linkAddr
      linkSources deviceMtu = ok (some s₀.lower))
    (startIp : fictionet_layer_ip.Ip.build vecIpMemory ipCfg ipLimits ipArenas addrs4 addrs6
      groups4 groups6 = ok (some s₀.upper.lower))
    {tcp₀ tcp₁}
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ deviceMtu = ok s₀.upper.upper.first)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some s₀.upper.upper.second))
    (run : Reach (stackShapeT lm vecIpMemory vecTcpMemory (vecUdpMemory boot))
      (chainApi (chainApi (pairApi (tcpHostApiOn vecTcpMemory deviceMtu) (udpApi (vecUdpMemory boot)))))
      (pairBackUp (fun _ _ => True) (fun _ _ => True))
      s₀ (pairSized (fun _ _ => True) (fun _ _ => True)) s) :
    let r₁ := _root_.Link.Calls.rfc
      (_root_.Link.Calls.linkLayerConfig linkAddr linkSources.nd
        (fictionet_layer_link.Medium.casesOn (motive := fun _ => Bool) medium false true)
        fictionet_layer_link.nd.sample_from
        fictionet_layer_link.KEEP_MS
        linkCfg.unreachable_ms
        linkCfg.upward_notices
        fictionet_layer_link.nd.REACHABLE_TIME_MS
        (_root_.Link.Calls.linkRouterPlaces
          lm.mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst linkArenas.routers6)
        linkArenas.owed_up.val.length deviceMtu)
    let r₂ := FictionetSpec.Ip.Host.Whole.wholeExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
      (FictionetSpec.Ip.Ipv4IdentificationCounted (IpLayerTop.ipIdCounter ipCfg))
      (RfcFormIpReading.ipHostsOf ipCfg.gateway4 ipCfg.gateway6 ipCfg.hop_limit ipCfg.mtu
        ipCfg.reassembly_timeout_ms ipCfg.loopback
        (addrs4.val.map fun e => (e.address, e.«prefix»))
        (addrs6.val.map fun e => (e.address, e.«prefix»))
        groups4.val groups6.val ipLimits.slots.val)
      IpLayerHost.ipChoices
    let r₃ := TcpLayerTopJoin.openResolutionForm (TcpProtoSpec.HostCalls.tcpHostConfig vecTcpMemory tcpCfg tcpArenas.rows) deviceMtu tcpKey cookieKey
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> (vecUdpMemory boot).AddressListInst.ipv4 udpArenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> (vecUdpMemory boot).AddressListInst.ipv6 udpArenas.addresses) []
    let s4 := Udp.Host.readOr
      (fictionet_layer_udp.source4_of (vecUdpMemory boot).AddressListInst udpHost.source4 udpArenas.addresses) udpHost.source4
    let r₄ := Udp.Host.formWithResolution fictionet_interface_datagrams.IcmpMessage
      (Udp.Host.udpLayerFacts s4 udpHost.source6 v4 v6
        udpHost.ephemeral_key (UdpLayerTop.socketsMade (vecUdpMemory boot) udpArenas.rows)
        fictionet_layer_udp.ephemeral_draw)
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Joined r₁ _root_.Link.Calls.linkReading r₂ RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ RfcFormIpReading.ipReading r₃ TcpProtoSpec.HostCalls.tcpReading
        r₄ Udp.Host.udpResolutionReading ipUpRouted s.upper.upper.first_number s.upper.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp, _⟩ :=
    stack_reach_joined_open_api linkCfg linkArenas medium linkAddr linkSources deviceMtu
      vecIpMemory
      vecIpStorageLaws.addrs4 vecIpStorageLaws.addrs6
      vecIpStorageLaws.routes4 vecIpStorageLaws.routes6
      vecIpStorageLaws.slots vecIpStorageLaws.reasm
      vecIpStorageLaws.msgs vecIpStorageLaws.msgBytes ⟨false, rfl, nofun⟩
      vecIpStorageLaws.pmtu4 vecIpStorageLaws.pmtu6
      ipCfg ipLimits ipArenas addrs4 addrs6 groups4 groups6
      vecTcpMemory
      vecTcpStorageLaws
      tcpCfg tcpArenas tcpKey cookieKey
      (vecUdpMemory boot)
      (vecUdpStorageLaws boot).metas (vecUdpStorageLaws boot).payload
      (vecUdpStorageLaws boot).rows
      udpCfg udpHost udpArenas
      startLink startIp startTcp installed onDevice startUdp run
  rw [RfcFormIpReading.ipHostsOf_never_grows (grows := vecIpMemory.MESSAGE_BYTES_GROW) rfl] at j jp
  exact ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, j, jp⟩

#print axioms iface_reach_joined_open_api_borrowed
#print axioms stack_reach_joined_open_api_borrowed
#print axioms iface_reach_joined_open_api_vec
#print axioms stack_reach_joined_open_api_vec

end StackHeadlineJoin
