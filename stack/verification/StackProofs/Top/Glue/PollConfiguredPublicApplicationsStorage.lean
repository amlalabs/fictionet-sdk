import StackProofs.Top.Glue.PollConfiguredPublicApplicationsCore

/-! # Standard borrowed and `Vec` storage public poll applications

Specializes the full-range (`68..65535`) empty-route concrete public poll
headlines (`PollConfiguredPublicApplicationsCore`) to both standard socket-set
storage backends — borrowed `&mut [T]` slices and owned `Vec<T>` buffers — and
all three supported driver contracts:
1. Arbitrary native-grant drivers (`PublicGrantPollSequenceObservations` /
   `PublicGrantPollStepObservation`, zero `ExactTxGrant` premise),
2. `LoopbackStorageSpec` drivers (exact-slice `PublicPollSequenceObservations` /
   `PublicPollStepObservation`), and
3. `FixedLoopbackStorageSpec` drivers (exact-slice `PublicPollSequenceObservations` /
   `PublicPollStepObservation`).

All TCP, UDP, entry-slice, and address-list storage laws are discharged
internally, leaving zero storage-law premises on the public headlines. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section StandardStorageApplications

variable {R MB : Usize} {D : Type} {driver : device.Device D}

local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- Borrowed `&mut [T]` TCP arena bundle. -/
abbrev AppBorrowTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

/-- Borrowed `&mut [T]` TCP host state. -/
abbrev AppBorrowTcpHost :=
  fictionet_layer_tcp.Tcp Unit (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)

/-- Borrowed `&mut [T]` UDP arena bundle. -/
abbrev AppBorrowUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Borrowed `&mut [T]` UDP layer state. -/
abbrev AppBorrowUdpState :=
  fictionet_layer_udp.Udp Unit (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Borrowed `&mut [T]` socket set. -/
abbrev AppBorrowSockets :=
  sockets.SocketSet Unit Unit (Slice sockets.TcpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed) (Slice sockets.UdpEntry)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Borrowed `&mut [T]` egress state. -/
abbrev AppBorrowState (R MB : Usize) (D : Type) :=
  EgressState R MB D Unit Unit (Slice sockets.TcpEntry) (Slice sockets.UdpEntry) (Slice U8)
    (Slice fictionet_layer_tcp.assemble.Run)
    (Slice (fictionet_layer_tcp.conn.Conn (Slice U8) (Slice fictionet_layer_tcp.assemble.Run)))
    (Slice fictionet_layer_tcp.Owed)
    (Slice fictionet_layer_udp.Meta) (Slice U8)
    (Slice (fictionet_layer_udp.Socket (Slice fictionet_layer_udp.Meta) (Slice U8))) UdpAddresses

/-- Owned `Vec<T>` TCP arena bundle. -/
abbrev AppVecTcpArenas :=
  fictionet_layer_tcp.memory.Arenas Unit (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

/-- Owned `Vec<T>` TCP host state. -/
abbrev AppVecTcpHost :=
  fictionet_layer_tcp.Tcp Unit (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)

/-- Owned `Vec<T>` UDP arena bundle. -/
abbrev AppVecUdpArenas :=
  fictionet_layer_udp.memory.Arenas Unit (alloc.vec.Vec fictionet_layer_udp.Meta)
    (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Owned `Vec<T>` UDP layer state. -/
abbrev AppVecUdpState :=
  fictionet_layer_udp.Udp Unit (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Owned `Vec<T>` socket set. -/
abbrev AppVecSockets :=
  sockets.SocketSet Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
    (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-- Owned `Vec<T>` egress state. -/
abbrev AppVecState (R MB : Usize) (D : Type) :=
  EgressState R MB D Unit Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec U8) (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)
    (alloc.vec.Vec (fictionet_layer_tcp.conn.Conn (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run)))
    (alloc.vec.Vec fictionet_layer_tcp.Owed)
    (alloc.vec.Vec fictionet_layer_udp.Meta) (alloc.vec.Vec U8)
    (alloc.vec.Vec (fictionet_layer_udp.Socket (alloc.vec.Vec fictionet_layer_udp.Meta)
      (alloc.vec.Vec U8))) UdpAddresses

/-! ### Borrowed `&mut [T]` storage headlines -/

/-- Borrowed `&mut [T]` multi-poll sequence headline for any native-grant driver. -/
theorem public_poll_configured_sequence_borrowed_grant (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  admitted_native_empty_routes_sequence_grant borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq

/-- Borrowed `&mut [T]` direct single-call headline for any native-grant driver. -/
theorem public_poll_configured_first_borrowed_grant (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_empty_routes_first_grant borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion returned

/-- Borrowed `&mut [T]` multi-poll sequence headline for a `LoopbackStorageSpec`
driver, yielding exact-slice `PublicPollSequenceObservations` and `PollSequenceTraces`. -/
theorem public_poll_configured_sequence_borrowed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  admitted_native_empty_routes_sequence_exact borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq

/-- Borrowed `&mut [T]` direct single-call headline for a `LoopbackStorageSpec` driver. -/
theorem public_poll_configured_first_borrowed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_empty_routes_first_exact borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion returned

/-- Borrowed `&mut [T]` multi-poll sequence headline for a
`FixedLoopbackStorageSpec` driver. -/
theorem public_poll_configured_sequence_borrowed_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  admitted_native_empty_routes_sequence_exact borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq

/-- Borrowed `&mut [T]` direct single-call headline for a
`FixedLoopbackStorageSpec` driver. -/
theorem public_poll_configured_first_borrowed_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) borrowTcpSocketsMemory
        (borrowUdpSocketsMemory boot) c facts n)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_empty_routes_first_exact borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion returned

/-! ### Owned `Vec<T>` storage headlines -/

/-- Owned `Vec<T>` multi-poll sequence headline for any native-grant driver. -/
theorem public_poll_configured_sequence_vec_grant (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  admitted_native_empty_routes_sequence_grant vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq

/-- Owned `Vec<T>` direct single-call headline for any native-grant driver. -/
theorem public_poll_configured_first_vec_grant (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_empty_routes_first_grant vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion returned

/-- Owned `Vec<T>` multi-poll sequence headline for a `LoopbackStorageSpec` driver. -/
theorem public_poll_configured_sequence_vec_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  admitted_native_empty_routes_sequence_exact vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq

/-- Owned `Vec<T>` direct single-call headline for a `LoopbackStorageSpec` driver. -/
theorem public_poll_configured_first_vec_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {answer : iface.PollResult}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_empty_routes_first_exact vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion returned

/-- Owned `Vec<T>` multi-poll sequence headline for a `FixedLoopbackStorageSpec` driver. -/
theorem public_poll_configured_sequence_vec_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  admitted_native_empty_routes_sequence_exact vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq

/-- Owned `Vec<T>` direct single-call headline for a `FixedLoopbackStorageSpec` driver. -/
theorem public_poll_configured_first_vec_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {answer : iface.PollResult}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h → IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) vecTcpSocketsMemory
        (vecUdpSocketsMemory boot) c facts n)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  admitted_native_empty_routes_first_exact vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion returned

end StandardStorageApplications

#print axioms public_poll_configured_sequence_borrowed_grant
#print axioms public_poll_configured_first_borrowed_grant
#print axioms public_poll_configured_sequence_borrowed_loopback
#print axioms public_poll_configured_first_borrowed_loopback
#print axioms public_poll_configured_sequence_borrowed_fixed_loopback
#print axioms public_poll_configured_first_borrowed_fixed_loopback
#print axioms public_poll_configured_sequence_vec_grant
#print axioms public_poll_configured_first_vec_grant
#print axioms public_poll_configured_sequence_vec_loopback
#print axioms public_poll_configured_first_vec_loopback
#print axioms public_poll_configured_sequence_vec_fixed_loopback
#print axioms public_poll_configured_first_vec_fixed_loopback

end StackGlue.Poll
