import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedGe576
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedFullRange
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollDeviceGrantHistory

/-! # Standard borrowed (`&mut [T]`) and owned (`Vec<T>`) closed public poll headlines

Specializes both the zero-protocol-premise `576..65535` headlines and the full
`68..65535` snap-in headlines to both standard storage backends (`&mut [T]`
borrowed slices and `Vec<T>` owned buffers) with ZERO storage-law premises,
across all three driver contracts:
1. arbitrary native-TX drivers,
2. `LoopbackStorageSpec`, and
3. `FixedLoopbackStorageSpec`.

Each combination covers multi-poll `PollSequence`, single-call `InterfaceOf.poll`,
and interleaved `EmptySixFitPublicSequence` (`InterfaceOf.new` → `configure` + `poll`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ClosedStandardStorage

variable {R MB : Usize} {D : Type} {driver : device.Device D}

local notation "initialSix" => publicInitialSix

/-! ## Section 1: Zero-protocol-premise `576..65535` standard-storage headlines -/

/-! ### Borrowed `&mut [T]` slices (`576..65535`, zero protocol or storage premises) -/

/-- Borrowed `&mut [T]` multi-poll sequence (`576..65535`, arbitrary native-TX driver). -/
theorem closed_ge_576_borrowed_sequence_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_ge_576_poll_sequence_native_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew seq

/-- Borrowed `&mut [T]` single-call poll (`576..65535`, arbitrary native-TX driver). -/
theorem closed_ge_576_borrowed_first_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  closed_ge_576_poll_first_native_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew returned

/-- Borrowed `&mut [T]` interleaved `configure` + `poll` (`576..65535`, arbitrary native-TX driver). -/
theorem closed_ge_576_borrowed_interleaved_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : EmptySixFitPublicSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        mid out timestamp answer ∧
        GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_ge_576_interleaved_then_poll_native_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew prefixSeq returned

/-- Borrowed `&mut [T]` multi-poll sequence (`576..65535`, `LoopbackStorageSpec`). -/
theorem closed_ge_576_borrowed_sequence_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_ge_576_poll_sequence_exact_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew seq

/-- Borrowed `&mut [T]` multi-poll sequence (`576..65535`, `FixedLoopbackStorageSpec`). -/
theorem closed_ge_576_borrowed_sequence_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_ge_576_poll_sequence_exact_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew seq

/-- Borrowed `&mut [T]` interleaved `configure` + `poll` (`576..65535`, `LoopbackStorageSpec`). -/
theorem closed_ge_576_borrowed_interleaved_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R MB D}
    {answer : iface.PollResult}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : EmptySixFitPublicSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_ge_576_interleaved_then_poll_exact_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew prefixSeq returned

/-! ### Owned `Vec<T>` buffers (`576..65535`, zero protocol or storage premises) -/

/-- Owned `Vec<T>` multi-poll sequence (`576..65535`, arbitrary native-TX driver). -/
theorem closed_ge_576_vec_sequence_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_ge_576_poll_sequence_native_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew seq

/-- Owned `Vec<T>` single-call poll (`576..65535`, arbitrary native-TX driver). -/
theorem closed_ge_576_vec_first_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s timestamp dev' ss = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  closed_ge_576_poll_first_native_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew returned

/-- Owned `Vec<T>` interleaved `configure` + `poll` (`576..65535`, arbitrary native-TX driver). -/
theorem closed_ge_576_vec_interleaved_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R MB D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : EmptySixFitPublicSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  closed_ge_576_interleaved_then_poll_native_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew prefixSeq returned

/-- Owned `Vec<T>` multi-poll sequence (`576..65535`, `LoopbackStorageSpec`). -/
theorem closed_ge_576_vec_sequence_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_ge_576_poll_sequence_exact_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew seq

/-- Owned `Vec<T>` multi-poll sequence (`576..65535`, `FixedLoopbackStorageSpec`). -/
theorem closed_ge_576_vec_sequence_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (h576 : 576 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_ge_576_poll_sequence_exact_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew h576 startTcp installed onDevice startUdp sockNew seq

/-! ## Section 2: Full `68..65535` snap-in standard-storage headlines -/

/-- Borrowed `&mut [T]` full-range (`68..65535`) snap-in multi-poll sequence
(arbitrary native-TX driver, parameterized ONLY by `IpNativeLowMtuPacketObligation`). -/
theorem closed_full_range_borrowed_sequence_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_native_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew lowOb seq

/-- Borrowed `&mut [T]` full-range (`68..65535`) snap-in multi-poll sequence
(`LoopbackStorageSpec`). -/
theorem closed_full_range_borrowed_sequence_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_exact_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew lowOb seq

/-- Borrowed `&mut [T]` full-range (`68..65535`) snap-in multi-poll sequence
(`FixedLoopbackStorageSpec`). -/
theorem closed_full_range_borrowed_sequence_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_exact_tx borrowTcpStorageLaws (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot) (borrowUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew lowOb seq

/-- Owned `Vec<T>` full-range (`68..65535`) snap-in multi-poll sequence
(arbitrary native-TX driver). -/
theorem closed_full_range_vec_sequence_native_tx (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_native_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew lowOb seq

/-- Owned `Vec<T>` full-range (`68..65535`) snap-in multi-poll sequence
(`LoopbackStorageSpec`). -/
theorem closed_full_range_vec_sequence_loopback (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_exact_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew lowOb seq

/-- Owned `Vec<T>` full-range (`68..65535`) snap-in multi-poll sequence
(`FixedLoopbackStorageSpec`). -/
theorem closed_full_range_vec_sequence_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R MB D}
    {calls : List (time.Instant × iface.PollResult)}
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  closed_full_range_poll_sequence_exact_tx vecTcpStorageLaws (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot) (vecUdpSocketsMemory_addressesLawful boot)
    (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew lowOb seq

end ClosedStandardStorage

#print axioms closed_ge_576_borrowed_sequence_native_tx
#print axioms closed_ge_576_borrowed_first_native_tx
#print axioms closed_ge_576_borrowed_interleaved_native_tx
#print axioms closed_ge_576_borrowed_sequence_loopback
#print axioms closed_ge_576_borrowed_sequence_fixed_loopback
#print axioms closed_ge_576_borrowed_interleaved_loopback
#print axioms closed_ge_576_vec_sequence_native_tx
#print axioms closed_ge_576_vec_first_native_tx
#print axioms closed_ge_576_vec_interleaved_native_tx
#print axioms closed_ge_576_vec_sequence_loopback
#print axioms closed_ge_576_vec_sequence_fixed_loopback
#print axioms closed_full_range_borrowed_sequence_native_tx
#print axioms closed_full_range_borrowed_sequence_loopback
#print axioms closed_full_range_borrowed_sequence_fixed_loopback
#print axioms closed_full_range_vec_sequence_native_tx
#print axioms closed_full_range_vec_sequence_loopback
#print axioms closed_full_range_vec_sequence_fixed_loopback

end StackGlue.Poll
