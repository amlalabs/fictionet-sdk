import StackProofs.Top.Glue.PollPublicFullRangeEmptyRoutes
import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Top.Glue.PollDeviceGrantHistory

/-! # Full-range (`68..65535`) standard-storage public poll headlines

Specializes all six full-range (`68..65535`) zero-packet-arrival empty-route
public poll headlines from `PollPublicFullRangeEmptyRoutes` to both standard
storage backends (`&mut [T]` borrowed slices and `Vec<T>` owned buffers) across
all three driver contracts:
1. arbitrary native-TX drivers,
2. `LoopbackStorageSpec`, and
3. `FixedLoopbackStorageSpec`,

covering multi-poll `PollSequence`, first-call `InterfaceOf.poll`, and
interleaved `EmptySixFitPublicSequence` (`InterfaceOf.new` → `configure` + `poll`)
with ZERO storage-law, packet-arrival, clock, empty-route, `SixFitBounds`, or
UDP sync exclusion premises. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section FullRangeStandardStorage

variable {R MB : Usize} {D : Type} {driver : device.Device D}

/-! ### Borrowed `&mut [T]` slices (full `68..65535` native MTU range) -/

/-- Borrowed `&mut [T]` full-range multi-poll sequence (arbitrary native-TX driver). -/
theorem public_full_range_borrowed_sequence_native_tx (boot : fictionet_layer_udp.Bootstrap)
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
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  public_full_range_empty_routes_poll_sequence_native_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew seq

/-- Borrowed `&mut [T]` full-range first poll (arbitrary native-TX driver). -/
theorem public_full_range_borrowed_first_native_tx (boot : fictionet_layer_udp.Bootstrap)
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
  public_full_range_empty_routes_poll_first_native_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew returned

/-- Borrowed `&mut [T]` full-range interleaved `configure` + `poll` (arbitrary native-TX driver). -/
theorem public_full_range_borrowed_interleaved_native_tx (boot : fictionet_layer_udp.Bootstrap)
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
  public_full_range_empty_routes_interleaved_then_poll_native_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq returned

/-- Borrowed `&mut [T]` full-range multi-poll sequence (`LoopbackStorageSpec`). -/
theorem public_full_range_borrowed_sequence_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  public_full_range_empty_routes_poll_sequence_exact_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew seq

/-- Borrowed `&mut [T]` full-range first poll (`LoopbackStorageSpec`). -/
theorem public_full_range_borrowed_first_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  public_full_range_empty_routes_poll_first_exact_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew returned

/-- Borrowed `&mut [T]` full-range interleaved `configure` + `poll` (`LoopbackStorageSpec`). -/
theorem public_full_range_borrowed_interleaved_loopback (boot : fictionet_layer_udp.Bootstrap)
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
  public_full_range_empty_routes_interleaved_then_poll_exact_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq returned

/-- Borrowed `&mut [T]` full-range multi-poll sequence (`FixedLoopbackStorageSpec`). -/
theorem public_full_range_borrowed_sequence_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  public_full_range_empty_routes_poll_sequence_exact_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew seq

/-- Borrowed `&mut [T]` full-range first poll (`FixedLoopbackStorageSpec`). -/
theorem public_full_range_borrowed_first_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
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
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
      (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  public_full_range_empty_routes_poll_first_exact_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew returned

/-- Borrowed `&mut [T]` full-range interleaved `configure` + `poll` (`FixedLoopbackStorageSpec`). -/
theorem public_full_range_borrowed_interleaved_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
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
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
  public_full_range_empty_routes_interleaved_then_poll_exact_tx borrowTcpStorageLaws
    (borrowUdpStorageLaws boot) (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq returned

/-! ### Owned `Vec<T>` buffers (full `68..65535` native MTU range) -/

/-- Owned `Vec<T>` full-range multi-poll sequence (arbitrary native-TX driver). -/
theorem public_full_range_vec_sequence_native_tx (boot : fictionet_layer_udp.Bootstrap)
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
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  public_full_range_empty_routes_poll_sequence_native_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew seq

/-- Owned `Vec<T>` full-range first poll (arbitrary native-TX driver). -/
theorem public_full_range_vec_first_native_tx (boot : fictionet_layer_udp.Bootstrap)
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
  public_full_range_empty_routes_poll_first_native_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew returned

/-- Owned `Vec<T>` full-range interleaved `configure` + `poll` (arbitrary native-TX driver). -/
theorem public_full_range_vec_interleaved_native_tx (boot : fictionet_layer_udp.Bootstrap)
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
  public_full_range_empty_routes_interleaved_then_poll_native_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq returned

/-- Owned `Vec<T>` full-range multi-poll sequence (`LoopbackStorageSpec`). -/
theorem public_full_range_vec_sequence_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  public_full_range_empty_routes_poll_sequence_exact_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew seq

/-- Owned `Vec<T>` full-range first poll (`LoopbackStorageSpec`). -/
theorem public_full_range_vec_first_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  public_full_range_empty_routes_poll_first_exact_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew returned

/-- Owned `Vec<T>` full-range interleaved `configure` + `poll` (`LoopbackStorageSpec`). -/
theorem public_full_range_vec_interleaved_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (loopback : LoopbackStorageSpec driver)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  public_full_range_empty_routes_interleaved_then_poll_exact_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_loopback loopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq returned

/-- Owned `Vec<T>` full-range multi-poll sequence (`FixedLoopbackStorageSpec`). -/
theorem public_full_range_vec_sequence_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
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
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ calls out ∧
        PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ calls out) :=
  public_full_range_empty_routes_poll_sequence_exact_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew seq

/-- Owned `Vec<T>` full-range first poll (`FixedLoopbackStorageSpec`). -/
theorem public_full_range_vec_first_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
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
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        ⟨s, dev', ss⟩ out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out timestamp) :=
  public_full_range_empty_routes_poll_first_exact_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew returned

/-- Owned `Vec<T>` full-range interleaved `configure` + `poll` (`FixedLoopbackStorageSpec`). -/
theorem public_full_range_vec_interleaved_fixed_loopback (boot : fictionet_layer_udp.Bootstrap)
    {slotMtu : Usize}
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
    (fixedLoopback : FixedLoopbackStorageSpec driver slotMtu)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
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
      (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        mid out timestamp answer ∧
        PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp) :=
  public_full_range_empty_routes_interleaved_then_poll_exact_tx vecTcpStorageLaws
    (vecUdpStorageLaws boot) (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) (exactTxGrant_of_fixedLoopback fixedLoopback)
    ifaceNew startTcp installed onDevice startUdp sockNew prefixSeq returned

end FullRangeStandardStorage

#print axioms public_full_range_borrowed_sequence_native_tx
#print axioms public_full_range_borrowed_first_native_tx
#print axioms public_full_range_borrowed_interleaved_native_tx
#print axioms public_full_range_borrowed_sequence_loopback
#print axioms public_full_range_borrowed_first_loopback
#print axioms public_full_range_borrowed_interleaved_loopback
#print axioms public_full_range_borrowed_sequence_fixed_loopback
#print axioms public_full_range_borrowed_first_fixed_loopback
#print axioms public_full_range_borrowed_interleaved_fixed_loopback
#print axioms public_full_range_vec_sequence_native_tx
#print axioms public_full_range_vec_first_native_tx
#print axioms public_full_range_vec_interleaved_native_tx
#print axioms public_full_range_vec_sequence_loopback
#print axioms public_full_range_vec_first_loopback
#print axioms public_full_range_vec_interleaved_loopback
#print axioms public_full_range_vec_sequence_fixed_loopback
#print axioms public_full_range_vec_first_fixed_loopback
#print axioms public_full_range_vec_interleaved_fixed_loopback

end StackGlue.Poll
