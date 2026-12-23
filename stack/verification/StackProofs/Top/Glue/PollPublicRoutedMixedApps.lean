import StackProofs.Top.Glue.PollPublicRoutedMixedFullRange
import StackProofs.Top.Glue.PollPublicMixedLifecycle

/-! # Concrete storage/driver matrices and `1500`-byte owned constructors for routed mixed TCP + UDP lifecycles

Specializes `public_full_range_routed_mixed_v4_wrap_then_poll_{native_tx,exact_tx}`
(consuming `ipNativeHighMtuLiveRouteObligations_of_v4_operative_wrap` via
`IpNativeV4WrapRouteResidue` alongside step-local `MixedPollSyncAdmission`) to:
1. the full `18`-combination concrete matrix across all 3 link media
   (`LinkConfigRel` `1280..1500`, `DisabledV6EthConfigRel` `68..1279`,
   `BareIpConfigRel` `68..1500`), both standard storage families (`&mut [T]`
   borrowed slices and owned `Vec<T>` buffers), and all 3 driver contracts
   (`native_tx`, `LoopbackStorageSpec`, `FixedLoopbackStorageSpec`), and
2. actual `1500`-byte standard owned construction
   (`standard_owned_interface_and_sockets`) for Ethernet (`1514`-byte frame)
   and Bare IP (`1500`-byte frame). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section RoutedMixedConcreteApps

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "initialSix" => publicInitialSix

/-! ### Borrowed `&mut [T]` storage specializations -/

theorem full_range_routed_mixed_borrowed_native_tx
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R0 MB0 D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
      (PublicRoutedMixedSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid (.poll timestamp answer) out) :=
  public_full_range_routed_mixed_v4_wrap_then_poll_native_tx borrowTcpStorageLaws
    borrowTcpEntriesLawful borrowBufferAsRefInjective (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) ifaceNew startTcp installed onDevice startUdp sockNew residue
    prefixSeq finalSyncAdm returned

theorem full_range_routed_mixed_borrowed_exact_tx
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R0 MB0 D}
    {answer : iface.PollResult}
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
      (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid (.poll timestamp answer) out) :=
  public_full_range_routed_mixed_v4_wrap_then_poll_exact_tx borrowTcpStorageLaws
    borrowTcpEntriesLawful borrowBufferAsRefInjective (borrowUdpStorageLaws boot)
    (borrowUdpEntriesLawful boot)
    (borrowUdpSocketsMemory_addressesLawful boot) exactTx ifaceNew startTcp installed onDevice startUdp sockNew
    residue prefixSeq finalSyncAdm returned

/-- Full-range (`68..1500` at standard arenas) borrowed `&mut [T]` routed mixed
TCP + UDP lifecycle matrix across all 3 media (`LinkConfigRel` `1280..1500`,
`DisabledV6EthConfigRel` `68..1279`, `BareIpConfigRel` `68..1500`) and all 3
driver contracts (`native_tx`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec`). -/
theorem concrete_full_range_routed_mixed_borrowed_matrix
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R0 MB0 D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
        (PublicRoutedMixedSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            ⟨s, dev', ss⟩ out ∧
          PublicRouteStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid (.poll timestamp answer) out) ∧
      (LoopbackStorageSpec driver →
        AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid (.poll timestamp answer) out)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid (.poll timestamp answer) out))) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
        (PublicRoutedMixedSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            ⟨s, dev', ss⟩ out ∧
          PublicRouteStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid (.poll timestamp answer) out) ∧
      (LoopbackStorageSpec driver →
        AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid (.poll timestamp answer) out)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid (.poll timestamp answer) out))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
        (PublicRoutedMixedSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            ⟨s, dev', ss⟩ out ∧
          PublicRouteStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid (.poll timestamp answer) out) ∧
      (LoopbackStorageSpec driver →
        AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid (.poll timestamp answer) out)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedRouteLifecycleOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (fun sk => UdpSocketTableInv (borrowUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid (.poll timestamp answer) out))) := by
  have hNat := full_range_routed_mixed_borrowed_native_tx boot ifaceNew startTcp installed
    onDevice startUdp sockNew residue prefixSeq finalSyncAdm returned
  refine ⟨fun hEth h1280 => ⟨hNat.of_eth_v6 hEth h1280,
      fun lb => (full_range_routed_mixed_borrowed_exact_tx boot
        (exactTxGrant_of_loopback lb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_v6 hEth h1280,
      fun {_} flb => (full_range_routed_mixed_borrowed_exact_tx boot
        (exactTxGrant_of_fixedLoopback flb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_v6 hEth h1280⟩,
    fun hEth hLt => ⟨hNat.of_eth_disabled_v6 hEth hLt,
      fun lb => (full_range_routed_mixed_borrowed_exact_tx boot
        (exactTxGrant_of_loopback lb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_disabled_v6 hEth hLt,
      fun {_} flb => (full_range_routed_mixed_borrowed_exact_tx boot
        (exactTxGrant_of_fixedLoopback flb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_disabled_v6 hEth hLt⟩,
    fun hIp => ⟨hNat.of_bare_ip hIp,
      fun lb => (full_range_routed_mixed_borrowed_exact_tx boot
        (exactTxGrant_of_loopback lb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_bare_ip hIp,
      fun {_} flb => (full_range_routed_mixed_borrowed_exact_tx boot
        (exactTxGrant_of_fixedLoopback flb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_bare_ip hIp⟩⟩

/-! ### Owned `Vec<T>` storage specializations and `1500`-byte owned constructors -/

theorem full_range_routed_mixed_vec_native_tx
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R0 MB0 D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
      (PublicRoutedMixedSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid (.poll timestamp answer) out) :=
  public_full_range_routed_mixed_v4_wrap_then_poll_native_tx vecTcpStorageLaws
    vecTcpEntriesLawful vecBufferAsRefInjective (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) ifaceNew startTcp installed onDevice startUdp sockNew residue
    prefixSeq finalSyncAdm returned

theorem full_range_routed_mixed_vec_exact_tx
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R0 MB0 D}
    {answer : iface.PollResult}
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
      (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          ⟨s, dev', ss⟩ out ∧
        PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid (.poll timestamp answer) out) :=
  public_full_range_routed_mixed_v4_wrap_then_poll_exact_tx vecTcpStorageLaws
    vecTcpEntriesLawful vecBufferAsRefInjective (vecUdpStorageLaws boot)
    (vecUdpEntriesLawful boot)
    (vecUdpSocketsMemory_addressesLawful boot) exactTx ifaceNew startTcp installed onDevice startUdp sockNew
    residue prefixSeq finalSyncAdm returned

/-- Full-range (`68..1500` at standard arenas) owned `Vec<T>` routed mixed
TCP + UDP lifecycle matrix across all 3 media and all 3 driver contracts. -/
theorem concrete_full_range_routed_mixed_vec_matrix
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R0 MB0 D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (residue : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor)
    (prefixSeq : PublicRoutedMixedSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (finalSyncAdm : MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid timestamp)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
        (PublicRoutedMixedSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            ⟨s, dev', ss⟩ out ∧
          PublicRouteStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid (.poll timestamp answer) out) ∧
      (LoopbackStorageSpec driver →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid (.poll timestamp answer) out)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid (.poll timestamp answer) out))) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
        (PublicRoutedMixedSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            ⟨s, dev', ss⟩ out ∧
          PublicRouteStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid (.poll timestamp answer) out) ∧
      (LoopbackStorageSpec driver →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid (.poll timestamp answer) out)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid (.poll timestamp answer) out))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
        (PublicRoutedMixedSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            ⟨s, dev', ss⟩ out ∧
          PublicRouteStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid (.poll timestamp answer) out) ∧
      (LoopbackStorageSpec driver →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid (.poll timestamp answer) out)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory boot) sk.udp)
          (PublicRoutedMixedSequenceObservationsExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev', ss⟩ out ∧
            PublicRouteStepObservationExactTx driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid (.poll timestamp answer) out))) := by
  have hNat := full_range_routed_mixed_vec_native_tx boot ifaceNew startTcp installed
    onDevice startUdp sockNew residue prefixSeq finalSyncAdm returned
  refine ⟨fun hEth h1280 => ⟨hNat.of_eth_v6 hEth h1280,
      fun lb => (full_range_routed_mixed_vec_exact_tx boot
        (exactTxGrant_of_loopback lb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_v6 hEth h1280,
      fun {_} flb => (full_range_routed_mixed_vec_exact_tx boot
        (exactTxGrant_of_fixedLoopback flb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_v6 hEth h1280⟩,
    fun hEth hLt => ⟨hNat.of_eth_disabled_v6 hEth hLt,
      fun lb => (full_range_routed_mixed_vec_exact_tx boot
        (exactTxGrant_of_loopback lb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_disabled_v6 hEth hLt,
      fun {_} flb => (full_range_routed_mixed_vec_exact_tx boot
        (exactTxGrant_of_fixedLoopback flb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_eth_disabled_v6 hEth hLt⟩,
    fun hIp => ⟨hNat.of_bare_ip hIp,
      fun lb => (full_range_routed_mixed_vec_exact_tx boot
        (exactTxGrant_of_loopback lb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_bare_ip hIp,
      fun {_} flb => (full_range_routed_mixed_vec_exact_tx boot
        (exactTxGrant_of_fixedLoopback flb) ifaceNew startTcp installed onDevice
        startUdp sockNew residue prefixSeq finalSyncAdm returned).of_bare_ip hIp⟩⟩

/-- Actual `1500`-byte Ethernet (`1514`-byte frame) standard owned constructor
wired to the routed mixed TCP + UDP lifecycle headline. -/
theorem standard_owned_constructed_routed_mixed_eth_v6
    (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ethernet ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {mid out : AppVecState R0 MB0 D} {timestamp : time.Instant} {answer : iface.PollResult},
        (∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
          IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
          IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor) →
        PublicRoutedMixedSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          s.cx.device_ip_mtu ⟨s, dev, ss⟩ mid →
        MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid timestamp →
        iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple) →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (LinkConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory .Off) sk.udp)
          (PublicRoutedMixedSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev, ss⟩ out ∧
            PublicRouteStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              mid (.poll timestamp answer) out) := by
  have subtract : core.num.Usize.saturating_sub 1514#usize fictionet_layer_link.HEADER = 1500#usize := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val]
    unfold fictionet_layer_link.HEADER
    rfl
  have linkCfg : iface.link_of ⟨.Ethernet, 1514#usize, loopback⟩ (some mac) =
      ok (.Ethernet, mac, 1500#usize) := by
    simp [iface.link_of, lift, Std.bind_ok, subtract]
  obtain ⟨s, ss, made, mtu, ownedStart⟩ :=
    standard_owned_interface_and_sockets driver dev (some mac) sources ports now id tcpKey udpKey
      capabilities linkCfg valid
  have hMed : s.stack.link.medium = .Ethernet := iface_new_medium_eq capabilities linkCfg made
  have h1280 : 1280 ≤ s.cx.device_ip_mtu.val := by rw [mtu]; decide
  refine ⟨s, ss, made, hMed, mtu, ownedStart, fun residue prefixSeq finalSyncAdm returned => ?_⟩
  obtain ⟨_, _, _, _, startTcp, installed, onDevice, startUdp, sockNew, _⟩ := ownedStart
  exact (full_range_routed_mixed_vec_native_tx .Off made startTcp installed onDevice startUdp
    sockNew residue prefixSeq finalSyncAdm returned).of_eth_v6 hMed h1280

/-- Actual `1500`-byte Bare IP standard owned constructor wired to the routed
mixed TCP + UDP lifecycle headline. -/
theorem standard_owned_constructed_routed_mixed_bare_ip
    (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver none sources ports dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ip ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {mid out : AppVecState R0 MB0 D} {timestamp : time.Instant} {answer : iface.PollResult},
        (∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
          IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
          IpNativeV4WrapRouteResidue R0 MB0 cfg [] [] [] initialSix ctor) →
        PublicRoutedMixedSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          s.cx.device_ip_mtu ⟨s, dev, ss⟩ mid →
        MixedPollSyncAdmission driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid timestamp →
        iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple) →
        AdmittedRouteLifecycleOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (BareIpConfigRel cfg))
          (fun sk => UdpSocketTableInv (vecUdpSocketsMemory .Off) sk.udp)
          (PublicRoutedMixedSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev, ss⟩ out ∧
            PublicRouteStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              mid (.poll timestamp answer) out) := by
  obtain ⟨s, ss, made, mtu, ownedStart⟩ :=
    standard_owned_interface_and_sockets driver dev none sources ports now id tcpKey udpKey
      capabilities rfl rfl
  have hMed : s.stack.link.medium = .Ip := iface_new_medium_eq capabilities rfl made
  refine ⟨s, ss, made, hMed, mtu, ownedStart, fun residue prefixSeq finalSyncAdm returned => ?_⟩
  obtain ⟨_, _, _, _, startTcp, installed, onDevice, startUdp, sockNew, _⟩ := ownedStart
  exact (full_range_routed_mixed_vec_native_tx .Off made startTcp installed onDevice startUdp
    sockNew residue prefixSeq finalSyncAdm returned).of_bare_ip hMed

end RoutedMixedConcreteApps

#print axioms full_range_routed_mixed_borrowed_native_tx
#print axioms full_range_routed_mixed_borrowed_exact_tx
#print axioms concrete_full_range_routed_mixed_borrowed_matrix
#print axioms full_range_routed_mixed_vec_native_tx
#print axioms full_range_routed_mixed_vec_exact_tx
#print axioms concrete_full_range_routed_mixed_vec_matrix
#print axioms standard_owned_constructed_routed_mixed_eth_v6
#print axioms standard_owned_constructed_routed_mixed_bare_ip

end StackGlue.Poll
