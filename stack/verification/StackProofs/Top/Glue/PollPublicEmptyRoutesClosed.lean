import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedMedia
import StackProofs.Top.Glue.PollStandardArenas

/-! # Concrete standard-arena (`7172#usize`, `6000#usize`) closed public poll application matrix

Top-level umbrella module exporting the closed `576..65535` (zero protocol
premise) and `68..65535` snap-in public poll headlines across all three media,
both standard storage backends, and all three driver contracts, together with
explicit compile-time concrete instantiations at the standard 1500-byte arenas
(`R = 7172#usize = reassembly_arena(1500)`, `MB = 6000#usize = message_arena(1500)`,
for which `arena_mtu 7172#usize 6000#usize = ok 1500#usize`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-! ## Concrete standard-arena (`7172#usize`, `6000#usize`) compile-time application matrix

Verifies zero universe, typeclass, or coercion snags across all 18
`(3 media × 2 storage × 3 drivers)` combinations for zero-protocol-premise
`576..65535` (with IPv6-capable Ethernet taking ZERO extra `576 ≤ mtu` premise),
interleaved `configure` + `poll`, and `68..65535` snap-in at the standard
1500-byte arenas (`R0 = 7172#usize`, `MB0 = 6000#usize`). -/

section ConcreteClosedApplications

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "initialSix" => publicInitialSix

/-- The concrete application matrix uses the standard 1500-byte IP arenas
(`R0 = 7172#usize`, `MB0 = 6000#usize`), which prove `arena_mtu = 1500#usize`
and construct the actual native IP layer at 1500 bytes (non-vacuous). -/
theorem closed_applications_standard_arenas :
    arena_mtu R0 MB0 = ok 1500#usize ∧
    ∀ ipv4Key, ∃ ip, ip_layer R0 MB0 1500#usize ipv4Key = ok (some ip) :=
  compile_time_applications_standard_arenas

/-- Concrete standard-arena (`7172#usize`, `6000#usize`) borrowed `&mut [T]`
constructor bundle (`Bootstrap.Off`). -/
private abbrev ClosedBorrowPremises (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize)) (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf R0 MB0) (id : U32) (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : AppBorrowTcpArenas) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (tcp₀ tcp₁ tcpHost : AppBorrowTcpHost)
    (tcpEntries : Slice sockets.TcpEntry) (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig) (udpArenas : AppBorrowUdpArenas)
    (udpState : AppBorrowUdpState) (udpEntries : Slice sockets.UdpEntry)
    (caps : sockets.Capacities) (ss : AppBorrowSockets) : Prop :=
  iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev') ∧
  fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) ∧
  TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey ∧
  fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost ∧
  fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) udpCfg udpHost udpArenas = ok (some udpState) ∧
  sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) id
    (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)

/-- Concrete standard-arena (`7172#usize`, `6000#usize`) owned `Vec<T>`
constructor bundle (`Bootstrap.Off`). -/
private abbrev ClosedVecPremises (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize)) (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf R0 MB0) (id : U32) (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : AppVecTcpArenas) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (tcp₀ tcp₁ tcpHost : AppVecTcpHost)
    (tcpEntries : alloc.vec.Vec sockets.TcpEntry) (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig) (udpArenas : AppVecUdpArenas)
    (udpState : AppVecUdpState) (udpEntries : alloc.vec.Vec sockets.UdpEntry)
    (caps : sockets.Capacities) (ss : AppVecSockets) : Prop :=
  iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev') ∧
  fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) ∧
  TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey ∧
  fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost ∧
  fictionet_layer_udp.Udp.new (vecUdpMemory .Off) udpCfg udpHost udpArenas = ok (some udpState) ∧
  sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off) id
    (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)

/-- Concrete standard-arena (`7172#usize`, `6000#usize`) borrowed `&mut [T]` zero-premise matrix across all 3
media and all 3 driver contracts (`native_tx`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec`). -/
theorem concrete_std_closed_ge_576_borrowed_matrix
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R0 MB0 D}
    {calls : List (time.Instant × iface.PollResult)}
    (p : ClosedBorrowPremises driver address linkSources ports ipv4Ids dev dev' now s id
      tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps ss)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls out) :
    -- 1. IPv6-capable Ethernet (1280..65535, ZERO extra 576 ≤ mtu premise!)
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) ∧
    -- 2. IPv6-disabled Ethernet (576..1279)
    (s.stack.link.medium = .Ethernet → 576 ≤ s.cx.device_ip_mtu.val → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) ∧
    -- 3. Bare IP (576..65535)
    (s.stack.link.medium = .Ip → 576 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) := by
  rcases p with ⟨hI, hT, hK, hD, hU, hS⟩
  refine ⟨fun hEth h1280 => ?_, fun hEth h576 hLt => ?_, fun hIp h576 => ?_⟩
  · exact ⟨
      (closed_ge_576_borrowed_sequence_native_tx .Off hI (by omega) hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun lb => (closed_ge_576_borrowed_sequence_loopback .Off lb hI (by omega) hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun _ flb => (closed_ge_576_borrowed_sequence_fixed_loopback .Off flb hI (by omega) hT hK hD hU hS seq).of_eth_v6 hEth h1280⟩
  · exact ⟨
      (closed_ge_576_borrowed_sequence_native_tx .Off hI h576 hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun lb => (closed_ge_576_borrowed_sequence_loopback .Off lb hI h576 hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun _ flb => (closed_ge_576_borrowed_sequence_fixed_loopback .Off flb hI h576 hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt⟩
  · exact ⟨
      (closed_ge_576_borrowed_sequence_native_tx .Off hI h576 hT hK hD hU hS seq).of_bare_ip hIp,
      fun lb => (closed_ge_576_borrowed_sequence_loopback .Off lb hI h576 hT hK hD hU hS seq).of_bare_ip hIp,
      fun _ flb => (closed_ge_576_borrowed_sequence_fixed_loopback .Off flb hI h576 hT hK hD hU hS seq).of_bare_ip hIp⟩

/-- Concrete standard-arena (`7172#usize`, `6000#usize`) owned `Vec<T>` zero-premise matrix across all 3 media
and all 3 driver contracts (`native_tx`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec`). -/
theorem concrete_std_closed_ge_576_vec_matrix
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {out : AppVecState R0 MB0 D}
    {calls : List (time.Instant × iface.PollResult)}
    (p : ClosedVecPremises driver address linkSources ports ipv4Ids dev dev' now s id
      tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps ss)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls out) :
    -- 1. IPv6-capable Ethernet (1280..65535, ZERO extra 576 ≤ mtu premise!)
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) ∧
    -- 2. IPv6-disabled Ethernet (576..1279)
    (s.stack.link.medium = .Ethernet → 576 ≤ s.cx.device_ip_mtu.val → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) ∧
    -- 3. Bare IP (576..65535)
    (s.stack.link.medium = .Ip → 576 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) := by
  rcases p with ⟨hI, hT, hK, hD, hU, hS⟩
  refine ⟨fun hEth h1280 => ?_, fun hEth h576 hLt => ?_, fun hIp h576 => ?_⟩
  · exact ⟨
      (closed_ge_576_vec_sequence_native_tx .Off hI (by omega) hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun lb => (closed_ge_576_vec_sequence_loopback .Off lb hI (by omega) hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun _ flb => (closed_ge_576_vec_sequence_fixed_loopback .Off flb hI (by omega) hT hK hD hU hS seq).of_eth_v6 hEth h1280⟩
  · exact ⟨
      (closed_ge_576_vec_sequence_native_tx .Off hI h576 hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun lb => (closed_ge_576_vec_sequence_loopback .Off lb hI h576 hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun _ flb => (closed_ge_576_vec_sequence_fixed_loopback .Off flb hI h576 hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt⟩
  · exact ⟨
      (closed_ge_576_vec_sequence_native_tx .Off hI h576 hT hK hD hU hS seq).of_bare_ip hIp,
      fun lb => (closed_ge_576_vec_sequence_loopback .Off lb hI h576 hT hK hD hU hS seq).of_bare_ip hIp,
      fun _ flb => (closed_ge_576_vec_sequence_fixed_loopback .Off flb hI h576 hT hK hD hU hS seq).of_bare_ip hIp⟩

/-- Concrete standard-arena (`7172#usize`, `6000#usize`) full-range (`68..65535`) snap-in checks across
`DisabledV6EthConfigRel` (`68..1279`) and `BareIpConfigRel` (`68..65535`) for
borrowed `&mut [T]` storage and all 3 driver contracts, parameterized ONLY by
`IpNativeLowMtuPacketObligation`. -/
theorem concrete_std_closed_full_range_borrowed_matrix
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {out : AppBorrowState R0 MB0 D}
    {calls : List (time.Instant × iface.PollResult)}
    (p : ClosedBorrowPremises driver address linkSources ports ipv4Ids dev dev' now s id
      tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps ss)
    (lowOb : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEmptyRoutesSixFitRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      cfg.mtu.val < 576 → IpNativeLowMtuPacketObligation R0 MB0 cfg [] [] [] initialSix ctor)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls out) :
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          ⟨s, dev', ss⟩ calls out ∧
          GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out)) ∧
      (∀ slotMtu, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
            ⟨s, dev', ss⟩ calls out ∧
            PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
              ⟨s, dev', ss⟩ calls out))) := by
  rcases p with ⟨hI, hT, hK, hD, hU, hS⟩
  refine ⟨fun hEth hLt => ?_, fun hIp => ?_⟩
  · exact ⟨
      (closed_full_range_borrowed_sequence_native_tx .Off hI hT hK hD hU hS lowOb seq).of_eth_disabled_v6 hEth hLt,
      fun lb => (closed_full_range_borrowed_sequence_loopback .Off lb hI hT hK hD hU hS lowOb seq).of_eth_disabled_v6 hEth hLt,
      fun _ flb => (closed_full_range_borrowed_sequence_fixed_loopback .Off flb hI hT hK hD hU hS lowOb seq).of_eth_disabled_v6 hEth hLt⟩
  · exact ⟨
      (closed_full_range_borrowed_sequence_native_tx .Off hI hT hK hD hU hS lowOb seq).of_bare_ip hIp,
      fun lb => (closed_full_range_borrowed_sequence_loopback .Off lb hI hT hK hD hU hS lowOb seq).of_bare_ip hIp,
      fun _ flb => (closed_full_range_borrowed_sequence_fixed_loopback .Off flb hI hT hK hD hU hS lowOb seq).of_bare_ip hIp⟩

/-- Concrete standard-arena (`7172#usize`, `6000#usize`) interleaved `configure` + `poll` compile-time check
for IPv6-capable Ethernet on borrowed `&mut [T]` storage (ZERO extra `576 ≤ mtu`
premise, ZERO protocol premises). -/
theorem concrete_std_closed_eth_v6_interleaved_borrowed
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppBorrowUdpArenas}
    {udpState : AppBorrowUdpState} {udpEntries : Slice sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppBorrowSockets} {mid out : AppBorrowState R0 MB0 D}
    {answer : iface.PollResult}
    (p : ClosedBorrowPremises driver address linkSources ports ipv4Ids dev dev' now s id
      tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps ss)
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (prefixSeq : EmptySixFitPublicSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
      (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        mid out timestamp answer ∧
        GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          mid out timestamp) := by
  rcases p with ⟨hI, hT, hK, hD, hU, hS⟩
  exact (closed_ge_576_borrowed_interleaved_native_tx .Off hI (by omega) hT hK hD hU hS
    prefixSeq returned).of_eth_v6 hEth h1280

end ConcreteClosedApplications

#print axioms closed_applications_standard_arenas
#print axioms concrete_std_closed_ge_576_borrowed_matrix
#print axioms concrete_std_closed_ge_576_vec_matrix
#print axioms concrete_std_closed_full_range_borrowed_matrix
#print axioms concrete_std_closed_eth_v6_interleaved_borrowed

end StackGlue.Poll
