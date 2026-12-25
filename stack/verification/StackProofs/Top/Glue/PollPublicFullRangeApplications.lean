import StackProofs.Top.Glue.PollPublicFullRangeApplicationsStorage
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollConfiguredPublicApplications

/-! # Full-range (`68..65535`) per-medium public poll headlines and non-vacuous application matrix

Specializes the unconditional full-range (`68..65535`) zero-packet-arrival
public poll headlines (`PollPublicFullRangeEmptyRoutes`) to all three supported
media:
1. IPv6-capable Ethernet (`LinkConfigRel`, `1280..65535`),
2. IPv6-disabled Ethernet (`DisabledV6EthConfigRel`, `68..1279`), and
3. Bare IP (`BareIpConfigRel`, `68..65535`),

and connects `PollInterfaceConstructor` (`R = 7172#usize`,
`MB = 6000#usize`, proving actual `InterfaceOf.new` success for bare-IP `1500`
and Ethernet `1514`) directly into the concrete 18-combination
`(3 media × 2 storage × 3 drivers)` full-range application matrix across
multi-poll `PollSequence`, first-call `InterfaceOf.poll`, and interleaved
`EmptySixFitPublicSequence`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section FullRangePerMediumHeadlines

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- IPv6-capable Ethernet (`LinkConfigRel`, `1280..65535`) full-range multi-poll
sequence headline with zero caller packet-arrival, clock, empty-route,
`SixFitBounds`, or UDP sync exclusion premises. -/
theorem public_full_range_eth_v6_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp) (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (LinkConfigRel cfg))
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (public_full_range_empty_routes_poll_sequence_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew seq).of_eth_v6 hEth h1280

/-- IPv6-disabled Ethernet (`DisabledV6EthConfigRel`, `68..1279`) full-range
multi-poll sequence headline with zero caller packet-arrival, clock,
empty-route, `SixFitBounds`, or UDP sync exclusion premises. -/
theorem public_full_range_eth_disabled_v6_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp) (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (public_full_range_empty_routes_poll_sequence_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew seq).of_eth_disabled_v6 hEth hLt

/-- Bare IP (`BareIpConfigRel`, `68..65535`) full-range multi-poll sequence
headline with zero caller packet-arrival, clock, empty-route, `SixFitBounds`,
or UDP sync exclusion premises. -/
theorem public_full_range_bare_ip_sequence_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp) (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hIp : s.stack.link.medium = .Ip)
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (BareIpConfigRel cfg))
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (public_full_range_empty_routes_poll_sequence_native_tx tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew seq).of_bare_ip hIp

end FullRangePerMediumHeadlines

/-! ## Non-vacuous standard-arena constructor witnesses and 18-combination matrix -/

section StandardConstructorAndConcreteMatrix

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- Locally administered unicast Ethernet address (`02:00:00:00:00:01`). -/
def standardEthMac : Std.Array U8 6#usize :=
  Std.Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

theorem standardEthMac_valid :
    LinkEffect.isInvalidEthAddress .Ethernet standardEthMac = false := by
  unfold LinkEffect.isInvalidEthAddress standardEthMac
  decide

/-- Extract `s.stack.link.medium = medium` from `InterfaceOf.new` when the
driver capabilities and `iface.link_of` select `medium`. -/
theorem iface_new_medium_eq {R MB : Usize} {driver : device.Device D} {dev dev' : D}
    {address : Option (Std.Array U8 6#usize)} {sources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {caps : device.DeviceCapabilities}
    {medium : fictionet_layer_link.Medium} {mac : Std.Array U8 6#usize} {mtu0 : Usize}
    (capabilities : driver.capabilities dev = ok caps)
    (linkConfig : iface.link_of caps address = ok (medium, mac, mtu0))
    (made : iface.InterfaceOf.new R MB driver address sources ports ipv4Ids dev now = ok (some s, dev')) :
    s.stack.link.medium = medium := by
  have f := iface_new_initial_facts driver address sources ports ipv4Ids dev dev' now s made
  obtain ⟨caps', medium', linkAddr', _, _, link0, _, _, _,
    hCaps', ⟨mtu0', hLinkOf'⟩, _, hLinkNew, hLinkAdv, _⟩ := f.readback
  have hCapsEq : caps' = caps := Library.ok_inj (hCaps'.symm.trans capabilities)
  subst hCapsEq
  have hLinkEq := Library.ok_inj (hLinkOf'.symm.trans linkConfig)
  have hMedEq : medium' = medium := (Prod.mk.inj hLinkEq).1
  subst hMedEq
  have hRun := LinkEffect.link_new_to_run _ _ _ _ _ _ _ _ hLinkNew
  cases hRun with
  | created _ _ _ _ _ _ _ _ _ _ _ fields =>
    rw [hLinkAdv]
    exact fields.mediumEq

/-- Standard bare-IP constructor witness carrying `s.stack.link.medium = .Ip`
and `s.cx.device_ip_mtu = 1500#u32` at the standard `(7172#usize, 6000#usize)` arenas. -/
theorem standard_bare_ip_interface_medium
    (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 driver none sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ip ∧ s.cx.device_ip_mtu = 1500#u32 := by
  obtain ⟨s, made, mtu⟩ :=
    standard_bare_ip_interface_constructor driver dev loopback sources ports ipv4Ids now capabilities
  exact ⟨s, made, iface_new_medium_eq capabilities rfl made, mtu⟩

/-- Standard Ethernet constructor witness carrying `s.stack.link.medium = .Ethernet`
and `s.cx.device_ip_mtu = 1500#u32` at the standard `(7172#usize, 6000#usize)` arenas. -/
theorem standard_ethernet_interface_medium
    (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ethernet ∧ s.cx.device_ip_mtu = 1500#u32 := by
  obtain ⟨s, made, mtu⟩ :=
    standard_ethernet_interface_constructor driver dev loopback mac sources ports ipv4Ids now capabilities valid
  have subtract : core.num.Usize.saturating_sub 1514#usize fictionet_layer_link.HEADER = 1500#usize := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val]
    unfold fictionet_layer_link.HEADER
    rfl
  have linkCfg : iface.link_of ⟨.Ethernet, 1514#usize, loopback⟩ (some mac) =
      ok (.Ethernet, mac, 1500#usize) := by
    simp [iface.link_of, lift, Std.bind_ok, subtract]
  exact ⟨s, made, iface_new_medium_eq capabilities linkCfg made, mtu⟩

/-- Constructive Ethernet 1514-byte `InterfaceOf.new` witness at standard arenas
`(7172#usize, 6000#usize)` (companion to `standard_bare_ip_interface_witness`). -/
theorem standard_ethernet_interface_witness
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) :
    ∃ (driver : device.Device Unit) (s : iface.InterfaceOf R0 MB0),
      driver.capabilities () = ok ⟨.Ethernet, 1514#usize, false⟩ ∧
      iface.InterfaceOf.new R0 MB0 driver (some standardEthMac) sources ports ipv4Ids () now = ok (some s, ()) ∧
      s.stack.link.medium = .Ethernet ∧ s.cx.device_ip_mtu = 1500#u32 := by
  let driver : device.Device Unit :=
    { capabilities := fun _ => ok ⟨.Ethernet, 1514#usize, false⟩
      receive := fun _ _ => ok (none, ())
      release := fun _ => ok ()
      transmit := fun _ _ _ => ok (none, fun _ => ())
      send := fun _ => ok () }
  obtain ⟨s, made, med, mtu⟩ :=
    standard_ethernet_interface_medium driver () false standardEthMac sources ports ipv4Ids now rfl standardEthMac_valid
  exact ⟨driver, s, rfl, made, med, mtu⟩

/-- Standard-arena (`7172#usize`, `6000#usize`) borrowed `&mut [T]` constructor
bundle (`Bootstrap.Off`). -/
private abbrev FullRangeBorrowPremises (driver : device.Device D)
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

/-- Standard-arena (`7172#usize`, `6000#usize`) owned `Vec<T>` constructor
bundle (`Bootstrap.Off`). -/
private abbrev FullRangeVecPremises (driver : device.Device D)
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

/-- Full-range (`68..65535`) borrowed `&mut [T]` matrix at standard arenas
`(7172#usize, 6000#usize)` across all 3 media (`LinkConfigRel` `1280..65535`,
`DisabledV6EthConfigRel` `68..1279`, `BareIpConfigRel` `68..65535`) and all 3
driver contracts (`native_tx`, `LoopbackStorageSpec`, `FixedLoopbackStorageSpec`),
with ZERO caller packet-arrival, clock, empty-route, `SixFitBounds`, or UDP sync
premises. -/
theorem concrete_full_range_borrowed_matrix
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
    (p : FullRangeBorrowPremises driver address linkSources ports ipv4Ids dev dev' now s id
      tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps ss)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls out) :
    -- 1. IPv6-capable Ethernet (1280..65535)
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
    -- 2. IPv6-disabled Ethernet (68..1279)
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
    -- 3. Bare IP (68..65535)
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
  refine ⟨fun hEth h1280 => ?_, fun hEth hLt => ?_, fun hIp => ?_⟩
  · exact ⟨
      (public_full_range_borrowed_sequence_native_tx .Off hI hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun lb => (public_full_range_borrowed_sequence_loopback .Off lb hI hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun _ flb => (public_full_range_borrowed_sequence_fixed_loopback .Off flb hI hT hK hD hU hS seq).of_eth_v6 hEth h1280⟩
  · exact ⟨
      (public_full_range_borrowed_sequence_native_tx .Off hI hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun lb => (public_full_range_borrowed_sequence_loopback .Off lb hI hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun _ flb => (public_full_range_borrowed_sequence_fixed_loopback .Off flb hI hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt⟩
  · exact ⟨
      (public_full_range_borrowed_sequence_native_tx .Off hI hT hK hD hU hS seq).of_bare_ip hIp,
      fun lb => (public_full_range_borrowed_sequence_loopback .Off lb hI hT hK hD hU hS seq).of_bare_ip hIp,
      fun _ flb => (public_full_range_borrowed_sequence_fixed_loopback .Off flb hI hT hK hD hU hS seq).of_bare_ip hIp⟩

/-- Full-range (`68..65535`) owned `Vec<T>` matrix at standard arenas
`(7172#usize, 6000#usize)` across all 3 media (`LinkConfigRel` `1280..65535`,
`DisabledV6EthConfigRel` `68..1279`, `BareIpConfigRel` `68..65535`) and all 3
driver contracts (`native_tx`, `LoopbackStorageSpec`, `FixedLoopbackStorageSpec`),
with ZERO caller packet-arrival, clock, empty-route, `SixFitBounds`, or UDP sync
premises. -/
theorem concrete_full_range_vec_matrix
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
    (p : FullRangeVecPremises driver address linkSources ports ipv4Ids dev dev' now s id
      tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps ss)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls out) :
    -- 1. IPv6-capable Ethernet (1280..65535)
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
    -- 2. IPv6-disabled Ethernet (68..1279)
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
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
    -- 3. Bare IP (68..65535)
    (s.stack.link.medium = .Ip →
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
  refine ⟨fun hEth h1280 => ?_, fun hEth hLt => ?_, fun hIp => ?_⟩
  · exact ⟨
      (public_full_range_vec_sequence_native_tx .Off hI hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun lb => (public_full_range_vec_sequence_loopback .Off lb hI hT hK hD hU hS seq).of_eth_v6 hEth h1280,
      fun _ flb => (public_full_range_vec_sequence_fixed_loopback .Off flb hI hT hK hD hU hS seq).of_eth_v6 hEth h1280⟩
  · exact ⟨
      (public_full_range_vec_sequence_native_tx .Off hI hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun lb => (public_full_range_vec_sequence_loopback .Off lb hI hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt,
      fun _ flb => (public_full_range_vec_sequence_fixed_loopback .Off flb hI hT hK hD hU hS seq).of_eth_disabled_v6 hEth hLt⟩
  · exact ⟨
      (public_full_range_vec_sequence_native_tx .Off hI hT hK hD hU hS seq).of_bare_ip hIp,
      fun lb => (public_full_range_vec_sequence_loopback .Off lb hI hT hK hD hU hS seq).of_bare_ip hIp,
      fun _ flb => (public_full_range_vec_sequence_fixed_loopback .Off flb hI hT hK hD hU hS seq).of_bare_ip hIp⟩

/-- Constructor-wired standard Ethernet (`1514`B → `LinkConfigRel`) full-range
application theorem: constructs an actual `InterfaceOf 7172#usize 6000#usize`
from `driver.capabilities` via `standard_ethernet_interface_constructor` and
delivers the full four-layer RFC outcome across borrowed `&mut [T]` and owned
`Vec<T>` storage for `PollSequence`, first poll, and interleaved
`EmptySixFitPublicSequence`. -/
theorem standard_ethernet_full_range_constructed_application
    (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ethernet ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      (∀ (boot : fictionet_layer_udp.Bootstrap)
        {id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
         udpCfg udpHost udpArenas udpState udpEntries caps ss out calls},
        fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) →
        TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey →
        fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost →
        fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState) →
        sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
          (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss) →
        PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) ⟨s, dev, ss⟩ calls out →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            ⟨s, dev, ss⟩ calls out ∧
            GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev, ss⟩ calls out)) ∧
      (∀ (boot : fictionet_layer_udp.Bootstrap)
        {id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
         udpCfg udpHost udpArenas udpState udpEntries caps ss out calls},
        fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) →
        TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey →
        fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost →
        fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState) →
        sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
          (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss) →
        PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot) ⟨s, dev, ss⟩ calls out →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            ⟨s, dev, ss⟩ calls out ∧
            GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev, ss⟩ calls out)) := by
  obtain ⟨s, made, hEth, hMtu⟩ :=
    standard_ethernet_interface_medium driver dev loopback mac sources ports ipv4Ids now capabilities valid
  have h1280 : 1280 ≤ s.cx.device_ip_mtu.val := by rw [hMtu]; decide
  exact ⟨s, made, hEth, hMtu,
    fun boot {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hT hK hD hU hS seq =>
      (public_full_range_borrowed_sequence_native_tx boot made hT hK hD hU hS seq).of_eth_v6 hEth h1280,
    fun boot {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hT hK hD hU hS seq =>
      (public_full_range_vec_sequence_native_tx boot made hT hK hD hU hS seq).of_eth_v6 hEth h1280⟩

/-- Constructor-wired standard bare-IP (`1500`B → `BareIpConfigRel`) full-range
application theorem: constructs an actual `InterfaceOf 7172#usize 6000#usize`
from `driver.capabilities` via `standard_bare_ip_interface_constructor` and
delivers the full four-layer RFC outcome across borrowed `&mut [T]` and owned
`Vec<T>` storage. -/
theorem standard_bare_ip_full_range_constructed_application
    (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0),
      iface.InterfaceOf.new R0 MB0 driver none sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ip ∧ s.cx.device_ip_mtu = 1500#u32 ∧
      (∀ (boot : fictionet_layer_udp.Bootstrap)
        {id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
         udpCfg udpHost udpArenas udpState udpEntries caps ss out calls},
        fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) →
        TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey →
        fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost →
        fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState) →
        sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
          (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss) →
        PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) ⟨s, dev, ss⟩ calls out →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            ⟨s, dev, ss⟩ calls out ∧
            GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              ⟨s, dev, ss⟩ calls out)) ∧
      (∀ (boot : fictionet_layer_udp.Bootstrap)
        {id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries
         udpCfg udpHost udpArenas udpState udpEntries caps ss out calls},
        fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) →
        TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey →
        fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost →
        fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState) →
        sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
          (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss) →
        PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot) ⟨s, dev, ss⟩ calls out →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            ⟨s, dev, ss⟩ calls out ∧
            GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              ⟨s, dev, ss⟩ calls out)) := by
  obtain ⟨s, made, hIp, hMtu⟩ :=
    standard_bare_ip_interface_medium driver dev loopback sources ports ipv4Ids now capabilities
  exact ⟨s, made, hIp, hMtu,
    fun boot {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hT hK hD hU hS seq =>
      (public_full_range_borrowed_sequence_native_tx boot made hT hK hD hU hS seq).of_bare_ip hIp,
    fun boot {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hT hK hD hU hS seq =>
      (public_full_range_vec_sequence_native_tx boot made hT hK hD hU hS seq).of_bare_ip hIp⟩

end StandardConstructorAndConcreteMatrix

#print axioms public_full_range_eth_v6_sequence_native_tx
#print axioms public_full_range_eth_disabled_v6_sequence_native_tx
#print axioms public_full_range_bare_ip_sequence_native_tx
#print axioms standardEthMac_valid
#print axioms iface_new_medium_eq
#print axioms standard_bare_ip_interface_medium
#print axioms standard_ethernet_interface_medium
#print axioms standard_ethernet_interface_witness
#print axioms concrete_full_range_borrowed_matrix
#print axioms concrete_full_range_vec_matrix
#print axioms standard_ethernet_full_range_constructed_application
#print axioms standard_bare_ip_full_range_constructed_application

end StackGlue.Poll
