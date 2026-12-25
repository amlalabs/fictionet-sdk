import StackProofs.Top.Glue.PollPublicTcpLifecycleClosedServer
import StackProofs.Top.Glue.PollPublicFullRangeApplications
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor

/-! # Actual `1500`-byte standard owned constructor wiring and 18-combination closed TCP lifecycle matrix

Distinguishes:
1. **Actual `1500`-byte standard owned constructor witnesses** wired directly
   to `standard_owned_interface_and_sockets` (`7172#usize, 6000#usize`, actual
   `InterfaceOf.new` + `Tcp.new` + `Tcp.set_device_mtu` + `Udp.new` +
   `SocketSet.new`) for both `1514`-byte Ethernet (`LinkConfigRel`) and
   `1500`-byte Bare IP (`BareIpConfigRel`), covering both arbitrary
   `PublicTcpSixFitSequence` + `poll` and the full 10-step README-server
   lifecycle with zero constructor premises and zero protocol premises.
2. **Full-range (`68..1500` at standard arenas) 18-combination matrix** across
   all 3 media (`LinkConfigRel`, `DisabledV6EthConfigRel`, `BareIpConfigRel`),
   both storage backends (`&mut [T]` and `Vec<T>`), and all 3 driver contracts
   (`native_tx`, `LoopbackStorageSpec`, `FixedLoopbackStorageSpec`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

section ClosedOwnedConstructorAndMatrix

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-! ### Actual `1500`-byte standard owned constructor wiring (`standard_owned_interface_and_sockets`) -/

/-- Unpack `StandardOwnedSocketStart` into the closed owned `Vec<T>` TCP
lifecycle headline (for any native-TX driver). -/
theorem closed_tcp_lifecycle_of_standard_owned_start
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {ss : AppVecSockets} {mid out : AppVecState R0 MB0 D} {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (ownedStart : StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss)
    (prefixSeq : PublicTcpSixFitSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        mid out timestamp answer ∧
        GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid out timestamp) := by
  obtain ⟨_, _, _, _, startTcp, installed, onDevice, startUdp, sockNew, _⟩ := ownedStart
  exact closed_full_range_tcp_lifecycle_vec_native_tx .Off ifaceNew startTcp installed onDevice
    startUdp sockNew prefixSeq returned

/-- Actual `1500`-byte Ethernet (`1514`-byte frame) owned constructor + closed
TCP lifecycle headline: constructs `s` (`InterfaceOf.new`) and `ss`
(`Tcp.new`, `Tcp.set_device_mtu`, `Udp.new`, `SocketSet.new`) directly from
`driver.capabilities`, with zero constructor premises and zero protocol
premises. -/
theorem standard_owned_constructed_tcp_lifecycle_closed_eth_v6
    (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ethernet ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {mid out : AppVecState R0 MB0 D} {timestamp : time.Instant} {answer : iface.PollResult},
        PublicTcpSixFitSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          s.cx.device_ip_mtu ⟨s, dev, ss⟩ mid →
        iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple) →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            mid out timestamp answer ∧
            GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              mid out timestamp) := by
  have subtract : core.num.Usize.saturating_sub 1514#usize fictionet_layer_link.HEADER = 1500#usize := by
    apply UScalar.eq_of_val_eq
    rw [CodecMeaning.usize_sat_sub_val]
    unfold fictionet_layer_link.HEADER
    rfl
  have linkCfg : iface.link_of ⟨.Ethernet, 1514#usize, loopback⟩ (some mac) =
      ok (.Ethernet, mac, 1500#usize) := by
    simp [iface.link_of, lift, Std.bind_ok, subtract]
  obtain ⟨s, ss, made, mtu, ownedStart⟩ :=
    standard_owned_interface_and_sockets driver dev (some mac) sources ports ipv4Ids now id tcpKey udpKey
      capabilities linkCfg valid
  have hMed : s.stack.link.medium = .Ethernet := iface_new_medium_eq capabilities linkCfg made
  have h1280 : 1280 ≤ s.cx.device_ip_mtu.val := by rw [mtu]; decide
  refine ⟨s, ss, made, hMed, mtu, ownedStart, fun prefixSeq returned => ?_⟩
  exact (closed_tcp_lifecycle_of_standard_owned_start made ownedStart prefixSeq returned).of_eth_v6
    hMed h1280

/-- Actual `1500`-byte Ethernet (`1514`-byte frame) owned constructor + closed
10-step README-server lifecycle headline: zero constructor premises and zero
protocol premises. -/
theorem standard_owned_constructed_readme_server_closed_eth_v6
    (driver : device.Device D) (dev : D) (loopback : Bool) (mac : Std.Array U8 6#usize)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ethernet, 1514#usize, loopback⟩)
    (valid : LinkEffect.isInvalidEthAddress .Ethernet mac = false) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver (some mac) sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ethernet ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {out : AppVecState R0 MB0 D}
        (tr : ReadmeServerLifecycleTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          ⟨s, dev, ss⟩ out),
        0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            tr.st9 out tr.t3 tr.ans3 ∧
            GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              tr.st9 out tr.t3) := by
  obtain ⟨s, ss, made, hMed, mtu, ownedStart, hRun⟩ :=
    standard_owned_constructed_tcp_lifecycle_closed_eth_v6 driver dev loopback mac sources ports ipv4Ids
      now id tcpKey udpKey capabilities valid
  exact ⟨s, ss, made, hMed, mtu, ownedStart,
    fun tr => ⟨tr.hRxPos, tr.hTxPos, hRun tr.toPrefixSequence tr.hPoll3⟩⟩

/-- Actual `1500`-byte Bare IP owned constructor + closed TCP lifecycle
headline: constructs `s` (`InterfaceOf.new`) and `ss` (`Tcp.new`,
`Tcp.set_device_mtu`, `Udp.new`, `SocketSet.new`) directly from
`driver.capabilities`, with zero constructor premises and zero protocol
premises. -/
theorem standard_owned_constructed_tcp_lifecycle_closed_bare_ip
    (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver none sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ip ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {mid out : AppVecState R0 MB0 D} {timestamp : time.Instant} {answer : iface.PollResult},
        PublicTcpSixFitSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          s.cx.device_ip_mtu ⟨s, dev, ss⟩ mid →
        iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple) →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            mid out timestamp answer ∧
            GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              mid out timestamp) := by
  obtain ⟨s, ss, made, mtu, ownedStart⟩ :=
    standard_owned_interface_and_sockets driver dev none sources ports ipv4Ids now id tcpKey udpKey
      capabilities rfl rfl
  have hMed : s.stack.link.medium = .Ip := iface_new_medium_eq capabilities rfl made
  refine ⟨s, ss, made, hMed, mtu, ownedStart, fun prefixSeq returned => ?_⟩
  exact (closed_tcp_lifecycle_of_standard_owned_start made ownedStart prefixSeq returned).of_bare_ip
    hMed

/-- Actual `1500`-byte Bare IP owned constructor + closed 10-step README-server
lifecycle headline: zero constructor premises and zero protocol premises. -/
theorem standard_owned_constructed_readme_server_closed_bare_ip
    (driver : device.Device D) (dev : D) (loopback : Bool)
    (sources : fictionet_layer_link.Sources) (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (now : time.Instant) (id : U32) (tcpKey udpKey : Std.Array U8 32#usize)
    (capabilities : driver.capabilities dev = ok ⟨.Ip, 1500#usize, loopback⟩) :
    ∃ (s : iface.InterfaceOf R0 MB0) (ss : AppVecSockets),
      iface.InterfaceOf.new R0 MB0 driver none sources ports ipv4Ids dev now = ok (some s, dev) ∧
      s.stack.link.medium = .Ip ∧
      s.cx.device_ip_mtu = 1500#u32 ∧
      StandardOwnedSocketStart id tcpKey udpKey s.cx.device_ip_mtu ss ∧
      ∀ {out : AppVecState R0 MB0 D}
        (tr : ReadmeServerLifecycleTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          ⟨s, dev, ss⟩ out),
        0 < tr.rxCount.val ∧ 0 < tr.txPayload.val.length ∧
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none dev dev s ss out
          (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
            tr.st9 out tr.t3 tr.ans3 ∧
            GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
              tr.st9 out tr.t3) := by
  obtain ⟨s, ss, made, hMed, mtu, ownedStart, hRun⟩ :=
    standard_owned_constructed_tcp_lifecycle_closed_bare_ip driver dev loopback sources ports ipv4Ids
      now id tcpKey udpKey capabilities
  exact ⟨s, ss, made, hMed, mtu, ownedStart,
    fun tr => ⟨tr.hRxPos, tr.hTxPos, hRun tr.toPrefixSequence tr.hPoll3⟩⟩

/-! ### Concrete 18-combination (`3 media × 2 storage × 3 drivers`) closed TCP lifecycle matrix -/

/-- Full-range (`68..1500` at standard arenas) borrowed `&mut [T]` closed TCP
lifecycle matrix across all 3 media (`LinkConfigRel` `1280..1500`,
`DisabledV6EthConfigRel` `68..1279`, `BareIpConfigRel` `68..1500`) and all 3
driver contracts (`native_tx`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec`). -/
theorem concrete_closed_tcp_lifecycle_borrowed_matrix
    (boot : fictionet_layer_udp.Bootstrap)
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
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicTcpSixFitSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp answer ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid out timestamp)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid out timestamp))) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp answer ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid out timestamp)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid out timestamp))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
        borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          mid out timestamp answer ∧
          GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid out timestamp)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
              mid out timestamp))) := by
  have hNat := closed_full_range_tcp_lifecycle_borrowed_native_tx boot ifaceNew startTcp installed
    onDevice startUdp sockNew prefixSeq returned
  refine ⟨fun hEth h1280 => ⟨hNat.of_eth_v6 hEth h1280,
      fun lb => (closed_full_range_tcp_lifecycle_borrowed_loopback boot lb ifaceNew startTcp
        installed onDevice startUdp sockNew prefixSeq returned).of_eth_v6 hEth h1280,
      fun {_} flb => (closed_full_range_tcp_lifecycle_borrowed_fixed_loopback boot flb ifaceNew
        startTcp installed onDevice startUdp sockNew prefixSeq returned).of_eth_v6 hEth h1280⟩,
    fun hEth hLt => ⟨hNat.of_eth_disabled_v6 hEth hLt,
      fun lb => (closed_full_range_tcp_lifecycle_borrowed_loopback boot lb ifaceNew startTcp
        installed onDevice startUdp sockNew prefixSeq returned).of_eth_disabled_v6 hEth hLt,
      fun {_} flb => (closed_full_range_tcp_lifecycle_borrowed_fixed_loopback boot flb ifaceNew
        startTcp installed onDevice startUdp sockNew prefixSeq returned).of_eth_disabled_v6 hEth hLt⟩,
    fun hIp => ⟨hNat.of_bare_ip hIp,
      fun lb => (closed_full_range_tcp_lifecycle_borrowed_loopback boot lb ifaceNew startTcp
        installed onDevice startUdp sockNew prefixSeq returned).of_bare_ip hIp,
      fun {_} flb => (closed_full_range_tcp_lifecycle_borrowed_fixed_loopback boot flb ifaceNew
        startTcp installed onDevice startUdp sockNew prefixSeq returned).of_bare_ip hIp⟩⟩

/-- Full-range (`68..1500` at standard arenas) owned `Vec<T>` closed TCP
lifecycle matrix across all 3 media (`LinkConfigRel` `1280..1500`,
`DisabledV6EthConfigRel` `68..1279`, `BareIpConfigRel` `68..1500`) and all 3
driver contracts (`native_tx`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec`). -/
theorem concrete_closed_tcp_lifecycle_vec_matrix
    (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R0 MB0} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig} {udpArenas : AppVecUdpArenas}
    {udpState : AppVecUdpState} {udpEntries : alloc.vec.Vec sockets.UdpEntry}
    {caps : sockets.Capacities} {ss : AppVecSockets} {mid out : AppVecState R0 MB0 D}
    {answer : iface.PollResult}
    (ifaceNew : iface.InterfaceOf.new R0 MB0 driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas =
      ok (some udpState))
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (prefixSeq : PublicTcpSixFitSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      s.cx.device_ip_mtu ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      mid.ifaceState timestamp mid.dev mid.sockets = ok (answer, out.toTuple)) :
    (s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp answer ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid out timestamp)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (LinkConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid out timestamp))) ∧
    (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp answer ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid out timestamp)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (DisabledV6EthConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid out timestamp))) ∧
    (s.stack.link.medium = .Ip →
      AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
        vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
        (PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          mid out timestamp answer ∧
          GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp) ∧
      (LoopbackStorageSpec driver →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid out timestamp)) ∧
      (∀ {slotMtu}, FixedLoopbackStorageSpec driver slotMtu →
        AdmittedClosedEmptySixFitOutcome vecTcpSocketsMemory (vecUdpSocketsMemory boot)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss out (fun cfg => Unlimited (BareIpConfigRel cfg))
          (PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
            mid out timestamp answer ∧
            PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
              mid out timestamp))) := by
  have hNat := closed_full_range_tcp_lifecycle_vec_native_tx boot ifaceNew startTcp installed
    onDevice startUdp sockNew prefixSeq returned
  refine ⟨fun hEth h1280 => ⟨hNat.of_eth_v6 hEth h1280,
      fun lb => (closed_full_range_tcp_lifecycle_vec_loopback boot lb ifaceNew startTcp
        installed onDevice startUdp sockNew prefixSeq returned).of_eth_v6 hEth h1280,
      fun {_} flb => (closed_full_range_tcp_lifecycle_vec_fixed_loopback boot flb ifaceNew
        startTcp installed onDevice startUdp sockNew prefixSeq returned).of_eth_v6 hEth h1280⟩,
    fun hEth hLt => ⟨hNat.of_eth_disabled_v6 hEth hLt,
      fun lb => (closed_full_range_tcp_lifecycle_vec_loopback boot lb ifaceNew startTcp
        installed onDevice startUdp sockNew prefixSeq returned).of_eth_disabled_v6 hEth hLt,
      fun {_} flb => (closed_full_range_tcp_lifecycle_vec_fixed_loopback boot flb ifaceNew
        startTcp installed onDevice startUdp sockNew prefixSeq returned).of_eth_disabled_v6 hEth hLt⟩,
    fun hIp => ⟨hNat.of_bare_ip hIp,
      fun lb => (closed_full_range_tcp_lifecycle_vec_loopback boot lb ifaceNew startTcp
        installed onDevice startUdp sockNew prefixSeq returned).of_bare_ip hIp,
      fun {_} flb => (closed_full_range_tcp_lifecycle_vec_fixed_loopback boot flb ifaceNew
        startTcp installed onDevice startUdp sockNew prefixSeq returned).of_bare_ip hIp⟩⟩

end ClosedOwnedConstructorAndMatrix

#print axioms closed_tcp_lifecycle_of_standard_owned_start
#print axioms standard_owned_constructed_tcp_lifecycle_closed_eth_v6
#print axioms standard_owned_constructed_readme_server_closed_eth_v6
#print axioms standard_owned_constructed_tcp_lifecycle_closed_bare_ip
#print axioms standard_owned_constructed_readme_server_closed_bare_ip
#print axioms concrete_closed_tcp_lifecycle_borrowed_matrix
#print axioms concrete_closed_tcp_lifecycle_vec_matrix

end StackGlue.Poll
