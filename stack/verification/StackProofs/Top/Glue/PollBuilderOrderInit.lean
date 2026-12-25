import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollEntryTcpEventMtuSpec
import StackProofs.Top.Glue.PollConfiguredUdpBundle
import StackProofs.Top.Glue.PollEntryUdpConfiguredAdmission
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Top.Glue.PollReceivePrep

/-! # Cold builder-order initialization for `InterfaceOf`, `Tcp`, `Udp`, and `SocketSet`

Matches the exact call sequence of the Net builders (`net/src/iface/owned.rs::owned_on`
and `net/src/iface/arenas.rs::set_on`):
1. `InterfaceOf.new` produces an interface with `68 ≤ device_ip_mtu ≤ 65535`,
   `addressing = Addressing.NONE`, `changed = false`, `StackUdpSourcesValid`, and
   `stack.config_gen` having low bit `1` and clear `AUX_GEN_BIT`.
2. `Tcp.new` followed by optional `InstallsCookieKey` passes the TCP host directly
   to `SocketSet.new` without any preceding `Tcp.set_device_mtu`, leaving
   `device_mtu = 0#u32`.
3. `Udp.new` runs with cold `HostConfig` (`source4 = 0`, `source6 = 0`,
   `size4_max = 0`, `size6_max = 0`) and `UdpAddresses.NONE`, passing the UDP
   state directly to `SocketSet.new`.
4. `SocketSet.new` keeps original transport state and metadata (`config_gen = 0`,
   `payload4_max = Usize.MAX`, `payload6_max = Usize.MAX`, `tcp.count = 0`,
   `udp.count = 0`), establishes both `OpenResolutionRelWithSettle` /
   `TcpEventMtuOpenRel` at `0#u32` and `UdpConfiguredStableRel` (empty sending
   queue), and guarantees `needs_config_sync = ok true` before the first poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section ColdBuilderConstruction

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A fresh TCP host constructed by `Tcp.new` always starts with
`device_mtu = 0#u32`. -/
theorem tcp_new_device_mtu_zero
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {tcp₀ : fictionet_layer_tcp.Tcp TM B G C O}
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀)) :
    tcp₀.device_mtu = 0#u32 ∧
    fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₀ 0#u32 = ok tcp₀ := by
  rw [TcpEffect.Tcp.new_eq] at startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  dsimp only at startTcp
  split at startTcp
  · cases Library.ok_inj startTcp
  obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
  split at startTcp
  · obtain ⟨_, -, startTcp⟩ := Library.bind_ok_inv startTcp
    obtain rfl := Option.some.inj (Library.ok_inj startTcp)
    refine ⟨rfl, ?_⟩
    unfold fictionet_layer_tcp.Tcp.set_device_mtu
    rfl
  · cases Library.ok_inj startTcp

/-- Optional `InstallsCookieKey` preserves `device_mtu = 0#u32`, so installing
`0#u32` via `Tcp.set_device_mtu` is a definitional identity on the returned
host. -/
theorem installs_cookie_key_keeps_device_mtu_zero
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {cookieKey : Option TcpCookieKey}
    (hZero : tcp₀.device_mtu = 0#u32)
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey) :
    tcp₁.device_mtu = 0#u32 ∧
    fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ 0#u32 = ok tcp₁ := by
  have hEq : tcp₁.device_mtu = 0#u32 := by
    cases cookieKey with
    | none =>
      change tcp₁ = tcp₀ at installed
      rw [installed, hZero]
    | some k =>
      change fictionet_layer_tcp.Tcp.set_cookie_key Tcp tcp₀ { seed := k } = ok tcp₁ at installed
      rw [TcpEffect.set_cookie_key_eq] at installed
      obtain rfl := (Library.ok_inj installed).symm
      exact hZero
  refine ⟨hEq, ?_⟩
  unfold fictionet_layer_tcp.Tcp.set_device_mtu
  cases tcp₁
  simp only at hEq
  subst hEq
  rfl

/-- Exact cold UDP host fields produced by `Udp.new` when constructed from
`HostConfig.ZERO` (with any ephemeral key) and empty `UdpAddresses.NONE`. -/
theorem udp_new_cold_host_fields
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr}
    (hZero4 : udpHost.source4 = 0#u32)
    (hZero6 : udpHost.source6 = 0#u128)
    (hSize4 : udpHost.size4_max = 0#usize)
    (hSize6 : udpHost.size6_max = 0#usize)
    (hSrc4 : fictionet_layer_udp.source4_of (Udp).AddressListInst 0#u32 udpArenas.addresses = ok 0#u32)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState)) :
    udpState.source4 = 0#u32 ∧
    udpState.source6 = 0#u128 ∧
    udpState.size4_max = 0#usize ∧
    udpState.size6_max = 0#usize ∧
    udpState.addresses = udpArenas.addresses := by
  unfold fictionet_layer_udp.Udp.new at startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · cases Library.ok_inj startUdp
  obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
  split at startUdp
  · obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain ⟨s4Out, hs4Out, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain ⟨_, -, startUdp⟩ := Library.bind_ok_inv startUdp
    obtain rfl := Option.some.inj (Library.ok_inj startUdp)
    rw [hZero4] at hs4Out
    exact ⟨Library.ok_inj (hs4Out.symm.trans hSrc4), hZero6, hSize4, hSize6, rfl⟩
  · cases Library.ok_inj startUdp

/-- Exact cold builder-order initialization witness matching
`net/src/iface/owned.rs::owned_on` and `net/src/iface/arenas.rs::set_on`:
`InterfaceOf.new`, `Tcp.new` + optional `InstallsCookieKey` (no
`Tcp.set_device_mtu`), `Udp.new` with cold zero sources and sizes, and
`SocketSet.new` passed both fresh transports directly. -/
structure BuilderColdStart
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (address : Option (Std.Array U8 6#usize))
    (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (ipv4Ids : fictionet_core.entropy.Ipv4IdKey)
    (dev dev' : D) (now : time.Instant)
    (id : U32) (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O)
    (tcpKey : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O) (tcpEntries : TE)
    (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig)
    (udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr)
    (udpState : fictionet_layer_udp.Udp UM U P Rows Addr) (udpEntries : UE)
    (caps : sockets.Capacities)
    (s : iface.InterfaceOf R MB) (ss : Sockets) : Prop where
  ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev')
  startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst tcpCfg tcpArenas tcpKey =
    ok (some tcp₀)
  installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst tcp₀ tcp₁ cookieKey
  startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst udpCfg udpHost udpArenas =
    ok (some udpState)
  udpZero4 : udpHost.source4 = 0#u32
  udpZero6 : udpHost.source6 = 0#u128
  udpSize4 : udpHost.size4_max = 0#usize
  udpSize6 : udpHost.size6_max = 0#usize
  udpAddrsNone :
    UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst udpArenas.addresses
      (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)
  sockNew : sockets.SocketSet.new tcp udp id (tcp₁, tcpEntries) (udpState, udpEntries) caps =
    ok (.Ok ss)

/-- Under empty `UdpAddresses.NONE`, `source4_of` for `0#u32` returns `0#u32`. -/
theorem source4_of_zero_none
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {addrs : Addr}
    (hReads : UdpEffect.ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst addrs
      (addressListsOf fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)) :
    fictionet_layer_udp.source4_of udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst 0#u32 addrs =
      ok 0#u32 := by
  have h := UdpEffect.source4_of_eq hReads 0#u32
  rw [h]
  apply congrArg ok
  unfold UdpEffect.source4Of addressListsOf
    fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE
  decide

/-- Extract all concrete cold-builder invariants directly from
`BuilderColdStart`, preserving every original TCP and UDP field and proving
that the first poll is forced to synchronize. -/
theorem initial_sockets_of_builder_cold
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {s : iface.InterfaceOf R MB} {ss : Sockets}
    (hTRows : RowsLawful TcpRows) (hURows : RowsLawful UdpRows)
    (hUEntries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (cold : BuilderColdStart driver tcp udp address linkSources ports ipv4Ids dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss) :
    InitialSocketsFacts tcp udp tcp₁ udpState ss ∧
    PollSocketEntryInvariants tcp udp ss ∧
    UdpSocketTableInv udp ss.udp ∧
    PrefixUdp.socketReady udp ss ∧
    StackUdpSourcesValid s.stack ∧
    StackConfigGenMarked s.stack.config_gen ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.udp.udp.source4 = 0#u32 ∧
    ss.udp.udp.source6 = 0#u128 ∧
    ss.udp.udp.size4_max = 0#usize ∧
    ss.udp.udp.size6_max = 0#usize ∧
    ss.udp.payload4_max = core.num.Usize.MAX ∧
    ss.udp.payload6_max = core.num.Usize.MAX ∧
    ss.config_gen = 0#u64 ∧
    ss.config_gen ≠ s.stack.config_gen ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    dev' = dev ∧
    68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 := by
  have hFields := socket_set_new_fields cold.sockNew
  have hTcp0 := tcp_new_device_mtu_zero cold.startTcp
  have hTcp1 := installs_cookie_key_keeps_device_mtu_zero hTcp0.1 cold.installed
  have hInit := initial_sockets_of_new hTRows hURows cold.startTcp cold.installed hTcp1.2
    cold.startUdp cold.sockNew
  have hTable := (udpSocketTableInv_of_new hURows hUEntries cold.startUdp cold.sockNew).1
  have hUdpValid := iface_new_udpSourcesValid cold.ifaceNew
  have hMarked := iface_new_config_gen_marked cold.ifaceNew
  have hSrc4 := source4_of_zero_none udp cold.udpAddrsNone
  have hUdpCold := udp_new_cold_host_fields (udp := udp) cold.udpZero4 cold.udpZero6
    cold.udpSize4 cold.udpSize6 hSrc4 cold.startUdp
  have hSync := cold_config_gen_needs_sync (ssGen := ss.config_gen) (stackGen := s.stack.config_gen)
    (by rw [hFields.configGen]; decide) hMarked
  have fIface := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s cold.ifaceNew
  obtain ⟨_, _, _, _, larenas, link0, _, _, _, _, _, _, hLinkNew, _⟩ := fIface.readback
  have hMin := LinkEffect.link_new_device_mtu_min StackEffect.Tx.linkMem
    fictionet_layer_link.memory.Config.DEFAULT larenas _ _ linkSources s.cx.device_ip_mtu link0 hLinkNew
  have hMax := (LinkEffect.link_new_device_mtu StackEffect.Tx.linkMem
    fictionet_layer_link.memory.Config.DEFAULT larenas _ _ linkSources s.cx.device_ip_mtu link0 hLinkNew).2
  refine ⟨hInit, hInit.toPollSocketEntryInvariants, hTable, hTable.toSocketReady (_tcp := tcp),
    hUdpValid, hMarked,
    by rw [hFields.tcpHostEq]; exact hTcp1.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.2.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.2.2.1,
    by rw [hFields.udpLayerEq]; exact hUdpCold.2.2.2.1,
    hFields.udpPayload4Max, hFields.udpPayload6Max, hFields.configGen,
    hSync.1, hSync.2.2, fIface.devEq, hMin, hMax⟩

/-- Establish both cold TCP relations (`OpenResolutionRelWithSettle` and
`TcpEventMtuOpenRel` at `0#u32`, optional `cookieKey`) and the evolving UDP
bundle (`UdpConfiguredStableRel`, empty sending queue, zero sources and sizes)
directly from `BuilderColdStart`. -/
theorem builder_cold_tcp_udp_relations_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {s : iface.InterfaceOf R MB} {ss : Sockets}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (cold : BuilderColdStart driver tcp udp address linkSources ports ipv4Ids dev dev' now
      id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁ tcpEntries
      udpCfg udpHost udpArenas udpState udpEntries caps s ss) :
    TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey 0#u32
      ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel Tcp tcpLaws tcpCfg tcpKey cookieKey 0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize) (udpPack : UdpBundlePack Udp ss.udp.udp UdpConfiguredEvent),
      LayerFactsOf c facts ∧
      udpPack.r₄ = udpConfiguredForm facts c ∧
      udpPack.Rel₄ = UdpConfiguredStableRel Udp c facts n ∧
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] := by
  have hFields := socket_set_new_fields cold.sockNew
  have hTcp0 := tcp_new_device_mtu_zero cold.startTcp
  have hTcp1 := installs_cookie_key_keeps_device_mtu_zero hTcp0.1 cold.installed
  have hOpen := (tcp_new_open_resolution_with_settle_start tcpLaws.buf tcpLaws.runs tcpLaws.rows
    tcpLaws.owed cold.startTcp cold.installed hTcp1.2 (Or.inl rfl)).2.2
  have hEvt := TcpEventMtuOpenRel.of_fixed hOpen
  have hStartUdp' : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some ss.udp.udp) := by
    rw [hFields.udpLayerEq]; exact cold.startUdp
  obtain ⟨c, n, udpPack, hLf, hForm, hRel⟩ := udpConfiguredBundlePack_of_new udpLaws hStartUdp'
  rw [← hFields.tcpHostEq] at hOpen hEvt
  exact ⟨hOpen, hEvt, c, _, n, udpPack, hLf, hForm, hRel, hRel ▸ udpPack.start₄⟩

end ColdBuilderConstruction

section StorageSpecializations

variable {R MB : Usize} {D : Type} {driver : device.Device D}

/-- Borrowed `&mut [T]` cold builder specialization (any `boot` and optional
`cookieKey`) with zero storage-law premises. -/
theorem builder_cold_start_borrowed (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppBorrowTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : AppBorrowTcpHost}
    {tcpEntries : Slice sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppBorrowUdpArenas} {udpState : AppBorrowUdpState}
    {udpEntries : Slice sockets.UdpEntry} {caps : sockets.Capacities}
    {s : iface.InterfaceOf R MB} {ss : AppBorrowSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey)
    (startUdp : fictionet_layer_udp.Udp.new (borrowUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (udpZero4 : udpHost.source4 = 0#u32) (udpZero6 : udpHost.source6 = 0#u128)
    (udpSize4 : udpHost.size4_max = 0#usize) (udpSize6 : udpHost.size6_max = 0#usize)
    (udpAddrsNone : udpArenas.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)
    (sockNew : sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory boot) id
      (tcp₁, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    BuilderColdStart driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      address linkSources ports ipv4Ids dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle borrowTcpMemory borrowTcpStorageLaws
      tcpCfg tcpKey cookieKey 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel borrowTcpMemory borrowTcpStorageLaws tcpCfg tcpKey cookieKey
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts ∧
      UdpConfiguredStableRel (borrowUdpMemory boot) c facts n ss.udp.udp [] [] := by
  have hCold : BuilderColdStart driver borrowTcpSocketsMemory (borrowUdpSocketsMemory boot)
      address linkSources ports ipv4Ids dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss :=
    { ifaceNew, startTcp, installed, startUdp, udpZero4, udpZero6, udpSize4, udpSize6,
      udpAddrsNone := by rw [udpAddrsNone]; exact ⟨rfl, rfl, rfl⟩,
      sockNew }
  have hInit := initial_sockets_of_builder_cold borrowTcpStorageLaws.rows (borrowUdpStorageLaws boot).rows
    (borrowUdpEntriesLawful boot) hCold
  obtain ⟨hOpen, hEvt, c, facts, n, _, hLf, _, _, hUdpRel⟩ :=
    builder_cold_tcp_udp_relations_of_new borrowTcpStorageLaws (borrowUdpStorageLaws boot) hCold
  exact ⟨hCold, hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOpen, hEvt, c, facts, n, hLf, hUdpRel⟩

/-- Owned `Vec<T>` cold builder specialization (any `boot` and optional
`cookieKey`) with zero storage-law premises. -/
theorem builder_cold_start_owned (boot : fictionet_layer_udp.Bootstrap)
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {id : U32}
    {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : AppVecTcpArenas} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ : AppVecTcpHost}
    {tcpEntries : alloc.vec.Vec sockets.TcpEntry}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : AppVecUdpArenas} {udpState : AppVecUdpState}
    {udpEntries : alloc.vec.Vec sockets.UdpEntry} {caps : sockets.Capacities}
    {s : iface.InterfaceOf R MB} {ss : AppVecSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey)
    (startUdp : fictionet_layer_udp.Udp.new (vecUdpMemory boot) udpCfg udpHost udpArenas = ok (some udpState))
    (udpZero4 : udpHost.source4 = 0#u32) (udpZero6 : udpHost.source6 = 0#u128)
    (udpSize4 : udpHost.size4_max = 0#usize) (udpSize6 : udpHost.size6_max = 0#usize)
    (udpAddrsNone : udpArenas.addresses = fictionet_layer_udp.memory.AddressesArrayU324ArrayU1284.NONE)
    (sockNew : sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory boot) id
      (tcp₁, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss)) :
    BuilderColdStart driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      address linkSources ports ipv4Ids dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss ∧
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle vecTcpMemory vecTcpStorageLaws
      tcpCfg tcpKey cookieKey 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel vecTcpMemory vecTcpStorageLaws tcpCfg tcpKey cookieKey
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts ∧
      UdpConfiguredStableRel (vecUdpMemory boot) c facts n ss.udp.udp [] [] := by
  have hCold : BuilderColdStart driver vecTcpSocketsMemory (vecUdpSocketsMemory boot)
      address linkSources ports ipv4Ids dev dev' now id tcpCfg tcpArenas tcpKey cookieKey tcp₀ tcp₁
      tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps s ss :=
    { ifaceNew, startTcp, installed, startUdp, udpZero4, udpZero6, udpSize4, udpSize6,
      udpAddrsNone := by rw [udpAddrsNone]; exact ⟨rfl, rfl, rfl⟩,
      sockNew }
  have hInit := initial_sockets_of_builder_cold vecTcpStorageLaws.rows (vecUdpStorageLaws boot).rows
    (vecUdpEntriesLawful boot) hCold
  obtain ⟨hOpen, hEvt, c, facts, n, _, hLf, _, _, hUdpRel⟩ :=
    builder_cold_tcp_udp_relations_of_new vecTcpStorageLaws (vecUdpStorageLaws boot) hCold
  exact ⟨hCold, hInit.2.2.2.2.2.2.1, hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hInit.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hOpen, hEvt, c, facts, n, hLf, hUdpRel⟩

/-- Connect `StandardOwnedSocketStartBeforeSync` directly into the generic
`BuilderColdStart` witness and both cold transport relations. -/
theorem standard_owned_before_sync_to_builder_cold
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpKey udpKey : Std.Array U8 32#usize}
    {ss : AppVecSockets}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (owned : StandardOwnedSocketStartBeforeSync id tcpKey udpKey ss) :
    ss.tcp.host.device_mtu = 0#u32 ∧
    ss.config_gen = 0#u64 ∧
    facade.needs_config_sync ss.config_gen s.stack.config_gen = ok true ∧
    TcpLayerTopJoin.OpenResolutionRelWithSettle vecTcpMemory vecTcpStorageLaws
      TcpLayerTopStart.defaultConfig tcpKey none 0#u32 ss.tcp.host [] [] ∧
    TcpEventMtuOpenRel vecTcpMemory vecTcpStorageLaws TcpLayerTopStart.defaultConfig tcpKey none
      0#u32 ss.tcp.host [] [] ∧
    ∃ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
      LayerFactsOf c facts ∧
      UdpConfiguredStableRel (vecUdpMemory .Off) c facts n ss.udp.udp [] [] := by
  obtain ⟨_, tcp, udp, startTcp, startUdp, sockNew, hTcpEq, hUdpEq, hMtu0, _, _, _, _, _, _, _, hIdle⟩ := owned
  have hMarked := iface_new_config_gen_marked ifaceNew
  have hSync := cold_config_gen_needs_sync (ssGen := ss.config_gen) (by rw [hIdle.generation]; decide) hMarked
  have hTcp0 := tcp_new_device_mtu_zero (tcp := vecTcpSocketsMemory) startTcp
  have hOpen := (tcp_new_open_resolution_with_settle_start (tcp := vecTcpSocketsMemory)
    vecTcpStorageLaws.buf vecTcpStorageLaws.runs vecTcpStorageLaws.rows vecTcpStorageLaws.owed
    startTcp (cookieKey := none) rfl hTcp0.2 (Or.inl rfl)).2.2
  have hEvt := TcpEventMtuOpenRel.of_fixed hOpen
  rw [← hUdpEq] at startUdp
  obtain ⟨c, n, udpPack, hLf, _, hRel⟩ := udpConfiguredBundlePack_of_new (vecUdpStorageLaws .Off) startUdp
  rw [← hTcpEq] at hOpen hEvt
  exact ⟨by rw [hTcpEq]; exact hMtu0, hIdle.generation, hSync.2.2, hOpen, hEvt, c, _, n, hLf,
    hRel ▸ udpPack.start₄⟩

end StorageSpecializations

#print axioms tcp_new_device_mtu_zero
#print axioms installs_cookie_key_keeps_device_mtu_zero
#print axioms udp_new_cold_host_fields
#print axioms source4_of_zero_none
#print axioms initial_sockets_of_builder_cold
#print axioms builder_cold_tcp_udp_relations_of_new
#print axioms builder_cold_start_borrowed
#print axioms builder_cold_start_owned
#print axioms standard_owned_before_sync_to_builder_cold

end StackGlue.Poll
