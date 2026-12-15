import StackProofs.Top.Glue.PollConfiguredPublicApplicationsStorage
import StackProofs.Lemmas.IpLayerWitness
import StackProofs.Lemmas.IpLayerNew

/-! # Per-medium public poll headlines and compile-time application matrix

Specializes the constructor-selected full-range (`68..65535`) empty-route
configured public poll headlines directly to each of the three supported media:
1. IPv6-capable Ethernet (`LinkConfigRel`),
2. IPv6-disabled Ethernet (`DisabledV6EthConfigRel`), and
3. Bare IP (`BareIpConfigRel`),

for both multi-poll sequences and single-call `InterfaceOf::poll` invocations.
Includes concrete application theorems at the standard IP arena sizes for a
1500-byte device MTU across all 18 `(medium × storage × driver)`
combinations (`{IPv6-capable Ethernet, IPv6-disabled Ethernet, Bare IP}` ×
`{borrowed &mut [T], owned Vec<T>}` × `{native grant, LoopbackStorageSpec,
FixedLoopbackStorageSpec}`) to verify zero universe, typeclass, or coercion
snags. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

section MediumSpecializations

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- IPv6-capable Ethernet (`LinkConfigRel`) specialization of any
constructor-selected public poll outcome. -/
theorem AdmittedNativePublicOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280

/-- IPv6-disabled Ethernet (`DisabledV6EthConfigRel`) specialization of any
constructor-selected public poll outcome (`68 ≤ device_ip_mtu < 1280`). -/
theorem AdmittedNativePublicOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt

/-- Bare IP (`BareIpConfigRel`) specialization of any constructor-selected
public poll outcome across the full `68..65535` native MTU range. -/
theorem AdmittedNativePublicOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_bare_ip hIp

/-- IPv6-capable Ethernet multi-poll sequence headline with native-grant traces
(pinning `LinkConfigRel`). -/
theorem public_poll_eth_v6_sequence_grant
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (admitted_native_empty_routes_sequence_grant tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq).of_eth_v6 hEth h1280

/-- IPv6-disabled Ethernet multi-poll sequence headline with native-grant traces
(pinning `DisabledV6EthConfigRel` across `68..1279`). -/
theorem public_poll_eth_disabled_v6_sequence_grant
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (admitted_native_empty_routes_sequence_grant tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq).of_eth_disabled_v6 hEth hLt

/-- Bare IP multi-poll sequence headline with native-grant traces (pinning
`BareIpConfigRel` across the full `68..65535` native MTU range). -/
theorem public_poll_bare_ip_sequence_grant
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State}
    {calls : List (time.Instant × iface.PollResult)}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (udpLaws : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (hIp : s.stack.link.medium = .Ip)
    (startTcp : fictionet_layer_tcp.Tcp.new tcp.fictionet_layer_tcpmemoryMemoryInst
      tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
      tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new udp.fictionet_layer_udpmemoryMemoryInst
      udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (arriveOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpNativeArriveClause R MB cfg [] [] [] initialSix ctor)
    (emptyRoutesOfStart : ∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      ∀ {st l h}, IpNativeEvolvedRel (R := R) (MB := MB) cfg [] [] [] initialSix ctor st l h →
        IpNativeEmptyRoutes st)
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    AdmittedNativePublicOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel
      (PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
        GrantPollSequenceTraces driver tcp udp ⟨s, dev', ss⟩ calls out) :=
  (admitted_native_empty_routes_sequence_grant tcpLaws udpLaws entries udpAddresses
    ifaceNew startTcp installed onDevice startUdp sockNew
    arriveOfStart emptyRoutesOfStart retainedExclusion seq).of_bare_ip hIp

end MediumSpecializations

/-! ## Compile-time concrete application matrix (3 media × 2 storage forms × 3 drivers) -/

section ConcreteCompileTimeApplications

variable {D : Type} {driver : device.Device D}

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- With 1,024 bytes in each IP arena, no device can yield a successful
`InterfaceOf.new`. The reassembly arena cannot meet the IPv4 minimum. -/
theorem compile_time_applications_small_arenas_rejected
    (address : Option (Std.Array U8 6#usize)) (sources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf 1024#usize 1024#usize) :
    iface.InterfaceOf.new 1024#usize 1024#usize driver address sources ports dev now ≠ ok (some s, dev') := by
  intro made
  obtain ⟨_, _, _, mtu, _, _, limits, _, _, _, _, _, _, _, _, _, _, readLimits, valid, _⟩ :=
    (iface_new_initial_facts driver address sources ports dev dev' now s made).readback
  have divEq (a b q : Usize) (positive : 0 < b.val) (value : a.val / b.val = q.val) :
      a / b = ok q := by
    obtain ⟨got, run, read⟩ := StackDifftest.ok_of_spec (Usize.div_spec (x := a) (y := b) (by scalar_tac))
    rwa [UScalar.eq_of_val_eq (read.trans value)] at run
  have data : fictionet_layer_ip.memory.data_in 1024#usize fictionet_layer_ip.reasm.SLOTS = ok 112#usize := by
    unfold fictionet_layer_ip.memory.data_in fictionet_layer_ip.reasm.SLOTS
      fictionet_layer_ip.reasm.HEAD fictionet_layer_ip.reasm.DATA_MAX
    have subtract : (256#usize - 128#usize : Result Usize) = ok 128#usize := by
      obtain ⟨diff, run, value⟩ := StackDifftest.ok_of_spec
        (Usize.sub_spec (x := 256#usize) (y := 128#usize) (by decide))
      rwa [show diff = 128#usize from UScalar.eq_of_val_eq value.1] at run
    have product : (14#usize * 8#usize : Result Usize) = ok 112#usize := by
      obtain ⟨n, run, value⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 14#usize) (y := 8#usize) (by scalar_tac))
      rwa [show n = 112#usize from UScalar.eq_of_val_eq value] at run
    simp only [show ¬ (4#usize : Usize) = 0#usize by decide, ↓reduceIte,
      divEq 1024#usize 4#usize 256#usize (by decide) rfl, bind_ok,
      show ¬ (256#usize : Usize) ≤ 128#usize by decide, subtract,
      divEq 128#usize 9#usize 14#usize (by decide) rfl, product,
      show ¬ (112#usize : Usize) > 65472#usize by decide]
  have queue : fictionet_layer_ip.icmp.QUEUE = 4#usize := by
    unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS
    rfl
  unfold StackDifftest.configuredIpLimits at readLimits
  rw [queue, divEq 1024#usize 4#usize 256#usize (by decide) rfl, bind_ok, data, bind_ok] at readLimits
  have dataMax : limits.data_max = 112#usize := by
    unfold fictionet_layer_ip.memory.Limits.new at readLimits
    rw [← Result.ok_injective readLimits]
  obtain ⟨_, layout, plusHeader, validFacts⟩ := IpLayerLimitsValid.limits_valid_true.mp valid
  obtain ⟨work, layoutFacts⟩ := IpEffect.layout_to_run _ _ validFacts.layoutCall
  have cap : IpEffect.cappedDataMax limits = 112#usize := by
    unfold IpEffect.cappedDataMax
    rw [dataMax, IpEffect.reasm_DATA_MAX_eq]
    decide
  have eighths : work.eighths = 14#usize := by
    have read := layoutFacts.eighthsCall
    rw [cap, divEq 112#usize 8#usize 14#usize (by decide) rfl] at read
    exact (Result.ok_injective read).symm
  have maxData : layout.data_max = 112#usize := by
    have read := layoutFacts.dataMaxCall
    rw [eighths] at read
    obtain ⟨n, calcRun, value⟩ := StackDifftest.ok_of_spec (Usize.mul_spec (x := 14#usize) (y := 8#usize) (by scalar_tac))
    rw [calcRun] at read
    exact (Result.ok_injective read).symm.trans (UScalar.eq_of_val_eq value)
  have header : fictionet_layer_ip.v4.HEADER = 20#usize := by
    unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
    rfl
  have sum := validFacts.dataPlusHdrCall
  rw [maxData, header, StackDifftest.usize_add_eq 112#usize 20#usize 132#usize rfl] at sum
  have exactSize : plusHeader = 132#usize := (Result.ok_injective sum).symm
  have bound := validFacts.dataFits
  rw [exactSize] at bound
  have impossible := (Nat.le_max_right mtu.val 576).trans bound
  exact (by decide : ¬ 576 ≤ (132#usize : Usize).val) impossible

/-- The application matrix uses arenas that admit the standard 1500-byte MTU
and construct the actual native IP layer at that MTU. -/
theorem compile_time_applications_standard_arenas :
    arena_mtu R0 MB0 = ok 1500#usize ∧
    ∃ ip, ip_layer R0 MB0 1500#usize = ok (some ip) := by
  constructor
  · unfold arena_mtu
    rw [StackDifftest.standard_data, bind_ok]
    have header : fictionet_layer_ip.v4.HEADER = 20#usize := by
      unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
      rfl
    rw [header, StackDifftest.usize_add_eq 1480#usize 20#usize 1500#usize rfl, bind_ok,
      StackDifftest.standard_message, bind_ok]
    simp
  · obtain ⟨limits, makeLimits, validLimits⟩ := StackDifftest.standard_limits_valid
    obtain ⟨ip, _, run, _, _⟩ :=
      StackDifftest.ip_layer_some_of_limits_valid R0 MB0 1500#usize 1500#usize 1480#usize limits
        StackDifftest.standard_message StackDifftest.standard_data makeLimits validLimits
    exact ⟨ip, run⟩

/-- Reusable concrete compile-time check helper for borrowed `&mut [T]` storage
with the standard IP arenas and `Bootstrap.Off`. -/
private abbrev BorrowAppPremises (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize)) (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf R0 MB0) (id : U32) (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : AppBorrowTcpArenas) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (tcp₀ tcp₁ tcpHost : AppBorrowTcpHost)
    (tcpEntries : Slice sockets.TcpEntry) (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig) (udpArenas : AppBorrowUdpArenas)
    (udpState : AppBorrowUdpState) (udpEntries : Slice sockets.UdpEntry)
    (caps : sockets.Capacities) (ss : AppBorrowSockets) : Prop :=
  iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev') ∧
  fictionet_layer_tcp.Tcp.new borrowTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) ∧
  TcpLayerTopStart.InstallsCookieKey borrowTcpMemory tcp₀ tcp₁ cookieKey ∧
  fictionet_layer_tcp.Tcp.set_device_mtu borrowTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost ∧
  fictionet_layer_udp.Udp.new (borrowUdpMemory .Off) udpCfg udpHost udpArenas = ok (some udpState) ∧
  sockets.SocketSet.new borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off) id
    (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss) ∧
  (∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
    IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
    IpNativeArriveClause R0 MB0 cfg [] [] [] initialSix ctor) ∧
  (∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
    IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
    ∀ {st l h}, IpNativeEvolvedRel (R := R0) (MB := MB0) cfg [] [] [] initialSix ctor st l h →
      IpNativeEmptyRoutes st) ∧
  (∀ c facts n, LayerFactsOf c facts →
    UdpConfiguredStableRel (borrowUdpMemory .Off) c facts n ss.udp.udp [] [] →
    RetainedSyncExclusionObligation (R := R0) (MB := MB0) borrowTcpSocketsMemory
      (borrowUdpSocketsMemory .Off) c facts n)

/-- Reusable concrete compile-time check helper for owned `Vec<T>` storage at
the standard IP arenas and `Bootstrap.Off`. -/
private abbrev VecAppPremises (driver : device.Device D)
    (address : Option (Std.Array U8 6#usize)) (linkSources : fictionet_layer_link.Sources)
    (ports : fictionet_core.entropy.PortSource) (dev dev' : D) (now : time.Instant)
    (s : iface.InterfaceOf R0 MB0) (id : U32) (tcpCfg : fictionet_layer_tcp.memory.Config)
    (tcpArenas : AppVecTcpArenas) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (tcp₀ tcp₁ tcpHost : AppVecTcpHost)
    (tcpEntries : alloc.vec.Vec sockets.TcpEntry) (udpCfg : fictionet_layer_udp.memory.Config)
    (udpHost : fictionet_layer_udp.memory.HostConfig) (udpArenas : AppVecUdpArenas)
    (udpState : AppVecUdpState) (udpEntries : alloc.vec.Vec sockets.UdpEntry)
    (caps : sockets.Capacities) (ss : AppVecSockets) : Prop :=
  iface.InterfaceOf.new R0 MB0 driver address linkSources ports dev now = ok (some s, dev') ∧
  fictionet_layer_tcp.Tcp.new vecTcpMemory tcpCfg tcpArenas tcpKey = ok (some tcp₀) ∧
  TcpLayerTopStart.InstallsCookieKey vecTcpMemory tcp₀ tcp₁ cookieKey ∧
  fictionet_layer_tcp.Tcp.set_device_mtu vecTcpMemory tcp₁ s.cx.device_ip_mtu = ok tcpHost ∧
  fictionet_layer_udp.Udp.new (vecUdpMemory .Off) udpCfg udpHost udpArenas = ok (some udpState) ∧
  sockets.SocketSet.new vecTcpSocketsMemory (vecUdpSocketsMemory .Off) id
    (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss) ∧
  (∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
    IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
    IpNativeArriveClause R0 MB0 cfg [] [] [] initialSix ctor) ∧
  (∀ (cfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop),
    IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
    ∀ {st l h}, IpNativeEvolvedRel (R := R0) (MB := MB0) cfg [] [] [] initialSix ctor st l h →
      IpNativeEmptyRoutes st) ∧
  (∀ c facts n, LayerFactsOf c facts →
    UdpConfiguredStableRel (vecUdpMemory .Off) c facts n ss.udp.udp [] [] →
    RetainedSyncExclusionObligation (R := R0) (MB := MB0) vecTcpSocketsMemory
      (vecUdpSocketsMemory .Off) c facts n)

/-- Compile-time application matrix for borrowed `&mut [T]` storage: instantiates
all 3 media × all 3 drivers (`grant`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec` at slot MTU `1514#usize`) for both multi-poll
`PollSequence` and single-call `InterfaceOf::poll`. -/
theorem compile_time_applications_borrowed
    {address linkSources ports dev dev' now timestamp s id tcpCfg tcpArenas tcpKey cookieKey
      tcp₀ tcp₁ tcpHost tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps ss}
    {outSeq outOne : AppBorrowState R0 MB0 D}
    {calls : List (time.Instant × iface.PollResult)} {answer : iface.PollResult}
    (p : BorrowAppPremises driver address linkSources ports dev dev' now s id tcpCfg tcpArenas
      tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries udpCfg udpHost udpArenas udpState udpEntries
      caps ss)
    (loopback : LoopbackStorageSpec driver)
    (fixedLoopback : FixedLoopbackStorageSpec driver 1514#usize)
    (seq : PollSequence driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls outSeq)
    (one : iface.InterfaceOf.poll driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
      s timestamp dev' ss = ok (answer, outOne.toTuple)) :
    let grantSeq :=
      PublicGrantPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq ∧
      GrantPollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq
    let grantOne :=
      PublicGrantPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp answer ∧
      GrantPollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp
    let exactSeq :=
      PublicPollSequenceObservations driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq ∧
      PollSequenceTraces driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq
    let exactOne :=
      PublicPollStepObservation driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp answer ∧
      PollStepTrace driver borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp
    ((s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq LinkConfigRel grantSeq ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne LinkConfigRel grantOne ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq LinkConfigRel exactSeq ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne LinkConfigRel exactOne) ∧
     (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq DisabledV6EthConfigRel grantSeq ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne DisabledV6EthConfigRel grantOne ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq DisabledV6EthConfigRel exactSeq ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne DisabledV6EthConfigRel exactOne) ∧
     (s.stack.link.medium = .Ip →
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq BareIpConfigRel grantSeq ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne BareIpConfigRel grantOne ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq BareIpConfigRel exactSeq ∧
        AdmittedNativePublicOutcome borrowTcpSocketsMemory (borrowUdpSocketsMemory .Off)
          borrowTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne BareIpConfigRel exactOne)) := by
  obtain ⟨hNew, hTcp, hInst, hMtu, hUdp, hSock, hArr, hEmp, hExcl⟩ := p
  have hGSeq := public_poll_configured_sequence_borrowed_grant .Off
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl seq
  have hGOne := public_poll_configured_first_borrowed_grant .Off
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl one
  have hLSeq := public_poll_configured_sequence_borrowed_loopback .Off loopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl seq
  have hLOne := public_poll_configured_first_borrowed_loopback .Off loopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl one
  have hFSeq := public_poll_configured_sequence_borrowed_fixed_loopback .Off fixedLoopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl seq
  have hFOne := public_poll_configured_first_borrowed_fixed_loopback .Off fixedLoopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl one
  exact ⟨fun hEth h1280 => ⟨hGSeq.of_eth_v6 hEth h1280, hGOne.of_eth_v6 hEth h1280,
      hLSeq.of_eth_v6 hEth h1280, hFOne.of_eth_v6 hEth h1280⟩,
    fun hEth hLt => ⟨hGSeq.of_eth_disabled_v6 hEth hLt, hGOne.of_eth_disabled_v6 hEth hLt,
      hFSeq.of_eth_disabled_v6 hEth hLt, hLOne.of_eth_disabled_v6 hEth hLt⟩,
    fun hIp => ⟨hGSeq.of_bare_ip hIp, hGOne.of_bare_ip hIp,
      hLSeq.of_bare_ip hIp, hFOne.of_bare_ip hIp⟩⟩

/-- Compile-time application matrix for owned `Vec<T>` storage: instantiates
all 3 media × all 3 drivers (`grant`, `LoopbackStorageSpec`,
`FixedLoopbackStorageSpec` at slot MTU `1514#usize`) for both multi-poll
`PollSequence` and single-call `InterfaceOf::poll`. -/
theorem compile_time_applications_vec
    {address linkSources ports dev dev' now timestamp s id tcpCfg tcpArenas tcpKey cookieKey
      tcp₀ tcp₁ tcpHost tcpEntries udpCfg udpHost udpArenas udpState udpEntries caps ss}
    {outSeq outOne : AppVecState R0 MB0 D}
    {calls : List (time.Instant × iface.PollResult)} {answer : iface.PollResult}
    (p : VecAppPremises driver address linkSources ports dev dev' now s id tcpCfg tcpArenas
      tcpKey cookieKey tcp₀ tcp₁ tcpHost tcpEntries udpCfg udpHost udpArenas udpState udpEntries
      caps ss)
    (loopback : LoopbackStorageSpec driver)
    (fixedLoopback : FixedLoopbackStorageSpec driver 1514#usize)
    (seq : PollSequence driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      ⟨s, dev', ss⟩ calls outSeq)
    (one : iface.InterfaceOf.poll driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
      s timestamp dev' ss = ok (answer, outOne.toTuple)) :
    let grantSeq :=
      PublicGrantPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq ∧
      GrantPollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq
    let grantOne :=
      PublicGrantPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp answer ∧
      GrantPollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp
    let exactSeq :=
      PublicPollSequenceObservations driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq ∧
      PollSequenceTraces driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ calls outSeq
    let exactOne :=
      PublicPollStepObservation driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp answer ∧
      PollStepTrace driver vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
        ⟨s, dev', ss⟩ outOne timestamp
    ((s.stack.link.medium = .Ethernet → 1280 ≤ s.cx.device_ip_mtu.val →
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq LinkConfigRel grantSeq ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne LinkConfigRel grantOne ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq LinkConfigRel exactSeq ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne LinkConfigRel exactOne) ∧
     (s.stack.link.medium = .Ethernet → s.cx.device_ip_mtu.val < 1280 →
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq DisabledV6EthConfigRel grantSeq ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne DisabledV6EthConfigRel grantOne ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq DisabledV6EthConfigRel exactSeq ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne DisabledV6EthConfigRel exactOne) ∧
     (s.stack.link.medium = .Ip →
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq BareIpConfigRel grantSeq ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne BareIpConfigRel grantOne ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outSeq BareIpConfigRel exactSeq ∧
        AdmittedNativePublicOutcome vecTcpSocketsMemory (vecUdpSocketsMemory .Off)
          vecTcpStorageLaws tcpCfg tcpKey cookieKey dev dev' s ss outOne BareIpConfigRel exactOne)) := by
  obtain ⟨hNew, hTcp, hInst, hMtu, hUdp, hSock, hArr, hEmp, hExcl⟩ := p
  have hGSeq := public_poll_configured_sequence_vec_grant .Off
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl seq
  have hGOne := public_poll_configured_first_vec_grant .Off
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl one
  have hLSeq := public_poll_configured_sequence_vec_loopback .Off loopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl seq
  have hLOne := public_poll_configured_first_vec_loopback .Off loopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl one
  have hFSeq := public_poll_configured_sequence_vec_fixed_loopback .Off fixedLoopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl seq
  have hFOne := public_poll_configured_first_vec_fixed_loopback .Off fixedLoopback
    hNew hTcp hInst hMtu hUdp hSock hArr hEmp hExcl one
  exact ⟨fun hEth h1280 => ⟨hGSeq.of_eth_v6 hEth h1280, hGOne.of_eth_v6 hEth h1280,
      hLSeq.of_eth_v6 hEth h1280, hFOne.of_eth_v6 hEth h1280⟩,
    fun hEth hLt => ⟨hGSeq.of_eth_disabled_v6 hEth hLt, hGOne.of_eth_disabled_v6 hEth hLt,
      hFSeq.of_eth_disabled_v6 hEth hLt, hLOne.of_eth_disabled_v6 hEth hLt⟩,
    fun hIp => ⟨hGSeq.of_bare_ip hIp, hGOne.of_bare_ip hIp,
      hLSeq.of_bare_ip hIp, hFOne.of_bare_ip hIp⟩⟩

end ConcreteCompileTimeApplications

#print axioms AdmittedNativePublicOutcome.of_eth_v6
#print axioms AdmittedNativePublicOutcome.of_eth_disabled_v6
#print axioms AdmittedNativePublicOutcome.of_bare_ip
#print axioms public_poll_eth_v6_sequence_grant
#print axioms public_poll_eth_disabled_v6_sequence_grant
#print axioms public_poll_bare_ip_sequence_grant
#print axioms compile_time_applications_borrowed
#print axioms compile_time_applications_vec

end StackGlue.Poll
