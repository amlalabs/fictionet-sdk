import TcpLayer.Top.Calls.HeldTextWaits
import TcpLayer.Top.Join.TimersRun
import StackProofs.Top.Glue.PollConfiguredBundleOfNew
import StackProofs.Top.Glue.PollEntryAdmittedClockBundle
import StackProofs.Top.Glue.PollAdmittedClockIpBoundary
import StackProofs.Top.Glue.PollEntryIpConfiguredV6Origin

/-! Constructor alignment for an IP layer with admitted native timestamps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls Machines.Storage
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (linkMem ipMem)
open StackDriven.Prepare (ipTakes networkTakes transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- Build the admitted-clock layer bundle directly and seed its outer chain
at the actual interface readback, with the reached Link arrival evidence. -/
theorem admitted_joined_seed_at_ip_evidence
    {ipEvidence : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {link0 : StackDriven.LinkState} {E₁ E₂ E₄ : Type}
    {ipRfc : Rfc E₂ FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
      FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down}
    {ipRel : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu E₁)
    (linkEq : s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now)
    (advance : ∃ events, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now events)
    (linkHands : HandsOff (fun u h => ∃ l, linkPack.Rel₁ u l h) (evidenceOk ipEvidence))
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack) ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true ipEvidence)
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (udpPack : UdpBundlePack Udp udpState E₄) :
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipRel (fun rq n => n = rq.payload.val) true ipEvidence
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss link0),
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      AdmittedLayerStatesLive bundle (joinedView s ss initControl) := by
  have ifaceFields := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨_, _, _, _, arenas, freshLink, _, _, _, _, _, _, linkNew, _⟩ := ifaceFields.readback
  have mtuMin := LinkEffect.link_new_device_mtu_min linkMem fictionet_layer_link.memory.Config.DEFAULT
    arenas _ _ linkSources s.cx.device_ip_mtu freshLink linkNew
  have mtuMax := (LinkEffect.link_new_device_mtu linkMem fictionet_layer_link.memory.Config.DEFAULT
    arenas _ _ linkSources s.cx.device_ip_mtu freshLink linkNew).2
  have sockets := socket_set_new_fields sockNew
  have tcpStart := (tcp_new_open_resolution_with_settle_start tcpLaws.buf tcpLaws.runs tcpLaws.rows
    tcpLaws.owed startTcp installed onDevice (Or.inr ⟨mtuMin, mtuMax⟩)).2.2
  have tcpMeets := meetsRfc_strengthen_sizedDown_noUnit
    (TcpLayerTopJoin.tcp_meets_open_resolution_with_settle (laws := tcpLaws) (config := tcpCfg)
      (key := tcpKey) (cookieKey := cookieKey) (deviceMtu := s.cx.device_ip_mtu))
    TcpLayerTopJoin.tcpReadingWithSettle_down_len
  let linkWitness : LinkBoundaryWitness linkPack.Rel₁ := ⟨linkPack.resolving⟩
  let tcpWitness := tcpBoundaryWitness_open_settle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu
  let udpWitness : UdpBoundaryWitness Udp udpPack.Rel₄ :=
    ⟨udpPack.keepsTooBig, fun now token _ => udpPack.failedV6 now token,
      fun token _ => udpPack.waitingV6 token⟩
  have boundary := admitted_configured_boundary_laws (tcp := tcp) (udp := udp)
    (okT := fun _ => True) ipSpec linkWitness ipBoundary tcpWitness udpWitness
  obtain ⟨events, advanced⟩ := advance
  have linkStart : linkPack.Rel₁ s.stack.link events [] := linkEq.symm ▸ advanced.rel
  refine ⟨{
    m₁ := linkPack.m₁
    m₂ := ipSpec
    m₃ := tcpMeets
    m₄ := udpPack.m₄
    hand₁ := linkHands
    hand := ip_hands_transport_evidence_of_kept linkPack (fun h => ipSpec.kept h) v6FromBelow
    p₂ := fun t pr rq hd _ h => IpLayerPads.pads_nothing (ipMem R MB) t pr rq hd trivial h
    p₃ := fun t pr rq hd _ h => TcpLayerTop.pads_nothing Tcp t pr rq hd trivial h
    p₄ := UdpLayerTop.pads_nothing Udp _
    textWaits := TcpTop.held_text_waits_keeps_rel
    runTimers := fun ⟨_, rel⟩ run =>
      let ⟨_, _, ran, kept, -⟩ := TcpLayerTopJoin.run_timers_keeps_settle _ rel
      ⟨_, Library.ok_inj (ran.symm.trans run) ▸ kept⟩
    hb := iface_bounds_le_usize_max s.cx.device_ip_mtu mtuMax
    joini := boundary.joini
    join := boundary.join
    insideRetry := boundary.insideRetry
    retries := boundary.retries
    resi := boundary.resi
    res := boundary.res
    start₁ := linkPack.start₁
    start₂ := ipStart
    start₃ := by simpa only [preAdvanceView, joinedView, sockets.tcpHostEq] using tcpStart
    start₄ := by simpa only [preAdvanceView, joinedView, sockets.udpLayerEq] using udpPack.start₄ },
    ifaceFields.devEq, mtuMin, mtuMax, ?_⟩
  apply admittedLayerStatesLive_of_outerChainInv
  exact ⟨[], [], [], ⟨[], ⟨[], [], ⟨events, linkStart⟩, ⟨[], ipStart⟩, Linked.nil, rfl, rfl,
    rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
    ⟨[], [], ⟨[], by simpa only [joinedView, sockets.tcpHostEq] using tcpStart⟩,
      ⟨[], by simpa only [joinedView, sockets.udpLayerEq] using udpPack.start₄⟩, .nil⟩,
    Linked.nil, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩

#print axioms admitted_joined_seed_at_ip_evidence

/-- Build the admitted-clock layer bundle directly and seed its outer chain
at the actual interface readback after the constructor's silent Link advance. -/
theorem admitted_joined_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {link0 : StackDriven.LinkState} {E₁ E₂ E₄ : Type}
    {ipRfc : Rfc E₂ FictionetSpec.Ip.Host.Whole.Below FictionetSpec.Ip.Host.Whole.Up
      FictionetSpec.Ip.Host.Whole.FromTransport FictionetSpec.Ip.Host.Whole.Down}
    {ipRel : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu E₁)
    (linkEq : s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now)
    (advance : ∃ events, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now events)
    (ipSpec : IpAdmittedClockSpec R MB ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      RfcFormIpReading.ipBack (pairBack TcpProtoSpec.HostCalls.tcpBack) ipRel
      (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true none)
    (ipStart : ipRel s.stack.ip [] [])
    (ipBoundary : IpBoundaryWitness R MB ipRel)
    (v6FromBelow : s.cx.device_ip_mtu.val < 1280 →
      ∀ {u l h pr dg a b}, ipRel u l h →
        (Ev.up (.record (.Upward (.Transport pr dg))) : PollIpEv) ∈ h →
        dg.endpoints = .V6 a b →
        ∃ bytes mc, (Ev.below (.Packet (.Ipv6 bytes mc)) : PollIpEv) ∈ h)
    (udpPack : UdpBundlePack Udp udpState E₄) :
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      ipRfc RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack ipRel (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss link0),
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      AdmittedLayerStatesLive bundle (joinedView s ss initControl) := by
  exact admitted_joined_seed_at_ip_evidence (ipEvidence := none)
    tcpLaws ifaceNew startTcp installed onDevice sockNew
    linkPack linkEq advance (fun _ _ _ _ _ => trivial) ipSpec ipStart ipBoundary v6FromBelow udpPack

#print axioms admitted_joined_seed_of_new


local notation "initialSix" => publicInitialSix

/-- Assemble the admitted-clock seed for the concrete native IP constructor.
The IP spec builder receives the relation at the actual constructor readback. -/
theorem admitted_native_joined_seed_of_new
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {s : iface.InterfaceOf R MB}
    {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {tcpKey : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Sockets}
    {link0 : StackDriven.LinkState} {E₁ E₄ : Type}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (linkPack : LinkBundlePack link0 s.cx.device_ip_mtu E₁)
    (linkEq : s.stack.link = LinkEffect.advancedLink link0 s.stack.last_now)
    (advance : ∃ events, LinkSilentAdvance linkPack.r₁ linkPack.Rel₁ link0 s.stack.last_now events)
    (ipSpecOfStart : ∀ (cfg : fictionet_layer_ip.Config)
        (ctor : FictionetSpec.Ip.Host.Whole.State → Prop),
      IpNativeEvolvedRel cfg [] [] [] initialSix ctor s.stack.ip [] [] →
      IpAdmittedClockSpec R MB (ipNativeEvolvedRfc cfg [] [] [] initialSix)
        RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
        RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
        (IpNativeEvolvedRel cfg [] [] [] initialSix ctor)
        (fun rq n => n = rq.payload.val) _root_.Link.Calls.linkSized true none)
    (udpPack : UdpBundlePack Udp udpState E₄) :
    ∃ (cfg : fictionet_layer_ip.Config) (ctor : FictionetSpec.Ip.Host.Whole.State → Prop),
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc cfg [] [] [] initialSix)
      RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen TcpProtoSpec.HostCalls.tcpBack
      (IpNativeEvolvedRel cfg [] [] [] initialSix ctor)
      (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss link0),
      dev' = dev ∧
      68 ≤ s.cx.device_ip_mtu.val ∧ s.cx.device_ip_mtu.val ≤ 65535 ∧
      AdmittedLayerStatesLive bundle (joinedView s ss initControl) := by
  obtain ⟨mtu, loopback, _, _, _, _, _, _, nativeStart, _⟩ :=
    ipNativeEvolvedRel_start_of_iface_new driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  have ipSpec := ipSpecOfStart _ _ nativeStart
  rw [ipBackUp_eq_pairBack] at ipSpec
  exact ⟨_, _, admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
    linkPack linkEq advance ipSpec nativeStart ipNativeEvolvedBoundaryWitness
    (by
      intro _ _ _ _ _ _ _ _ rel handed endpoint
      exact IpNativeEvolvedRel.v6_transport_from_below rel handed endpoint) udpPack⟩

#print axioms admitted_native_joined_seed_of_new

end StackGlue.Poll
