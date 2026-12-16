import StackProofs.Top.Glue.PollPublicUdpLifecycleHeadline
import StackProofs.Top.Glue.PollPublicFullRangeEmptyRoutes

/-! # Full `68..65535` zero-packet-arrival public UDP lifecycle and poll headlines

Instantiates interleaved public UDP socket lifecycle operations (`add_udp`,
`remove_udp`, `bind`, `connect`, `close`, `send_slice`, `recv_slice`,
`permit_ipv4_bootstrap`, `end_ipv4_bootstrap`, `set_options`, `take_icmp_error`),
empty-route six-fit `InterfaceOf.configure` calls, and public `InterfaceOf.poll`
calls across the full `68..65535` native device MTU range with ZERO packet
arrival premise (discharged via `ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range`
and `ipNativeLowMtuPacketObligation`).

Keeps `RetainedSyncExclusionObligation` explicit for general address-changing
reconfigurations, and provides direct corollaries discharging it under the
empty-sending, explicit-source, and unchanged-default disciplines, plus a
standard-arena (`R = 7172#usize, MB = 6000#usize`) borrowed-storage corollary
across all three media. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (tcpHostApiWithSettleOn)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

section SixFitUdpLifecycleSteps

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "initialSix" => RfcFormIpReading.ipSixOf 0#u128 []

/-- One step in an interleaved public UDP lifecycle sequence whose accepted
`InterfaceOf.configure` calls satisfy `EmptySixFitAddressing`. -/
inductive SixFitPublicUdpLifecycleStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | addUdp {before after : State} (res : core.result.Result sockets.UdpHandle sockets.Full)
      (ran : sockets.SocketSet.add_udp tcp udp before.sockets = ok (res, after.sockets))
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after
  | udpFacadeStutter {before after : State}
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (udpEq : after.sockets.udp.udp = before.sockets.udp.udp)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after
  | permitBootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.udp.BootstrapError)
      (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after
  | endBootstrap {before after : State} (h : sockets.UdpHandle)
      (res : core.result.Result Unit sockets.InvalidHandle)
      (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp before.sockets h = ok (res, after.sockets))
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after
  | udpLayerCall {before after : State} (now : U64)
      (cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8))
      (scratch scratch' : Slice U8)
      (ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage))
      (ran : Udp.call (udpMemOf udp) before.sockets.udp.udp now cmd scratch =
        ok (ans, after.sockets.udp.udp, scratch'))
      (tcpEq : after.sockets.tcp = before.sockets.tcp)
      (tooBigAfter : after.sockets.udp.udp.too_big = none)
      (readyAfter : PrefixUdp.socketReady udp after.sockets)
      (ifaceEq : after.ifaceState = before.ifaceState) (devEq : after.dev = before.dev) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (sixFit : applied = true → EmptySixFitAddressing before.ifaceState.cx.device_ip_mtu addressing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      SixFitPublicUdpLifecycleStep driver tcp udp before after

/-- Finite interleaved sequence of public UDP lifecycle steps, empty-route
six-fit `InterfaceOf.configure` calls, and public `InterfaceOf.poll` calls. -/
inductive SixFitPublicUdpLifecycleSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : SixFitPublicUdpLifecycleSequence driver tcp udp s s
  | cons {s₁ s₂ s₃ : State}
      (step : SixFitPublicUdpLifecycleStep driver tcp udp s₁ s₂)
      (rest : SixFitPublicUdpLifecycleSequence driver tcp udp s₂ s₃) :
      SixFitPublicUdpLifecycleSequence driver tcp udp s₁ s₃

/-- Any `EmptySixFitPublicSequence` embeds directly into
`SixFitPublicUdpLifecycleSequence`. -/
theorem SixFitPublicUdpLifecycleSequence.of_emptySixFit
    {a b : State} (seq : EmptySixFitPublicSequence driver tcp udp a b) :
    SixFitPublicUdpLifecycleSequence driver tcp udp a b := by
  induction seq with
  | nil s => exact .nil s
  | cons step _ ih =>
    cases step with
    | configure addr applied sf ran devEq sockEq =>
      exact .cons (.configure addr applied sf ran devEq sockEq) ih
    | poll ts ans ran =>
      exact .cons (.poll ts ans ran) ih

/-- Outcome record for the full `68..65535` zero-packet-arrival public UDP
lifecycle and poll headlines. -/
def AdmittedFullRangeUdpLifecycleOutcome
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (obs : Prop) : Prop :=
  ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
    (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
    (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
    (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp UdpConfiguredEvent),
    linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
    linkPack.r₁ = linkConfigRfc linkCfg ∧
    linkPack.Rel₁ = linkRelOf linkCfg ∧
    udpPack.r₄ = udpConfiguredForm udpFacts udpCfgLive ∧
    udpPack.Rel₄ = UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst
      udpCfgLive udpFacts udpCount ∧
    ∃ bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      linkPack.r₁ _root_.Link.Calls.linkReading (_root_.Link.Calls.linkMaxFrameFor s.cx.device_ip_mtu)
      RfcFormIpReading.ipBack linkPack.Rel₁ _root_.Link.Calls.linkSized
      (_root_.Link.Calls.linkSizedDownFor s.cx.device_ip_mtu)
      (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading RfcFormIpReading.ipMaxPacketLen
      TcpProtoSpec.HostCalls.tcpBack (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ctor)
      (fun rq n => n = rq.payload.val) true none
      (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle TcpProtoSpec.maxIpPayload
      (TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
        tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      false (some (TcpProtoSpec.HostCalls.tcpArrivalEvidence s.cx.device_ip_mtu))
      udpPack.r₄ UdpLayerTop.udpPullReading Udp.maxLength
      udpPack.Rel₄ false (some Udp.Host.udpArrivalEvidence)
      (preAdvanceView s ss freshLink),
    ∃ controlOut final,
      dev' = dev ∧
      obs ∧
      EmptySixFitContext out.ifaceState.cx ∧
      IpNativeEmptyRoutes final.lower.upper ∧
      SixFitBounds final.lower.upper ∧
      RelatedByRows tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        linkPack.Rel₁ final.lower.lower g₁ h₁ ∧
        IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ctor final.lower.upper g₂ h₂ ∧
        TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
          tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu final.upper.first g₃ h₃ ∧
        udpPack.Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined linkPack.r₁ _root_.Link.Calls.linkReading
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer
          (ipNativeEvolvedRfc ipCfg [] [] [] initialSix) RfcFormIpReading.ipReading
          (TcpLayerTopJoin.openResolutionFormWithSettle tcpCfg s.cx.device_ip_mtu tcpKey cookieKey)
          TcpLayerTopJoin.tcpReadingWithSettle udpPack.r₄ UdpLayerTop.udpPullReading ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H

theorem AdmittedFullRangeUdpLifecycleOutcome.map_linkRel
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ obs) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

theorem AdmittedFullRangeUdpLifecycleOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      LinkConfigRel obs :=
  h.map_linkRel (fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280)

theorem AdmittedFullRangeUdpLifecycleOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      DisabledV6EthConfigRel obs :=
  h.map_linkRel (fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt)

theorem AdmittedFullRangeUdpLifecycleOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium) obs) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      BareIpConfigRel obs :=
  h.map_linkRel (fun _ => configuredLinkRelForMedium_bare_ip hIp)

private theorem sixFit_udp_stutter_step
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {ctrl : Control} {j : Layers}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun _ => True)) initial s ss ctrl j)
    (hTcp : ss'.tcp = ss.tcp) (hUdp : ss'.udp.udp = ss.udp.udp)
    (hReady : PrefixUdp.socketReady udp ss') :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun _ => True)) initial s ss' ctrl j := by
  have hRel' : RelatedByRows TcpRows s ss' ctrl j := by
    refine ⟨by rw [hTcp]; exact hInv.related.1, ?_⟩
    rw [hInv.related.2]; unfold withTcpRows joinedView; rw [hTcp, hUdp]
  exact { hInv with
    related := hRel'
    quiet := by rw [hTcp, hUdp]; exact hInv.quiet
    startLive := ⟨{ hInv.startLive.1 with socketsReady := hReady },
      hInv.startLive.2.1, hInv.startLive.2.2.1, trivial, hInv.startLive.2.2.2.2⟩ }

private theorem sixFit_udp_matched_call_step
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
    {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
    {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
    {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
    {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
    {bk₂ : fictionet_interface_datagrams.PortUnreachable
      (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
    {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
    {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
    {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
    {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundleInitial initial : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {ctrl : Control} {j : Layers} {now : U64}
    {cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)}
    {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun _ => True)) initial s ss ctrl j)
    (hTcp : ss'.tcp = ss.tcp) (hTooBig : ss'.udp.udp.too_big = none)
    (hReady : PrefixUdp.socketReady udp ss')
    (hCall : Udp.call Udp ss.udp.udp now cmd scratch = ok (ans, ss'.udp.udp, scratch')) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedEmptySixFitStagedLive bundle linkLaws (fun _ => True)) initial s ss' ctrl
      { j with upper := { j.upper with second := ss'.udp.udp } } := by
  have hSameUdp : j.upper.second = ss.udp.udp := by rw [hInv.related.2]; rfl
  rw [← hSameUdp] at hCall
  have hRel' : RelatedByRows TcpRows s ss' ctrl
      { j with upper := { j.upper with second := ss'.udp.udp } } := by
    refine ⟨by rw [hTcp]; exact hInv.related.1, ?_⟩
    conv_lhs => rw [hInv.related.2]
    unfold withTcpRows joinedView; rw [hTcp]
  exact { hInv with
    related := hRel'
    prior := pollReach_udp_call hInv.prior hCall
    quiet := ⟨by rw [hTcp]; exact hInv.quiet.1, hTooBig⟩
    startLive := ⟨{ hInv.startLive.1 with socketsReady := hReady },
      hInv.startLive.2.1, hInv.startLive.2.2.1, trivial,
      admitted_staged_outer_udp_call hInv.startLive.2.2.2.2 hCall⟩ }

/-- Full `68..65535` zero-packet-arrival interleaved public UDP lifecycle and
poll headline across all three media (`LinkConfigRel`, `DisabledV6EthConfigRel`,
`BareIpConfigRel`), with ZERO `arriveOfStart` premise and explicit
`RetainedSyncExclusionObligation` for general address-changing reconfigurations. -/
theorem public_full_range_udp_lifecycle_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp)
    (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps =
      ok (.Ok ss))
    (retainedExclusion : ∀ c facts n, LayerFactsOf c facts →
      UdpConfiguredStableRel Udp c facts n ss.udp.udp [] [] →
      RetainedSyncExclusionObligation (R := R) (MB := MB) tcp udp c facts n)
    (prefixSeq : SixFitPublicUdpLifecycleSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    AdmittedFullRangeUdpLifecycleOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      (PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
        GrantPollStepTrace driver tcp udp mid out timestamp) := by
  obtain ⟨linkCfg, freshLink, linkPack, linkMtu, linkEq, _, linkForm, linkRel, linkAdvance⟩ :=
    configuredLinkBundlePack_of_iface_new ifaceNew
  have udpEq := (socket_set_new_fields sockNew).udpLayerEq
  subst udpState
  obtain ⟨udpCfgLive, udpCount, udpPack, udpFacts, udpForm, udpRel⟩ :=
    udpConfiguredBundlePack_of_new udpLaws startUdp
  obtain ⟨mtu, loopback, ifaceMtu, _, _, _, _, initMtu, ipStart, _⟩ :=
    ipNativeEmptyRoutesSixFitRel_start_of_iface_new driver address linkSources ports dev dev' now s ifaceNew
  let ipCfg := initStackIpConfig mtu loopback
  let ipCtor : Whole.State → Prop := fun q =>
    q = IpLayerBuild.initialWholeState s.stack.ip.reasm.count.val s.stack.ip.host.icmp.count.val
      s.stack.ip.host.path_mtu_entries.1.val s.stack.ip.host.path_mtu_entries.2.val
      (some s.stack.ip.reasm.data_max.val) initialSix
  have ipSpec := @ipNativeEmptyRoutesSixFitRel_admittedClockSpec_full_range R MB ipCfg [] [] [] initialSix ipCtor
    (fun _ => ipNativeLowMtuPacketObligation)
  rw [StackHeadlineJoin.ipBackUp_eq_pairBack] at ipSpec
  obtain ⟨bundle, _, _, _, seed⟩ :=
    admitted_joined_seed_of_new tcpLaws ifaceNew startTcp installed onDevice sockNew
      linkPack linkEq linkAdvance ipSpec ipStart ipNativeEmptyRoutesSixFitBoundaryWitness
      (by
        intro _ _ _ _ _ _ _ _ rel handed endpoint
        exact IpNativeEmptyRoutesSixFitRel.v6_transport_from_below rel handed endpoint)
      udpPack
  have hUdpBatch : StagedUdpSyncBatchStepWhenSocket (R := R) (MB := MB) tcp udp
      (fun st _ => StackUdpSourcesValid st ∧ True) udpPack.Rel₄ := by
    rw [udpRel]
    intro s' ss' ss'' h₄ hReady hSock hValid hRel hSync
    exact stagedUdpSyncBatchStep_of_evolvedUdp_survivors udpLaws udpAddresses udpFacts
      ((nativeUdpSyncSurvivorsCompatible_iff_retainedExclusion udpLaws).2
        (retainedExclusion _ _ _ udpFacts (udpRel ▸ udpPack.start₄)))
      hReady hSock hValid.1 hRel hSync
  have batch : EmptySixFitBatchLaws R MB tcp udp s.cx.device_ip_mtu false linkPack.Rel₁
      (IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor)
      (TcpLayerTopJoin.OpenResolutionRelWithSettle Tcp tcpLaws tcpCfg tcpKey cookieKey s.cx.device_ip_mtu)
      udpPack.Rel₄ (fun _ => True) :=
    { event := fun active => IpEvolvedEv.normal (.setAcquiring4 active)
      ipAcquire := ipNativeEmptyRoutesSixFitRel_acquireStep ipCfg [] [] [] initialSix ipCtor
      ipConfigureEmptySixFit := ipNativeEmptyRoutesSixFitRel_configure_empty_six_fit
      linkLaws := by rw [linkRel]; exact configuredLinkStagedClockLaws R MB linkCfg _ _
      udpSyncBatch := hUdpBatch
      fixedTcp := by
        intro _ _ _ _ related; obtain ⟨_, _, top, _, _, _, _⟩ := related
        exact top.clock_inv.device_mtu_eq
      tcpSync := by simp }
  have media {link log history} (related : linkPack.Rel₁ link log history) :=
    configuredLinkRelForMedium_media (linkRel ▸ related)
  have hIpMtuEq : ∀ {ip : StackEffect.StackIp R MB} {log h},
      IpNativeEmptyRoutesSixFitRel ipCfg [] [] [] initialSix ipCtor ip log h →
      ip.host.config.mtu.val = s.cx.device_ip_mtu.val := by
    intro ip log h rel
    have cfgMtu := (IpNativeEmptyRoutesRel.egressMtu ipStart.1).device.symm.trans initMtu.device
    exact (congrArg UScalar.val ((IpNativeEmptyRoutesRel.egressMtu rel.1).device.trans cfgMtu)).trans ifaceMtu.symm
  have hSock := initial_sockets_of_new tcpLaws.rows udpLaws.rows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedEmptySixFitStagedLive bundle batch.linkLaws (fun _ => True))
    tcpLaws.rows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptySixFitContext_of_iface_new ifaceNew, trivial, Or.inl seed.outerInv⟩
  let receipts := AdmittedPollStepReceipts.of_empty_six_fit_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    batch udpCountInvariant_true tcpLaws.rows udpLaws.rows entries
    (fun rel copy => IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid rel.1 copy)
    hIpMtuEq header_plus_ip_max_le_usize_max configured_ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    (fun before after => (media after).1.trans (media before).1.symm)
    (fun live => (IpNativeEmptyRoutesRel.egressMtu live.1).payload)
    (by
      intro link ip l₁ h₁ l₂ h₂ bare linkLive ipLive
      have nativeBare : s.stack.link.medium = .Ip := (media linkLive).1.symm.trans bare
      have related : configuredLinkRelForMedium linkCfg s.cx.device_ip_mtu s.stack.link.medium link l₁ h₁ :=
        linkRel ▸ linkLive
      rw [nativeBare] at related
      obtain ⟨_, linkDevice, linkNd⟩ := BareIpConfigRel.configured_link_mtus linkMtu related
      have cfgMtu := (IpNativeEmptyRoutesRel.egressMtu ipStart.1).device.symm.trans initMtu.device
      have same := (IpNativeEmptyRoutesRel.egressMtu ipLive.1).device.trans cfgMtu
      rw [linkDevice, linkNd, same]; exact ⟨ifaceMtu, ifaceMtu⟩)
    (fun ethernet related => (media related).2 ethernet)
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      SixFitPublicUdpLifecycleSequence driver tcp udp a b →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedEmptySixFitStagedLive bundle batch.linkLaws (fun _ => True))
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ ctrlOut fin,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedEmptySixFitStagedLive bundle batch.linkLaws (fun _ => True))
          (joinedView s ss initControl) b.ifaceState b.sockets ctrlOut fin := by
    intro a b ctrl j hSeq
    induction hSeq generalizing ctrl j with
    | nil _ => exact fun hInv => ⟨ctrl, j, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      intro hInv
      cases step with
      | addUdp res ran readyAfter ifaceEq _ =>
        have hAddFields : s₂.sockets.tcp = s₁.sockets.tcp ∧ s₂.sockets.udp.udp = s₁.sockets.udp.udp := by
          unfold sockets.SocketSet.add_udp at ran
          obtain ⟨⟨_, us'⟩, hUsAdd, hTail⟩ := Library.bind_ok_inv ran
          obtain ⟨_, hSockEq⟩ := Prod.mk.inj (Library.ok_inj hTail)
          unfold sockets.udp.UdpSockets.add at hUsAdd
          obtain ⟨_, _, hUsAdd⟩ := Library.bind_ok_inv hUsAdd
          obtain ⟨⟨_, _, _⟩, _, hUsAdd⟩ := Library.bind_ok_inv hUsAdd
          obtain ⟨_, hUsEq⟩ := Prod.mk.inj (Library.ok_inj hUsAdd)
          rw [← hSockEq, ← hUsEq]; exact ⟨rfl, rfl⟩
        have hMid := sixFit_udp_stutter_step hInv hAddFields.1 hAddFields.2 readyAfter
        rw [← ifaceEq] at hMid; exact ih hMid
      | udpFacadeStutter tcpEq udpEq readyAfter ifaceEq _ =>
        have hMid := sixFit_udp_stutter_step hInv tcpEq udpEq readyAfter
        rw [← ifaceEq] at hMid; exact ih hMid
      | permitBootstrap h res ran tooBigAfter readyAfter ifaceEq _ =>
        obtain ⟨hTcp, hCase⟩ := socketSet_permit_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
        rcases hCase with hUdpEq | ⟨_, _, _, hCall⟩
        · have hMid := sixFit_udp_stutter_step hInv hTcp hUdpEq readyAfter
          rw [← ifaceEq] at hMid; exact ih hMid
        · have hMid := sixFit_udp_matched_call_step hInv hTcp tooBigAfter readyAfter hCall
          rw [← ifaceEq] at hMid; exact ih hMid
      | endBootstrap h res ran tooBigAfter readyAfter ifaceEq _ =>
        obtain ⟨hTcp, hCase⟩ := socketSet_end_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
        rcases hCase with hUdpEq | ⟨_, _, _, hCall⟩
        · have hMid := sixFit_udp_stutter_step hInv hTcp hUdpEq readyAfter
          rw [← ifaceEq] at hMid; exact ih hMid
        · have hMid := sixFit_udp_matched_call_step hInv hTcp tooBigAfter readyAfter hCall
          rw [← ifaceEq] at hMid; exact ih hMid
      | udpLayerCall now cmd scratch scratch' ans ran tcpEq tooBigAfter readyAfter ifaceEq _ =>
        have hMid := sixFit_udp_matched_call_step hInv tcpEq tooBigAfter readyAfter ran
        rw [← ifaceEq] at hMid; exact ih hMid
      | configure addressing applied sixFit ran _ sockEq =>
        obtain ⟨jMid, hMid, _⟩ := emptySixFit_iface_configure_step batch hInv
          (fun rel copy => IpNativeEmptyRoutesRel.stack_copied_udpSourcesValid rel.1 copy)
          (fun rel => by rw [hInv.startLive.2.1]; exact hIpMtuEq rel) sixFit ran
        exact ih (sockEq.symm ▸ hMid)
      | poll timestamp answer ran =>
        have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
        obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
          admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpLaws.rows
            (fun r => with_addressed_config_api r false) receipts hInv hTrim
        exact ih hMid
  obtain ⟨_, _, hMidInv⟩ := hRun prefixSeq hInitLive
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpLaws.rows
      (fun r => with_addressed_config_api r false) receipts hMidInv hTrim
  have hObs := public_grant_poll_step_observation_iff.1 returned
  have hHist := hFinalLayers.unpacked
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hIpSixRel, _⟩ := hFinalLayers.unpacked
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ipCtor, udpCfgLive, _, udpCount, udpPack,
    linkMtu, linkForm, linkRel, udpForm, udpRel, bundle, controlOut, final, hDevEq,
    ⟨hObs, hObs.toGrantPollStepTrace⟩, hOutInv.startLive.2.2.1, hIpSixRel.1.2, hIpSixRel.2.1,
    hOutInv.related, hOutInv.prior, hFinalLayers, hHist⟩

end SixFitUdpLifecycleSteps

#print axioms SixFitPublicUdpLifecycleSequence.of_emptySixFit
#print axioms public_full_range_udp_lifecycle_then_poll

end StackGlue.Poll
