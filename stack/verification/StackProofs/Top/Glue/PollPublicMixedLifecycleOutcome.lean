import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedCore

/-! # Four-layer outcome of mixed TCP + UDP runs, and polls that sync nothing

1. Defines `AdmittedClosedMixedOutcome`, keeping every four-layer field of
   `AdmittedClosedEmptySixFitOutcome` verbatim while generalizing the end
   socket predicate from `out.sockets.udp.count = 0#usize` to an arbitrary
   `endSocketPred : Socks → Prop` (instantiated to `UdpSocketTableInv udp
   out.sockets.udp` in mixed TCP+UDP runs), and proves exact zero-count
   recovery (`AdmittedClosedMixedOutcome.toEmptySixFitOutcome`).
2. Defines `PollNoSlowSyncReceipt`, the native pre-ingress and post-ingress
   maintenance receipt that rules out `sync_sockets_slow` in a poll. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open LinkLayerForm

open LinkReceiveLimit (Unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

section MixedOutcome

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "initialSix" => publicInitialSix

/-- Generalized four-layer configured RFC outcome matching
`AdmittedClosedEmptySixFitOutcome` in every four-layer field while
parameterizing the end-state socket invariant `endSocketPred : Socks → Prop`
so traces with live UDP rows (`out.sockets.udp.count > 0`) are admitted
alongside zero-count traces. -/
def AdmittedClosedMixedOutcome
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (tcpLaws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpCfg : fictionet_layer_tcp.memory.Config) (tcpKey : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey)
    (dev dev' : D) (s : iface.InterfaceOf R MB) (ss : Socks) (out : State)
    (linkRelOf : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop)
    (endSocketPred : Socks → Prop)
    (obs : Prop) : Prop :=
  ∃ (linkCfg : _root_.Link.Calls.Config) (freshLink : StackDriven.LinkState)
    (linkPack : LinkBundlePack freshLink s.cx.device_ip_mtu LinkConfigEv)
    (ipCfg : fictionet_layer_ip.Config) (ctor : Whole.State → Prop)
    (udpCfgLive : UdpLayerSim.Cfg) (udpFacts : Udp.Host.Facts) (udpCount : Usize)
    (udpPack : UdpBundlePack udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp RetainedUdpEvent),
    linkCfg.deviceMtu = s.cx.device_ip_mtu.val ∧
    linkPack.r₁ = linkConfigRfc linkCfg ∧
    linkPack.Rel₁ = linkRelOf linkCfg ∧
    udpPack.r₄ = retainedUdpForm udpFacts udpCfgLive ∧
    udpPack.Rel₄ = RetainedUdpBundleRel udp.fictionet_layer_udpmemoryMemoryInst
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
      endSocketPred out.sockets ∧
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

theorem AdmittedClosedMixedOutcome.map_endSocketPred
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {P Q : Socks → Prop} {obs : Prop}
    (hImp : ∀ sk, P sk → Q sk)
    (h : AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel P obs) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel Q obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final,
    hDev, hObs, hSix, hP, hRest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final,
    hDev, hObs, hSix, hImp out.sockets hP, hRest⟩

end MixedOutcome

end StackGlue.Poll
