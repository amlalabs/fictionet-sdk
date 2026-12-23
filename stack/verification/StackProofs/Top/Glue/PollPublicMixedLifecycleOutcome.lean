import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrame
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedCore

/-! # Generalized mixed four-layer outcome, step-local poll sync admission, and `PollFrameInvariant` poll receipts

1. Defines `AdmittedClosedMixedOutcome`, keeping every four-layer field of
   `AdmittedClosedEmptySixFitOutcome` verbatim while generalizing the end
   socket predicate from `out.sockets.udp.count = 0#usize` to an arbitrary
   `endSocketPred : Socks → Prop` (instantiated to `UdpSocketTableInv udp
   out.sockets.udp` in mixed TCP+UDP runs), and proves exact zero-count
   recovery (`AdmittedClosedMixedOutcome.toEmptySixFitOutcome`).
2. Defines `PollNoSlowSyncReceipt` (the native pre-ingress and post-ingress
   maintenance execution receipt ruling out `sync_sockets_slow` after ingress
   and link events) and `MixedPollSyncAdmission` (step-local per-poll sync
   evidence: `zeroNamed`, `emptyTx`, `noSyncTriggered`, or step-local
   `retainedSourceCompatible`).
3. Generalizes `egressHistorySpec`, `pull_phase`, `pollBeforeEgress`, and the
   single-poll step theorem from `UdpCountInvariant` to any
   `PollFrameInvariant udp socketPred`, plus a dedicated zero-`udpSyncBatch`
   branch for `noSyncTriggered`. -/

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

section MixedOutcomeAndSyncAdmission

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

theorem AdmittedClosedMixedOutcome.map_linkRel
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel₁ linkRel₂ : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hEq : ∀ cfg, linkRel₁ cfg = linkRel₂ cfg)
    (h : AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₁ endSocketPred obs) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel₂ endSocketPred obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, rest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel.trans (hEq linkCfg), hUdpForm, hUdpRel, rest⟩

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

/-- Exact specialization recovering `AdmittedClosedEmptySixFitOutcome` whenever
`endSocketPred` implies `out.sockets.udp.count = 0#usize`, preserving every
four-layer history and socket-association field verbatim. -/
theorem AdmittedClosedMixedOutcome.toEmptySixFitOutcome
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {linkRel : _root_.Link.Calls.Config → StackDriven.LinkState → List LinkConfigEv →
      List PollLinkEv → Prop}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hZero : endSocketPred out.sockets → out.sockets.udp.count = 0#usize)
    (h : AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel endSocketPred obs) :
    AdmittedClosedEmptySixFitOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      linkRel obs := by
  obtain ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final,
    hDev, hObs, hSix, hP, hRest⟩ := h
  exact ⟨linkCfg, freshLink, linkPack, ipCfg, ctor, udpCfgLive, udpFacts, udpCount, udpPack,
    hMtu, hForm, hRel, hUdpForm, hUdpRel, bundle, controlOut, final,
    hDev, hObs, hSix, hZero hP, hRest⟩

theorem AdmittedClosedMixedOutcome.of_eth_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (h1280 : 1280 ≤ s.cx.device_ip_mtu.val)
    (h : AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      endSocketPred obs) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (LinkConfigRel cfg)) endSocketPred obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_v6 hEth h1280

theorem AdmittedClosedMixedOutcome.of_eth_disabled_v6
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hEth : s.stack.link.medium = .Ethernet) (hLt : s.cx.device_ip_mtu.val < 1280)
    (h : AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      endSocketPred obs) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (DisabledV6EthConfigRel cfg)) endSocketPred obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_eth_disabled_v6 hEth hLt

theorem AdmittedClosedMixedOutcome.of_bare_ip
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws Tcp}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {dev dev' : D} {s : iface.InterfaceOf R MB} {ss : Socks} {out : State}
    {endSocketPred : Socks → Prop} {obs : Prop}
    (hIp : s.stack.link.medium = .Ip)
    (h : AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => configuredLinkRelForMedium cfg s.cx.device_ip_mtu s.stack.link.medium)
      endSocketPred obs) :
    AdmittedClosedMixedOutcome tcp udp tcpLaws tcpCfg tcpKey cookieKey dev dev' s ss out
      (fun cfg => Unlimited (BareIpConfigRel cfg)) endSocketPred obs :=
  h.map_linkRel fun _ => configuredLinkRelForMedium_bare_ip hIp

/-- Native execution receipt ruling out `InterfaceOf.sync_sockets_slow` both
before ingress (`cfg.stack.config_gen = before.sockets.config_gen`) and in
post-ingress maintenance `pull_phase` (`changed = false ∨
facade.needs_config_sync maintSocks.config_gen maintStack.config_gen = ok false`)
after ingress and link events. -/
def PollNoSlowSyncReceipt
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : State) (timestamp : time.Instant) : Prop :=
  ∀ (isIp : Bool) (now : time.Instant) (timed cfg : iface.InterfaceOf R MB),
    Stack.is_ip_medium before.ifaceState.stack = ok isIp →
    iface.InterfaceOf.advance_time before.ifaceState timestamp = ok (now, timed) →
    (if timed.changed then iface.InterfaceOf.routes_due timed else ok timed) = ok cfg →
    cfg.stack.config_gen = before.sockets.config_gen ∧
    (∀ (preChg : Bool) (preStack : Stack R MB) (preSocks : Socks),
      Stack.poll_maintenance_now (socketUpper tcp udp) cfg.stack
          (clockedSockets before.sockets timed.stack.last_now) =
        ok (preChg, preStack, preSocks) →
      preChg = false ∨ facade.needs_config_sync preSocks.config_gen preStack.config_gen = ok false) ∧
    ∀ (preEmpty : Bool) (preIface : iface.InterfaceOf R MB) (preSocks : Socks)
      (received : Bool) (rxIface : iface.InterfaceOf R MB) (rxDev : D) (rxSocks : Socks)
      (changed : Bool) (maintStack : Stack R MB) (maintSocks : Socks),
      iface.InterfaceOf.pull_phase tcp udp cfg (clockedSockets before.sockets timed.stack.last_now) =
        ok (preEmpty, preIface, preSocks) →
      iface.ingress.InterfaceOf.receive_frames isIp false driver tcp udp preIface now before.dev preSocks =
        ok (received, rxIface, rxDev, rxSocks) →
      Stack.poll_maintenance_now (socketUpper tcp udp) rxIface.stack rxSocks =
        ok (changed, maintStack, maintSocks) →
      changed = false ∨ facade.needs_config_sync maintSocks.config_gen maintStack.config_gen = ok false

private theorem receive_frames_native_of_trimmed {isIp acq : Bool}
    {s : iface.InterfaceOf R MB} {ts : time.Instant} {dev : D} {ss : Socks} {res}
    (h : iface.ingress.InterfaceOf.receive_frames isIp acq (trimmedDriver driver) tcp udp s ts dev ss = ok res) :
    iface.ingress.InterfaceOf.receive_frames isIp acq driver tcp udp s ts dev ss = ok res := by
  have hRun : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {ss0 : Socks} {r0 : Bool} {out},
      ReceiveLoopRun isIp acq (trimmedDriver driver) tcp udp ts s0 d0 ss0 r0 out →
      ReceiveLoopRun isIp acq driver tcp udp ts s0 d0 ss0 r0 out := by
    intro s0 d0 ss0 r0 out hr
    induction hr with
    | stop h0 => exact .stop h0
    | step h1 h2 h3 _ ih => exact .step h1 h2 h3 ih
  exact (receive_frames_loop_iff isIp acq driver tcp udp ts s dev ss false res).2
    (hRun ((receive_frames_loop_iff isIp acq (trimmedDriver driver) tcp udp ts s dev ss false res).1 h))

theorem PollNoSlowSyncReceipt.toTrimmed {before : State} {timestamp : time.Instant}
    (h : PollNoSlowSyncReceipt driver tcp udp before timestamp) :
    PollNoSlowSyncReceipt (trimmedDriver driver) tcp udp before timestamp := by
  intro isIp now timed cfg hIp hAdv hCfg
  obtain ⟨hGen, hPreMaint, hMaint⟩ := h isIp now timed cfg hIp hAdv hCfg
  exact ⟨hGen, hPreMaint, fun preEmp preI preS rec rxI rxD rxS chg mSt mS hPre hRx hM =>
    hMaint preEmp preI preS rec rxI rxD rxS chg mSt mS hPre (receive_frames_native_of_trimmed hRx) hM⟩

/-- Step-local UDP synchronization admission witness for a single actual
`InterfaceOf.poll` call `before` at `timestamp`:
- `zeroNamed`: `before.sockets.udp.count = 0#usize` (recovers zero-count runs),
- `emptyTx`: `UdpAllRowsTxEmpty udp before.sockets.udp.udp` (established at
  every slow sync boundary during this poll even with live UDP rows),
- `noSyncTriggered`: native maintenance receipt `PollNoSlowSyncReceipt` ruling
  out `sync_sockets_slow` both before ingress and after ingress & link events,
- `retainedSourceCompatible`: explicit step-local `QueueSourcesCompatible`
  obligation when a source-changing configuration and surviving queued UDP
  sends actually cross `sync_sockets_slow` at this poll step. -/
inductive MixedPollSyncAdmission
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (before : State) (timestamp : time.Instant) : Prop where
  | zeroNamed (hZero : before.sockets.udp.count = 0#usize) :
      MixedPollSyncAdmission driver tcp udp before timestamp
  | emptyTx (hEmpty : UdpAllRowsTxEmpty udp before.sockets.udp.udp) :
      MixedPollSyncAdmission driver tcp udp before timestamp
  | noSyncTriggered (hNoSync : PollNoSlowSyncReceipt driver tcp udp before timestamp) :
      MixedPollSyncAdmission driver tcp udp before timestamp
  | retainedSourceCompatible
      (hCompat : ∀ (c : Cfg) (facts : Udp.Host.Facts) (n : Usize),
        LayerFactsOf c facts →
        ∀ {s : iface.InterfaceOf R MB} {ss ss' : Socks}
          {log history q tagged addrs uPre uSized uDrained uChecked tMtu
           log' history' q' pending},
          LowerStackReady s.stack → PrefixUdp.socketReady udp ss → StackUdpSourcesValid s.stack →
          UdpConfiguredStable (udpMemOf udp) c facts n ss.udp.udp log history q tagged →
          SyncSocketsSlowSteps tcp udp s ss ss' addrs uPre uSized uDrained uChecked tMtu →
          UdpConfiguredRel (udpMemOf udp) c facts n uDrained log' history' q' pending →
          HasPendingSources (udpMemOf udp) c uDrained q'
            (Machines.Calls.ups (projectUdpHistory history')) n pending
            s.stack.sources.1 s.stack.sources.2 (addressListsOf s.stack.addresses) →
          (∀ p ∈ q'.res.udp.sending, p ∈ q.res.udp.sending) →
          QueueSourcesCompatible
            { cfgWithLive c q'.live with
              s4 := UdpEffect.source4Of s.stack.sources.1 (addressListsOf s.stack.addresses),
              s6 := s.stack.sources.2, addrs := addressListsOf s.stack.addresses }
            q'.res.udp) :
      MixedPollSyncAdmission driver tcp udp before timestamp

theorem MixedPollSyncAdmission.toTrimmed {before : State} {timestamp : time.Instant}
    (h : MixedPollSyncAdmission driver tcp udp before timestamp) :
    MixedPollSyncAdmission (trimmedDriver driver) tcp udp before timestamp := by
  cases h with
  | zeroNamed h0 => exact .zeroNamed h0
  | emptyTx hE => exact .emptyTx hE
  | noSyncTriggered hN => exact .noSyncTriggered hN.toTrimmed
  | retainedSourceCompatible hC => exact .retainedSourceCompatible hC

end MixedOutcomeAndSyncAdmission


end StackGlue.Poll
