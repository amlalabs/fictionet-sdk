import StackProofs.Top.Glue.PollPublicRoutedMixedPrefix

/-! # Routed mixed poll-step dispatch and routing-insensitive socket lifts

Provides the internal routing-strip proof aid for routing-insensitive TCP and
UDP socket operations (carrying the original unstripped interface state through
every public step, including TCP `connect` context updates), unified
`MixedPollSyncAdmission` dispatch (`admitted_routedMixed_poll_step_dispatch`),
and UDP socket lifts over `AdmittedRouteLifecycleStagedLive` with
`UdpSocketTableInv`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section RoutedMixedStepDispatch

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "RMixedBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn Tcp devMtu)
    (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init
local notation "RMixedBundleAt" devMtu:max init:max guard:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn Tcp devMtu)
    (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init guard

/-! ### Internal proof-aid routing strip for routing-insensitive socket calls -/

private def stripRoutingCx (cx : iface.context.Context) : iface.context.Context :=
  { cx with addressing := { cx.addressing with routing :=
      { cx.addressing.routing with routes4_len := 0#usize, routes6_len := 0#usize } } }

private def stripRoutingIface (s : iface.InterfaceOf R MB) : iface.InterfaceOf R MB :=
  { s with cx := stripRoutingCx s.cx }

private theorem stripRoutingCx_empty (cx : iface.context.Context) :
    EmptyContextRoutes (stripRoutingCx cx) :=
  ⟨rfl, rfl⟩

/-- `TcpSockets.connect` reads only `cx.addressing.{v4, n4, v6, n6}`,
`cx.device_ip_mtu`, and `cx.ports` (never `cx.addressing.routing`), so
stripping static route lengths yields the exact same return and stripped
output context. -/
private theorem tcpSockets_connect_stripRouting
    {ts ts' : sockets.tcp.TcpSockets TM TE B G C O}
    {h : sockets.TcpHandle} {cx cx' : iface.context.Context}
    {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (ran : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote ep = ok (res, ts', cx')) :
    sockets.tcp_calls.TcpSockets.connect tcp ts h (stripRoutingCx cx) remote ep =
      ok (res, ts', stripRoutingCx cx') := by
  have hDraw : ∀ {p : U16} {cx1 : iface.context.Context},
      iface.context.Context.draw_port cx = ok (p, cx1) →
      iface.context.Context.draw_port (stripRoutingCx cx) = ok (p, stripRoutingCx cx1) := by
    intro p cx1 hd
    unfold iface.context.Context.draw_port at hd ⊢
    obtain ⟨⟨port, ports'⟩, hEp, hd⟩ := Library.bind_ok_inv hd
    simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    change Std.bind (ephemeral_port cx.ports) _ = _
    rw [hEp, Std.bind_ok]; rfl
  unfold sockets.tcp_calls.TcpSockets.connect at ran ⊢
  obtain ⟨r, hr, ran⟩ := Library.bind_ok_inv ran
  rw [hr, Std.bind_ok]
  cases r with
  | Err _ =>
    dsimp only at ran ⊢
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Library.ok_inj ran)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl
  | Ok at_ =>
    dsimp only at ran ⊢
    obtain ⟨st, hst, ran⟩ := Library.bind_ok_inv ran
    rw [hst, Std.bind_ok]
    obtain ⟨b, hb, ran⟩ := Library.bind_ok_inv ran
    rw [hb, Std.bind_ok]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran ⊢
      obtain ⟨rfl, rfl, rfl⟩ := ran; exact ⟨rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at ran ⊢
      obtain ⟨r1, hr1, ran⟩ := Library.bind_ok_inv ran
      have hr1' : sockets.tcp_calls.active_ends (stripRoutingCx cx) remote ep = ok r1 := hr1
      rw [hr1', Std.bind_ok]
      obtain ⟨cf, hcf, ran⟩ := Library.bind_ok_inv ran
      rw [hcf, Std.bind_ok]
      cases cf with
      | Break residual =>
        dsimp only at ran ⊢
        obtain ⟨r2, hr2, ran⟩ := Library.bind_ok_inv ran
        rw [hr2, Std.bind_ok]
        obtain ⟨rfl, h2⟩ := Prod.mk.inj (Library.ok_inj ran)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl
      | Continue val =>
        rcases val with ⟨source, drawn⟩
        dsimp only at ran ⊢
        obtain ⟨⟨cx1, port⟩, hcx, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        have hcx' : (if drawn = true then do
              let (i1, cx2) ← iface.context.Context.draw_port (stripRoutingCx cx)
              ok (cx2, i1)
            else ok (stripRoutingCx cx, ep.port)) = ok (stripRoutingCx cx1, port) := by
          cases drawn with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hcx ⊢
            obtain ⟨rfl, rfl⟩ := hcx; exact ⟨rfl, rfl⟩
          | true =>
            simp only [↓reduceIte] at hcx ⊢
            obtain ⟨⟨i1, cx2⟩, hd, hcx⟩ := Library.bind_ok_inv hcx
            simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hcx
            obtain ⟨rfl, rfl⟩ := hcx
            rw [hDraw hd, Std.bind_ok]; rfl
        change Std.bind (if drawn = true then do
              let (i1, cx2) ← iface.context.Context.draw_port (stripRoutingCx cx)
              ok (cx2, i1)
            else ok (stripRoutingCx cx, ep.port)) _ = _
        rw [hcx', Std.bind_ok]
        change Std.bind _ _ = _
        obtain ⟨b1, hb1, ran⟩ := Library.bind_ok_inv ran
        rw [hb1, Std.bind_ok]
        obtain ⟨self1, hs1, ran⟩ := Library.bind_ok_inv ran
        rw [hs1, Std.bind_ok]
        obtain ⟨i1, hi1, ran⟩ := Library.bind_ok_inv ran
        have hi1' : iface.context.Context.impl.device_ip_mtu (stripRoutingCx cx1) = ok i1 := hi1
        rw [hi1', Std.bind_ok]
        obtain ⟨t, ht, ran⟩ := Library.bind_ok_inv ran
        rw [ht, Std.bind_ok]
        obtain ⟨⟨r2, self2⟩, hoa, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        rw [hoa, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
        cases r2 with
        | Ok nm =>
          dsimp only at ran ⊢
          obtain ⟨le, hle, ran⟩ := Library.bind_ok_inv ran
          rw [hle, Std.bind_ok]
          obtain ⟨self3, hfin, ran⟩ := Library.bind_ok_inv ran
          rw [hfin, Std.bind_ok]
          obtain ⟨rfl, h2⟩ := Prod.mk.inj (Library.ok_inj ran)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl
        | Err te =>
          dsimp only at ran ⊢
          cases te <;> (
            dsimp only at ran ⊢
            obtain ⟨rfl, h2⟩ := Prod.mk.inj (Library.ok_inj ran)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; rfl)

/-- Lift `AdmittedRouteLifecycleStagedLive` to `AdmittedNativeEmptyRoutesStagedLive`
on `stripRoutingIface s` as an internal proof aid for routing-insensitive socket
operations. -/
theorem routedMixed_live_to_empty_aid
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws)
      initial (stripRoutingIface s) ss control joined :=
  PollLiveStateByRows.of_parts live.related live.prior
    ⟨live.ifaceInvariants.lastNowLeMax, live.ifaceInvariants.clockMicros, live.ifaceInvariants.linkDue⟩
    live.quiet
    ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
        live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
      live.startLive.2.1, stripRoutingCx_empty s.cx, live.startLive.2.2.2⟩

/-- Restore `AdmittedRouteLifecycleStagedLive` on the original unstripped
interface `s` after a routing-insensitive socket operation. -/
theorem routedMixed_live_of_empty_aid
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedNativeEmptyRoutesStagedLive bundle linkLaws)
      initial (stripRoutingIface s) ss control joined)
    (hPred : socketPred ss) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined :=
  PollLiveStateByRows.of_parts live.related live.prior
    ⟨live.ifaceInvariants.lastNowLeMax, live.ifaceInvariants.clockMicros, live.ifaceInvariants.linkDue⟩
    live.quiet
    ⟨⟨live.startLive.1.socketsReady, live.startLive.1.lowerReady,
        live.startLive.1.lastNowLeMax, live.startLive.1.udpSources⟩,
      live.startLive.2.1, hPred, live.startLive.2.2.2⟩

/-- Lift `TcpSockets.connect` directly on the unstripped interface `s` (carrying
the real `cx'` update into `{ s with cx := cx' }`) while preserving
`AdmittedRouteLifecycleStagedLive`, `cx'.addressing`, and `cx'.device_ip_mtu`. -/
theorem public_routedMixed_tcp_connect_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpRows : RowsLawful TcpRows)
    (fixedTcp : ∀ {st l h}, Rel₃ st l h → st.device_mtu = deviceMtu)
    {s : iface.InterfaceOf R MB} {ss : Socks} {ts' : sockets.tcp.TcpSockets TM TE B G C O}
    {cx' : iface.context.Context} {control : Control}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (v6Adm : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device deviceMtu)
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hPred : socketPred { ss with tcp := ts' })
    (ran : sockets.tcp_calls.TcpSockets.connect tcp ss.tcp h s.cx remote ep = ok (res, ts', cx')) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
        (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred)
        initial { s with cx := cx' } { ss with tcp := ts' } control final := by
  have hStrip := tcpSockets_connect_stripRouting ran
  obtain ⟨final, hOut⟩ := public_tcp_connect_preserves_live (bundle := bundle) tcpRows fixedTcp v6Adm
    (routedMixed_live_to_empty_aid live) hStrip
  exact ⟨final, routedMixed_live_of_empty_aid hOut hPred⟩

/-! ### Unified `MixedPollSyncAdmission` dispatch -/

/-- Unified single-poll step theorem dispatching all four
`MixedPollSyncAdmission` witnesses (`zeroNamed`, `emptyTx`, `noSyncTriggered`,
`retainedSourceCompatible`) over `AdmittedRouteLifecycleStagedLive`,
`UdpConfiguredStableRel`, and any `PollFrameInvariant udp socketPred`. -/
theorem admitted_routedMixed_poll_step_dispatch
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {bundleInitial initial joined : Layers} {deviceMtu : U32}
    {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃
      (udpConfiguredForm facts c) UdpLayerTop.udpPullReading Udp.maxLength
      (UdpConfiguredStableRel Udp c facts n) al₄ ev₄ bundleInitial}
    (lawsNoSync : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
      (UdpConfiguredStableRel Udp c facts n) (fun _ => False))
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws Udp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpAddresses : UdpAddressesLawful udp)
    (layerFacts : LayerFactsOf c facts)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws socketPred)
      initial start.ifaceState start.sockets control joined)
    (syncAdm : MixedPollSyncAdmission driver tcp udp start timestamp)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle lawsNoSync.linkLaws socketPred)
        initial out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  refine admitted_routedMixed_poll_step_from_prefix hInvPred tcpRows udpLaws.rows sizeBound ipHeaderBound
    exactTx linkMediumStable ipPayloadFits bareIpMtus ethCoherent stateInv (fun {input} prepared => ?_) returned
  cases syncAdm with
  | zeroNamed hZero =>
    let P : Socks → Prop := fun sk => socketPred sk ∧ sk.udp.count = 0#usize
    have hPInv : PollFrameInvariant udp P :=
      hInvPred.and (PollFrameInvariant.of_udpCountInvariant udpCountInvariant_zero_named)
    let lawsZ : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
        (UdpConfiguredStableRel Udp c facts n) P :=
      { event := lawsNoSync.event, ipAcquire := lawsNoSync.ipAcquire,
        ipConfigure := lawsNoSync.ipConfigure, ipCommitReadback := lawsNoSync.ipCommitReadback,
        linkLaws := lawsNoSync.linkLaws, fixedTcp := lawsNoSync.fixedTcp, tcpSync := lawsNoSync.tcpSync,
        udpSyncBatch := fun low sock ⟨src, _, hZ⟩ live ran =>
          stagedUdpSyncBatchStep_of_zero_named udpLaws udpAddresses layerFacts low sock ⟨src, hZ⟩ live ran }
    obtain ⟨c', f', rch, rel, invI, rdy, hPOut, stOut, qOut⟩ :=
      routedMixed_poll_before_egress_with_sync lawsZ hPInv tcpRows udpLaws.rows entries
        stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
        (fun _ => stateInv.startLive.2.1) ⟨stateInv.startLive.2.2.1, hZero⟩
        stateInv.startLive.2.2.2 copyValid prepared
    exact ⟨c', f', rch, rel, invI, rdy, hPOut.1, stOut, qOut⟩
  | emptyTx hEmpty =>
    let P : Socks → Prop := fun sk => socketPred sk ∧ UdpAllRowsTxEmpty udp sk.udp.udp
    have hPInv : PollFrameInvariant udp P :=
      hInvPred.and (PollFrameInvariant.of_allRowsTxEmpty udp)
    let lawsE : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
        (UdpConfiguredStableRel Udp c facts n) P :=
      { event := lawsNoSync.event, ipAcquire := lawsNoSync.ipAcquire,
        ipConfigure := lawsNoSync.ipConfigure, ipCommitReadback := lawsNoSync.ipCommitReadback,
        linkLaws := lawsNoSync.linkLaws, fixedTcp := lawsNoSync.fixedTcp, tcpSync := lawsNoSync.tcpSync,
        udpSyncBatch := fun low sock ⟨src, _, hE⟩ live ran =>
          stagedUdpSyncBatchStep_of_empty_tx udpLaws udpAddresses layerFacts low sock ⟨src, hE⟩ live ran }
    obtain ⟨c', f', rch, rel, invI, rdy, hPOut, stOut, qOut⟩ :=
      routedMixed_poll_before_egress_with_sync lawsE hPInv tcpRows udpLaws.rows entries
        stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
        (fun _ => stateInv.startLive.2.1) ⟨stateInv.startLive.2.2.1, hEmpty⟩
        stateInv.startLive.2.2.2 copyValid prepared
    exact ⟨c', f', rch, rel, invI, rdy, hPOut.1, stOut, qOut⟩
  | noSyncTriggered hNoSync =>
    exact routedMixed_poll_before_egress_no_sync lawsNoSync hInvPred tcpRows udpLaws.rows entries
      stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
      stateInv.startLive.2.2.1 stateInv.startLive.2.2.2 copyValid hNoSync prepared
  | retainedSourceCompatible hCompat =>
    let lawsC : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃
        (UdpConfiguredStableRel Udp c facts n) socketPred :=
      { event := lawsNoSync.event, ipAcquire := lawsNoSync.ipAcquire,
        ipConfigure := lawsNoSync.ipConfigure, ipCommitReadback := lawsNoSync.ipCommitReadback,
        linkLaws := lawsNoSync.linkLaws, fixedTcp := lawsNoSync.fixedTcp, tcpSync := lawsNoSync.tcpSync,
        udpSyncBatch := fun low sock ⟨src, _⟩ ⟨log, stable⟩ ran => by
          obtain ⟨events, reports, kept, _⟩ :=
            sync_sockets_slow_preserves_evolved_udp_survivors udpLaws layerFacts stable
              (fun _ wrote => udpAddresses _ _ _ wrote)
              (fun state => src.targetCfgOk state.body.sim.config.cfg_ok.min_receive_buffer)
              (fun state hSteps hRel' hPend hSub =>
                hCompat c facts n layerFacts low sock src state hSteps hRel' hPend hSub)
              initControl ran
          exact ⟨reports, log ++ events, kept⟩ }
    exact routedMixed_poll_before_egress_with_sync lawsC hInvPred tcpRows udpLaws.rows entries
      stateInv.prior stateInv.related stateInv.startLive.1 stateInv.ifaceInvariants stateInv.quiet
      (fun _ => stateInv.startLive.2.1) stateInv.startLive.2.2.1
      stateInv.startLive.2.2.2 copyValid prepared

/-! ### UDP socket lifts over `AdmittedRouteLifecycleStagedLive` -/

theorem public_routedMixed_udp_stutter_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hTcp : ss'.tcp = ss.tcp) (hUdp : ss'.udp.udp = ss.udp.udp)
    (hReady : PrefixUdp.socketReady udp ss') (hPred : socketPred ss') :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss' control joined :=
  routedMixed_live_of_empty_aid
    (pollLiveState_udp_stutter_step (routedMixed_live_to_empty_aid live) hTcp hUdp hReady) hPred

theorem public_routedMixed_udp_matched_call_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control} {now : U64}
    {cmd : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8)}
    {scratch scratch' : Slice U8}
    {ans : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
      fictionet_interface_datagrams.IcmpMessage)}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (hTcp : ss'.tcp = ss.tcp) (hTooBig : ss'.udp.udp.too_big = none)
    (hReady : PrefixUdp.socketReady udp ss') (hPred : socketPred ss')
    (hCall : Udp.call Udp ss.udp.udp now cmd scratch = ok (ans, ss'.udp.udp, scratch')) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss' control
      { joined with upper := { joined.upper with second := ss'.udp.udp } } :=
  routedMixed_live_of_empty_aid
    (pollLiveState_udp_matched_call_step (routedMixed_live_to_empty_aid live) hTcp hTooBig hReady hCall) hPred

theorem public_routedMixed_udp_add_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {res : core.result.Result sockets.UdpHandle sockets.Full}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined)
    (ran : sockets.SocketSet.add_udp tcp udp ss = ok (res, ss')) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss' control joined := by
  obtain ⟨hUdp, hTcp, _, hInv', _⟩ := socketSet_add_udp_spec entries live.startLive.2.2.1 ran
  exact public_routedMixed_udp_stutter_preserves_live live hTcp hUdp (hInv'.toSocketReady (_tcp := tcp)) hInv'

theorem public_routedMixed_udp_permit_bootstrap_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (udpRows : RowsLawful UdpRows)
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.udp.BootstrapError}
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined)
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ∃ final, PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss' control final := by
  obtain ⟨hTcp, _, _, hTooBigEq, _, hInv'⟩ :=
    socketSet_permit_ipv4_bootstrap_preserves_tableInv udpRows live.startLive.2.2.1 ran
  have hTooBig : ss'.udp.udp.too_big = none := hTooBigEq.trans live.quiet.2
  obtain ⟨_, hCase⟩ := socketSet_permit_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
  rcases hCase with hSame | ⟨_, _, _, hCall⟩
  · exact ⟨joined, public_routedMixed_udp_stutter_preserves_live live hTcp hSame
      (hInv'.toSocketReady (_tcp := tcp)) hInv'⟩
  · exact ⟨_, public_routedMixed_udp_matched_call_preserves_live live hTcp hTooBig
      (hInv'.toSocketReady (_tcp := tcp)) hInv' hCall⟩

theorem public_routedMixed_udp_end_bootstrap_preserves_live
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : RMixedBundleAt deviceMtu bundleInitial headerGuard} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {ss ss' : Socks} {control : Control}
    {h : sockets.UdpHandle} {res : core.result.Result Unit sockets.InvalidHandle}
    (hNz : h.tag ≠ 0#u64)
    (live : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss control joined)
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss h = ok (res, ss')) :
    ∃ final, PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
      initial s ss' control final := by
  obtain ⟨hTcp, _, _, hTooBigEq, _, hInv'⟩ :=
    socketSet_end_ipv4_bootstrap_preserves_tableInv udpRows entries live.startLive.2.2.1 hNz ran
  have hTooBig : ss'.udp.udp.too_big = none := hTooBigEq.trans live.quiet.2
  obtain ⟨_, hCase⟩ := socketSet_end_ipv4_bootstrap_eq_udp_call 0#u64 (Slice.new U8) ran
  rcases hCase with hSame | ⟨_, _, _, hCall⟩
  · exact ⟨joined, public_routedMixed_udp_stutter_preserves_live live hTcp hSame
      (hInv'.toSocketReady (_tcp := tcp)) hInv'⟩
  · exact ⟨_, public_routedMixed_udp_matched_call_preserves_live live hTcp hTooBig
      (hInv'.toSocketReady (_tcp := tcp)) hInv' hCall⟩

end RoutedMixedStepDispatch

#print axioms routedMixed_live_to_empty_aid
#print axioms routedMixed_live_of_empty_aid
#print axioms public_routedMixed_tcp_connect_preserves_live
#print axioms admitted_routedMixed_poll_step_dispatch
#print axioms public_routedMixed_udp_stutter_preserves_live
#print axioms public_routedMixed_udp_matched_call_preserves_live
#print axioms public_routedMixed_udp_add_preserves_live
#print axioms public_routedMixed_udp_permit_bootstrap_preserves_live
#print axioms public_routedMixed_udp_end_bootstrap_preserves_live

end StackGlue.Poll
