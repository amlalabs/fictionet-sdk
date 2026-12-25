import StackProofs.Top.Glue.PollNativeEmptyRoutesInductivePrefix

/-! # Empty-route native step receipts, `PollSequence`, and interleaved `configure`/`poll` sequences

Assembles `AdmittedPollStepReceipts` over `AdmittedNativeEmptyRoutesPollLive` and
`AdmittedNativeEmptyRoutesStagedLive`, discharging:
1. `admitted_empty_routes_public_poll_sequence` and
   `admitted_empty_routes_public_poll_first` (direct native `PollSequence`
   and single-poll replays from `InterfaceOf.new` with `EmptyContextRoutes` preserved).
2. `EmptyRoutePublicStep` / `EmptyRoutePublicSequence`: arbitrary interleaved sequences
   of completed empty-route `InterfaceOf.configure` calls (and rejected `false` returns)
   and public `InterfaceOf.poll` calls from `InterfaceOf.new`, preserving
   `AdmittedNativeEmptyRoutesStagedLive`, `EmptyContextRoutes`, `RelatedByRows`, and
   `PollReach`, and recovering full `AdmittedLayerStatesLive`, `Machines.Calls.Joined`,
   and `JoinedPairRecorded` on every subsequent `InterfaceOf.poll`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open LinkLayerState LinkLayerTop LinkEffect
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section EmptyRoutesReceiptsAndSequences

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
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
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem staged_outer_link_medium_eq
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {stack : Stack R MB} {joined : Layers}
    (st : AdmittedStagedOuter bundle linkLaws stack joined)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv}
    (reached : Rel₁ link log history) :
    link.medium = joined.lower.lower.medium := by
  rcases st with stable | ⟨_, _, staged⟩
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, liveLink⟩, _, _⟩, _⟩, _, _⟩ := stable
    exact linkMediumStable liveLink reached
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, stageLink⟩, _, _⟩, _⟩, _, _⟩ := staged
    have hTarget := linkLaws.at_target stageLink
    have hMed := (linkLaws.atTarget_fields stageLink).1
    exact (linkMediumStable hTarget reached).trans hMed

/-- Staged step receipts over `AdmittedNativeEmptyRoutesStagedLive`, preserving
`EmptyContextRoutes` and recovering full `AdmittedOuterChainInv` at the end of every poll. -/
def AdmittedPollStepReceipts.of_empty_routes_staged
    {deviceMtu : U32} {bundleInitial initial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactGrants : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link) :
    AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      bundle (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws) :=
  AdmittedPollStepReceipts.of_staged_recovering_egress
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now point.joined)
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        AdmittedStagedOuter bundle laws.linkLaws point.concrete.ifaceState.stack point.joined)
    (fun live => live.2.2)
    (fun live ran => by
      obtain ⟨_, control, joined, _, _, reached, entry, ready, staged⟩ :=
        emptyRoutes_poll_before_egress_native laws tcpRows udpRows entries live.prior live.related
          live.startLive.1 live.ifaceInvariants live.quiet (fun _ => live.startLive.2.1)
          live.startLive.2.2.1 live.startLive.2.2.2 copyValid ran
      exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, ⟨ready, rfl, staged⟩,
        entry.pathNoticesEmpty⟩)
    (by
      intro start timestamp input control joined udpEmpty tcpIdle live prepared
      have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
        congrArg (fun j : Layers => j.lower.lower) live.related.2
      have media := pollBeforeEgress_medium_and_isIp prepared
      have medium {link log history} (reached : Rel₁ link log history) :
          link.medium = if input.isIp then .Ip else .Ethernet := by
        rw [staged_outer_link_medium_eq live.startLive.2.2.2 linkMediumStable reached,
          exactLink, ← media.1]
        exact media.2.2
      apply admitted_stable_egress_history_of_turn tcpRows udpRows sizeBound (exactGrants input.now)
      intro _ _ _ _ _ _ _ _ cursor _ active returned
      refine admitted_egress_turn_of_active_step tcpRows udpRows ?_ cursor active returned
      intro turn _ _ went cursor nonIdle step
      cases went with
      | Nothing => exact (nonIdle rfl).elim
      | Retry =>
        exact admitted_transport_retry_at_cursor (turn := turn) tcpRows udpRows ipHeaderBound cursor step
      | Full =>
        exact admitted_transport_full_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) cursor step
      | Sent =>
        exact admitted_transport_sent_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) ethCoherent (exactGrants input.now) cursor step)
    (by
      intro start timestamp input _ _ point _ _ related ⟨ready, clock, staged⟩ answer stack dev returned
      obtain ⟨ctrl, j, frame, call, rows, kept, history⟩ :=
        recovering_first_lower_step_of_admitted_staged_outer staged ready related sizeBound
          (deviceTransmitExact_of_exactTxGrant _ (exactGrants input.now)) returned
      exact ⟨ctrl, j, frame, call, rows, kept,
        (lower_step_keeps_ready returned ready.lowerReady).2.trans clock, clock ▸ history⟩)
    (by
      intro start timestamp input _ _ point quiet face set live _ reached related ⟨ready, clock, history⟩ context pulled
      obtain ⟨j, reached, rows, ready, _, _, _, kept, _, _, _, _, _, _, _, staged⟩ :=
        emptyRoutes_staged_outer_pull_phase laws tcpRows udpRows reached related ready
          (fun _ => by rw [context]; exact live.startLive.2.1) (Or.inl history.to_outer) copyValid pulled
      exact ⟨_, j, reached, rows, ready, kept.trans clock, staged⟩)
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨midLive.1.of_closing sameIface sweep, by rw [context]; exact startLive.2.1,
        by rw [context]; exact startLive.2.2.1, Or.inl finalLive.outerInv⟩)

/-- Poll-boundary step receipts over `AdmittedNativeEmptyRoutesPollLive` (for direct
`AdmittedClockPublicPollAssembly` instantiation). -/
def AdmittedPollStepReceipts.of_empty_routes_native
    {deviceMtu : U32} {bundleInitial initial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactGrants : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link) :
    AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      bundle (AdmittedNativeEmptyRoutesPollLive bundle) :=
  AdmittedPollStepReceipts.of_staged_recovering_egress
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now point.joined)
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        AdmittedStagedOuter bundle laws.linkLaws point.concrete.ifaceState.stack point.joined)
    (fun live => live.2.2)
    (fun live ran => by
      obtain ⟨_, control, joined, _, _, reached, entry, ready, staged⟩ :=
        emptyRoutes_poll_before_egress_native laws tcpRows udpRows entries live.prior live.related
          live.startLive.1.1 live.ifaceInvariants live.quiet (fun _ => live.startLive.1.2.1)
          live.startLive.2 (Or.inl live.startLive.1.2.2) copyValid ran
      exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, ⟨ready, rfl, staged⟩,
        entry.pathNoticesEmpty⟩)
    (by
      intro start timestamp input control joined udpEmpty tcpIdle live prepared
      obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, liveLink⟩, _, _⟩, _⟩, _, _⟩ := live.startLive.1.2.2
      have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
        congrArg (fun j : Layers => j.lower.lower) live.related.2
      have media := pollBeforeEgress_medium_and_isIp prepared
      have medium {link log history} (reached : Rel₁ link log history) :
          link.medium = if input.isIp then .Ip else .Ethernet := by
        rw [linkMediumStable liveLink reached, exactLink, ← media.1]
        exact media.2.2
      apply admitted_stable_egress_history_of_turn tcpRows udpRows sizeBound (exactGrants input.now)
      intro _ _ _ _ _ _ _ _ cursor _ active returned
      refine admitted_egress_turn_of_active_step tcpRows udpRows ?_ cursor active returned
      intro turn _ _ went cursor nonIdle step
      cases went with
      | Nothing => exact (nonIdle rfl).elim
      | Retry =>
        exact admitted_transport_retry_at_cursor (turn := turn) tcpRows udpRows ipHeaderBound cursor step
      | Full =>
        exact admitted_transport_full_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) cursor step
      | Sent =>
        exact admitted_transport_sent_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) ethCoherent (exactGrants input.now) cursor step)
    (by
      intro start timestamp input _ _ point _ _ related ⟨ready, clock, staged⟩ answer stack dev returned
      obtain ⟨ctrl, j, frame, call, rows, kept, history⟩ :=
        recovering_first_lower_step_of_admitted_staged_outer staged ready related sizeBound
          (deviceTransmitExact_of_exactTxGrant _ (exactGrants input.now)) returned
      exact ⟨ctrl, j, frame, call, rows, kept,
        (lower_step_keeps_ready returned ready.lowerReady).2.trans clock, clock ▸ history⟩)
    (by
      intro start timestamp input _ _ point quiet face set live _ reached related ⟨ready, clock, history⟩ context pulled
      obtain ⟨j, reached, rows, ready, _, _, _, kept, _, _, _, _, _, _, _, staged⟩ :=
        emptyRoutes_staged_outer_pull_phase laws tcpRows udpRows reached related ready
          (fun _ => by rw [context]; exact live.startLive.1.2.1) (Or.inl history.to_outer) copyValid pulled
      exact ⟨_, j, reached, rows, ready, kept.trans clock, staged⟩)
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨⟨midLive.1.of_closing sameIface sweep, by rw [context]; exact startLive.1.2.1, finalLive.outerInv⟩,
        by rw [context]; exact startLive.2⟩)

/-- Build `AdmittedClockPublicPollAssembly` over `AdmittedNativeEmptyRoutesPollLive`
directly from `InterfaceOf.new`, seeding `EmptyContextRoutes s.cx` automatically. -/
def AdmittedClockPublicPollAssembly.of_empty_routes_live
    {s : iface.InterfaceOf R MB} {ss : Socks}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (receipts : AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      (joinedView s ss initControl) bundle (AdmittedNativeEmptyRoutesPollLive bundle)) :
    AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial bundle where
  live := AdmittedNativeEmptyRoutesPollLive bundle
  seedOuter := seed.outerInv
  initLive := fun ready =>
    ⟨⟨admittedNativePollReady_of_new ifaceNew ready, rfl, seed.outerInv⟩,
      emptyContextRoutes_of_iface_new ifaceNew⟩
  receipts := receipts
  liveToLayers := fun live => admittedLayerStatesLive_of_outerChainInv live.1.2.2

/-- Public native poll sequence over `EmptyRouteConfigBatchLaws` with ZERO `ExactTxGrant`
premise, preserving `EmptyContextRoutes out.ifaceState.cx` and full four-layer histories. -/
theorem admitted_empty_routes_public_poll_sequence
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
    {calls : List (time.Instant × iface.PollResult)} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : PollSequence driver tcp udp ⟨s, dev', ss⟩ calls out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollSequenceObservations driver tcp udp ⟨s, dev', ss⟩ calls out ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesPollLive bundle)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have trimmedNew := (iface_new_trimmed driver address linkSources ports ipv4Ids dev now).trans ifaceNew
  let receipts := AdmittedPollStepReceipts.of_empty_routes_native
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  let assembly := AdmittedClockPublicPollAssembly.of_empty_routes_live trimmedNew seed receipts
  obtain ⟨controlOut, final, devEq, obs, state, rows, reach, live, hist⟩ :=
    admitted_public_poll_sequence_grant_headline tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew assembly seq
  exact ⟨controlOut, final, devEq, obs, state.startLive.2, state, rows, reach, live, hist⟩

/-- One step in an interleaved sequence of empty-route `InterfaceOf.configure` calls
and public `InterfaceOf.poll` calls. -/
inductive EmptyRoutePublicStep
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | configure {before after : State} (addressing : iface.Addressing) (applied : Bool)
      (empty : applied = true → EmptyRouting addressing.routing)
      (ran : iface.InterfaceOf.configure before.ifaceState addressing = ok (applied, after.ifaceState))
      (devEq : after.dev = before.dev) (sockEq : after.sockets = before.sockets) :
      EmptyRoutePublicStep driver tcp udp before after
  | poll {before after : State} (timestamp : time.Instant) (answer : iface.PollResult)
      (ran : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
        ok (answer, after.toTuple)) :
      EmptyRoutePublicStep driver tcp udp before after

/-- Finite interleaved sequence of empty-route `InterfaceOf.configure` and public
`InterfaceOf.poll` calls. -/
inductive EmptyRoutePublicSequence
    (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) :
    State → State → Prop where
  | nil (s : State) : EmptyRoutePublicSequence driver tcp udp s s
  | cons {s₁ s₂ s₃ : State}
      (step : EmptyRoutePublicStep driver tcp udp s₁ s₂)
      (rest : EmptyRoutePublicSequence driver tcp udp s₂ s₃) :
      EmptyRoutePublicSequence driver tcp udp s₁ s₃

/-- Arbitrary interleaved sequences of completed empty-route `InterfaceOf.configure`
calls (and rejected `false` returns) and public `InterfaceOf.poll` calls preserve
`AdmittedNativeEmptyRoutesStagedLive`, `EmptyContextRoutes`, `RelatedByRows`,
`PollReach`, and live `Rel₂ final.lower.upper`. -/
theorem admitted_empty_routes_interleaved_sequence
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ out) :
    ∃ controlOut final,
      dev' = dev ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂, Rel₂ final.lower.upper g₂ h₂ := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl,
      emptyContextRoutes_of_iface_new ifaceNew, Or.inl seed.outerInv⟩
  let receipts := AdmittedPollStepReceipts.of_empty_routes_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hRun : ∀ {a b : State} {ctrl : Control} {j : Layers},
      EmptyRoutePublicSequence driver tcp udp a b →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) a.ifaceState a.sockets ctrl j →
      ∃ ctrlOut fin,
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
          (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
          (joinedView s ss initControl) b.ifaceState b.sockets ctrlOut fin := by
    intro a b ctrl j hSeq
    induction hSeq generalizing ctrl j with
    | nil _ => exact fun hInv => ⟨ctrl, j, hInv⟩
    | @cons s₁ s₂ s₃ step _ ih =>
      intro hInv
      cases step with
      | configure addressing applied empty ran devEq sockEq =>
        obtain ⟨jMid, hMid, _⟩ := emptyRoutes_iface_configure_step laws hInv copyValid empty ran
        have hMid' : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
            (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
            (joinedView s ss initControl) s₂.ifaceState s₂.sockets ctrl jMid := by
          rw [sockEq]; exact hMid
        exact ih hMid'
      | poll timestamp answer ran =>
        have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
        obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
          admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
            (fun r => with_addressed_config_api r false)
            receipts hInv hTrim
        exact ih hMid
  obtain ⟨controlOut, final, hFinal⟩ := hRun seq hInitLive
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [hFinal.related.2]; rfl
  obtain ⟨g₂, h₂, hIpLive⟩ := emptyRoutes_staged_outer_ip_live hFinal.startLive.2.2.2 hIpEq
  exact ⟨controlOut, final, hDevEq, hFinal.startLive.2.2.1, hFinal, hFinal.related, hFinal.prior,
    g₂, h₂, hIpEq.symm ▸ hIpLive⟩

/-- An arbitrary `EmptyRoutePublicSequence` followed by a public `InterfaceOf.poll`
recovers full `AdmittedLayerStatesLive`, `Machines.Calls.Joined`, `JoinedPairRecorded`,
`PublicGrantPollStepObservation`, and `EmptyContextRoutes`. -/
theorem admitted_empty_routes_interleaved_then_poll
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State} {answer : iface.PollResult}
    {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : EmptyRouteConfigBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (prefixSeq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicGrantPollStepObservation driver tcp udp mid out timestamp answer ∧
      EmptyContextRoutes out.ifaceState.cx ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨_, _, devEq, _, hMidInv, _, _, _⟩ :=
    admitted_empty_routes_interleaved_sequence tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws entries copyValid sizeBound ipHeaderBound linkMediumStable
      ipPayloadFits bareIpMtus ethCoherent seed prefixSeq
  let receipts := AdmittedPollStepReceipts.of_empty_routes_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun r => with_addressed_config_api r false)
      receipts hMidInv hTrim
  exact ⟨controlOut, final, devEq, public_grant_poll_step_observation_iff.1 returned,
    hOutInv.startLive.2.2.1, hOutInv.related, hOutInv.prior, hFinalLayers,
    hFinalLayers.unpacked⟩

end EmptyRoutesReceiptsAndSequences

#print axioms AdmittedPollStepReceipts.of_empty_routes_staged
#print axioms AdmittedPollStepReceipts.of_empty_routes_native
#print axioms AdmittedClockPublicPollAssembly.of_empty_routes_live
#print axioms admitted_empty_routes_public_poll_sequence
#print axioms admitted_empty_routes_interleaved_sequence
#print axioms admitted_empty_routes_interleaved_then_poll

end StackGlue.Poll
