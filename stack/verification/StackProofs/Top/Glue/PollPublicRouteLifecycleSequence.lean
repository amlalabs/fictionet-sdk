import StackProofs.Top.Glue.PollPublicRouteLifecyclePrefix
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedReceipts

/-! # Route-capable poll receipts, append/induction laws, and public sequences

Assembles `AdmittedPollStepReceipts.of_route_lifecycle_staged` over
`AdmittedRouteLifecycleStagedLive` and proves:
1. `routeLifecycle_sequence_step_append`: append/induction law over arbitrary
   `PublicRouteSequence` traces from any reachable staged boundary state,
   preserving `InstalledContextRoutes`, `changed = false`, `socketPred`,
   `PollLiveStateByRows`, and producing `PublicRouteSequenceObservations`
   (preserving every accepted route change, refused `configure`, and `poll`
   pre-state and device/socket/trace facts).
2. `admitted_route_lifecycle_sequence_{native_tx,exact_tx}`: full trace from
   `InterfaceOf.new` and `SocketSet.new` over any `PublicRouteSequence`.
3. `admitted_route_lifecycle_then_poll_{native_tx,exact_tx}`: any
   `PublicRouteSequence` from `InterfaceOf.new` followed by a public
   `InterfaceOf.poll`, recovering full `AdmittedLayerStatesLive`,
   `Machines.Calls.Joined`, `JoinedPairRecorded`, and all concrete trace
   observations. -/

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

section RouteLifecycleSequences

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

/-- Staged poll-step receipts over `AdmittedRouteLifecycleStagedLive`, supporting
arbitrary nonempty installed static routes and any `UdpCountInvariant` socket
predicate. -/
def AdmittedPollStepReceipts.of_route_lifecycle_staged
    {deviceMtu : U32} {bundleInitial initial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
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
      Rel₁ link log history → LinkLayerArp.LinkCoherent link) :
    AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      bundle (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred) :=
  AdmittedPollStepReceipts.of_staged_recovering_egress
    (fun _ _ input point =>
      (AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now point.joined) ∧
      socketPred point.concrete.sockets)
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        socketPred point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        AdmittedStagedOuter bundle laws.linkLaws point.concrete.ifaceState.stack point.joined)
    (fun live => live.1.2.2)
    (fun live ran => by
      obtain ⟨_, control, joined, _, _, reached, entry, ready, pred, staged⟩ :=
        routeLifecycle_poll_before_egress_native laws hInvPred tcpRows udpRows entries live.prior
          live.related live.startLive.1 live.ifaceInvariants live.quiet (fun _ => live.startLive.2.1)
          live.startLive.2.2.1 live.startLive.2.2.2 copyValid ran
      exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, ⟨ready, pred, rfl, staged⟩,
        entry.pathNoticesEmpty⟩)
    (by
      intro start timestamp input control joined udpEmpty tcpIdle live prepared
      have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
        congrArg (fun j : Layers => j.lower.lower) live.related.2
      have media := pollBeforeEgress_medium_and_isIp prepared
      have medium {link log history} (reached : Rel₁ link log history) :
          link.medium = if input.isIp then .Ip else .Ethernet := by
        rw [staged_outer_link_medium_eq_sf live.startLive.2.2.2 linkMediumStable reached,
          exactLink, ← media.1]
        exact media.2.2
      have hBase : EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
          (openPollAddressedConfigApi tcp udp deviceMtu false) initial
          (AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now) := by
        apply admitted_stable_egress_history_of_turn tcpRows udpRows sizeBound (exactTx input.now)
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
            (fun _ => ipPayloadFits) (fun _ => bareIpMtus) ethCoherent (exactTx input.now) cursor step
      have hLift := egressHistorySpec_with_udp_count_inv hInvPred hBase
      have hEq : (fun pt : Point => AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now pt ∧
            socketPred pt.concrete.sockets) =
          (fun pt : Point => RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
            (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
              pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
              OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
            socketPred pt.concrete.sockets) := by
        funext pt; exact propext ⟨fun ⟨⟨r, n, c, o⟩, p⟩ => ⟨r, ⟨n, c, o⟩, p⟩, fun ⟨r, ⟨n, c, o⟩, p⟩ => ⟨⟨r, n, c, o⟩, p⟩⟩
      rwa [hEq] at hLift)
    (fun _ _ related ⟨ready, pred, clock, staged⟩ =>
      staged.recovers clock ready related pred sizeBound (exactTx _))
    (by
      intro start timestamp input _ _ point quiet face set live _ reached related ⟨⟨ready, clock, history⟩, pred⟩ context pulled
      obtain ⟨j, reached, rows, ready, pred, _, _, _, kept, _, _, _, _, _, _, _, staged⟩ :=
        routeLifecycle_staged_outer_pull_phase laws hInvPred tcpRows udpRows reached related ready pred
          (fun _ => by rw [context]; exact live.startLive.2.1) (Or.inl history.to_outer) copyValid pulled
      exact ⟨_, j, reached, rows, ready, pred, kept.trans clock, staged⟩)
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨midLive.1.1.of_closing sameIface sweep, by rw [context]; exact startLive.2.1,
        hInvPred midLive.2 (congrArg (·.count) sweep.udpKept), Or.inl finalLive.outerInv⟩)

/-- Induction and append law over any `PublicRouteSequence` starting from any
reachable staged boundary state, preserving `PollLiveStateByRows`,
`InstalledContextRoutes`, `changed = false`, `socketPred`, and producing the
exact ordered `PublicRouteSequenceObservations`. -/
theorem routeLifecycle_sequence_step_append
    {deviceMtu : U32} {bundleInitial initial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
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
    {start out : State} {acts : List PublicRouteAction} {ctrl : Control} {j : Layers}
    (hInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
      initial start.ifaceState start.sockets ctrl j)
    (hInst : InstalledContextRoutes start.ifaceState)
    (hNotChanged : start.ifaceState.changed = false)
    (seq : PublicRouteSequence driver tcp udp start acts out) :
    ∃ ctrlOut final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
        initial out.ifaceState out.sockets ctrlOut final ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      PublicRouteSequenceObservations driver tcp udp start acts out := by
  let receipts := AdmittedPollStepReceipts.of_route_lifecycle_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := initial)
    laws hInvPred tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  induction seq generalizing ctrl j with
  | nil _ => exact ⟨ctrl, j, hInv, hInst, hNotChanged, .nil _⟩
  | @cons s₁ s₂ s₃ act rest step _ ih =>
    cases step with
    | configure addressing applied ran devEq sockEq =>
      obtain ⟨jMid, hMid, hInstMid, hChgMid, hObsHead⟩ :=
        routeLifecycle_iface_configure_step (driver := driver) laws hInv hInst hNotChanged
          copyValid ran devEq sockEq
      obtain ⟨ctrlOut, final, hFin, hInstFin, hChgFin, hObsTail⟩ := ih hMid hInstMid hChgMid
      exact ⟨ctrlOut, final, hFin, hInstFin, hChgFin, .cons hObsHead hObsTail⟩
    | poll timestamp answer ran =>
      have hTrim := poll_trimmed_of_native (start := s₁) (out := s₂) ran
      obtain ⟨ctrlMid, jMid, _, _, hMid, _, _, _⟩ :=
        admitted_public_poll_step_of_receipts (deviceMtu := deviceMtu) tcpRows
          (fun r => with_addressed_config_api r false) receipts hInv hTrim
      obtain ⟨hSame, hCx, hChgMid⟩ := poll_keeps_installed_routes hNotChanged ran
      have hInstMid := hInst.of_same hSame hCx
      have hObsHead := publicRouteStepObservation_of_poll hNotChanged ran
      obtain ⟨ctrlOut, final, hFin, hInstFin, hChgFin, hObsTail⟩ := ih hMid hInstMid hChgMid
      exact ⟨ctrlOut, final, hFin, hInstFin, hChgFin, .cons hObsHead hObsTail⟩

/-- Route-capable public `configure`/`poll` sequence starting from
`InterfaceOf.new` and `SocketSet.new` for any native-TX driver, preserving
`InstalledContextRoutes`, `PublicRouteSequenceObservations`, `socketPred`,
`RelatedByRows`, `PollReach`, `AdmittedRouteLifecycleStagedLive`, and live
`Rel₂ final.lower.upper`. -/
theorem admitted_route_lifecycle_sequence_native_tx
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
    {acts : List PublicRouteAction} {bundleInitial : Layers} {socketPred : Socks → Prop}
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
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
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
    (seq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩ acts out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      socketPred out.sockets ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂, Rel₂ final.lower.upper g₂ h₂ := by
  have hSock := initial_sockets_of_new tcpRows udpRows startTcp installed onDevice startUdp sockNew
  have hReady : PrefixUdp.socketReady udp ss := ⟨hSock.udpCount, hSock.udpNoNamed⟩
  have hInitFacts := iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew
  obtain ⟨hDevEq, _, hInitLive, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
    tcpRows udpRows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew hReady, rfl, hInitPred, Or.inl seed.outerInv⟩
  obtain ⟨controlOut, final, hFinal, hInst, hChg, hObs⟩ :=
    routeLifecycle_sequence_step_append laws hInvPred tcpRows udpRows entries copyValid
      sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
      hInitLive (installedContextRoutes_of_iface_new ifaceNew) hInitFacts.changedFalse seq
  have hIpEq : final.lower.upper = out.ifaceState.stack.ip := by rw [hFinal.related.2]; rfl
  obtain ⟨g₂, h₂, hIpLive⟩ := emptyRoutes_staged_outer_ip_live hFinal.startLive.2.2.2 hIpEq
  exact ⟨controlOut, final, hDevEq, hObs, hInst, hChg, hFinal.startLive.2.2.1,
    hFinal, hFinal.related, hFinal.prior, g₂, h₂, hIpEq.symm ▸ hIpLive⟩

/-- Route-capable public `configure`/`poll` sequence followed by a public
`InterfaceOf.poll` for any native-TX driver, recovering full
`AdmittedLayerStatesLive`, `Machines.Calls.Joined`, `JoinedPairRecorded`,
`InstalledContextRoutes`, and concrete ordered observations including the
closing poll step. -/
theorem admitted_route_lifecycle_then_poll_native_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    {bundleInitial : Layers} {socketPred : Socks → Prop}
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
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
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
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRouteSequenceObservations driver tcp udp ⟨s, dev', ss⟩
        (acts ++ [.poll timestamp answer]) out ∧
      PublicRouteStepObservation driver tcp udp mid (.poll timestamp answer) out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      socketPred out.sockets ∧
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
  obtain ⟨_, _, devEq, hPrefixObs, hMidInst, hMidChg, _, hMidInv, _, _, _⟩ :=
    admitted_route_lifecycle_sequence_native_tx tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws hInvPred hInitPred entries copyValid sizeBound ipHeaderBound
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent seed prefixSeq
  let receipts := AdmittedPollStepReceipts.of_route_lifecycle_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := joinedView s ss initControl)
    laws hInvPred tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  have hTrim := poll_trimmed_of_native (start := mid) (out := out) returned
  obtain ⟨controlOut, final, _, _, hOutInv, _, _, hFinalLayers⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := s.cx.device_ip_mtu) tcpRows
      (fun r => with_addressed_config_api r false) receipts hMidInv hTrim
  obtain ⟨hSame, hCx, hOutChg⟩ := poll_keeps_installed_routes hMidChg returned
  have hLastObs := publicRouteStepObservation_of_poll hMidChg returned
  exact ⟨controlOut, final, devEq, hPrefixObs.snoc hLastObs, hLastObs,
    hMidInst.of_same hSame hCx, hOutChg, hOutInv.startLive.2.2.1,
    hOutInv.related, hOutInv.prior, hFinalLayers, hFinalLayers.unpacked⟩

/-- Exact-TX variant of `admitted_route_lifecycle_sequence_native_tx`. -/
theorem admitted_route_lifecycle_sequence_exact_tx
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
    {acts : List PublicRouteAction} {bundleInitial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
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
    (seq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts out) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩ acts out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      socketPred out.sockets ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
        (joinedView s ss initControl) out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      ∃ g₂ h₂, Rel₂ final.lower.upper g₂ h₂ := by
  obtain ⟨controlOut, final, devEq, obs, hInst, hChg, hPred, hLive, rows, reach, hIp⟩ :=
    admitted_route_lifecycle_sequence_native_tx tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws hInvPred hInitPred entries copyValid sizeBound ipHeaderBound
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent seed seq
  exact ⟨controlOut, final, devEq, obs.toExactTx exactTx, hInst, hChg, hPred, hLive, rows, reach, hIp⟩

/-- Exact-TX variant of `admitted_route_lifecycle_then_poll_native_tx`. -/
theorem admitted_route_lifecycle_then_poll_exact_tx
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now timestamp : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {mid out : State}
    {acts : List PublicRouteAction} {answer : iface.PollResult}
    {bundleInitial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (exactTx : ∀ t, ExactTxGrant driver t)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new Tcp tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey Tcp tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu Tcp tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new Udp udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred) (hInitPred : socketPred ss)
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
    (prefixSeq : PublicRouteSequence driver tcp udp ⟨s, dev', ss⟩ acts mid)
    (returned : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      dev' = dev ∧
      PublicRouteSequenceObservationsExactTx driver tcp udp ⟨s, dev', ss⟩
        (acts ++ [.poll timestamp answer]) out ∧
      PublicRouteStepObservationExactTx driver tcp udp mid (.poll timestamp answer) out ∧
      InstalledContextRoutes out.ifaceState ∧
      out.ifaceState.changed = false ∧
      socketPred out.sockets ∧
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
  obtain ⟨controlOut, final, devEq, obs, lastObs, hInst, hChg, hPred, rows, reach, live, hist⟩ :=
    admitted_route_lifecycle_then_poll_native_tx tcpRows udpRows ifaceNew startTcp installed
      onDevice startUdp sockNew laws hInvPred hInitPred entries copyValid sizeBound ipHeaderBound
      linkMediumStable ipPayloadFits bareIpMtus ethCoherent seed prefixSeq returned
  exact ⟨controlOut, final, devEq, obs.toExactTx exactTx, lastObs.toExactTx exactTx,
    hInst, hChg, hPred, rows, reach, live, hist⟩

end RouteLifecycleSequences

#print axioms AdmittedPollStepReceipts.of_route_lifecycle_staged
#print axioms routeLifecycle_sequence_step_append
#print axioms admitted_route_lifecycle_sequence_native_tx
#print axioms admitted_route_lifecycle_then_poll_native_tx
#print axioms admitted_route_lifecycle_sequence_exact_tx
#print axioms admitted_route_lifecycle_then_poll_exact_tx

end StackGlue.Poll
