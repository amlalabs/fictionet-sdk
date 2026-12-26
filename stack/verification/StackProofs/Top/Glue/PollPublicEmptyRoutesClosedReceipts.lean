import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedPrefix
import StackProofs.Top.Glue.PollNativeEmptyRoutesInductiveSequence

/-! # Empty-route six-fit receipts, `PollSequence`, and interleaved `configure`/`poll` sequences

Assembles `AdmittedPollStepReceipts` over `AdmittedEmptySixFitPollLive` and
`AdmittedEmptySixFitStagedLive`, carrying any `UdpCountInvariant` socket
predicate (in particular `ss.udp.count = 0#usize` for zero-UDP-premise
discharges, or `True` for general configured runs) through every phase of
`InterfaceOf.poll` and `InterfaceOf.configure`, for both:
1. arbitrary native-TX drivers (native-TX observations and traces), and
2. exact-TX drivers (exact-TX driver contract →
   `PublicPollSequenceObservations` / `PublicPollStepObservation`, feeding
   `LoopbackStorageSpec` and `FixedLoopbackStorageSpec`). -/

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

section EmptySixFitReceiptsAndSequences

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

private theorem egressCursor_map_inv {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {now : time.Instant} {dev0 : D} {ready : State} {inv₁ inv₂ : Point → Prop}
    (hMap : ∀ pt, inv₁ pt → inv₂ pt)
    (cursor : EgressCursor driver now tcp udp api initial inv₁ dev0 ready) :
    EgressCursor driver now tcp udp api initial inv₂ dev0 ready := by
  cases cursor with
  | exact reach tx live => exact .exact reach tx (hMap _ live)
  | afterLowerIdle reach tx lower sEq iEq lPre lPost =>
    exact .afterLowerIdle reach tx lower sEq iEq (hMap _ lPre) (hMap _ lPost)

private theorem egressCursor_socketPred {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {now : time.Instant} {dev0 : D} {ready : State} {inv : Point → Prop} {socketPred : Socks → Prop}
    (cursor : EgressCursor driver now tcp udp api initial (fun pt => inv pt ∧ socketPred pt.concrete.sockets) dev0 ready) :
    socketPred ready.sockets := by
  cases cursor with
  | exact _ _ live => exact live.2
  | afterLowerIdle _ _ _ _ _ _ livePost => exact livePost.2

/-- Lift any `EgressHistorySpec` to additionally carry any `UdpCountInvariant`
socket predicate (`ss.udp.count = 0#usize` or `True`) across all lower steps,
TCP clock writes, UDP report pulls, quiet rounds, and transport turns. -/
theorem egressHistorySpec_with_udp_count_inv {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}
    {inv : Point → Prop} {socketPred : Socks → Prop}
    (hInvPred : UdpCountInvariant socketPred)
    (base : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial
      (fun pt => inv pt ∧ socketPred pt.concrete.sockets) where
  lowerStep := fun pt ans st dev ⟨hI, hP⟩ hLow => by
    obtain ⟨ctrl, j, out, hCall, hI'⟩ := base.lowerStep pt ans st dev hI hLow
    exact ⟨ctrl, j, out, hCall, hI', hP⟩
  lowerExpire := fun pt ip ⟨hI, hP⟩ ended => by
    obtain ⟨ctrl, j, hReach, hI'⟩ := base.lowerExpire pt ip hI ended
    exact ⟨ctrl, j, hReach, hI', hP⟩
  setTcpNow := fun pt ⟨hI, hP⟩ => ⟨base.setTcpNow pt hI, hInvPred hP rfl⟩
  udpPullAll := fun pt us' ⟨hI, hP⟩ _ hPull => by
    obtain ⟨ctrl', j', hReach, hI'⟩ := base.udpPullAll pt us' hI hPull
    exact ⟨ctrl', j', hReach, hI', hInvPred hP (udp_pull_all_keeps_count udp hPull)⟩
  textWaits := fun pt host ⟨hI, hP⟩ due run => by
    obtain ⟨ctrl', j', hReach, hI'⟩ := base.textWaits pt host hI due run
    exact ⟨ctrl', j', hReach, hI', hInvPred hP rfl⟩
  runTimers := fun pt host ⟨hI, hP⟩ due run => by
    obtain ⟨ctrl', j', hReach, hI'⟩ := base.runTimers pt host hI due run
    exact ⟨ctrl', j', hReach, hI', hInvPred hP rfl⟩
  udpPullAfterIdle := fun pre post us' hLow hS ⟨hI1, hP1⟩ ⟨hI2, hP2⟩ _ hPull => by
    obtain ⟨pre', post', hReach, hLow', hPre, hPost, hS', hI1', hI2'⟩ :=
      base.udpPullAfterIdle pre post us' hLow hS hI1 hI2 hPull
    have hCount := udp_pull_all_keeps_count udp hPull
    have hP1' : socketPred pre'.concrete.sockets := by
      rw [hPre]; exact hInvPred hP1 (by rw [← hS]; exact hCount)
    have hP2' : socketPred post'.concrete.sockets := by
      rw [hPost]; exact hInvPred hP2 hCount
    exact ⟨pre', post', hReach, hLow', hPre, hPost, hS', ⟨hI1', hP1'⟩, ⟨hI2', hP2'⟩⟩
  quietRound := fun cursor elig hQuiet => by
    have hPred := egressCursor_socketPred cursor
    obtain ⟨pt, ops, hConc, hReach, hTx, hI⟩ :=
      base.quietRound (egressCursor_map_inv (fun _ h => h.1) cursor) elig hQuiet
    exact ⟨pt, ops, hConc, hReach, hTx, hI, by rw [hConc]; exact hPred⟩
  turn := fun cursor elig hAct hTurn => by
    have hPred := egressCursor_socketPred cursor
    have hPred' : socketPred _ := hInvPred hPred (turn_keeps_udp_count hTurn)
    have hOut := base.turn (egressCursor_map_inv (fun _ h => h.1) cursor) elig hAct hTurn
    cases hOut with
    | settled notRetry reach tx live => exact .settled notRetry reach tx ⟨live, hPred'⟩
    | retry reach tx handoff liveMid => exact .retry reach tx handoff ⟨liveMid, hPred'⟩

theorem staged_outer_link_medium_eq_sf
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
    exact (linkMediumStable (linkLaws.at_target stageLink) reached).trans
      (linkLaws.atTarget_fields stageLink).1

/-- Staged step receipts over `AdmittedEmptySixFitStagedLive`, preserving
`EmptySixFitContext` and `socketPred` across every poll. -/
def AdmittedPollStepReceipts.of_empty_six_fit_staged
    {deviceMtu : U32} {bundleInitial initial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = deviceMtu.val)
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
      bundle (AdmittedEmptySixFitStagedLive bundle laws.linkLaws socketPred) :=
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
        emptySixFit_poll_before_egress_native laws hInvPred tcpRows udpRows entries live.prior
          live.related live.startLive.1 live.ifaceInvariants live.quiet (fun _ => live.startLive.2.1)
          live.startLive.2.2.1 live.startLive.2.2.2.1
          (fun rel => by rw [live.startLive.2.1]; exact ipMtuEq rel)
          live.startLive.2.2.2.2 copyValid ran
      exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, ⟨ready, pred, rfl, staged⟩,
        entry.pathNoticesEmpty⟩)
    (by
      intro start timestamp input control joined udpEmpty tcpIdle live prepared
      have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
        congrArg (fun j : Layers => j.lower.lower) live.related.2
      have media := pollBeforeEgress_medium_and_isIp prepared
      have medium {link log history} (reached : Rel₁ link log history) :
          link.medium = if input.isIp then .Ip else .Ethernet := by
        rw [staged_outer_link_medium_eq_sf live.startLive.2.2.2.2 linkMediumStable reached,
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
        emptySixFit_staged_outer_pull_phase laws hInvPred tcpRows udpRows reached related ready pred
          (fun _ => by rw [context]; exact live.startLive.2.1) (Or.inl history.to_outer) copyValid pulled
      exact ⟨_, j, reached, rows, ready, pred, kept.trans clock, staged⟩)
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨midLive.1.1.of_closing sameIface sweep, by rw [context]; exact startLive.2.1,
        by rw [context]; exact startLive.2.2.1,
        hInvPred midLive.2 (congrArg (·.count) sweep.udpKept), Or.inl finalLive.outerInv⟩)

/-- Poll-boundary step receipts over `AdmittedEmptySixFitPollLive`. -/
def AdmittedPollStepReceipts.of_empty_six_fit_native
    {deviceMtu : U32} {bundleInitial initial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : EmptySixFitBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ socketPred)
    (hInvPred : UdpCountInvariant socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ipMtuEq : ∀ {ip log h}, Rel₂ ip log h → ip.host.config.mtu.val = deviceMtu.val)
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
      bundle (AdmittedEmptySixFitPollLive bundle socketPred) :=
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
        emptySixFit_poll_before_egress_native laws hInvPred tcpRows udpRows entries live.prior
          live.related live.startLive.1.1 live.ifaceInvariants live.quiet (fun _ => live.startLive.1.2.1)
          live.startLive.2.1 live.startLive.2.2
          (fun rel => by rw [live.startLive.1.2.1]; exact ipMtuEq rel)
          (Or.inl live.startLive.1.2.2) copyValid ran
      exact ⟨control, joined, reached, entry.live.1, entry.ifaceInv, ⟨ready, pred, rfl, staged⟩,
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
        emptySixFit_staged_outer_pull_phase laws hInvPred tcpRows udpRows reached related ready pred
          (fun _ => by rw [context]; exact live.startLive.1.2.1) (Or.inl history.to_outer) copyValid pulled
      exact ⟨_, j, reached, rows, ready, pred, kept.trans clock, staged⟩)
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨⟨midLive.1.1.of_closing sameIface sweep, by rw [context]; exact startLive.1.2.1, finalLive.outerInv⟩,
        by rw [context]; exact startLive.2.1,
        hInvPred midLive.2 (congrArg (·.count) sweep.udpKept)⟩)

/-- Build `AdmittedClockPublicPollAssembly` over `AdmittedEmptySixFitPollLive`
directly from `InterfaceOf.new`, seeding `EmptySixFitContext s.cx`. -/
def AdmittedClockPublicPollAssembly.of_empty_six_fit_live
    {s : iface.InterfaceOf R MB} {ss : Socks}
    {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {dev dev' : D} {now : time.Instant} {bundleInitial : Layers} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (hInitPred : socketPred ss)
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (receipts : AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      (joinedView s ss initControl) bundle (AdmittedEmptySixFitPollLive bundle socketPred)) :
    AdmittedClockPublicPollAssembly driver tcp udp s ss bundleInitial bundle where
  live := AdmittedEmptySixFitPollLive bundle socketPred
  seedOuter := seed.outerInv
  initLive := fun ready =>
    ⟨⟨admittedNativePollReady_of_new ifaceNew ready, rfl, seed.outerInv⟩,
      emptySixFitContext_of_iface_new ifaceNew, hInitPred⟩
  receipts := receipts
  liveToLayers := fun live => admittedLayerStatesLive_of_outerChainInv live.1.2.2

end EmptySixFitReceiptsAndSequences

end StackGlue.Poll
