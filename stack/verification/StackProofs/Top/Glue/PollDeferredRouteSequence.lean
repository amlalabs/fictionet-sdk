import StackProofs.Top.Glue.PollPublicRouteLifecycleSequence
import StackProofs.Top.Glue.PollDeferredRouteTrace

/-! # Deferred-route staged sequence replay over `AdmittedRouteLifecycleStagedLive`

Reuses `RouteLifecycleBatchLaws`, `AdmittedRouteLifecycleStagedLive`,
`routeLifecycle_staged_outer_stack_configure`, and
`AdmittedPollStepReceipts.of_route_lifecycle_staged` to replay arbitrary
`PublicDeferredRouteSequence` traces (interleaved immediate `configure`,
deferred `set_addressing`, and native `poll` calls) without requiring
`changed = false` on entry, discharging `stack_configure_native_readback`
automatically at every commit point to produce six-branch
`PublicDeferredRouteSequenceObservations` on the original driver. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open IpLayerQueue
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.Tx (ipMem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section DeferredRouteSequenceReplay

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
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Any `InterfaceOf.configure` call (accepted or refused, regardless of
prior `changed` bit) preserves `PollLiveStateByRows` over
`AdmittedRouteLifecycleStagedLive`. -/
theorem deferredRoute_iface_configure_step
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred lawSocketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    (laws : RouteLifecycleBatchLaws R MB tcp udp deviceMtu false Rel₁ Rel₂ Rel₃ Rel₄ lawSocketPred)
    {s after : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {addressing : iface.Addressing} {applied : Bool}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred) initial s ss control joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ran : iface.InterfaceOf.configure s addressing = ok (applied, after)) :
    ∃ final,
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred) initial after ss control final := by
  cases applied with
  | false =>
    have hEq := iface_configure_false_eq ran
    subst hEq
    exact ⟨joined, stateInv⟩
  | true =>
    unfold iface.InterfaceOf.configure at ran
    obtain ⟨⟨b, stack⟩, wrote, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran; cases (Library.ok_pair_inj ran).1
    | true =>
      simp only [↓reduceIte] at ran
      cases (Library.ok_pair_inj ran).2
      let sAddr : iface.InterfaceOf R MB := { s with cx := { s.cx with addressing } }
      have hRelAddr : RelatedByRows TcpRows sAddr ss control joined := stateInv.related
      have hReadyStack := stack_configure_keeps_ready wrote stateInv.startLive.1.lowerReady
      have hFields := (stack_configure_return_fields wrote).2 rfl
      obtain ⟨current, reached, rows, upperEq, _⟩ :=
        routes_applied_reaches_in_addressed_config_by_rows stateInv.prior hRelAddr wrote
      have linkEq : joined.lower.lower = s.stack.link := by rw [stateInv.related.2]; rfl
      have ipEq : joined.lower.upper = s.stack.ip := by rw [stateInv.related.2]; rfl
      have currentEq : current =
          { joined with lower := { joined.lower with lower := stack.link, upper := stack.ip } } := by
        have turn := (stack_configure_factor wrote).2.2.2.1
        have rowsEq : current.upper.first.rows = joined.upper.first.rows := by rw [upperEq]
        rw [rows.2, hRelAddr.2]; simp [joinedView, withTcpRows, turn, rowsEq, sAddr]
      have staged := routeLifecycle_staged_outer_stack_configure laws linkEq ipEq
        stateInv.startLive.1.lowerReady.linkClock wrote stateInv.startLive.2.2.2
      rw [← currentEq] at staged
      obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live staged (by rw [currentEq])
      have sources := stateInv.startLive.1.udpSources.configure wrote (fun same copied => by
        rw [← same] at ipLive; exact copyValid ipLive copied)
      have maxBound : stack.last_now ≤ facade.MAX_INSTANT_MS :=
        hReadyStack.2.symm ▸ stateInv.ifaceInvariants.lastNowLeMax
      have clockMicros : fictionet_core.clock.micros_to_ms s.now.micros = ok stack.last_now := by
        rw [hReadyStack.2]; exact stateInv.ifaceInvariants.clockMicros
      have invAfter : PollIfaceInvariants { sAddr with stack := stack, changed := false } :=
        ⟨maxBound, clockMicros, hFields.2.2.1⟩
      have readyAfter : AdmittedNativePollReady udp { sAddr with stack := stack, changed := false } ss :=
        ⟨stateInv.startLive.1.socketsReady, hReadyStack.1, maxBound, sources⟩
      exact ⟨current, PollLiveStateByRows.of_parts rows reached invAfter stateInv.quiet
        ⟨readyAfter, stateInv.startLive.2.1, stateInv.startLive.2.2.1, staged⟩⟩

/-- Any native `InterfaceOf.set_addressing` call preserves `PollLiveStateByRows`
over `AdmittedRouteLifecycleStagedLive` with the exact same reached joined state. -/
theorem deferredRoute_iface_set_addressing_step
    {headerGuard : Option (StackDriven.IpState R MB → Prop)}
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {s after : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {addressing : iface.Addressing}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial s ss control joined)
    (ran : iface.InterfaceOf.set_addressing s addressing = ok after) :
    PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle linkLaws socketPred) initial after ss control joined := by
  obtain ⟨hEq, _, _, _, _, _, _⟩ := iface_set_addressing_exact ran
  subst hEq
  exact PollLiveStateByRows.of_parts stateInv.related stateInv.prior
    ⟨stateInv.ifaceInvariants.lastNowLeMax, stateInv.ifaceInvariants.clockMicros,
      stateInv.ifaceInvariants.linkDue⟩
    stateInv.quiet
    ⟨⟨stateInv.startLive.1.socketsReady, stateInv.startLive.1.lowerReady,
      stateInv.startLive.1.lastNowLeMax, stateInv.startLive.1.udpSources⟩,
      stateInv.startLive.2.1, stateInv.startLive.2.2.1, stateInv.startLive.2.2.2⟩

/-- Replay any `PublicDeferredRouteSequence` from a live staged state,
preserving `PollLiveStateByRows` over `AdmittedRouteLifecycleStagedLive` and
producing the full six-branch `PublicDeferredRouteSequenceObservations` on the
original driver (with zero `ExactTxGrant` premise). -/
theorem admitted_deferred_route_sequence_replay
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
    (ipReadback : ∀ {ip log history},
      Rel₂ ip log history → IpNativeLiveBounds ip ∧ ∃ frames, Owes (ipMem R MB) ip.host.icmp frames)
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
    {start out : State} {acts : List PublicDeferredRouteAction}
    {control : Control} {joined : Layers}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
      initial start.ifaceState start.sockets control joined)
    (seq : PublicDeferredRouteSequence driver tcp udp start acts out) :
    ∃ controlOut final,
      PublicDeferredRouteSequenceObservations driver tcp udp start acts out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
        initial out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial final ∧
      socketPred out.sockets ∧
      ∃ g₂ h₂, Rel₂ final.lower.upper g₂ h₂ := by
  let receipts := AdmittedPollStepReceipts.of_route_lifecycle_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := initial)
    laws hInvPred tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  induction seq generalizing control joined with
  | nil s =>
    have hIpEq : joined.lower.upper = s.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
    obtain ⟨g₂, h₂, hIp⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 hIpEq
    exact ⟨control, joined, .nil s, stateInv, stateInv.related, stateInv.prior,
      stateInv.startLive.2.2.1, g₂, h₂, by rwa [hIpEq]⟩
  | @cons s₁ s₂ s₃ act rest step _ ih =>
    have hIpEq : joined.lower.upper = s₁.ifaceState.stack.ip := by rw [stateInv.related.2]; rfl
    obtain ⟨_, _, hIpLive⟩ := emptyRoutes_staged_outer_ip_live stateInv.startLive.2.2.2 hIpEq
    obtain ⟨hBounds, frames, hOwed⟩ := ipReadback hIpLive
    have hHeadObs := public_deferred_route_step_observation_of_step hBounds hOwed step
    cases step with
    | configure addressing applied ran devEq sockEq =>
      obtain ⟨midJ, midState⟩ := deferredRoute_iface_configure_step laws stateInv copyValid ran
      rw [← sockEq] at midState
      obtain ⟨cOut, fin, tailObs, finState, finRows, finReach, finPred, finIp⟩ := ih midState
      exact ⟨cOut, fin, .cons hHeadObs tailObs, finState, finRows, finReach, finPred, finIp⟩
    | setAddressing addressing ran devEq sockEq =>
      have midState := deferredRoute_iface_set_addressing_step stateInv ran
      rw [← sockEq] at midState
      obtain ⟨cOut, fin, tailObs, finState, finRows, finReach, finPred, finIp⟩ := ih midState
      exact ⟨cOut, fin, .cons hHeadObs tailObs, finState, finRows, finReach, finPred, finIp⟩
    | poll timestamp answer ran =>
      obtain ⟨cMid, jMid, _, _, midState, _, _, _⟩ :=
        admitted_public_poll_step_of_receipts (deviceMtu := deviceMtu) tcpRows
          (fun r => with_addressed_config_api r false) receipts stateInv
          (poll_trimmed_of_native (start := s₁) (out := s₂) ran)
      obtain ⟨cOut, fin, tailObs, finState, finRows, finReach, finPred, finIp⟩ := ih midState
      exact ⟨cOut, fin, .cons hHeadObs tailObs, finState, finRows, finReach, finPred, finIp⟩

/-- Replay any `PublicDeferredRouteSequence` followed by a real `InterfaceOf.poll`
from a live staged state, returning BOTH the chronological six-branch
observations AND the full unpacked four-layer `AdmittedLayerStatesLive`,
`Machines.Calls.Joined`, and `JoinedPairRecorded` invariants at the end of the
poll. -/
theorem admitted_deferred_route_sequence_then_poll_replay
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
    (ipReadback : ∀ {ip log history},
      Rel₂ ip log history → IpNativeLiveBounds ip ∧ ∃ frames, Owes (ipMem R MB) ip.host.icmp frames)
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
    {start mid out : State} {acts : List PublicDeferredRouteAction}
    {timestamp : time.Instant} {answer : iface.PollResult}
    {control : Control} {joined : Layers}
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
      initial start.ifaceState start.sockets control joined)
    (seq : PublicDeferredRouteSequence driver tcp udp start acts mid)
    (polled : iface.InterfaceOf.poll driver tcp udp mid.ifaceState timestamp mid.dev mid.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicDeferredRouteSequenceObservations driver tcp udp start acts mid ∧
      PublicDeferredRouteStepObservation driver tcp udp mid (.poll timestamp answer) out ∧
      PublicDeferredRouteSequenceObservations driver tcp udp start
        (acts ++ [.poll timestamp answer]) out ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedRouteLifecycleStagedLive bundle laws.linkLaws socketPred)
        initial out.ifaceState out.sockets controlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets controlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial final ∧
      socketPred out.sockets ∧
      AdmittedLayerStatesLive bundle final ∧
      ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
        Rel₁ final.lower.lower g₁ h₁ ∧ Rel₂ final.lower.upper g₂ h₂ ∧
        Rel₃ final.upper.first g₃ h₃ ∧ Rel₄ final.upper.second g₄ h₄ ∧
        Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
        JoinedPairRecorded ipLessonCall ipLessonAnswer r₂ rd₂ r₃ rd₃ r₄ rd₄ ipUpRouted
          final.upper.first_number final.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  obtain ⟨cMid, jMid, preObs, midState, _, _, _, _, _, midIp⟩ :=
    admitted_deferred_route_sequence_replay laws hInvPred tcpRows udpRows entries copyValid
      ipReadback sizeBound ipHeaderBound linkMediumStable ipPayloadFits bareIpMtus ethCoherent
      stateInv seq
  have hMidIpEq : jMid.lower.upper = mid.ifaceState.stack.ip := by rw [midState.related.2]; rfl
  rw [hMidIpEq] at midIp
  obtain ⟨hBounds, frames, hOwed⟩ := ipReadback midIp
  have hPollObs := public_deferred_route_step_observation_of_step hBounds hOwed
    (.poll timestamp answer polled)
  let receipts := AdmittedPollStepReceipts.of_route_lifecycle_staged
    (driver := trimmedDriver driver) (bundle := bundle) (initial := initial)
    laws hInvPred tcpRows udpRows entries copyValid sizeBound ipHeaderBound
    (fun t => trimmedDriver_exactTxGrant driver t)
    linkMediumStable ipPayloadFits bareIpMtus ethCoherent
  obtain ⟨cOut, fin, _, _, finState, _, _, finLive⟩ :=
    admitted_public_poll_step_of_receipts (deviceMtu := deviceMtu) tcpRows
      (fun r => with_addressed_config_api r false) receipts midState
      (poll_trimmed_of_native (start := mid) (out := out) polled)
  exact ⟨cOut, fin, preObs, hPollObs, preObs.append (.cons hPollObs (.nil _)),
    finState, finState.related, finState.prior, finState.startLive.2.2.1, finLive, finLive.unpacked⟩

end DeferredRouteSequenceReplay

#print axioms deferredRoute_iface_configure_step
#print axioms deferredRoute_iface_set_addressing_step
#print axioms admitted_deferred_route_sequence_replay
#print axioms admitted_deferred_route_sequence_then_poll_replay

end StackGlue.Poll
