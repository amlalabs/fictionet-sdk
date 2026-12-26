import StackProofs.Top.Glue.PollAdmittedClockTransportSent
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! Recover the admitted outer history from the staged Link state at the first lower call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (chainPrepare ifacePrepare linkTakes ipTakes networkTakes transportsTakes)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackHeadlineJoin (ipUpRouted)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ Q₃ A₃ Q₄ A₄ : Type}
variable {a₃ : Api (fictionet_layer_tcp.Tcp TM B G C O) Q₃ A₃}
variable {a₄ : Api (fictionet_layer_udp.Udp UM U P Rows Addr) Q₄ A₄}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ Q₃ A₃} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ → List (PollTcpEv Q₃ A₃) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄} {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ Q₄ A₄} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List (PollUdpEv Q₄ A₄) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "udpRowOps" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Bundle" =>
  AdmittedClockJoinedBundle R MB tcp udp a₃ a₄
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial

/-- The same four-layer history, allowing Link's native clock to lag the target
recorded during prefix configuration. -/
def AdmittedOuterChainInvAtLinkStage (bundle : Bundle)
    (linkLaws : LinkStagedClockLaws R MB Rel₁) (target : U64) (j : Layers) : Prop :=
  let _ := bundle
  ∃ history, ChainInv (networkTakes R MB) (transportsTakes Tcp Udp)
    (Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv linkTakes (ipTakes R MB)
        (fun link h => ∃ log, linkLaws.Stage link target log h)
        (fun ip h => ∃ log, Rel₂ ip log h)))
    (PairInv ipUpRouted (fun t h => ∃ log, Rel₃ t log h) (fun u h => ∃ log, Rel₄ u log h))
    j history

/-- A prefix can retain ordinary admitted history or a staged Link view whose
target clock is reachable at the next lower call. -/
def AdmittedStagedOuter (bundle : Bundle)
    (linkLaws : LinkStagedClockLaws R MB Rel₁) (stack : Stack R MB) (j : Layers) : Prop :=
  AdmittedOuterChainInv bundle j ∨
    ∃ target, target.val ≤ stack.last_now.val ∧ AdmittedOuterChainInvAtLinkStage bundle linkLaws target j

theorem AdmittedOuterChainInvAtLinkStage.of_outer
    {bundle : Bundle} {linkLaws : LinkStagedClockLaws R MB Rel₁} {j : Layers}
    (outer : AdmittedOuterChainInv bundle j) :
    AdmittedOuterChainInvAtLinkStage bundle linkLaws j.lower.lower.now j := by
  obtain ⟨H, net, trans, ⟨source, ⟨h₁, h₂, ⟨g₁, link⟩, ip, paired, rest⟩, same⟩, up, keep⟩ := outer
  exact ⟨H, net, trans, ⟨source, ⟨h₁, h₂, ⟨g₁, linkLaws.of_rel link⟩, ip, paired, rest⟩, same⟩,
    up, keep⟩

theorem AdmittedOuterChainInvAtLinkStage.at_target
    {bundle : Bundle} {linkLaws : LinkStagedClockLaws R MB Rel₁} {target : U64} {j : Layers}
    (staged : AdmittedOuterChainInvAtLinkStage bundle linkLaws target j) :
    AdmittedOuterChainInv bundle (joinedWithLinkStage linkLaws j target) := by
  obtain ⟨H, net, trans, ⟨source, ⟨h₁, h₂, ⟨g₁, link⟩, ip, paired, rest⟩, same⟩, up, keep⟩ := staged
  exact ⟨H, net, trans, ⟨source, ⟨h₁, h₂, ⟨g₁, linkLaws.at_target link⟩, ip, paired, rest⟩, same⟩,
    up, keep⟩

theorem AdmittedStagedOuter.to_stage
    {bundle : Bundle} {linkLaws : LinkStagedClockLaws R MB Rel₁} {stack : Stack R MB} {j : Layers}
    (staged : AdmittedStagedOuter bundle linkLaws stack j)
    (link : j.lower.lower = stack.link) (clock : stack.link.now.val ≤ stack.last_now.val) :
    ∃ target, target.val ≤ stack.last_now.val ∧ AdmittedOuterChainInvAtLinkStage bundle linkLaws target j := by
  rcases staged with stable | lagged
  · exact ⟨j.lower.lower.now, by rw [link]; exact clock, AdmittedOuterChainInvAtLinkStage.of_outer stable⟩
  · exact lagged

/-- Recover all four admitted histories at the exact first lower writeback. The
native prepare bridge moves the proof view to Link's target before replaying
the actual step. The receipt starts at the original native point. -/
theorem recovering_first_lower_step_of_admitted_staged_outer
    {bundle : Bundle} {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {point : Point} {now : time.Instant} {answer : iface.Went} {stack : Stack R MB} {dev : D}
    (staged : AdmittedStagedOuter bundle linkLaws point.concrete.ifaceState.stack point.joined)
    (ready : AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets)
    (related : RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (deviceExact : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (answer, stack, dev)) :
    ∃ control joined frame,
      let next : Point :=
        ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp Udp point answer frame next ∧
      RelatedByRows rowOps next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      AdmittedNativePollReady udp next.concrete.ifaceState next.concrete.sockets ∧
      OuterChainInvAtIpCeiling bundle point.concrete.ifaceState.stack.last_now next.joined := by
  have linkEq : point.joined.lower.lower = point.concrete.ifaceState.stack.link := by
    rw [related.2]; rfl
  obtain ⟨target, targetBound, atStage⟩ := staged.to_stage linkEq ready.lowerReady.linkClock
  have reached : target.val ≤ (callNow point.concrete.ifaceState.stack.last_now).val := by
    rw [(callNow_eq_of_le_max_instant_ms ready.lastNowLeMax).2]
    exact targetBound
  have liveAtTarget := AdmittedOuterChainInvAtLinkStage.at_target atStage
  obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, linkStage⟩, _, _, _⟩, _⟩, _, _⟩ := atStage
  rw [linkEq] at linkStage
  let before := point.concrete.ifaceState.stack
  let shiftedStack : Stack R MB := { before with link := linkLaws.atTarget before.link target }
  let shifted : Point :=
    { point with
      concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack := shiftedStack } }
      joined := joinedWithLinkStage linkLaws point.joined target }
  have shiftedRelated : RelatedByRows rowOps shifted.concrete.ifaceState shifted.concrete.sockets
      shifted.control shifted.joined :=
    ⟨related.1, congrArg (fun j : Layers => joinedWithLinkStage linkLaws j target) related.2⟩
  have linkFields := linkLaws.atTarget_fields linkStage
  have targetClock := linkLaws.atTarget_clock linkStage
  have shiftedReady : AdmittedNativePollReady udp shifted.concrete.ifaceState shifted.concrete.sockets :=
    ⟨ready.socketsReady,
      ⟨by dsimp only [shifted, shiftedStack, before]
          rw [linkFields.2.1, linkFields.2.2.1]
          exact ready.lowerReady.linkDue,
        by dsimp only [shifted, shiftedStack, before]; rw [targetClock]; exact targetBound,
        ready.lowerReady.ipClock⟩,
      ready.lastNowLeMax, ready.udpSources.of_cache_eq rfl rfl⟩
  have shiftedStep : iface.egress.InterfaceOf.lower_step driver shiftedStack now point.concrete.dev =
      ok (answer, stack, dev) := by
    have sameStep : iface.egress.InterfaceOf.lower_step driver before now point.concrete.dev =
        iface.egress.InterfaceOf.lower_step driver shiftedStack now point.concrete.dev := by
      unfold iface.egress.InterfaceOf.lower_step
      rw [linkLaws.prepare_lower_bridge linkStage reached]
    exact sameStep.symm.trans step
  have cap := Nat.lt_of_le_of_lt ready.lastNowLeMax max_instant_lt_u64_max
  have ceiling : OuterChainInvAtIpCeiling bundle before.last_now shifted.joined := by
    apply OuterChainInvAtIpCeiling.of_outer_of_cap liveAtTarget _ cap
    have ipEq := congrArg (fun j : Layers => j.lower.upper) related.2
    change point.joined.lower.upper.host.now.val ≤ _
    rw [ipEq]
    exact ready.lowerReady.ipClock
  obtain ⟨control, joined, frame, shiftedCall, rows, nextReady, nextOuter⟩ :=
    lower_step_replay_of_admitted_native_live (before := shifted) shiftedReady ceiling shiftedRelated
      sizeBound deviceExact shiftedStep
  let next : Point :=
    ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
  change LowerCall driver now Tcp Udp shifted answer frame next at shiftedCall
  have prepareLinkEq : linkTakes.LayerInst.prepare point.joined.lower.lower before.last_now =
      linkTakes.LayerInst.prepare shifted.joined.lower.lower before.last_now := by
    change linkTakes.LayerInst.prepare point.joined.lower.lower before.last_now =
      linkTakes.LayerInst.prepare (linkLaws.atTarget point.joined.lower.lower target) before.last_now
    rw [linkEq]
    exact linkLaws.prepare_bridge linkStage reached
  have chainEq : chainPrepare R MB point.joined.lower before.last_now =
      chainPrepare R MB shifted.joined.lower before.last_now := by
    unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [prepareLinkEq]
    rfl
  have ifaceEq : ifacePrepare Tcp Udp R MB point.joined before.last_now =
      ifacePrepare Tcp Udp R MB shifted.joined before.last_now := by
    unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    have networkEq := chainEq
    change (networkTakes R MB).LayerInst.prepare point.joined.lower before.last_now =
      (networkTakes R MB).LayerInst.prepare shifted.joined.lower before.last_now at networkEq
    rw [networkEq]
    rfl
  have actual : LowerCall driver now Tcp Udp point answer frame next := by
    cases shiftedCall with
    | idle _ prepared upper pending device =>
      exact .idle step (chainEq.trans prepared) upper pending device
    | denied _ network prepared size tx empty writeback =>
      exact .denied step (chainEq.trans network) (ifaceEq.trans prepared) size tx empty writeback
    | sent _ network prepared size tx grant emit send =>
      exact .sent step (chainEq.trans network) (ifaceEq.trans prepared) size tx grant emit send
  exact ⟨control, joined, frame, actual, rows, nextReady, nextOuter⟩

/-- The first lower call from a staged point leads to the stable history of the poll at `tick`. -/
theorem AdmittedStagedOuter.recovers
    {bundle : Bundle} {linkLaws : LinkStagedClockLaws R MB Rel₁} {point : Point} {now : time.Instant} {tick : U64}
    {socketPred : Sockets → Prop}
    (staged : AdmittedStagedOuter bundle linkLaws point.concrete.ifaceState.stack point.joined)
    (clock : point.concrete.ifaceState.stack.last_now = tick)
    (ready : AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets)
    (related : RelatedByRows rowOps point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (pred : socketPred point.concrete.sockets)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max) (exactGrant : ExactTxGrant driver now) :
    LowerRecovers driver now tcp udp (fun next =>
      RelatedByRows rowOps next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
        (AdmittedNativePollReady udp next.concrete.ifaceState next.concrete.sockets ∧
          next.concrete.ifaceState.stack.last_now = tick ∧ OuterChainInvAtIpCeiling bundle tick next.joined) ∧
        socketPred next.concrete.sockets) point := by
  intro answer stack dev step
  obtain ⟨control, joined, frame, call, rows, kept, history⟩ :=
    recovering_first_lower_step_of_admitted_staged_outer staged ready related sizeBound
      (deviceTransmitExact_of_exactTxGrant _ exactGrant) step
  exact ⟨control, joined, frame, call, rows, ⟨kept,
    (lower_step_keeps_ready step ready.lowerReady).2.trans clock, clock ▸ history⟩, pred⟩

/-- A pull phase under the settings of `deviceMtu` keeps the staged history, the readiness of the interface and
`socketPred`. -/
abbrev PullKeepsStaged (bundle : Bundle) (linkLaws : LinkStagedClockLaws R MB Rel₁) (deviceMtu : U32) (initial : Layers)
    (socketPred : Sockets → Prop) : Prop :=
  ∀ {s next : iface.InterfaceOf R MB} {ss after : Sockets} {control : Control} {joined : Layers} {quiet : Bool},
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joined →
    RelatedByRows rowOps s ss control joined → AdmittedNativePollReady udp s ss → socketPred ss →
    s.cx.device_ip_mtu = deviceMtu → AdmittedStagedOuter bundle linkLaws s.stack joined →
    iface.InterfaceOf.pull_phase tcp udp s ss = ok (quiet, next, after) →
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial final ∧
      RelatedByRows rowOps next after control final ∧ AdmittedNativePollReady udp next after ∧ socketPred after ∧
      next.stack.last_now = s.stack.last_now ∧ AdmittedStagedOuter bundle linkLaws next.stack final

/-- Build native admitted receipts from the staged prefix and the native driver and media laws.
The first lower call and closing sweep supply their histories directly. -/
def AdmittedPollStepReceipts.of_native_staged_egress
    {deviceMtu : U32} {initial : Layers}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
    {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
      List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
    {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
    {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
      List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
    {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (tcpRows : RowsLawful rowOps)
    (udpRows : RowsLawful
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactGrants : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (prefixByRows : ∀ {start : State} {timestamp : time.Instant} {control : Control} {joined : Layers}
      {input : Input},
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedNativePollLive bundle deviceMtu) initial
        start.ifaceState start.sockets control joined →
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ controlEntry joinedEntry,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joinedEntry ∧
        RelatedByRows rowOps input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
        PollIfaceInvariants input.state.ifaceState ∧
        (AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
          AdmittedStagedOuter bundle linkLaws input.state.ifaceState.stack joinedEntry) ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none)
    (pullByRows : PullKeepsStaged bundle linkLaws deviceMtu initial fun _ => True)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    : AdmittedPollStepReceipts driver tcp udp
      (openPollAddressedConfigApi tcp udp deviceMtu false) initial
      bundle (AdmittedNativePollLive bundle deviceMtu) :=
  AdmittedPollStepReceipts.of_staged_recovering_egress
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now point.joined)
    (fun _ _ input point =>
      AdmittedNativePollReady udp point.concrete.ifaceState point.concrete.sockets ∧
        point.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
        AdmittedStagedOuter bundle linkLaws point.concrete.ifaceState.stack point.joined)
    (fun live => live.2.2)
    (fun live ran => by
      obtain ⟨control, joined, reached, rows, inv, ⟨ready, staged⟩, quiet⟩ := prefixByRows live ran
      exact ⟨control, joined, reached, rows, inv, ⟨ready, rfl, staged⟩, quiet⟩)
    (by
      intro start timestamp input control joined udpEmpty tcpIdle live prepared
      obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, liveLink⟩, _, _⟩, _⟩, _, _⟩ := live.startLive.2.2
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
      obtain ⟨j, reached, rows, ready, -, kept, staged⟩ := pullByRows reached related ready trivial
        (by rw [context]; exact live.startLive.2.1) (Or.inl history.to_outer) pulled
      exact ⟨_, j, reached, rows, ready, kept.trans clock, staged⟩)
    (fun startLive context midLive _ _ _ sweep sameIface _ _ finalLive =>
      ⟨midLive.1.of_closing sameIface sweep, by rw [context]; exact startLive.2.1, finalLive.outerInv⟩)

#print axioms AdmittedOuterChainInvAtLinkStage.of_outer
#print axioms AdmittedOuterChainInvAtLinkStage.at_target
#print axioms AdmittedStagedOuter.to_stage
#print axioms recovering_first_lower_step_of_admitted_staged_outer
#print axioms AdmittedPollStepReceipts.of_native_staged_egress

end StackGlue.Poll
