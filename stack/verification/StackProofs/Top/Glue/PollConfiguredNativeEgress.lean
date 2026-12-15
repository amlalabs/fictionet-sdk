import StackProofs.Top.Glue.PollConfiguredNativePrefix
import StackProofs.Top.Glue.PollRecoveringEgressHistory
import StackProofs.Top.Glue.PollConfiguredNetworkHistory

/-! # Recovering first-lower step and local-outer stable egress history

Connects `poll_before_egress_native_admitted` into `egress_loop_history_of_recovering_lower`
with zero global `extract`:
1. `recovering_first_lower_step_of_stagedOuter`: replays the first `InterfaceOf.lower_step`
   from `StagedOuter`, unconditionally recovering `OuterChainInv bundle` and `LayerStatesLive`.
2. `stable_egress_history_of_local_outer`: builds `EgressHistorySpec` over
   `pollAddressedTransportApi (openPollApi ...)` by re-anchoring local cursors at each point's
   `OuterChainInv` (zero global `extract`, zero unrestricted route/sync premises).
3. `egress_loop_native_admitted_recovers`: feeds both into `egress_loop_history_of_recovering_lower`
   and embeds the egress segment back into `openPollAddressedConfigApi`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open fictionet_layer_link (MIN_FRAME)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes transportsTakes linkTakes ipLayer chainPrepare ifacePrepare)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeEgress

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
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
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
private abbrev BoundedReady (R MB : Usize) (stack : Stack R MB) : Prop :=
  LowerStackReady stack ∧ stack.last_now ≤ facade.MAX_INSTANT_MS

/-- Local-outer addressed-transport extraction from any `OuterChainInv` seed
(zero route/sync/acquire premises). -/
theorem layerStatesLive_of_egress_only_from
    {bundleInitial start final : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (seed : OuterChainInv bundle start)
    (run : PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu)) start final) :
    LayerStatesLive bundle final :=
  layerStatesLive_of_reach_addressed_transport_of
    (fun ran outer => (layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv outer) ran).outerInv)
    run seed

/-- First native `InterfaceOf.lower_step` from `StagedOuter` unconditionally
produces exact `LowerCall`, `RelatedByRows`, and full `OuterChainInv` /
`LayerStatesLive` at the post-step writeback. -/
theorem recovering_first_lower_step_of_stagedOuter
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {point : Point} {went : iface.Went} {stack : Stack R MB} {dev : D}
    (staged : StagedOuter bundle linkLaws point.concrete.ifaceState.stack point.joined)
    (related : RelatedByRows TcpRows point.concrete.ifaceState point.concrete.sockets point.control point.joined)
    (ready : LowerStackReady point.concrete.ifaceState.stack)
    (lastMax : point.concrete.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (exactDevice : DeviceTransmitExact driver point.concrete.dev now)
    (step : iface.egress.InterfaceOf.lower_step driver point.concrete.ifaceState.stack now
      point.concrete.dev = ok (went, stack, dev)) :
    ∃ control joined frame,
      let next : Point :=
        ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
      LowerCall driver now Tcp Udp point went frame next ∧
      RelatedByRows TcpRows next.concrete.ifaceState next.concrete.sockets next.control next.joined ∧
      LayerStatesLive bundle next.joined := by
  have hLinkEq : point.joined.lower.lower = point.concrete.ifaceState.stack.link := by
    rw [related.2]; rfl
  obtain ⟨targetClock, hTargetLe, hStage⟩ := staged.to_stage hLinkEq ready.linkClock
  have hCallEq : Machines.callNow point.concrete.ifaceState.stack.last_now =
      point.concrete.ifaceState.stack.last_now :=
    (callNow_eq_of_le_max_instant_ms lastMax).2
  have hReachT : targetClock.val ≤ (Machines.callNow point.concrete.ifaceState.stack.last_now).val := by
    rw [hCallEq]; exact hTargetLe
  obtain ⟨hOuterT, hLiveT⟩ := hStage.at_target_outerChainInv
  obtain ⟨_, _, _, ⟨_, ⟨_, _, ⟨_, hL⟩, _, _, _⟩, _⟩, _, _⟩ := hStage
  rw [hLinkEq] at hL
  let s := point.concrete.ifaceState.stack
  let atTarget : Stack R MB := { s with link := linkLaws.atTarget s.link targetClock }
  let shifted : Point :=
    { point with
      concrete := { point.concrete with ifaceState := { point.concrete.ifaceState with stack := atTarget } }
      joined := joinedWithLinkStage linkLaws point.joined targetClock }
  have shiftedRelated : RelatedByRows TcpRows shifted.concrete.ifaceState shifted.concrete.sockets
      shifted.control shifted.joined :=
    ⟨related.1, congrArg (fun l : Layers => joinedWithLinkStage linkLaws l targetClock) related.2⟩
  have hFields := linkLaws.atTarget_fields hL
  have hClkAt : (linkLaws.atTarget s.link targetClock).now = targetClock := linkLaws.atTarget_clock hL
  have readyShifted : LowerStackReady atTarget :=
    ⟨by dsimp only [atTarget, s]; rw [hFields.2.1, hFields.2.2.1]; exact ready.linkDue,
     by dsimp only [atTarget, s]; rw [hClkAt]; exact hTargetLe,
     ready.ipClock⟩
  have stepEq : iface.egress.InterfaceOf.lower_step driver s now point.concrete.dev =
      iface.egress.InterfaceOf.lower_step driver atTarget now point.concrete.dev := by
    unfold iface.egress.InterfaceOf.lower_step
    rw [linkLaws.prepare_lower_bridge hL hReachT]
  have stepShifted : iface.egress.InterfaceOf.lower_step driver atTarget now point.concrete.dev =
      ok (went, stack, dev) := stepEq.symm.trans step
  obtain ⟨_, _, _, ⟨_, ⟨linkHistory, ipHistory, ⟨linkLog, linkLive⟩, ⟨ipLog, ipLive⟩, _⟩, _⟩, _, _⟩ := hOuterT
  obtain ⟨control, joined, frame, fromShifted, rows⟩ := lower_step_replay_of_network_live
    (bundle := bundle) (point := shifted) ⟨linkLog, linkHistory, linkLive⟩ ⟨ipLog, ipHistory, ipLive⟩
    shiftedRelated readyShifted sizeBound exactDevice stepShifted
  let next : Point :=
    ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
  change LowerCall driver now Tcp Udp shifted went frame next at fromShifted
  have schedulerReach : PollReach tcp udp (openPollApi tcp udp deviceMtu) shifted.joined next.joined := by
    by_cases idle : went = .Nothing
    · subst went
      cases fromShifted with
      | idle native prepared upper pending device =>
        exact lower_idle_reaches .start (.idle native prepared upper pending device)
    · exact lower_transmit_reaches .start fromShifted idle
  have live := layerStatesLive_of_schedule_from hLiveT schedulerReach
  have hPrepLinkEq : linkTakes.LayerInst.prepare point.joined.lower.lower s.last_now =
      linkTakes.LayerInst.prepare shifted.joined.lower.lower s.last_now := by
    change linkTakes.LayerInst.prepare point.joined.lower.lower s.last_now =
      linkTakes.LayerInst.prepare (linkLaws.atTarget point.joined.lower.lower targetClock) s.last_now
    rw [hLinkEq]
    exact linkLaws.prepare_bridge hL hReachT
  have chainEq : chainPrepare R MB point.joined.lower s.last_now =
      chainPrepare R MB shifted.joined.lower s.last_now := by
    unfold chainPrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    rw [hPrepLinkEq]
    rfl
  have ifaceEq : ifacePrepare Tcp Udp R MB point.joined s.last_now =
      ifacePrepare Tcp Udp R MB shifted.joined s.last_now := by
    unfold ifacePrepare layer.Chain.Insts.Fictionet_coreLayerLayer.prepare layer.prepare_through
    have netEq := chainEq
    change (networkTakes R MB).LayerInst.prepare point.joined.lower s.last_now =
      (networkTakes R MB).LayerInst.prepare shifted.joined.lower s.last_now at netEq
    rw [netEq]
    rfl
  have actual : LowerCall driver now Tcp Udp point went frame next := by
    cases fromShifted with
    | idle _ prepared upper pending device =>
      exact .idle step (chainEq.trans prepared) upper pending device
    | denied _ network prepared size tx empty writeback =>
      exact .denied step (chainEq.trans network) (ifaceEq.trans prepared) size tx empty writeback
    | sent _ network prepared size tx grant emit send =>
      exact .sent step (chainEq.trans network) (ifaceEq.trans prepared) size tx grant emit send
  exact ⟨control, joined, frame, actual, rows, live⟩

private theorem local_egress_full_step
    {deviceMtu : U32} {isIp : Bool} {point : Point} {after : State} {turn : layer.Turn}
    {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (hooks : UdpActiveNetworkHooks driver now bundle isIp (BoundedReady R MB))
    (live : UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ (BoundedReady R MB)) point)
    (outer : OuterChainInv bundle point.joined)
    (full : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp point.concrete.ifaceState now point.concrete.dev point.concrete.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp point.concrete.ifaceState now point.concrete.dev point.concrete.sockets) =
        ok (.Full, after.toTuple)) :
    ∃ offset request total joined,
      PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu)) point.joined joined ∧
      RelatedByRows TcpRows after.ifaceState after.sockets
        { (point.chooseTransport turn).control with transportPending := .Upper offset request total } joined ∧
      TxDeviceTrace driver now point.concrete.dev [] after.dev ∧
      OuterChainInv bundle joined := by
  let selected := point.chooseTransport turn
  have selectedReach : PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu))
      point.joined selected.joined :=
    (choose_transport_reaches .start point.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls
  have selectedRelated : RelatedByRows TcpRows selected.concrete.ifaceState selected.concrete.sockets
      selected.control selected.joined := live.1.1.chooseTransport turn
  obtain ⟨⟨linkLog, linkHistory, linkLive⟩, ⟨ipLog, ipHistory, ipLive⟩⟩ :=
    link_ip_live_of_networkChainHistory live.1.1 live.2.1
  have medium := hooks.linkMedium linkLive
  have payloadFits (bare : isIp = true) := hooks.ipPayloadFits bare ipLive
  have own (bare : isIp = true) : StackDriven.Own
      (⟨selected.concrete.ifaceState.stack,
        ⟨selected.concrete.sockets.tcp.host, selected.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
    have native := own_of_udp_ready_point (ready := point.concrete) hooks live.2.2
      ⟨linkLog, linkHistory, linkLive⟩ ⟨ipLog, ipHistory, ipLive⟩ bare
    exact ⟨native.link_due, native.link_clock, native.ip_fits_link, native.ip_clock⟩
  have hDenial : ∀ {offset total : Usize} {request : IpSend U32 Unit}
      {unit : layer.Header (IpSend U32 Unit)} {outerH : layer.Header fictionet_interface_frames.Device}
      {raw : Option (Slice U8)} {back : Option (Slice U8) → D},
      (transportsTakes Tcp Udp).LayerInst.prepare
        (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
        selected.concrete.ifaceState.stack.last_now =
        ok (some unit, (joinedView after.ifaceState after.sockets
          { selected.control with transportPending := .Upper outerH.len unit.requested total }).upper) →
      (networkTakes R MB).LayerInst.header
        (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
        ok (.Now outerH, (joinedView after.ifaceState after.sockets
          { selected.control with transportPending := .Upper outerH.len unit.requested total }).lower) →
      outerH.len + unit.len = ok total →
      driver.transmit selected.concrete.dev now (if total < outerH.least then outerH.least else total) =
        ok (raw, back) →
      (raw = none ∨ ∃ buf, raw = some buf ∧ buf.len < (if total < outerH.least then outerH.least else total)) →
      after.dev = back raw →
      offset = outerH.len → request = unit.requested →
      ∃ joined,
        PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu)) point.joined joined ∧
        RelatedByRows TcpRows after.ifaceState after.sockets
          { selected.control with transportPending := .Upper offset request total } joined ∧
        TxDeviceTrace driver now point.concrete.dev [] after.dev ∧
        OuterChainInv bundle joined := by
    intro offset total request unit outerH raw back prepared header added transmit denial writeback rfl rfl
    obtain ⟨_, reserved, agrees⟩ := scheduled_upper_reservation_by_rows hooks.tcpRows selectedRelated.1
      prepared header added rfl
    rw [← selectedRelated.2] at reserved
    have ran : PollReach tcp udp (openPollApi tcp udp deviceMtu) selected.joined _ :=
      scheduled_upper_reservation_reaches .start reserved
    have totalReach : PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu))
        point.joined _ := selectedReach.append (with_addressed_transport_api ran)
    refine ⟨_, totalReach, Related.byRows rfl |>.writeTcpRows agrees, ?_,
      (layerStatesLive_of_egress_only_from outer totalReach).outerInv⟩
    rw [writeback]
    exact .denied transmit denial (.nil _)
  cases turn with
  | First =>
    have offered : ∃ unit prepared, (StackGlue.tcpLayer Tcp).prepare point.concrete.sockets.tcp.host
        point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
      cases isIp with
      | true => obtain ⟨u, _, _, p, _, _, _, r, _⟩ := tcp_ip_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
      | false => obtain ⟨u, _, _, _, _, _, _, _, p, _, _, _, r, _⟩ := tcp_eth_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
    obtain ⟨_, _, offered⟩ := offered
    have denied := (tcp_step_with_preferred_turn (udp := udp) isIp driver point.concrete.ifaceState now
      point.concrete.dev point.concrete.sockets offered).trans full
    cases isIp with
    | true =>
      obtain ⟨unit, header, total, prepared, _, raw, back, offered', _, _, ipHeader, least, enabled,
        added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
          tcp_ip_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper header.len unit.requested total }
      have net := tcp_ip_step_full_network_header selected.control.networkPending medium ipHeader least enabled
        (bare_ip_offer_fits_link_of_payload_bounds (own rfl) medium (payloadFits rfl) ipHeader)
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_tcp_ready Tcp Udp selected.concrete.sockets.tcp.host prepared
          selected.concrete.sockets.udp.udp selected.concrete.sockets.udp.udp .First selected.control.holder
          selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          udp_after_preference, ctrl, state, socketsWrite] using sel
      have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
      obtain ⟨j, rj, kj, tj, oj⟩ := hDenial prepRun headerRun added
        (by simpa only [noPad, ↓reduceIte, selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit)
        (by simpa only [noPad, ↓reduceIte] using unavailable) written rfl rfl
      exact ⟨header.len, unit.requested, total, j, rj, kj, tj, oj⟩
    | false =>
      obtain ⟨unit, header, _, _, _, _, offset, total, prepared, _, raw, back, offered', _, _,
        ipHeader, least, _, _, linkHeader, _, _, _, offsetSize, added, _, _, _, transmit, unavailable, _,
        written, _, _, state, socketsWrite⟩ := tcp_eth_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper offset unit.requested total }
      obtain ⟨_, _, net⟩ := tcp_eth_step_full_network_header selected.control.networkPending
        medium ipHeader least linkHeader offsetSize
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_tcp_ready Tcp Udp selected.concrete.sockets.tcp.host prepared
          selected.concrete.sockets.udp.udp selected.concrete.sockets.udp.udp .First selected.control.holder
          selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          udp_after_preference, ctrl, state, socketsWrite] using sel
      obtain ⟨j, rj, kj, tj, oj⟩ := hDenial prepRun headerRun added
        (by simpa only [selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit) unavailable written rfl rfl
      exact ⟨offset, unit.requested, total, j, rj, kj, tj, oj⟩
  | Second =>
    have offered : ∃ unit prepared, (StackGlue.udpLayer Udp).prepare point.concrete.sockets.udp.udp
        point.concrete.ifaceState.stack.last_now = ok (some unit, prepared) := by
      cases isIp with
      | true => obtain ⟨u, _, _, p, _, _, _, r, _⟩ := udp_ip_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
      | false => obtain ⟨u, _, _, _, _, _, p, _, _, _, _, _, r, _⟩ := udp_eth_step_full_operations driver tcp udp full; exact ⟨u, p, r⟩
    obtain ⟨_, _, offered⟩ := offered
    have denied := (udp_step_with_preferred_turn (ready := point.concrete) isIp offered).trans full
    cases isIp with
    | true =>
      obtain ⟨unit, header, total, _, _, raw, back, offered', _, _, _, ipHeader, least, enabled,
        added, _, _, _, transmit, unavailable, _, written, _, _, state, socketsWrite⟩ :=
          udp_ip_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper header.len unit.requested total }
      have net := udp_ip_step_full_network_header selected.control.networkPending medium ipHeader least enabled
        (bare_ip_offer_fits_link_of_payload_bounds (own rfl) medium (payloadFits rfl) ipHeader)
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨header.len, (), 0#usize⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_udp_ready Tcp Udp selected.concrete.sockets.tcp.host
          selected.concrete.sockets.tcp.host selected.concrete.sockets.udp.udp _ .Second
          selected.control.holder selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          tcp_after_preference, ctrl, state, socketsWrite] using sel
      have noPad : ¬ total < (0#usize : Usize) := Nat.not_lt_zero _
      obtain ⟨j, rj, kj, tj, oj⟩ := hDenial prepRun headerRun added
        (by simpa only [noPad, ↓reduceIte, selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit)
        (by simpa only [noPad, ↓reduceIte] using unavailable) written rfl rfl
      exact ⟨header.len, unit.requested, total, j, rj, kj, tj, oj⟩
    | false =>
      obtain ⟨unit, header, _, _, offset, total, _, _, raw, back, _, _, offered', _,
        ipHeader, least, _, linkHeader, _, _, offsetSize, added, _, _, _, transmit, unavailable, _,
        written, _, _, state, socketsWrite⟩ := udp_eth_step_full_operations driver tcp udp denied
      let ctrl : Control := { selected.control with transportPending := .Upper offset unit.requested total }
      obtain ⟨_, _, net⟩ := udp_eth_step_full_network_header selected.control.networkPending
        medium ipHeader least linkHeader offsetSize
      have headerRun : (networkTakes R MB).LayerInst.header (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).lower unit.requested =
          ok (.Now ⟨offset, (), MIN_FRAME⟩, (joinedView after.ifaceState after.sockets ctrl).lower) := by
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport, ctrl, state] using net
      have prepRun : (transportsTakes Tcp Udp).LayerInst.prepare
          (joinedView selected.concrete.ifaceState selected.concrete.sockets selected.control).upper
          selected.concrete.ifaceState.stack.last_now =
          ok (some unit, (joinedView after.ifaceState after.sockets ctrl).upper) := by
        have sel := pair_prepare_udp_ready Tcp Udp selected.concrete.sockets.tcp.host
          selected.concrete.sockets.tcp.host selected.concrete.sockets.udp.udp _ .Second
          selected.control.holder selected.concrete.ifaceState.stack.last_now unit offered' (by intro imp; cases imp)
        simpa only [joinedView, selected, EgressPoint.chooseTransport, EgressState.chooseTransport,
          tcp_after_preference, ctrl, state, socketsWrite] using sel
      obtain ⟨j, rj, kj, tj, oj⟩ := hDenial prepRun headerRun added
        (by simpa only [selected, EgressPoint.chooseTransport, EgressState.chooseTransport] using transmit) unavailable written rfl rfl
      exact ⟨offset, unit.requested, total, j, rj, kj, tj, oj⟩

/-- Local-outer stable `EgressHistorySpec` over `pollAddressedTransportApi (openPollApi ...)`
carrying `OuterChainInv bundle point.joined` directly inside `inv`: requires
zero global `extract`, zero `LinkRoutesStep`, zero `IpRoutesStep`, zero `UdpSyncStep`. -/
theorem stable_egress_history_of_local_outer
    {deviceMtu : U32} {isIp udpEmpty tcpIdle : Bool} {initial : Layers}
    {bundleInitial : Layers}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpHooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle (BoundedReady R MB))
    (udpHooks : UdpActiveNetworkHooks driver now bundle isIp (BoundedReady R MB)) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle
      (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu)) initial
      (fun point => UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ (BoundedReady R MB)) point ∧
        OuterChainInv bundle point.joined) := by
  let api := pollAddressedTransportApi (R := R) (MB := MB) tcp udp
    (openPollApi (R := R) (MB := MB) tcp udp deviceMtu)
  let inv : Point → Prop := fun point =>
    UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ (BoundedReady R MB)) point ∧
      OuterChainInv bundle point.joined
  have keepsLower : ∀ {s s' : Stack R MB} {dev dev' : D} {answer : iface.Went},
      BoundedReady R MB s → iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, s', dev') →
      BoundedReady R MB s' := by
    intro s s' dev dev' answer ready step
    obtain ⟨kept, clk⟩ := lower_step_keeps_ready step ready.1
    exact ⟨kept, clk.symm ▸ ready.2⟩
  have keepsTcp : TcpStepKeepsStackReady isIp driver tcp udp now (BoundedReady R MB) := by
    intro _ _ _ _ ready step
    obtain ⟨kept, _, clk⟩ := tcp_step_keeps_ready isIp driver tcp udp step ready.1
    exact ⟨kept, clk.symm ▸ ready.2⟩
  have keepsUdp : UdpStepKeepsStackReady isIp driver tcp udp now (BoundedReady R MB) := by
    intro _ _ _ _ ready step
    obtain ⟨kept, _, clk⟩ := udp_step_keeps_ready isIp driver tcp udp step ready.1
    exact ⟨kept, clk.symm ▸ ready.2⟩
  refine { lowerStep := ?_, setTcpNow := ?_, udpPullAll := ?_, udpPullAfterIdle := ?_, quietRound := ?_, turn := ?_ }
  · intro point answer stack dev ⟨live, outer⟩ step
    obtain ⟨⟨history, network⟩, ready⟩ := live.2
    have frameBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max :=
      Nat.le_trans (Nat.le_add_right _ _) udpHooks.frameBound
    obtain ⟨control, joined, frame, call, kept, written⟩ := lower_step_replay_of_network_history
      (bundle := bundle) (history := history) network live.1.1 (udpHooks.toLowerReady ready)
      frameBound (deviceTransmitExact_of_exactTxGrant point.concrete.dev udpHooks.exactTx) step
    let next : Point := ⟨{ point.concrete with ifaceState := { point.concrete.ifaceState with stack }, dev }, control, joined⟩
    have hReach : PollReach tcp udp (openPollApi tcp udp deviceMtu) point.joined next.joined := by
      by_cases idle : answer = .Nothing
      · subst answer
        cases call with
        | idle s p u q d => exact lower_idle_reaches .start (.idle s p u q d)
      · exact lower_transmit_reaches .start call idle
    have nextLive := layerStatesLive_of_schedule_from (layerStatesLive_of_outerChainInv outer) hReach
    exact ⟨control, joined, frame, call, ⟨⟨kept, live.1.2⟩, ⟨written, keepsLower ready step⟩⟩, nextLive.outerInv⟩
  · intro _ ⟨live, outer⟩; exact ⟨live, outer⟩
  · intro point _ ⟨live, outer⟩ pull
    obtain ⟨reached, related⟩ := egress_udp_pull_all_reaches_addressed
      (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu) live.1.1 pull
    have r : PollReach tcp udp api point.joined _ :=
      with_addressed_transport_api (base := openPollApi (R := R) (MB := MB) tcp udp deviceMtu)
        reached.withScheduleCalls
    exact ⟨_, _, r, ⟨⟨related, live.1.2.pull_all_ready udpHooks.udpRows pull⟩, live.2⟩,
      (layerStatesLive_of_egress_only_from outer r).outerInv⟩
  · intro _ _ _ idle socketsEq ⟨preLive, preOuter⟩ ⟨postLive, _⟩ pull
    obtain ⟨pre, post, reached, call, preEq, postEq, same, preRelated, postRelated, preLower, postLower⟩ :=
      egress_udp_pull_after_idle_addressed (tcpApi := TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
        idle socketsEq preLive.1.1 postLive.1.1 pull
    have prePull := pull
    rw [socketsEq, idle.idle_keeps_last_now] at prePull
    have r : PollReach tcp udp api _ _ :=
      with_addressed_transport_api (base := openPollApi (R := R) (MB := MB) tcp udp deviceMtu)
        reached.withScheduleCalls
    have preOuter' := (layerStatesLive_of_egress_only_from preOuter r).outerInv
    have postOuter' := (layerStatesLive_of_schedule_from
      (layerStatesLive_of_outerChainInv preOuter') (lower_idle_reaches .start call)).outerInv
    exact ⟨pre, post, r, call, preEq, postEq, same,
      ⟨⟨⟨preRelated, preEq.symm ▸ preLive.1.2.pull_all_ready udpHooks.udpRows prePull⟩,
        by simpa only [preEq, preLower] using preLive.2⟩, preOuter'⟩,
      ⟨⟨⟨postRelated, postEq.symm ▸ postLive.1.2.pull_all_ready udpHooks.udpRows pull⟩,
        by simpa only [postEq, postLower] using postLive.2⟩, postOuter'⟩⟩
  · exact fun cursor _ _ => egress_idle_cursor_exact_of_schedule with_addressed_transport_api cursor
  · intro dev0 start after _ _ _ _ went cursor _ active step
    have handleTurn : ∀ {turn : layer.Turn} {st0 af0 : State} {w0 : iface.Went}
        (cur0 : EgressCursor driver now tcp udp api initial inv dev0 st0)
        (step0 : (match turn with
          | .First => iface.egress.InterfaceOf.tcp_step isIp driver tcp udp st0.ifaceState now st0.dev st0.sockets
          | .Second => iface.egress.InterfaceOf.udp_step isIp driver tcp udp st0.ifaceState now st0.dev st0.sockets) =
            ok (w0, af0.toTuple))
        (act0 : turn = .First → w0 ≠ .Nothing),
        TurnHistoryOutcome driver now tcp udp api initial inv dev0 w0 af0 := by
      intro turn st0 af0 w0 cur0 step0 act0
      obtain ⟨pt, _, rfl, reach, tx, live, outer⟩ :=
        egress_idle_cursor_exact_of_schedule with_addressed_transport_api cur0
      let localExtract : ∀ {s}, PollReach tcp udp api pt.joined s → LayerStatesLive bundle s :=
        fun r => layerStatesLive_of_egress_only_from outer r
      let localCur : EgressCursor driver now tcp udp api pt.joined
          (UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ (BoundedReady R MB)))
          pt.concrete.dev pt.concrete := .exact Reach.start (.nil _) live
      cases w0 with
      | Nothing =>
        cases turn with
        | First => exact (act0 rfl rfl).elim
        | Second =>
          obtain ⟨hIface, hDev, idleUdp, hUdpIdle, hSocks⟩ := udp_step_nothing_inv step0
          obtain ⟨joined', rStep, sameLower, _, _, _, _, rel', _⟩ :=
            udp_idle_reaches_by_rows (api := pollTransportChoiceApi (openPollApi tcp udp deviceMtu))
              live.1.1 Reach.start hUdpIdle
          have hAfEq : af0 = { pt.concrete with sockets := { pt.concrete.sockets with udp := { pt.concrete.sockets.udp with udp := idleUdp } } } := by
            cases af0; dsimp only [EgressState.toTuple] at hIface hDev hSocks; subst hIface hDev hSocks; rfl
          rw [hAfEq]
          exact .settled (pt := ⟨{ pt.concrete with sockets := { pt.concrete.sockets with udp := { pt.concrete.sockets.udp with udp := idleUdp } } }, pt.control, joined'⟩)
            (by intro h; cases h) (reach.append rStep) tx
            ⟨⟨⟨rel', by simpa only [hAfEq] using udp_step_keeps_prefixUdp udpHooks.udpRows live.1.2 step0⟩,
              sameLower.symm ▸ live.2⟩, (localExtract rStep).outerInv⟩
      | Sent =>
        cases turn with
        | First =>
          have hOut := tcp_sent_outcome_at_cursor_with_network (fun r => r) localExtract
            tcpHooks keepsTcp localCur step0
          cases hOut with
          | settled neq rLoc txLoc liveLoc =>
            exact .settled neq (reach.append rLoc) (tx.append txLoc)
              ⟨liveLoc, (localExtract rLoc).outerInv⟩
        | Second =>
          have hOut := udp_sent_outcome_at_cursor_with_network (fun r => r) udpHooks keepsUdp
            localExtract localCur step0
          cases hOut with
          | settled neq rLoc txLoc liveLoc =>
            exact .settled neq (reach.append rLoc) (tx.append txLoc)
              ⟨liveLoc, (localExtract rLoc).outerInv⟩
      | Full =>
        obtain ⟨offset, req, total, joined, rLoc, kept, txLoc, outer'⟩ :=
          local_egress_full_step (turn := turn) udpHooks live outer step0
        have post : PrefixUdp Udp af0.sockets.udp.count af0.sockets.udp.udp ∧ BoundedReady R MB af0.ifaceState.stack := by
          cases turn with
          | First => exact ⟨tcp_step_keeps_prefixUdp live.1.2 step0, keepsTcp (by intro h; cases h) live.2.2 step0⟩
          | Second => exact ⟨udp_step_keeps_prefixUdp udpHooks.udpRows live.1.2 step0, keepsUdp (by intro h; cases h) live.2.2 step0⟩
        exact .settled (pt := ⟨af0, { (pt.chooseTransport turn).control with transportPending := .Upper offset req total }, joined⟩)
          (by intro h; cases h) (reach.append rLoc) (tx.append txLoc)
          ⟨⟨⟨kept, post.1⟩, ⟨networkChainHistory_of_layerStatesLive (layerStatesLive_of_outerChainInv outer'), post.2⟩⟩, outer'⟩
      | Retry =>
        let selected := pt.chooseTransport turn
        have selectedReach : PollReach tcp udp api pt.joined selected.joined :=
          (choose_transport_reaches .start pt.concrete.ifaceState.stack.last_now turn).withTransportIdleCalls
        have selectedRelated := live.1.1.chooseTransport turn
        obtain ⟨_, ⟨_, _, ipLive⟩⟩ := link_ip_live_of_networkChainHistory live.1.1 live.2.1
        have headerBound (_ : isIp = false) (req) (header : layer.Header (fictionet_interface_packets.Frame U32))
            (ready : (ipLayer R MB).header pt.concrete.ifaceState.stack.ip req =
              ok (.Now header, pt.concrete.ifaceState.stack.ip)) : header.len.val ≤ U32.max := by
          obtain ⟨_, _, ran, _, _, bounded, _⟩ := bundle.m₂.header req ipLive
          exact (bounded header (Library.ok_pair_inj (ran.symm.trans ready)).1).1.trans udpHooks.ipHeaderBound
        obtain ⟨device, ran⟩ := scheduled_upper_retry_of_native_step (turn := turn) pt.control step0 headerBound
        obtain ⟨writtenRows, retried, agrees⟩ := scheduled_upper_retry_by_rows udpHooks.tcpRows selectedRelated.1 ran
        have hSelJ : selected.joined = withTcpRows
            (joinedView (pt.concrete.chooseTransport turn).ifaceState pt.concrete.sockets pt.control)
            selected.joined.upper.first.rows := selectedRelated.2
        rw [← hSelJ] at retried
        have rStep : PollReach tcp udp (openPollApi tcp udp deviceMtu) selected.joined _ :=
          scheduled_upper_retry_reaches .start retried
        have rLoc : PollReach tcp udp api pt.joined _ := selectedReach.append (with_addressed_transport_api rStep)
        have outer' := (localExtract rLoc).outerInv
        have post : PrefixUdp Udp af0.sockets.udp.count af0.sockets.udp.udp ∧ BoundedReady R MB af0.ifaceState.stack := by
          cases turn with
          | First => exact ⟨tcp_step_keeps_prefixUdp live.1.2 step0, keepsTcp (by intro h; cases h) live.2.2 step0⟩
          | Second => exact ⟨udp_step_keeps_prefixUdp udpHooks.udpRows live.1.2 step0, keepsUdp (by intro h; cases h) live.2.2 step0⟩
        let mid : Point := ⟨af0, { selected.control with transportPending := .Nothing },
          withTcpRows (joinedView af0.ifaceState af0.sockets { selected.control with transportPending := .Nothing }) writtenRows⟩
        exact .retry (preRetry := mid) (mid := mid) (reach.append rLoc) (device ▸ tx)
          (retryHandoff_of_scheduled_lower with_addressed_transport_api)
          ⟨⟨⟨Related.byRows rfl |>.writeTcpRows agrees, post.1⟩,
            ⟨networkChainHistory_of_layerStatesLive (layerStatesLive_of_outerChainInv outer'), post.2⟩⟩, outer'⟩
    refine egress_turn_of_native_turns ?_
      (fun cur' udpRan => udp_turn_with_addressed_replay
        (fun cur'' st => handleTurn (turn := .Second) cur'' st (fun h => by cases h)) cur' udpRan)
      cursor active step
    intro _ _ _ _ _ _ tcpCur tcpRan
    refine tcp_turn_with_addressed_replay ?_ ?_
      (fun cur' act' st => handleTurn (turn := .First) cur' st (fun _ => act'))
      (fun {_ _ idleTcp tcpDone} cur' idle done => by
        obtain ⟨pt, _, rfl, reach, tx, live, outer⟩ :=
          egress_idle_cursor_exact_of_schedule with_addressed_transport_api cur'
        obtain ⟨joined', rStep, sameLower, _, _, _, _, rel'⟩ :=
          tcp_idle_reaches_by_rows (udp := udp)
            (api := pollTransportChoiceApi (openPollApi (R := R) (MB := MB) tcp udp deviceMtu))
            udpHooks.tcpRows live.1.1 Reach.start idle
        let midPt : Point := ⟨{ pt.concrete with sockets :=
          { pt.concrete.sockets with tcp := { pt.concrete.sockets.tcp with host := idleTcp } } }, pt.control, joined'⟩
        obtain ⟨_, hDoneRel⟩ := egress_done_keeps_relatedByRows_point (pt := midPt) rel' done
        exact .settled (pt := ⟨{ pt.concrete with sockets := { pt.concrete.sockets with tcp := tcpDone } }, pt.control, joined'⟩)
          (by intro h; cases h) (reach.append rStep) tx
          ⟨⟨⟨hDoneRel, live.1.2⟩, sameLower.symm ▸ live.2⟩,
            (layerStatesLive_of_egress_only_from outer rStep).outerInv⟩)
      tcpCur tcpRan
    · intro _ tick ⟨live, outer⟩ _ _
      exact ⟨⟨⟨tcp_due_at_keeps_relatedByRows tick live.1.1, live.1.2⟩, live.2⟩, outer⟩
    · intro _ _ _ ⟨live, outer⟩ done
      exact ⟨⟨⟨(egress_done_keeps_relatedByRows_point live.1.1 done).2, live.1.2⟩, live.2⟩, outer⟩

private theorem egress_api_to_addressed_config
    {deviceMtu : U32} {allowTcp : Bool} {before after : Layers}
    (run : PollReach tcp udp (pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu)) before after) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) before after := by
  refine run.oneCall (P := PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) before) .start ?_
  intro b a tick _ reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused ar bk rf => exact .refused reached ar bk rf
  | release ar rel => exact .release reached ar rel
  | heldRefused ar hd bk rf rel => exact .heldRefused reached ar hd bk rf rel
  | @call _ q x adm ret =>
    cases q with
    | inl q1 =>
      cases q1 with
      | inl q2 =>
        dsimp only [pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf,
          pollTransportChoiceApi] at adm ret
        obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv ret
        obtain ⟨⟨x2, _⟩, h0, h1⟩ := Library.bind_ok_inv h1
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
        exact reached.append (with_addressed_config_api (Reach.call .start adm h0) allowTcp)
      | inr q2 =>
        dsimp only [pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf,
          pollTransportChoiceApi] at adm ret
        obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv ret
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h2
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h1
        exact reached.append ((choose_transport_reaches
          (api := chainRoutesApi (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu) allowTcp))
          .start tick q2).withTransportIdleCalls)
    | inr q1 =>
      dsimp only [pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf] at adm ret
      cases hq : q1 with
      | tcp t | udp t =>
        simp only [hq] at adm ret
        by_cases hEq : t = tick
        · simp only [hEq, ↓reduceIte] at ret
          obtain ⟨⟨offer, _⟩, hP, hO⟩ := Library.bind_ok_inv ret
          cases offer <;> (
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hO
            exact .call (now := tick) (q := .inr q1) (x := .inr _) reached (by
              dsimp only [openPollAddressedConfigApi, pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf]
              simpa only [hq] using adm) (by
              dsimp only [openPollAddressedConfigApi, pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf]
              simp only [hq, hEq, ↓reduceIte, hP, Std.bind_ok]; rfl))
        · simp only [hEq, ↓reduceIte] at ret
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ret
          exact .call (now := tick) (q := .inr q1) (x := .inr false) reached (by
            dsimp only [openPollAddressedConfigApi, pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf]
            simpa only [hq] using adm) (by
            dsimp only [openPollAddressedConfigApi, pollAddressedTransportApi, chainTransportIdleApi, chainTransportIdleApiOf]
            simp only [hq, hEq, ↓reduceIte])
  | pull e => exact .pull reached e
  | pulledRefused pl bk rf => exact .pulledRefused reached pl bk rf
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit pr len em => exact .emit reached pr len em
  | unsent pr us => exact .unsent reached pr us
  | deferred pr df => exact .deferred reached pr df
  | wrap hd len sz wr => exact .wrap reached hd len sz wr

/-- Recovering native egress loop replay: consumes `StagedOuter` at entry to
`egress_until_blocked`, recovers full `OuterChainInv` on the first `lower_step`
via `egress_loop_history_of_recovering_lower`, and returns full `OuterChainInv`
and `PollReach (openPollAddressedConfigApi ...)` at the end of egress. -/
theorem egress_loop_native_admitted_recovers
    {deviceMtu : U32} {allowTcp isIp udpEmpty before changed : Bool}
    {initial bundleInitial : Layers} {start : Point} {out : State}
    {bundle : ParametricJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu)
      (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ (fun req n => n = req.payload.val) al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    (tcpHooks : TcpActiveNetworkHooks driver now tcp udp isIp bundle (BoundedReady R MB))
    (udpHooks : UdpActiveNetworkHooks driver now bundle isIp (BoundedReady R MB))
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial start.joined)
    (related : RelatedByRows TcpRows start.concrete.ifaceState start.concrete.sockets start.control start.joined)
    (udpReady : PrefixUdp.socketReady udp start.concrete.sockets)
    (ready : LowerStackReady start.concrete.ifaceState.stack)
    (lastMax : start.concrete.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (staged : StagedOuter bundle linkLaws start.concrete.ifaceState.stack start.joined)
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start.concrete out before changed) :
    ∃ final : Point, ∃ ops,
      final.concrete = out ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final.joined ∧
      TxDeviceTrace driver now start.concrete.dev ops out.dev ∧
      RelatedByRows TcpRows final.concrete.ifaceState final.concrete.sockets final.control final.joined ∧
      PrefixUdp.socketReady udp final.concrete.sockets ∧
      LowerStackReady final.concrete.ifaceState.stack ∧
      final.concrete.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      OuterChainInv bundle final.joined := by
  have hRec := egress_loop_history_of_recovering_lower
    (base := pollUdpCallsApi udp (TcpLayerTopJoin.tcpHostApiWithSettleOn Tcp deviceMtu))
    (api := pollAddressedTransportApi tcp udp (openPollApi tcp udp deviceMtu))
    (initial := start.joined)
    (inv := fun point => UdpNetworkLiveEgressPoint tcp udp (NetworkReadyHistory Rel₁ Rel₂ (BoundedReady R MB)) point ∧
      OuterChainInv bundle point.joined)
    with_addressed_transport_api
    (fun _ _ => stable_egress_history_of_local_outer tcpHooks udpHooks)
    (fun answer stack dev step => by
      obtain ⟨control, joined, frame, call, rows, livePost⟩ :=
        recovering_first_lower_step_of_stagedOuter (driver := driver) (now := now)
          (bundle := bundle) (linkLaws := linkLaws) staged related ready lastMax
          (by have := udpHooks.frameBound; omega)
          (fun {len buf back} => udpHooks.exactTx start.concrete.dev len buf back) step
      obtain ⟨keptReady, clkEq⟩ := lower_step_keeps_ready step ready
      exact ⟨control, joined, frame, call,
        ⟨⟨rows, udpReady⟩, ⟨networkChainHistory_of_layerStatesLive livePost, keptReady, clkEq.symm ▸ lastMax⟩⟩,
        livePost.outerInv⟩)
    Reach.start run
  obtain ⟨final, ops, hConc, hLocalReach, hTx, ⟨hNetPt, hOuter⟩⟩ := hRec
  exact ⟨final, ops, hConc,
    prior.append (egress_api_to_addressed_config hLocalReach),
    hTx, hNetPt.1.1, hNetPt.1.2, hNetPt.2.2.1, hNetPt.2.2.2, hOuter⟩

end NativeEgress

#print axioms layerStatesLive_of_egress_only_from
#print axioms recovering_first_lower_step_of_stagedOuter
#print axioms stable_egress_history_of_local_outer
#print axioms egress_loop_native_admitted_recovers

end StackGlue.Poll
