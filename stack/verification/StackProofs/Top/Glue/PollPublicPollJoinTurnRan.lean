import StackProofs.Top.Glue.PollScheduledTransportRetry
import StackProofs.Top.Glue.PollConfiguredBareIpHooks
import StackProofs.Top.Glue.PollPublicPollJoinTurnFrame
import StackProofs.Top.Glue.PollPublicPollJoinTurnFull
import StackProofs.Top.Glue.PollPublicPollJoinTurnHistory
import StackProofs.Top.Glue.PollPublicPollJoinTurnLayers
import StackProofs.Top.Glue.PollPublicPollJoinTurnSentBoth
import StackProofs.Top.Glue.PollDeviceGrantTrim

/-! # One native transport step, as a call of the joined layers

From the state before a step, with nothing passed yet, each outcome of the native step is
one scheduled call of the joined layers: the idle prepare, the retry, the reservation the
device had no room for, or the whole send. Its frames are the ones the device got. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes networkTakes transportsTakes)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The native state with no receive limit on its Link. -/
abbrev publicUnlimited (s : p.State) : p.State :=
  { s with ifaceState := { s.ifaceState with stack := unlimitedStack s.ifaceState.stack } }

/-- One step of the transport `turn`. -/
abbrev PublicTurnStep (turn : layer.Turn) (isIp : Bool) (driver : device.Device p.D) (now : time.Instant)
    (before after : p.State) (went : iface.Went) : Prop :=
  (match turn with
    | .First => iface.egress.InterfaceOf.tcp_step isIp driver p.tcp p.udp before.ifaceState now before.dev before.sockets
    | .Second => iface.egress.InterfaceOf.udp_step isIp driver p.tcp p.udp before.ifaceState now before.dev
        before.sockets) = ok (went, after.toTuple)

/-- What a step wrote: the writes the device took, and the same frames in what passed. On
bare IP the native step writes the packet itself, past the native Link. -/
def PublicTurnWrote (m : PublicModel p) (T : U64) (now : time.Instant) (before after : p.State) : Prop :=
  ∃ control H, ∃ writes : List (DeviceTransmitFrame p.D),
    PublicJoinedSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) T (PublicAtClock p T) False (publicView after control) H ∧
      TxGrantTrace p.driver now before.dev (writes.map DeviceTransmitFrame.operation) after.dev ∧
      framesOf H = writes.map (fun write => .transmitted write.operation.emitted.val) ∧ came H = [] ∧
      ∀ op, .fromIp op ∈ writes → before.ifaceState.stack.link.medium = .Ip

/-- A retry asks the layers below for no output of their own. -/
private theorem retry_still {U Rq' : Type} {upper : layer.Layer U Rq' _ _} {s after} {tick : U64}
    (retry : UpperRetry (networkTakes p.R p.MB).LayerInst upper s tick after) :
    UpperRetry (networkStill p.R p.MB).LayerInst upper s tick after := by
  cases retry with
  | refused prepared header unsent => exact .refused prepared header unsent
  | waited prepared header asks resolving wait deferred =>
    exact .waited prepared header asks resolving wait deferred

section Step

variable {m : PublicModel p} {before after : p.State} {turn : layer.Turn} {isIp : Bool} {now : time.Instant}

local notation "Tick" => before.ifaceState.stack.last_now

/-- The prepare of one transport that has nothing to send leaves the joined layers with the
same history. -/
private theorem idle_first {heard : Prop} {clock : StackDriven.IpState p.R p.MB → List PollIpEv → Prop}
  {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {s : Joined p.R p.MB p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    {H} {T : U64} {idle : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} (joined : PublicJoinedSince m host T clock heard s H)
    (prepared : (tcpTakes p.tcp.fictionet_layer_tcpmemoryMemoryInst).LayerInst.prepare s.upper.first T = ok (none,
      idle)) :
    PublicJoinedSince m host T clock heard { s with upper := { s.upper with first := idle } } H := by
  obtain ⟨h₁, h₂, net, ⟨⟨a, b, tcp, udp, merge⟩, hears⟩, rest⟩ := joined
  obtain ⟨o, s', h', ran, grew, kept, -⟩ := publicTcp_lawful.prepare T rfl tcp
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepared)
  obtain rfl := grew.eq_of_not id
  exact ⟨h₁, h₂, net, ⟨⟨_, b, kept, udp, merge⟩, hears⟩, rest⟩

private theorem idle_second (udpLaws : PublicUdpLawfulSince p) {heard : Prop}
  {clock : StackDriven.IpState p.R p.MB → List PollIpEv → Prop}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {s : Joined p.R p.MB p.TM p.UM p.B p.G p.C p.O p.U p.P p.Rows p.Addr} {H} {T tick : U64}
    {idle : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} (joined : PublicJoinedSince m host T clock heard s H)
    (prepared : (udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare s.upper.second tick = ok (none, idle)) :
    PublicJoinedSince m host T clock heard { s with upper := { s.upper with second := idle } } H := by
  obtain ⟨h₁, h₂, net, ⟨⟨a, b, tcp, udp, merge⟩, hears⟩, rest⟩ := joined
  obtain ⟨o, s', h', ran, grew, kept, -⟩ := (udpLaws m).1.prepare tick trivial udp
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepared)
  obtain rfl := grew.eq_of_not id
  exact ⟨h₁, h₂, net, ⟨⟨a, _, tcp, kept, merge⟩, hears⟩, rest⟩

/-- The step on the Link without the limit, with a device that lends what is asked. -/
theorem PublicTurnStep.unlimited {went : iface.Went} (step : PublicTurnStep turn isIp p.driver now before after went) :
    PublicTurnStep turn isIp (trimmedDriver p.driver) now (publicUnlimited before) (publicUnlimited after) went ∧
      after.ifaceState.stack.link.receive_limit = before.ifaceState.stack.link.receive_limit ∧
      after.ifaceState.stack.config_gen = before.ifaceState.stack.config_gen := by
  cases turn with
  | First =>
    obtain ⟨ran, kept⟩ := TurnLimit.tcp_step_unlimited p.driver p.tcp p.udp step
    exact ⟨tcp_step_trimmed_of_native ran, kept⟩
  | Second =>
    obtain ⟨ran, kept⟩ := TurnLimit.udp_step_unlimited p.driver p.tcp p.udp step
    exact ⟨udp_step_trimmed_of_native ran, kept⟩

variable (spec : PublicIpSpec p) (udpLaws : PublicUdpLawfulSince p)
  (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val)

include spec in
/-- IP's headers are as short as a packet can be. -/
theorem PublicPollAt.header_bound (at_ : PublicPollAt p before m) (request)
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (run : (ipLayer p.R p.MB).header before.ifaceState.stack.ip request =
      ok (.Now header, before.ifaceState.stack.ip)) : header.len.val ≤ U32.max := by
  have ip : PublicIpRel m before.ifaceState.stack.ip m.ipLog m.ipEvents := by
    rcases at_.lower.lower with staged | aligned
    · exact ⟨staged.ip, .refl⟩
    · exact ⟨aligned.ip, .refl⟩
  obtain ⟨_, _, ran, _, _, bounded⟩ := (spec m).header_decision request ip
  refine ((bounded header (Library.ok_pair_inj (ran.symm.trans run)).1).1).trans ?_
  unfold RfcFormIpReading.ipMaxPacketLen
  scalar_tac

include spec udpLaws linkMtu in
theorem PublicPollAt.turn_wrote {went : iface.Went} (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after went) (at_ : PublicPollAt p before m)
    (synced : PublicSynced p before m) (ready : PublicTurnReady p before m) :
    PublicTurnWrote m Tick now before after := by
  let u := publicUnlimited before
  let v := publicUnlimited after
  let control : Control := ⟨.First, .Nothing, .Nothing⟩
  have cap : (Tick).val < U64.max := Nat.lt_of_le_of_lt at_.lower.maxTime max_instant_lt_u64_max
  have clock : IpEgressClockReadyAt Tick before.ifaceState.stack.ip :=
    IpPollClockReady.toIpEgressClockReadyAt ⟨at_.lower.ready, cap, ready.1⟩
  obtain ⟨link, -, native, joined⟩ := at_.joined synced (clock := PublicAtClock p Tick) clock control
  obtain rfl := native ready
  have start : PublicJoinedSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) Tick (PublicAtClock p Tick) False
      (joinedView (u.chooseTransport turn).ifaceState u.sockets control) [] := joined
  have linkRel : m.base.link.Rel₁ u.ifaceState.stack.link m.linkLog m.linkEvents := ready.2.link
  have ipRel := ready.2.ip
  have configured := linkRel
  rw [m.base.linkRel] at configured
  have small : m.base.mtu.val ≤ 65535 := by
    obtain ⟨_, _, ⟨_, ⟨_, _, _, ip, _⟩, _⟩, _⟩ := start
    exact publicIp_mtu ip.1
  have net := (turnNet_lawful (T := Tick) spec linkMtu cap small).unlessoned (ci := ipLessonCall) (ai := ipLessonAnswer)
  have transports := publicTransports_lawful (m := m) (host := tcpAtMtu before.sockets.tcp.host m.base.mtu) (T := Tick) (heard := False) udpLaws
  have media : u.ifaceState.stack.link.medium = if isIp then .Ip else .Ethernet := by
    change before.ifaceState.stack.link.medium = _
    rw [medium]
    cases before.ifaceState.stack.link.medium <;> rfl
  have ipMtu := ipRel.egressMtu
  have own (bare : isIp = true) : StackDriven.Own
      (⟨u.ifaceState.stack, ⟨u.sockets.tcp.host, u.sockets.udp.udp⟩⟩ :
        StackDriven.State p.R p.MB p.TM p.B p.G p.C p.O p.UM p.U p.P p.Rows p.Addr) := by
    have isBare : u.ifaceState.stack.link.medium = .Ip := by rw [media, bare]; rfl
    refine ⟨at_.lower.ready.linkDue, ?_, fun _ => ?_, at_.lower.ready.ipClock⟩
    · change before.ifaceState.stack.link.now.val ≤ _
      rw [callTime_eq_val_of_lt_max cap]
      exact at_.lower.ready.linkClock
    · have baseBare := (configuredLinkRelForMedium_media configured).1.symm.trans isBare
      rw [baseBare] at configured
      obtain ⟨_, device, nd⟩ := BareIpConfigRel.configured_link_mtus linkMtu configured.1
      have ipDevice : before.ifaceState.stack.ip.host.config.mtu.val = m.base.mtu.val := by
        rw [ipMtu.device, m.base.ipMtu]
      exact ⟨by rw [device]; exact ipDevice.symm, by rw [nd]; exact ipDevice.symm⟩
  obtain ⟨ran, -⟩ := PublicTurnStep.unlimited step
  cases went with
  | Nothing =>
    have still : after.dev = before.dev ∧ PublicJoinedSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) Tick (PublicAtClock p Tick) False
      (publicView after control)
      [] := by
      have whole : PublicJoinedSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) Tick (PublicAtClock p Tick) False (publicView before control) [] := joined
      cases turn with
      | First =>
        obtain ⟨sameIface, sameDev, idle, prepared, sockets⟩ := tcp_step_nothing_inv step
        have left := idle_first whole prepared
        refine ⟨sameDev, ?_⟩
        unfold publicView
        rw [sameIface, sockets]
        exact left
      | Second =>
        obtain ⟨sameIface, sameDev, idle, prepared, sockets⟩ := udp_step_nothing_inv step
        have left := idle_second udpLaws whole prepared
        refine ⟨sameDev, ?_⟩
        unfold publicView
        rw [sameIface, sockets]
        exact left
    exact ⟨_, [], [], still.2, by rw [still.1]; exact .nil _, rfl, rfl, nofun⟩
  | Retry =>
    obtain ⟨sameDev, retried⟩ := scheduled_upper_retry_of_native_step (turn := turn) (before := u) (after := v)
      control ran fun _ request header run => at_.header_bound spec request header run
    obtain ⟨H, grew, kept⟩ := UpperRetry.keeps_history_grown net transports
      ((turnOuter_lookups (T := Tick) spec udpLaws).unlessoned ipLessonCall ipLessonAnswer) rfl start
      (retry_still (p := p) retried)
    obtain ⟨frames, took, _⟩ := framesOf_grown grew
    exact ⟨_, H, [], kept, by rw [show after.dev = before.dev from sameDev]; exact .nil _, frames, took, nofun⟩
  | Full =>
    obtain ⟨offset, request, total, joinedAfter, room, reserved, related, denied⟩ :=
      native_transport_full_exact (point := ⟨u, control, joinedView u.ifaceState u.sockets control⟩) (after := v)
        rfl media (fun bare {request header} run => by
          refine bare_ip_offer_fits_link_of_payload_bounds (own bare) (by rw [media, bare]; rfl) ipMtu.payload run) ran
    obtain rfl : joinedAfter = _ := related
    obtain ⟨H, grew, kept⟩ := scheduledUpperReserve.keeps_history net transports rfl start reserved
    obtain ⟨frames, took, _⟩ := framesOf_grown grew
    obtain ⟨ops, trace, none_⟩ := txGrantTrace_of_trimmed_txDeviceTrace denied (by simp)
    obtain rfl : ops = [] := List.map_eq_nil_iff.mp none_
    exact ⟨_, H, [], kept, trace, frames, took, nofun⟩
  | Sent =>
    obtain ⟨op, frame, emission, trace, bytes, length⟩ :=
      native_transport_sent_exact (start := u) (after := v) control media own (fun _ => ipMtu.payload)
        (fun eth => (configuredLinkRelForMedium_media configured).2 (by rw [media, eth]; rfl))
        (deviceTransmitExact_of_exactTxGrant _ (trimmedDriver_exactTxGrant p.driver now)) ran
    obtain ⟨_, _, unit, outer, total, input, prepared, header, totalLen, inputLen, emitted, settled⟩ := emission
    obtain ⟨emitLength, wrapLength⟩ := scheduledUpperSend.write_lengths net transports rfl start prepared header totalLen
    obtain ⟨room, assembled, sent⟩ := scheduled_upper_send_of_iface_emit prepared header totalLen inputLen
      emitLength wrapLength emitted
    obtain ⟨beforeSend, device, grew, kept⟩ := scheduledUpperSend.keeps_history net transports rfl start sent
    obtain ⟨frames, took⟩ := framesOf_sent grew device frame.val
    obtain ⟨ops, granted, same⟩ := txGrantTrace_of_trimmed_txDeviceTrace trace
      (by intro o here; rcases List.mem_singleton.mp here with rfl; exact length)
    obtain ⟨write, rfl⟩ : ∃ write, ops = [write] := by
      have one := congrArg List.length same
      simp only [List.length_map, List.length_singleton] at one
      exact List.length_eq_one_iff.mp one
    have octets : write.emitted = op.bytes := by simpa using same
    cases isIp with
    | true =>
      exact ⟨_, _, [.fromIp write], kept, granted, by rw [frames, ← bytes, ← octets]; rfl, took,
        fun _ _ => media⟩
    | false =>
      exact ⟨_, _, [.throughLink write], kept, granted, by rw [frames, ← bytes, ← octets]; rfl, took,
        fun _ here => nomatch List.mem_singleton.mp here⟩

end Step

#print axioms PublicPollAt.turn_wrote

end StackGlue.Poll
