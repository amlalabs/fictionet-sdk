import IpLayer.Top.Wrap
import StackProofs.Top.Glue.PollNetTraceInsideSent
import StackProofs.Top.Glue.PollNetTraceWriteProducerCross
import StackProofs.Top.Glue.PollPublicPollJoinInside
import StackProofs.Top.Glue.PollPublicPollJoinInsideSend
import StackProofs.Top.Glue.PollPublicPollJoinTurnDone
import StackProofs.Top.Glue.TransportProtocolNumbers
import UdpLayer.Top.SentUnit

/-! # A turn whose packet stays inside the host is a step of the model

The transport gave IP one unit. IP logged the packet, and took it in in the same step, with what the host owes itself for it. The
device saw nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin (tcpTakes udpTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- After the unit was given nothing else is, and no datagram of the program ends: what UDP handed up ends none. -/
private theorem PublicStepDone.Stands.quiet {done : PublicStepDone p} {m : PublicModel p}
    {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {after : p.State} {mid : p.Sockets} {more : List JoinedEv}
    (stands : done.Stands m host T after) (unasked : NoUnitAbove done.ip) (noCall : NoCallAbove done.items)
    (out : ups done.pair = outs more) (heard : PublicHeard mid after.sockets more) :
    writtenUnitsDown done.pair = [] ∧ writtenUnitsDown done.tcp = [] ∧ writtenUnitsDown done.items = [] ∧
      done.items.filterMap PublicUdpHistoryItem.finish = [] := by
  have none_ : writtenUnitsDown done.pair = [] := by rw [← stands.upper.written_units]; exact unasked.unlesson.written
  have both : writtenUnitsDown done.tcp = [] ∧ writtenUnitsDown done.items = [] := by
    have order := stands.merged.written_units_interleave
    rw [none_] at order
    generalize writtenUnitsDown done.tcp = a at order ⊢
    generalize writtenUnitsDown done.items = b at order ⊢
    cases order
    exact ⟨rfl, rfl⟩
  refine ⟨none_, both.1, both.2, List.filterMap_eq_nil_iff.mpr fun item here => ?_⟩
  obtain ⟨-, reports, told, -⟩ := heard.told
  have handed := (stands.merged.ups_second (out.trans told)).2
  cases item with
  | down asked => cases asked with
    | unit rq octets =>
      have there : (rq, octets) ∈ writtenUnitsDown done.items :=
        List.mem_filterMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, here, rfl⟩, rfl⟩
      rw [both.2] at there; cases there
    | _ => rfl
  | up x => cases x with
    | record x =>
      have there : .record x ∈ ups done.items := List.mem_filterMap.mpr ⟨_, here, rfl⟩
      rw [handed] at there
      obtain ⟨_, among, is_⟩ := List.mem_map.mp there
      cases is_
      exact heard.unended x (told ▸ List.mem_map.mpr ⟨_, among, rfl⟩)
    | answer => exact (noCall.1 _ here).elim
    | _ => rfl
  | _ => rfl

/-- What the transport `turn` passed when it gave IP `octets` for `unit`: that alone. A datagram ends by it, and one from 0.0.0.0
went under its permission. What a SYN passed in the queue of replies had been put off. -/
def PublicTurnGave (turn : layer.Turn) (before : p.State) (m : PublicModel p) (mid : p.Sockets)
    (unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (octets : List U8) : Prop :=
  ∃ tcpLog tcp items udp log accepted ends,
    PublicGave m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now mid (unit.requested, octets)
        tcpLog tcp items udp log accepted ends ∧
    match turn with
    | .First => tcp = [.down (.unit unit.requested octets)] ∧ items = [] ∧
        TcpTop.SynsPass PTcp (tcpAtMtu before.sockets.tcp.host m.base.mtu) m.tcpLog tcpLog
    | .Second => tcp = [] ∧ items = [.down (.unit unit.requested octets)] ∧ ∃ id, ends = [(id, .sent octets)] ∧
        (unit.requested.initializing = true → UdpGoes p before.sockets m.accepted id)

/-- **A packet that a transport sends to the host itself is a step of the model**, and the device call of none. -/
theorem PublicPollAt.sent_inside (udpLaws : PublicUdpLawfulSince p) {before after : p.State} {m : PublicModel p}
    {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time} (at_ : PublicPollAt p before m)
    (ready : PublicTurnReady p before m) (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after .Sent) (dev : after.dev = before.dev) {made : List (IpCallAt p.ip)}
    (listed : turnStepCalls p turn isIp now before = ok made) {Host : Type} {prepared emit} {mid : Host → p.Sockets}
    (sent : CrossedTurn (socketUpper p.tcp p.udp) before.ifaceState prepared emit mid made after.ifaceState after.sockets)
    (kept : ∀ host, SocketsKept before.sockets (mid host))
    (beside : turn = .Second → (∀ host, (mid host).tcp = before.sockets.tcp) ∧
      ∀ {unit host}, prepared = ok (some unit, host) → unit.requested.protocol.val = 17)
    (asks : ∀ {unit host}, prepared = ok (some unit, host) → unit.requested.protocol.val ≠ 1 ∧ unit.requested.protocol.val ≠ 58 ∧
      (unit.requested.protocol.val ≠ 17 → unit.requested.options.len = 0#u8) ∧ unit.requested.payload.val = min unit.len.val 4294967295)
    (same : ∀ {host left lent body}, emit host lent = ok (left, body) → body.length = lent.length)
    (gives : ∀ {unit host left lent body}, prepared = ok (some unit, host) → lent.length = unit.len.val → emit host lent = ok
        (left, body) →
      PublicTurnGave turn before m (mid left) unit body.val) :
    ∃ unit, PublicPollRan p before after m
      (fun events => PublicDeviceSent p now before after events ∧
        events = ([] : List (PublicDeviceCall p.D)).filterMap PublicDeviceCall.written)
      (fun next => PublicSynced p after next ∧ PublicTurnReady p after next ∧ PublicTurnUnit turn .Sent [] m next unit ∧
        PublicSentStill m next ∧ PublicTurnNative p turn isIp now [] before after m next unit) := by
  obtain ⟨iface, dev', set'⟩ := after
  obtain rfl : dev' = before.dev := dev
  dsimp only at sent
  cases sent with
  | @mk unit _ head total lent body room packet wrapped memory left last heard ip _ next turns offered header home sum wrote stood
      wraps
      written delivered rest one =>
  obtain ⟨not4, not6, bare, payload⟩ := asks offered
  have length := same wrote
  obtain ⟨tcpLog, tcp, items, udp, log, accepted, ends, gave, passed⟩ := gives offered (inside_out_length stood length sum) wrote
  obtain ⟨cap, within, -⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  obtain ⟨ipLog, went, routed, head, holder, more, joined, hears, settled, owed, apart⟩ := publicJoined_gave
    (links := fun s h => s = before.ifaceState.stack.link ∧ h = []) (heard := SocketsMarked set') udpLaws at_.crossed.lower.linked
    (by rintro _ _ ⟨-, rfl⟩; exact (at_.link_rests before.ifaceState.stack.ip).related.imp fun _ rel => ⟨_, rel⟩)
    rfl within ready.ip header home not4 not6 bare payload sum length stood wraps written gave delivered rest id ⟨rfl, rfl⟩
    (LayerTimed.start ⟨⟨ready.lower.ip, .refl⟩, rfl⟩) (at_.takes_inside home) initControl
  have run := (StackEffect.Tx.deliver_local_packet_run (ip := { before.ifaceState.stack.ip with
    host := wrapped, reasm := { before.ifaceState.stack.ip.reasm with memory } }) delivered).trans rest.run
  have after_ : IpEgressClockReadyAt before.ifaceState.stack.last_now ip :=
    StackEffect.Tx.InsideRun.keeps_ip (Kept := IpEgressClockReadyAt before.ifaceState.stack.last_now)
      (fun call stands => stands.of_local cap call) run
      (ready.ip.toIpEgressClockReadyAt.of_local cap (.wraps (IpLayerTop.wrap_of_inside wraps)))
  obtain ⟨done, stands, ⟨linkLog, link⟩, stood_, noCall, out, told, -, -⟩ := PublicJoinedOver.done
    (after := ⟨{ before.ifaceState with local_turns := turns, stack := { before.ifaceState.stack with ip, turn := next } },
        before.dev, set'⟩)
    (link := before.ifaceState.stack.link) (control := { initControl with holder }) (Left := fun es h => es = [] ∧ h = []) joined
    (by
      rintro _ ⟨-, rfl⟩
      have rests := at_.link_rests ip next turns
      exact ⟨[], ⟨rests.related, rests.lower, rests.normal, rests.left, rests.arp, rests.stamped⟩, rfl, rfl⟩) (·.2) after_.ceiling
  obtain ⟨pairNone, tcpNone, udpNone, unended⟩ := stands.quiet stood_.2 noCall out hears
  obtain ⟨ordinary, all⟩ := gave.stands went stands stood_.2
  obtain ⟨_, _, _, was⟩ := gave.udpSide
  obtain ⟨_, _, _, ran⟩ := id all.udp
  have noEnds : done.ends = [] := by
    have now_ := List.Forall₂.length_eq ran.read
    have then_ := List.Forall₂.length_eq was.read
    simp only [PublicStepDone.after, List.filterMap_append, unended, List.append_nil, List.length_append] at now_
    exact List.eq_nil_of_length_eq_zero (by omega)
  have gaveUnit := crossed_unit (packet := packet) (now := before.ifaceState.stack.last_now) (after := ip) header stood length
  refine ⟨some (unit.requested, body.val), all.turn medium step at_ (fun was => was.beside at_.ip_at all.ip all.ipStamped
      (at_.takes_inside home) rfl
    stood_.2 (went.inside.mono (List.subset_append_left ..))) (writes := []) ⟨after_, head ready.settled⟩
    (have ⟨_, owes, _⟩ := ready.settled; settled owes.later) ?_ ?_ (by simp) (fun _ _ no => (no rfl).elim)
    (.nil _) rfl (by simp [PublicStepDone.after, link, linkDeviceFrames]) ?_ (.trans (.none (kept left)) (out.symm.subst hears.told)) ?_⟩
  · simpa only [PublicStepDone.after, linkLog, link, List.append_nil] using ready.lower.link
  · refine ⟨(writtenUnitsDown_append [_] done.pair).trans (by rw [pairNone]; rfl), (writtenUnitsDown_append tcp done.tcp).trans ?_,
      (writtenUnitsDown_append items done.items).trans ?_, ?_⟩
    · rw [tcpNone]
      cases turn with
      | First => rw [passed.1]; rfl
      | Second => rw [passed.1]; rfl
    · rw [udpNone]
      cases turn with
      | First => rw [passed.2.1]; rfl
      | Second => rw [passed.2.1]; rfl
    · rintro rfl _ is_
      cases is_
      exact ⟨done.tcp, congrArg (· ++ done.tcp) passed.1, fun no => (no rfl).elim⟩
  · refine fun was_ => was_.elim (fun marked => ?_) fun loud => ?_
    · exact StackEffect.Tx.InsideRun.keeps (Kept := (SocketsMarked ·.2)) (inside_call_marks ·) run ((kept left).marked marked)
    · by_contra still
      exact loud (unheard_of_calls (by simp) all.merged ran.crossing
        (fun record here isTcp => still (told record (by simpa [PublicStepDone.after] using here) isTcp))
        (out.trans (by_contra fun some_ => still (hears.marks some_))))
  · refine ⟨fun again is_ => ?_, ?_, owed, routed.trans ?_, fun second => ?_, ?_,
      fun _ is_ => by cases is_; exact .inl ⟨home, _, header⟩⟩
    · cases Library.ok_inj (is_.symm.trans listed)
      refine ⟨by rw [← ipCallsUnits_writing, one, ipCallsUnits, List.filterMap_cons, gaveUnit]; rfl,
        fun some_ => (some_ (by rw [ipCallsFraming, one]; rfl)).elim, fun call among _ _ _ _ op unitOf => ?_⟩
      have writes : call ∈ ipCallsWriting made := List.mem_filter.mpr ⟨among, by rw [op]; rfl⟩
      rw [one] at writes
      cases List.mem_singleton.mp writes
      cases op
      cases Option.some.inj (gaveUnit.symm.trans unitOf)
      exact ⟨ipLog ++ done.ipLog, rfl, went.inside.mono (List.subset_append_left ..)⟩
    · rintro rfl _ is_
      cases is_
      obtain ⟨-, -, id, single, allowed⟩ := passed
      exact ⟨id, congrArg (m.ended ++ ·) (by rw [single, PublicStepDone.after, noEnds]; rfl), allowed⟩
    · exact (IpLayerTop.host_wrap_keeps (IpLayerTop.wrap_of_inside wraps)).1.routing
    · have udp := (beside second).2 offered
      obtain ⟨own, same, heard⟩ := apart fun tcp => by rw [tcp, tcp_protocol_number] at udp; cases udp
      exact ⟨own, same.trans ((beside second).1 left), heard⟩
    · rintro rfl _ -
      exact ⟨_, rfl, gave.syns_pass stands stood_.2 passed.2.2⟩

/-- **A turn that sent its packet to the host itself is a step of the model.** -/
theorem PublicPollAt.turn_inside (udpLaws : PublicUdpLawfulSince p) {before after : p.State} {m : PublicModel p}
    {turn : layer.Turn} {isIp : Bool} {now : fictionet_core.Time} (at_ : PublicPollAt p before m) (synced : PublicSynced p before m)
    (ready : PublicTurnReady p before m) (medium : isIp = isIpMediumBool before.ifaceState.stack.link.medium)
    (step : PublicTurnStep turn isIp p.driver now before after .Sent) (dev : after.dev = before.dev)
    (turned : match (generalizing := false) turn with
      | .First => TcpTurned isIp p.tcp p.udp before.ifaceState before.sockets .Sent after.ifaceState after.sockets
      | .Second => UdpTurned isIp p.tcp p.udp before.ifaceState before.sockets .Sent after.ifaceState after.sockets) :
    ∃ unit, PublicPollRan p before after m
      (fun events => PublicDeviceSent p now before after events ∧
        events = ([] : List (PublicDeviceCall p.D)).filterMap PublicDeviceCall.written)
      (fun next => PublicSynced p after next ∧ PublicTurnReady p after next ∧ PublicTurnUnit turn .Sent [] m next unit ∧
        PublicSentStill m next ∧ PublicTurnNative p turn isIp now [] before after m next unit) := by
  cases turn with
  | First =>
    obtain ⟨_, listed, -⟩ := tcpStepCalls_ran step
    refine at_.sent_inside udpLaws ready medium step dev listed (turned.sent listed) (fun _ => ⟨⟨id, id, id⟩, rfl, rfl⟩)
        nofun
      (fun offered => ?_) (fun wrote => tcp_emit_length wrote) fun offered length wrote =>
        have ⟨_, gave, syns⟩ := publicTcp_gave at_.tcp synced at_.udpSince (by rfl) offered length wrote
        ⟨_, _, _, _, _, _, _, gave, rfl, rfl, syns⟩
    obtain ⟨payload, protocol, bare⟩ := tcp_unit_request offered
    rw [protocol, tcp_protocol_number]
    exact ⟨by decide, by decide, fun _ => bare, length_min payload⟩
  | Second =>
    obtain ⟨_, listed, -⟩ := udpStepCalls_ran step
    refine at_.sent_inside udpLaws ready medium step dev listed (turned.sent listed) (fun _ => ⟨⟨id, id, id⟩, rfl, rfl⟩)
      (fun _ => ⟨fun _ => rfl, fun offered => ?_⟩) (fun offered => ?_)
      (fun wrote => UdpLayerTop.udp_emit_length (now := before.ifaceState.stack.last_now) wrote)
      fun {_ _ left _ _} offered length wrote => ?_
    · rw [(UdpLayerTop.udp_prepare_receiver_limit_none _ _ _ _ _ offered).2]
      decide
    · rw [(UdpLayerTop.udp_prepare_receiver_limit_none _ _ _ _ _ offered).2]
      exact ⟨by decide, by decide, fun no => (no (by decide)).elim, UdpLayerTop.udp_prepare_payload offered⟩
    · obtain ⟨_, _, _, _, id, gave, allowed⟩ := publicUdp_gave
        (mid := { before.sockets with udp := { before.sockets.udp with udp := left } }) udpLaws at_ (at_.tcp.since synced _)
            offered length wrote
      exact ⟨_, _, _, _, _, _, _, gave, rfl, rfl, id, rfl, allowed⟩

#print axioms PublicPollAt.turn_inside

end StackGlue.Poll
