import StackProofs.Top.Glue.PollPublicPollJoinReportsArrive
import StackProofs.Top.Glue.PollPublicPollJoinRxDeliver
import StackProofs.Top.Glue.PollPublicPollJoinRxUntaught

/-! # One native delivery is one step of the joined layers

With Link read without the receive limit. The path report a transport may still hold
from before makes no difference to what is proved. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold StackIpLessons
open StackDriven.Prepare (ipTakes ipLearns networkTakes networkTold transportsTakes transportsLearns)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Empty

variable {im : IpMemory} {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O) (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- IP held the packet and has no record of it: the transports, told of a route that ends (`told`), are asked for a
report and IP lets the packet go, on both sides. -/
theorem deliver_ip_held_none_eq (s : stackOn! lm im) (u told : StackDriven.Transports T X B G C O U P D A)
    (turn chosen holder : layer.Turn) (inner : layer.Pending (fictionet_interface_packets.Frame U32))
    (outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (frame : Slice U8) (packet link ip : _)
    (linkUp : lm.takes.arrive s.link s.last_now { bytes := frame } = ok (.Up packet, link))
    (ipHeld : (ipTakes im).arrive s.ip s.last_now packet = ok (.Held, ip))
    (held : (ipTakes im).held ip = ok none)
    (first : StackEffect.RouteTold (hosts tcp udp) s.ip s.last_now u told) :
    Stack.deliver_frame lm.mem im.mem (hosts tcp udp) s u frame =
      StackGlue.joinedDelivery tcp udp s told turn chosen holder inner outer frame := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    lm.mem s.link s.last_now { bytes := frame } = _ at linkUp
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
    (StackEffect.Tx.ipMem im) s.ip s.last_now packet = _ at ipHeld
  have lower : (networkTakes lm im).arrive ⟨s.link, s.ip, inner⟩ s.last_now { bytes := frame } =
      ok (.Held, ⟨link, ip, inner⟩) := by
    unfold networkTakes
    dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
    unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
    simp only [linkUp, ipHeld, bind_ok, uncurry_apply_pair, layer.teach, StackDriven.Prepare.ipLearns,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
  have lowerHeld : (networkTakes lm im).held ⟨link, ip, inner⟩ = ok none := held
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.held
    (StackEffect.Tx.ipMem im) ip = _ at held
  have lesson (ip : StackDriven.IpState im) := StackGlue.teach_eq tcp udp { s with link, ip }
    ⟨told.tcp, fictionet_layer_tcp.PROTOCOL, told.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩ inner s.last_now
  dsimp only at lesson
  unfold Stack.deliver_frame StackGlue.joinedDelivery StackGlue.ifaceArrive
  rw [linkUp, bind_ok]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through
  rw [lower, bind_ok]
  have through : layer.held_through (networkTakes lm im) (networkTold lm im) (transportsTakes tcp udp)
      (transportsLearns tcp udp) ⟨link, ip, inner⟩
      ⟨told.tcp, fictionet_layer_tcp.PROTOCOL, told.udp, fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩ s.last_now =
      Std.bind (deliver_ip_held (hosts tcp udp) im.mem ip told s.last_now)
        (fun (ip, transports) => ok (⟨link, ip, inner⟩, ⟨transports.tcp, fictionet_layer_tcp.PROTOCOL, transports.udp,
          fictionet_layer_udp.PROTOCOL, turn, chosen, holder⟩)) := by
    unfold layer.held_through deliver_ip_held
    rw [lowerHeld, held]
    simp only [Std.bind_assoc, bind_ok, uncurry_apply_pair, layer.Chain.Insts.Fictionet_coreLayerHolds.release, lesson]
  simp only [through, deliver_ip_packet, first.goes_on, ipHeld, bind_ok, uncurry_apply_pair, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun taught => ?_)
  obtain ⟨_, ⟨_, _⟩⟩ := taught
  simp only [bind_ok, uncurry_apply_pair]

end Empty

variable {p : PublicProfile} {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {takes : Prop}

local notation "PTcp" => p.tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => p.udp.fictionet_layer_udpmemoryMemoryInst
local notation "Hosts" => hosts PTcp PUdp

/-- Where the joined layers are after a native delivery they made as one arrival. -/
private theorem delivered_view {s : p.Iface} {next : stackOn! p.link p.ip} {before mid after : p.Sockets} {control : Control}
    {frame : Slice U8} (ran : Stack.deliver_frame p.link.mem p.ip.mem Hosts s.stack (socketTransports before) frame =
      ok (next, socketTransports after))
    (same_ : Stack.deliver_frame p.link.mem p.ip.mem Hosts s.stack (socketTransports before) frame =
      StackGlue.joinedDelivery PTcp PUdp s.stack (socketTransports mid) control.turn control.chosen control.holder
        control.networkPending control.transportPending frame) :
    ∃ answer holder, StackGlue.ifaceArrive PTcp PUdp p.link p.ip (joinedView s mid control) s.stack.last_now
      { bytes := frame } = ok (answer, joinedView { s with stack := next } after { control with holder }) := by
  have joined := same_.symm.trans ran
  unfold StackGlue.joinedDelivery at joined
  obtain ⟨⟨answer, final⟩, arrived, joined⟩ := Library.bind_ok_inv joined
  obtain ⟨_, due, joined⟩ := Library.bind_ok_inv joined
  obtain ⟨stacked, hosts⟩ := Library.ok_pair_inj joined
  rw [stacked] at due
  obtain ⟨hnp, htp, control_⟩ := ifaceArrive_control_eq PTcp PUdp arrived
  simp only [pairControl, Prod.mk.injEq] at control_
  obtain ⟨hf, hs, ht, hc⟩ := control_
  have hTcp : after.tcp.host = final.upper.first := (congrArg StackDriven.Transports.tcp hosts).symm
  have hUdp : after.udp.udp = final.upper.second := (congrArg StackDriven.Transports.udp hosts).symm
  have stack : next.link = final.lower.lower ∧ next.ip = final.lower.upper := by
    rw [StackEffect.sync_link_due_eq] at due
    split at due <;> (cases Library.ok_inj due; exact ⟨rfl, rfl⟩)
  refine ⟨answer, final.upper.holder, arrived.trans (congrArg (fun x => ok (answer, x)) ?_)⟩
  rcases final with ⟨⟨jl, ji, jnp⟩, ⟨jf, jfn, js, jsn, jturn, jchosen, jhold⟩, jtp⟩
  dsimp only at hnp htp hf hs ht hc hTcp hUdp stack
  simp only [joinedView, hnp, htp, hf, hs, ht, hc, hTcp, hUdp, stack.1, stack.2]

/-- A delivered frame. TCP got a record of it, and something went up for it, only where that marked the sockets. What went up is in the entries. -/
theorem publicJoined_deliver (spec : PublicIpSpec p) (linkMtu : m.base.linkCfg.deviceMtu = m.base.mtu.val)
    (cap : T.val < U64.max) (udpLaws : PublicUdpLawfulSince p) (linked : LinkedRecords m.linkEvents m.ipEvents)
    {s : p.Iface} {next : stackOn! p.link p.ip} {before after : p.Sockets} {control : Control} {frame : Slice U8}
    (now : s.stack.last_now = T)
    (ran : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) s.stack before frame = ok (next, after))
    (at_ : PublicJoinedSince m host T (PublicAtMost p T) (SocketsMarked after) takes (joinedView s before control) []) :
    ∃ holder H, PublicJoinedSince m host T (PublicAtMost p T) (SocketsMarked after) takes
        (joinedView { s with stack := next } after { control with holder }) H ∧
      framesOf H = [.received frame.val] ∧ (downs H).filterMap wentFrame = [] ∧
      (outs H ≠ [] → SocketsMarked after) ∧ EntriesTold before after (outs H) := by
  have hosts_ := socket_hosts_read (tcp := p.tcp) p.storage.udpEntries s control
  have hostsRan := hosts_.deliver_frame ran
  subst now
  obtain ⟨mid, first⟩ := FrameTold.of_run ran
  replace at_ : PublicJoinedSince m host s.stack.last_now (PublicAtMost p s.stack.last_now) (SocketsMarked after) takes
      (joinedView s mid control) [] := first.keeps at_ (publicJoined_told udpLaws at_)
  have hostsFirst := first.read hosts_.unblocked
  have joined : Stack.deliver_frame p.link.mem p.ip.mem Hosts s.stack (socketTransports before) frame =
      StackGlue.joinedDelivery PTcp PUdp s.stack (socketTransports mid) control.turn control.chosen control.holder
        control.networkPending control.transportPending frame → ∃ holder H,
      PublicJoinedSince m host s.stack.last_now (PublicAtMost p s.stack.last_now) (SocketsMarked after) takes
        (joinedView { s with stack := next } after { control with holder }) H ∧
      framesOf H = [.received frame.val] ∧ (downs H).filterMap wentFrame = [] ∧
      (outs H ≠ [] → SocketsMarked after) ∧ EntriesTold before after (outs H) := fun same_ => by
    obtain ⟨_, holder, arrived⟩ := delivered_view hostsRan same_
    obtain ⟨H, kept, frames, downward, made⟩ := publicJoined_arrive spec linkMtu cap udpLaws linked
      (fun handed => (deliver_frame_tells ran first handed).1) at_ arrived
    refine ⟨holder, H, by simpa only [List.nil_append] using kept, frames, downward, deliver_frame_told ran first made⟩
  have run := hostsRan
  unfold Stack.deliver_frame at run
  obtain ⟨⟨answer, link⟩, linkRan, run⟩ := Library.bind_ok_inv run
  have went_ := hostsFirst.of_link linkRan
  cases answer with
  | Done => exact joined (went_ ▸ StackGlue.deliver_link_done_eq PTcp PUdp s.stack _ _ _ _ _ _ frame link linkRan)
  | Refused why => exact joined (went_ ▸ StackGlue.deliver_link_refused_eq PTcp PUdp s.stack _ _ _ _ _ _ frame why link linkRan)
  | Held => exact (LinkLayerTop.arrive_ne_held _ linkRan).elim
  | Up packet =>
    obtain ⟨⟨_, hostsOut⟩, handed, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨refusal, ip', hostsMid⟩, handed, went⟩ := Library.bind_ok_inv handed
    unfold deliver_ip_packet at handed
    replace handed := (went_.goes_on _).symm.trans handed
    obtain ⟨⟨answer, ip⟩, ipRan, handed⟩ := Library.bind_ok_inv handed
    cases answer with
    | Done => exact joined (StackGlue.deliver_ip_consumed_eq PTcp PUdp s.stack _ _ _ _ _ _ _ frame packet link ip _ linkRan
        ipRan went_ (.inl rfl))
    | Refused why => exact joined (StackGlue.deliver_ip_consumed_eq PTcp PUdp s.stack _ _ _ _ _ _ _ frame packet link ip _
        linkRan ipRan went_ (.inr ⟨why, rfl⟩))
    | Held =>
      obtain ⟨_, held, _⟩ := Library.bind_ok_inv handed
      unfold deliver_ip_held at held
      obtain ⟨record, read, held⟩ := Library.bind_ok_inv held
      cases record with
      | none => exact joined (deliver_ip_held_none_eq PTcp PUdp s.stack _ _ _ _ _ _ _ frame packet link ip linkRan ipRan read went_)
      | some record =>
        obtain ⟨_, took, _⟩ := Library.bind_ok_inv held
        obtain ⟨⟨_, _⟩, arrived, _⟩ := Library.bind_ok_inv took
        have pair := (StackGlue.transport_arrive_eq PTcp PUdp (socketTransports mid) control.turn control.chosen control.holder
          s.stack.last_now record).symm.trans arrived
        obtain ⟨⟨answer, pair⟩, pairRan, _⟩ := Library.bind_ok_inv pair
        exact joined (StackGlue.deliver_ip_held_eq PTcp PUdp s.stack _ _ _ _ _ _ _ frame packet record link ip answer pair
          linkRan ipRan read went_ pairRan)
    | Up record =>
      obtain ⟨isError, kind, handed⟩ := Library.bind_ok_inv handed
      obtain ⟨⟨why, hosts⟩, arrived, handed⟩ := Library.bind_ok_inv handed
      obtain ⟨⟨answer, pair⟩, pairRan, told⟩ := Library.bind_ok_inv
        ((StackGlue.transport_arrive_eq PTcp PUdp (socketTransports mid) control.turn control.chosen control.holder
          s.stack.last_now record).symm.trans arrived)
      cases isError with
      | true => exact joined (StackGlue.deliver_ip_up_eq PTcp PUdp s.stack _ _ _ _ _ _ _ frame packet record link ip answer
          pair true linkRan ipRan kind went_ pairRan (by simp))
      | false =>
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj told
        obtain ⟨_, answered, handed⟩ := Library.bind_ok_inv handed
        obtain ⟨rfl, rest⟩ := Library.ok_pair_inj handed
        cases rest
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj went
        obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
        obtain ⟨stacked, hosts⟩ := Library.ok_pair_inj run
        rw [stacked] at due
        have network : (networkTakes p.link p.ip).arrive ⟨s.stack.link, s.stack.ip, control.networkPending⟩
            s.stack.last_now { bytes := frame } = ok (.Up record, ⟨link, ip, control.networkPending⟩) := by
          change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
            p.link.mem s.stack.link s.stack.last_now { bytes := frame } = _ at linkRan
          change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.arrive
            (StackEffect.Tx.ipMem p.ip) s.stack.ip s.stack.last_now packet = _ at ipRan
          unfold networkTakes
          dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
          unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive layer.arrive_through layer.up_through
          simp only [linkRan, ipRan, bind_ok, uncurry_apply_pair, layer.teach, StackDriven.Prepare.ipLearns,
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson,
            fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLearnsNoLesson.learned]
        obtain ⟨low, refused, kept⟩ := chain_arrive_untaught (publicNet_lawful spec linkMtu cap).unlessoned
          (publicNet_answers spec linkMtu cap).unlessoned (publicTransports_lawful udpLaws)
          (fun inv here => ⟨(publicNet_hands publicIp_reads linked PublicLinkSince.related).unlessoned _ _ _ inv here,
            (deliver_frame_tells ran first ⟨_, _, network, .inl rfl⟩).1⟩)
          s.stack.last_now rfl { bytes := frame } trivial at_ network pairRan
          (transports_arrive_ne_held PTcp PUdp pairRan)
        have lowEq : low = ⟨link, ip', control.networkPending⟩ := by
          cases answer with
          | Refused why =>
            change (do
              let u ← (ipTakes p.ip).refused ip s.stack.last_now why
              ok (⟨link, u, control.networkPending⟩ : Network p.link p.ip)) = ok low at refused
            change (ipTakes p.ip).refused ip s.stack.last_now why = ok ip' at answered
            rw [answered, Std.bind_ok] at refused
            exact (Library.ok_inj refused).symm
          | Held => exact absurd rfl (transports_arrive_ne_held PTcp PUdp pairRan)
          | Done | Up _ =>
            obtain rfl := Library.ok_inj answered
            exact (Library.ok_inj refused).symm
        subst lowEq
        have control_ := pair_arrive_keeps_control PTcp PUdp pairRan
        simp only [pairControl, Prod.mk.injEq] at control_
        obtain ⟨hf, hs, ht, hc⟩ := control_
        have hTcp : after.tcp.host = pair.first := (congrArg StackDriven.Transports.tcp hosts).symm
        have hUdp : after.udp.udp = pair.second := (congrArg StackDriven.Transports.udp hosts).symm
        have stack : next.link = link ∧ next.ip = ip' := by
          rw [StackEffect.sync_link_due_eq] at due
          split at due <;> (cases Library.ok_inj due; exact ⟨rfl, rfl⟩)
        have view : joinedView { s with stack := next } after { control with holder := pair.holder } =
            { joinedView s mid control with lower := ⟨link, ip', control.networkPending⟩, upper := pair } := by
          rcases pair with ⟨jf, jfn, js, jsn, jturn, jchosen, jhold⟩
          dsimp only at hf hs ht hc hTcp hUdp
          simp only [joinedView, hf, hs, ht, hc, hTcp, hUdp, stack.1, stack.2]
        rw [← view, List.nil_append] at kept
        refine ⟨_, _, kept, (answered_frames _ _).1, (answered_frames _ _).2, deliver_frame_told ran first
          (.inr ⟨record, answer, pair, ⟨_, _, network, .inl rfl⟩, pairRan, by cases answer <;> rfl⟩)⟩

#print axioms deliver_ip_held_none_eq
#print axioms publicJoined_deliver

end StackGlue.Poll
