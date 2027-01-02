import StackProofs.Top.Glue.PollPublicPollJoinStackLower
import StackProofs.Top.Glue.PollPublicPollJoinRxLimit
import StackProofs.Top.Glue.PollPublicPollJoinRxWent
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinSteps
import StackProofs.Top.Glue.PollPublicPollJoinSent
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicPollJoinUdpLawful
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeReceive
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollPullRoutes
import StackProofs.Top.Glue.PollUdpSourceCacheIngress
import StackProofs.Top.Glue.PollEntryPrefixLowerReadiness
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollNetTraceSettings
import StackProofs.Top.Glue.SocketsInStep

/-! # One received frame as a step of the model

A frame within the receive limit is one arrival of the joined layers. A longer one is
shown as over the limit: no layer reads it, and Link's clock may move. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

open LinkLayerForm (LinkConfigEv)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The joined layers where nothing has passed: each layer at its history. -/
private theorem PublicJoinedSince.at_rest {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64}
    {clock : StackDriven.IpState p.ip → List PollIpEv → Prop}
    {heard takes : Prop} {state : p.State} {control : Control}
    (link : PublicLinkSince m T takes (unlimitedStack state.ifaceState.stack).link [])
    (ip : PublicIpKept m state.ifaceState.stack.ip m.ipLog m.ipEvents) (ready : clock state.ifaceState.stack.ip [])
    (pair : PairInv ipUpRouted (PublicTcpSince m host T) (PublicUdpSince m) (publicView state control).upper []) :
    PublicJoinedSince m host T clock heard takes (publicView state control) [] := by
  exact ⟨[], [], ⟨[], ⟨[], [], link,
    ⟨.start ip, ready⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl,
    KeepsDeferrals.nil⟩, rfl⟩, ⟨pair, fromBelow_nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩

/-- Both transports where a step starts. -/
private theorem PublicPollAt.transports {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) (control : Control) {T : U64} :
    PairInv ipUpRouted (PublicTcpSince m (tcpAtMtu state.sockets.tcp.host m.base.mtu) T) (PublicUdpSince m)
      (publicView state control).upper [] :=
  ⟨[], [], at_.tcp.since synced T, ⟨⟨_, _, _, _, at_.udpSince⟩, .nil⟩, .nil⟩

/-- Where a frame was delivered, the facts the layers do not say. -/
private theorem PublicPollAt.deliver_frame_facts {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    {frame : Slice U8} {stack : stackOn! p.link p.ip} {set : p.Sockets} {dev : p.D}
    (run : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets frame = ok (stack, set))
    (limit : stack.link.receive_limit = before.ifaceState.stack.link.receive_limit)
    (synced : PublicSynced p ⟨{ before.ifaceState with stack }, dev, set⟩ m) :
    PublicStepFrame before ⟨{ before.ifaceState with stack }, dev, set⟩ m := by
  obtain ⟨ready, clock⟩ := deliver_frame_keeps_ready (socketUpper p.tcp p.udp) run at_.lower.ready
  obtain ⟨sources, addresses, sizes, _⟩ := deliver_frame_keeps_udp_source_fields (socketUpper p.tcp p.udp) run
  have table := udpDeliverFrame_aged p.storage.udpLayer p.storage.udpEntries run
  exact {
    ready
    sources := at_.lower.sources.of_cache_eq sources addresses
    anyIpCopied := by
      change (addressListsOf stack.addresses).any_ip = stack.ip.host.config.any_ip
      rw [addresses, (deliver_frame_keeps_installed_routes (socketUpper p.tcp p.udp) run).anyIp]
      exact at_.lower.anyIpCopied
    sizesCopied := by change PayloadsAt _ stack.sizes; rw [sizes]; exact at_.lower.sizesCopied
    medium := (deliver_frame_keeps_fields (socketUpper p.tcp p.udp) run).2.2.2
    bare := by
      change stack.link.medium = _ → stack.lookups = _
      rw [(deliver_frame_keeps_fields (socketUpper p.tcp p.udp) run).2.2.2,
        (deliver_frame_keeps_config_gen (socketUpper p.tcp p.udp) run).2]
      exact at_.lower.bare
    marked := by
      change StackConfigGenMarked stack.config_gen
      rw [(deliver_frame_keeps_config_gen (socketUpper p.tcp p.udp) run).1]; exact at_.lower.marked
    link := (deliver_frame_keeps_link · run)
    maxTime := by change stack.last_now.val ≤ _; rw [clock]; exact at_.lower.maxTime
    timeRead := by change _ = ok stack.last_now; rw [clock]; exact at_.lower.timeRead
    installed := at_.lower.installed.of_same (deliver_frame_keeps_installed_routes (socketUpper p.tcp p.udp) run)
    limit
    changed := rfl
    context := rfl
    table := table.steady.occupied at_.udp.carrier.table p.storage.udpLayer.rows
    rooms := at_.udp.rooms.aged p.storage.udpEntries table
    synced }

/-- One frame the device gave, delivered and released. -/
theorem public_frame_law (p : PublicProfile) (spec : PublicIpSpec p) : PublicFrameLaw p := by
  intro before now frame lent released stack set _ run _ m at_ synced
  obtain ⟨cap, callNow_, callTime_⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have ceiling : PublicAtMost p before.ifaceState.stack.last_now before.ifaceState.stack.ip [] := by
    refine ⟨?_, .nil⟩; rw [callTime_]; exact at_.lower.ready.ipClock
  let after : p.State := ⟨{ before.ifaceState with stack }, released, set⟩
  rcases deliver_frame_limit run with ⟨fits, limit, free⟩ | ⟨long, over⟩
  · obtain ⟨link, from_, _, joined⟩ := at_.joined synced (clock := PublicAtMost p before.ifaceState.stack.last_now)
      ceiling initControl (heard := SocketsMarked set) (takes := True)
    let start : p.Iface := { before.ifaceState with stack := { unlimitedStack before.ifaceState.stack with link } }
    have whole : Stack.deliver_frame p.link.mem p.ip.mem (socketUpper p.tcp p.udp) start.stack before.sockets frame =
        ok (unlimitedStack stack, set) := by
      rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
      · exact free
      · exact (deliver_frame_eq_of_link_arrive_eq (stack := unlimitedStack before.ifaceState.stack)
          (m.base.linkClock.arrive_bridge _ staged reached)).symm.trans free
    obtain ⟨holder, H, reached, frames, quiet, up, written⟩ := publicJoined_deliver spec m.base.linkMtu cap
      (public_udp_lawful_since p) at_.crossed.lower.linked (s := start) (control := initControl) rfl whole joined
    exact (PublicJoinedOver.ran (after := after) (shown := [.received frame])
      (device := fun events => events = [.received frame]) at_ reached (PublicLinkSince.remains (after := after.ifaceState)) (·.2)
          (at_.deliver_frame_facts run limit reached.synced)
      (·.elim (deliver_frame_keeps_marks run).marked (·.elim id up)) written
      (by simp [PublicObservation.ofDevice]) rfl frames.symm (by simp) (.inr quiet)
      (by simpa [PublicObservation.framesRead] using fits) (by simp [PublicObservation.framesOverLimit])).weaken
        (fun _ h => h) fun _ base _ ⟨same, sent, ⟨_, events, _, none_⟩, _, placed⟩ =>
          ⟨same, ⟨sent, _, events, none_⟩, base, placed trivial⟩
  · have rested : PublicJoinedSince m (tcpAtMtu before.sockets.tcp.host m.base.mtu) before.ifaceState.stack.last_now
        (PublicAtMost p before.ifaceState.stack.last_now) False True (publicView after initControl) [] := by
      obtain ⟨link, from_, rel, ipRel⟩ : ∃ link, PublicLinkFrom m before link ∧
          m.base.link.Rel₁ link m.linkLog m.linkEvents ∧
          IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart before.ifaceState.stack.ip m.ipLog
            m.ipEvents := by
        rcases at_.lower.lower with staged | aligned
        · exact ⟨_, .inr ⟨_, staged.link, staged.targetTime, rfl⟩, m.base.linkClock.at_target staged.link, staged.ip⟩
        · exact ⟨_, .inl rfl, aligned.link, aligned.ip⟩
      obtain ⟨_, told, ipNext⟩ := (spec m).unblocked ⟨ipRel, .refl⟩
      obtain rfl := Library.ok_inj (told.symm.trans over.ip)
      obtain ⟨_, heard, pair, _⟩ := (publicTransports_lawful (m := m) (T := before.ifaceState.stack.last_now)
        (public_udp_lawful_since p)).unblocked ⟨at_.transports synced initControl, fromBelow_nil (P := TcpHears False)⟩
      obtain rfl := Library.ok_inj (heard.symm.trans
        (pair_unblocked_socket_eq p.tcp p.udp initControl.turn initControl.chosen initControl.holder over.told))
      have old := at_.link_arp_at from_ rel
      obtain ⟨es, linkNext, linkNorm, linkStamped, keeps, places⟩ := over.linkWentWithArpRecord at_.lower.medium from_ rel
      have new : LinkArpAt m.base (unlimitedStack stack).link (m.linkLog ++ es) := fun eth =>
        ⟨m.base.arp_clock_lt_of_stamped eth rel linkNext (old eth).1 linkStamped,
          keeps eth (old eth).1 (old eth).2⟩
      refine PublicJoinedSince.at_rest
        (by
          refine ⟨es, ?_⟩
          rw [List.append_nil]
          exact ⟨⟨⟨⟨linkNext, EventTailFrom.refl.append linkNorm⟩, at_.linkLeft.append_log⟩, new, fun _ _ _ => ⟨es, rfl, places⟩⟩, linkStamped⟩) ⟨ipNext, rfl⟩ ?_ ?_
      · refine ⟨?_, .nil⟩
        change stack.ip.host.now.val ≤ _
        rw [ip_unblocked_keeps_now over.ip]; exact ceiling.1
      · exact pair
    have limit : stack.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
      rcases over.link with ⟨_, same_⟩ | ⟨_, same_⟩
      · rw [same_]
      · exact LinkLayerTop.advance_keeps_receive_limit same_
    exact (PublicJoinedOver.ran (after := after) (shown := [.overLimit frame]) (H := [])
      (device := fun events => events = [.received frame]) at_ rested PublicLinkSince.remains (·.2)
          (at_.deliver_frame_facts run limit rested.synced)
      (·.elim (deliver_frame_keeps_marks run).marked (·.elim False.elim (absurd rfl)))
      (.none (unblocked_kept over.told))
      (by simp [PublicObservation.ofDevice]) rfl rfl (by simp) (.inl rfl)
      (by simp [PublicObservation.framesRead]) (by simpa [PublicObservation.framesOverLimit] using long)).weaken
        (fun _ h => h) fun _ base _ ⟨same, sent, ⟨_, events, _, none_⟩, _, placed⟩ =>
          ⟨same, ⟨sent, _, events, none_⟩, base, placed trivial⟩

#print axioms public_frame_law

end StackGlue.Poll
