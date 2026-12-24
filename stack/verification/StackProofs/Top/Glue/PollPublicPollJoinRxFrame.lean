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

/-! # One received frame as a step of the model

A frame within the receive limit is one arrival of the joined layers. A longer one is
shown as over the limit: no layer reads it, and Link's clock may move. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem deliver_frame_keeps_config_gen {R MB : Usize} {U : Type} (above : Upper U) {before out : Stack R MB}
    {u u' : U} {frame : Slice U8} (run : Stack.deliver_frame above before u frame = ok (out, u')) :
    out.config_gen = before.config_gen := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨arrival, _⟩, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨mid, _⟩, finish, run⟩ := Library.bind_ok_inv run
  obtain ⟨last, deadline, run⟩ := Library.bind_ok_inv run
  rw [← (Library.ok_pair_inj run).1]
  have same_ : last.config_gen = mid.config_gen := by
    rw [StackEffect.sync_link_due_eq] at deadline
    split at deadline <;> cases Library.ok_inj deadline <;> rfl
  refine same_.trans ?_
  cases arrival with
  | Done =>
    unfold Stack.link_took at finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
    cases Library.ok_inj finish; rfl
  | Held => obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish; cases Library.ok_inj finish; rfl
  | Refused => cases Library.ok_inj finish; rfl
  | Up =>
    obtain ⟨⟨refused, _, _⟩, _, finish⟩ := Library.bind_ok_inv finish
    cases refused with
    | none => cases Library.ok_inj finish; rfl
    | some =>
      unfold Stack.ip_refused at finish
      obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
      obtain ⟨_, _, finish⟩ := Library.bind_ok_inv finish
      cases Library.ok_inj finish; rfl

/-- The joined layers where nothing has passed: each layer at its history. -/
private theorem PublicJoinedSince.at_rest {m : PublicModel p} {T : U64}
    {clock : StackDriven.IpState p.R p.MB → List PollIpEv → Prop}
    {heard : Prop} {state : p.State} {control : Control}
    (link : ∃ es, LinkNormalFrom m.base.link.Rel₁ m.linkLog (unlimitedStack state.ifaceState.stack).link
      (m.linkLog ++ es) m.linkEvents ∧ Stamped m.linkRules m.linkLog T (m.linkLog ++ es))
    (ip : PublicIpKept m state.ifaceState.stack.ip m.ipLog m.ipEvents) (ready : clock state.ifaceState.stack.ip [])
    (pair : PairInv ipUpRouted
      (LayerTimed (TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst
        p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu) m.tcpRules T m.tcpLog m.tcpEvents)
      (PublicUdpOn m) (publicView state control).upper []) :
    PublicJoinedSince m T clock heard (publicView state control) [] := by
  obtain ⟨es, link⟩ := link
  exact ⟨[], [], ⟨[], ⟨[], [], ⟨es, by rw [List.append_nil]; exact link⟩,
    ⟨.start ip, ready⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl,
    KeepsDeferrals.nil⟩, rfl⟩, ⟨pair, fromBelow_nil⟩, Linked.nil, rfl, rfl, rfl, rfl, rfl, .inl rfl, KeepsDeferrals.nil⟩

/-- Both transports where a step starts. -/
private theorem PublicPollAt.transports {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    (synced : PublicSynced p state m) (control : Control) {T : U64} :
    PairInv ipUpRouted
      (LayerTimed (TcpLayerTopJoin.OpenResolutionRelWithSettle p.tcp.fictionet_layer_tcpmemoryMemoryInst
        p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu) m.tcpRules T m.tcpLog m.tcpEvents)
      (PublicUdpOn m) (publicView state control).upper [] := by
  refine ⟨[], [], LayerTimed.start ?_, ⟨_, _, _, _, at_.udpSince⟩, .nil⟩
  have live := at_.tcp
  unfold PublicTcpReached at live
  have equal : tcpAtMtu state.sockets.tcp.host m.base.mtu = state.sockets.tcp.host := by
    unfold PublicSynced at synced
    rw [← synced]
  rw [equal] at live
  exact live

/-- Where a frame was delivered, the facts the layers do not say. -/
private theorem PublicPollAt.deliver_frame_facts {before : p.State} {m : PublicModel p} (at_ : PublicPollAt p before m)
    {frame : Slice U8} {stack : Stack p.R p.MB} {set : p.Sockets} {dev : p.D}
    (run : Stack.deliver_frame (socketUpper p.tcp p.udp) before.ifaceState.stack before.sockets frame = ok (stack, set))
    (limit : stack.link.receive_limit = before.ifaceState.stack.link.receive_limit)
    (synced : PublicSynced p ⟨{ before.ifaceState with stack }, dev, set⟩ m) :
    PublicStepFrame before ⟨{ before.ifaceState with stack }, dev, set⟩ m := by
  obtain ⟨ready, clock⟩ := deliver_frame_keeps_ready (socketUpper p.tcp p.udp) run at_.lower.ready
  obtain ⟨sources, addresses⟩ := deliver_frame_keeps_udp_source_fields (socketUpper p.tcp p.udp) run
  have table := udpDeliverFrame_aged p.storage.udpLayer p.storage.udpEntries run
  exact {
    ready
    sources := at_.lower.sources.of_cache_eq sources addresses
    anyIpCopied := by
      change (addressListsOf stack.addresses).any_ip = stack.ip.host.config.any_ip
      rw [addresses, (deliver_frame_keeps_installed_routes (socketUpper p.tcp p.udp) run).anyIp]
      exact at_.lower.anyIpCopied
    medium := (deliver_frame_keeps_fields (socketUpper p.tcp p.udp) run).2.2
    marked := by
      change StackConfigGenMarked stack.config_gen
      rw [deliver_frame_keeps_config_gen (socketUpper p.tcp p.udp) run]; exact at_.lower.marked
    deviceMtu := rfl
    maxTime := by change stack.last_now ≤ _; rw [clock]; exact at_.lower.maxTime
    timeRead := by change _ = ok stack.last_now; rw [clock]; exact at_.lower.timeRead
    installed := at_.lower.installed.of_same (deliver_frame_keeps_installed_routes (socketUpper p.tcp p.udp) run)
    limit
    changed := rfl
    addressing := rfl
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
      ceiling initControl (heard := SocketsMarked set)
    let start : p.Iface := { before.ifaceState with stack := { unlimitedStack before.ifaceState.stack with link } }
    have whole : Stack.deliver_frame (socketUpper p.tcp p.udp) start.stack before.sockets frame =
        ok (unlimitedStack stack, set) := by
      rcases from_ with rfl | ⟨target, staged, reached, rfl⟩
      · exact free
      · exact (deliver_frame_eq_of_link_arrive_eq (stack := unlimitedStack before.ifaceState.stack)
          (m.base.linkClock.arrive_bridge _ staged reached)).symm.trans free
    obtain ⟨holder, H, reached, frames, quiet, up⟩ := publicJoined_deliver spec m.base.linkMtu cap
      (public_udp_lawful_since p) at_.crossed.lower.linked (s := start) (control := initControl) rfl whole joined
    have kept : PublicSynced p after m := by
      obtain ⟨_, _, _, ⟨⟨_, _, ⟨_, ⟨_, _, top, _⟩, _⟩, _⟩, _⟩, _⟩ := reached
      exact top.clock_inv.device_mtu_eq
    exact (PublicJoinedSince.ran (after := after) (shown := [.received frame])
      (device := fun events => events = [.received frame]) at_ reached (at_.deliver_frame_facts run limit kept)
      (·.elim (deliver_frame_keeps_marks run).marked (·.elim id up))
      (by simp [PublicObservation.ofDevice]) rfl frames.symm (by simp) (.inr quiet)
      (by simpa [PublicObservation.framesRead] using fits) (by simp [PublicObservation.framesOverLimit])).weaken
        (fun _ h => h) fun _ _ _ ⟨same, sent, ⟨_, events, _, none_⟩, _⟩ => ⟨same, sent, PublicModel.units_of_none events none_⟩
  · have rested : PublicJoinedSince m before.ifaceState.stack.last_now
        (PublicAtMost p before.ifaceState.stack.last_now) False (publicView after initControl) [] := by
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
        (pair_unblocked_socket_eq p.tcp p.udp before.ifaceState.stack.turn initControl.holder over.told).1)
      obtain ⟨es, linkNext, linkNorm, linkStamped⟩ := over.linkWent at_.lower.medium from_ rel
      refine PublicJoinedSince.at_rest ⟨es, ⟨linkNext, EventTailFrom.refl.append linkNorm⟩, linkStamped⟩ ⟨ipNext, rfl⟩ ?_ ?_
      · refine ⟨?_, .nil⟩
        change stack.ip.host.now.val ≤ _
        rw [ip_unblocked_keeps_now over.ip]; exact ceiling.1
      · have turn := (deliver_frame_keeps_fields (socketUpper p.tcp p.udp) run).2.1
        change PairInv _ _ _ (⟨set.tcp.host, _, set.udp.udp, _, stack.turn, _⟩ : TransportPair _ _ _ _ _ _ _ _ _ _) _
        rw [turn]; exact pair
    have kept : PublicSynced p after m := by
      obtain ⟨_, _, _, ⟨⟨_, _, ⟨_, ⟨_, _, top, _⟩, _⟩, _⟩, _⟩, _⟩ := rested
      exact top.clock_inv.device_mtu_eq
    have limit : stack.link.receive_limit = before.ifaceState.stack.link.receive_limit := by
      rcases over.link with ⟨_, same_⟩ | ⟨_, same_⟩
      · rw [same_]
      · rw [same_]; rfl
    exact (PublicJoinedSince.ran (after := after) (shown := [.overLimit frame]) (H := [])
      (device := fun events => events = [.received frame]) at_ rested (at_.deliver_frame_facts run limit kept)
      (·.elim (deliver_frame_keeps_marks run).marked (·.elim False.elim (absurd rfl)))
      (by simp [PublicObservation.ofDevice]) rfl rfl (by simp) (.inl rfl)
      (by simp [PublicObservation.framesRead]) (by simpa [PublicObservation.framesOverLimit] using long)).weaken
        (fun _ h => h) fun _ _ _ ⟨same, sent, ⟨_, events, _, none_⟩, _⟩ => ⟨same, sent, PublicModel.units_of_none events none_⟩

#print axioms public_frame_law

end StackGlue.Poll
