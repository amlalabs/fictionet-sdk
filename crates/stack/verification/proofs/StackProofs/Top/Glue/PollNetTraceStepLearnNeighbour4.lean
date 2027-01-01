import StackProofs.Effect.InterfaceSettings
import StackProofs.Top.Glue.PollPublicStackStep
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollPublicLearnNeighbourStage
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import StackProofs.Top.Glue.PollPublicPollJoinGroups
import StackProofs.Top.Glue.PollPublicPollJoinUdpQuiet
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeUpper
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeFrame
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollReturnsSyncSockets
import StackProofs.Top.Glue.PollEntryTcpMtuReplay
import StackProofs.Top.Glue.SocketDispatch
import StackProofs.Effect.Sockets.Unblocked

/-! # The public neighbour call on a reached state

Link learns the pair: the model moves by Link events alone, the ones `LearnShownWithForget` names. On bare IP there is
none. Then IP and the sockets are told that they may send, as after an ARP packet Link took: one call of IP in
the book, which logs nothing, and TCP and UDP at the histories they had. No side of a layer is crossed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes ipLayer)
open LinkLayerForm LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A list that shows Link events alone shows nothing else. -/
private theorem only_steps {β : Type} (f : PublicObservation p → Option β) (no : ∀ e, f (.linkStep e) = none)
    (events : List LinkConfigEv) : (events.map (PublicObservation.linkStep (p := p))).filterMap f = [] := by
  rw [List.filterMap_map, List.filterMap_eq_nil_iff]; exact fun e _ => no e

/-- Link events alone: the model with them added, at the IP layer the call left. -/
private theorem follows_link (model : PublicModel p) (target : U64) (events : List LinkConfigEv)
    (owed : IpOwedPoint p.ip) :
    model.Follows (events.map .linkStep)
      { model with linkTarget := target, linkLog := model.linkLog ++ events, owed } := by
  have all : PublicObservation.linkSteps (events.map (PublicObservation.linkStep (p := p))) = events := by
    unfold PublicObservation.linkSteps
    rw [List.filterMap_map]
    exact List.filterMap_some
  constructor <;> first
    | rfl
    | rw [all]
    | exact UdpLedgerKept.refl _
    | exact UdpRowsMade.same
    | (symm; refine (congrArg _ (only_steps _ (fun _ => rfl) events)).trans (List.append_nil _))

/-- `learnNeighbour4` made the step `SettingOf` names: Link events alone, the ones `LearnShownWithForget` names. IP and the
sockets are told that they may send, as after an ARP packet Link took. -/
theorem PublicCall.learnNeighbour4_steps_with_arp_table {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {address : U32} {link : Std.Array U8 6#usize} {next : p.Iface} {told : p.Sockets}
      (ran : iface.settings.InterfaceOf.learn_neighbour4 p.link.mem p.ip.mem p.tcp p.udp
        before.ifaceState before.sockets address link = ok (next, told)) :
    let call : PublicCall p before ((before.withIface next).withSockets told) :=
      .learnNeighbour4 address link next told ran
    ∃ target nextModel seen,
      model.base.linkClock.Stage (unlimitedStack before.ifaceState.stack).link target model.linkLog model.linkEvents ∧
      call.Saw model nextModel seen ∧ call.Valid p model nextModel seen ∧
      PublicReached p ((before.withIface next).withSockets told) nextModel ∧
      (model.base.medium = .Ethernet →
        LinkArpTableHeld model.base.linkCfg
          { (unlimitedStack next.stack).link with now := nextModel.linkTarget } nextModel.linkLog) ∧
      (model.base.medium = .Ethernet →
        LinkArpRequestsRecorded model.base.linkCfg { (unlimitedStack before.ifaceState.stack).link with now := target }
          model.linkLog →
        LinkArpRequestsRecorded model.base.linkCfg
          { (unlimitedStack next.stack).link with now := nextModel.linkTarget } nextModel.linkLog) := by
  obtain ⟨next, took, rfl⟩ := StackEffect.interface_learn_neighbour4_iff.mp ran
  have called := StackStep.keeps_linkCalled (.learn took) reached.lower.called
  have lower := reached.lower.lower
  have ready := reached.lower.ready
  have whole := callNow_eq_of_le_max_instant_ms reached.lower.maxTime
  have wide := stack_learn_neighbour4_unlimited took
  have frame := stack_learn_neighbour4_frame took
  obtain ⟨toldIp, heard⟩ := stack_learn_neighbour4_told took
  obtain ⟨target, early, stage, ip, clock⟩ : ∃ target, target.val ≤ before.ifaceState.stack.last_now.val ∧
      model.base.linkClock.Stage (unlimitedStack before.ifaceState.stack).link target model.linkLog model.linkEvents ∧
      IpNativeUnifiedRel model.base.ipCfg [] [] [] publicInitialSix model.base.ipStart
        before.ifaceState.stack.ip model.ipLog model.ipEvents ∧
      before.ifaceState.stack.ip.host.now.val ≤ Machines.callTime before.ifaceState.stack.last_now := by
    rcases lower with ⟨stage, early, ip, clock⟩ | ⟨rel, ip, clock⟩
    · exact ⟨_, by rw [whole.2] at early; exact early, stage, ip, clock⟩
    · exact ⟨_, ready.any_limit.linkClock, model.base.linkClock.of_rel rel, ip, clock⟩
  have inputStage := stage
  have arp (eth : model.base.medium = .Ethernet) := reached.lower.arp eth target (model.base.ethernet_stage_latest eth stage)
  rw [model.base.linkClock_stage] at stage
  obtain ⟨events, shown, after, pairs, keepsRequests⟩ :=
    stack_learn_neighbour4_stage_with_forget stage ((LinkLayerTop.limited_medium ..).trans reached.lower.medium) early whole.1
      (fun eth => (arp eth).1) wide
  rw [← model.base.linkClock_stage] at after
  simp only [linkCallClock_any_limit] at after pairs keepsRequests
  -- IP: the same history, and one call of IP.
  obtain ⟨ipOut, toldIp', ipNext⟩ := ip.unblocked
  obtain rfl : ipOut = next.ip := Library.ok_inj (toldIp'.symm.trans toldIp)
  have calls : IpCallsRan [stackCall .unblocked before.ifaceState.stack next] model.owed.ip next.ip := by
    rw [reached.lower.owed.layer]; exact .one (.unblocked toldIp)
  have follows := follows_link model (linkCallClock before.ifaceState.stack) events ⟨next.ip⟩
  have shown : LearnShownWithForget before.ifaceState.stack.link.medium before.ifaceState.stack next address link events := by
    rw [reached.lower.medium]
    cases medium : model.base.medium with
    | Ip => rw [medium] at shown; exact shown
    | Ethernet =>
      rw [medium] at shown
      have same : (unlimitedStack next).link = (unlimitedStack before.ifaceState.stack).link ↔
          next.link = before.ifaceState.stack.link := by
        refine ⟨fun same => ?_, congrArg (LinkLayerTop.limited core.num.Usize.MAX)⟩
        have own := congrArg (LinkLayerTop.limited before.ifaceState.stack.link.receive_limit) same
        rwa [LinkLayerTop.limited_limited, LinkLayerTop.limited_limited,
          LinkLayerTop.limited_same (LinkLayerTop.receive_limit_eq p.link.mem before.ifaceState.stack.link),
          LinkLayerTop.limited_same (by rw [frame]; exact LinkLayerTop.receive_limit_eq p.link.mem _)] at own
      refine shown.imp fun _ => And.imp_right (Or.imp (And.imp_left same.mp) (And.imp (mt same.mpr) ?_))
      refine Exists.imp fun _ => And.imp_right fun lost e here => (lost e here).imp fun _ => And.imp_left (mt ?_)
      exact Exists.imp fun _ => And.imp_left fun row => by rw [LinkReceiveLimit.limited_neighbours]; exact row
  refine ⟨target, { model with
      linkTarget := linkCallClock before.ifaceState.stack
      linkLog := model.linkLog ++ events
      owed := ⟨next.ip⟩ }, events.map .linkStep, inputStage,
    .setting _ _ _ _ ⟨events, shown, rfl, rfl⟩, ?_, ?_, pairs, keepsRequests⟩
  · have none_ : ∀ {β : Type} (f : PublicObservation p → Option β), (∀ e, f (.linkStep e) = none) →
        (events.map (PublicObservation.linkStep (p := p))).filterMap f = [] := fun f no => only_steps f no events
    constructor
    case follows => exact follows
    case device => exact none_ _ fun _ => rfl
    case ipSteps =>
      exact ⟨[⟨⟨.own, [_]⟩, model, model⟩], rfl,
        .own follows (.settings (shown.settingAt fun _ => rfl) rfl) calls rfl (.same rfl) rfl List.prefix_rfl (none_ _ fun _ => rfl)⟩
    case frames =>
      exact (congrArg linkDeviceFrames (none_ _ fun _ => rfl)).trans (none_ _ fun _ => rfl).symm
    case bypass => intro _ found; obtain ⟨_, _, other⟩ := List.mem_map.mp found; cases other
    case read =>
      intro frame found
      rw [show PublicObservation.framesRead _ = [] from none_ _ fun _ => rfl] at found
      cases found
    case overLimit =>
      intro frame found
      rw [show PublicObservation.framesOverLimit _ = [] from none_ _ fun _ => rfl] at found
      cases found
  · -- TCP and UDP: each told that it may send, at the history it had.
    obtain ⟨host, us, clears, unblocks, same⟩ := StackEffect.socket_unblocked_ran heard
    obtain ⟨host', clears', told, tcpNext⟩ := tcp_unblocked_at_mtu (one := before.sockets.tcp) reached.tcp.1
    obtain rfl : host' = host := Library.ok_inj (clears'.symm.trans clears)
    have mtu := (tcp_unblocked_keeps_device_mtu p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer.rows
      clears).1
    obtain ⟨owing, q, tagged, at_⟩ := PublicPollAt.udpSince reached
    obtain ⟨udpOut, layer, udpNext⟩ := at_.unblocked
    rw [StackGlue.socket_udp_unblock_eq] at unblocks
    obtain ⟨udpOut', layer', unblocks⟩ := Library.bind_ok_inv unblocks
    obtain rfl := Library.ok_inj unblocks
    obtain rfl : udpOut = udpOut' := Library.ok_inj (layer.symm.trans layer')
    have aged := udpSocketUnblocked_aged p.storage.udpLayer heard
    have table := aged.steady.occupied reached.udp.carrier.table p.storage.udpLayer.rows
    have rooms := reached.udp.rooms.aged p.storage.udpEntries aged
    have due := stack_learn_neighbour4_due took
    clear heard took wide shown
    subst same
    generalize next.link.neighbours = rows, next.link.neighbours_used = used,
      next.link.neighbour_hint = hint, next.link.arp_due = arpDue, next.link_due = linkDue at frame due
    subst frame
    exact { reached with
      lower := { reached.lower with
        lower := .inl ⟨after, by rw [whole.2]; exact linkCallClock_le ready.linkClock, ipNext, clock⟩
        ready := ⟨due, ready.linkClock, ready.ipClock⟩
        sources := { reached.lower.sources with }
        installed := reached.lower.installed.of_same (.refl _)
        owed := ⟨rfl⟩
        called
        held := reached.lower.held.of_same
        arp := by
          intro eth tick latest
          have returned := model.base.ethernet_stage_latest eth after
          have exactTick : tick = linkCallClock before.ifaceState.stack := UScalar.eq_of_val_eq (latest.symm.trans returned)
          cases exactTick
          exact ⟨pairs eth, keepsRequests eth (arp eth).2⟩ }
      tcp := ⟨tcpNext, reached.tcp.2.1, reached.tcp.2.2.1, reached.tcp.2.2.2.of_unblocked reached.tcp.1 told⟩
      udp := ⟨PublicSourceHistory.OnRows.carrier ⟨udpNext.lookups, q, tagged, udpNext.state⟩ table
          udpNext.aligned.source_positions,
        ⟨q, tagged, udpNext.state, udpNext.aligned⟩,
          ⟨owing, by simpa using udpNext.ledger, udpNext.owing, by simpa using udpNext.told⟩, rooms,
          udpNext.ledgerKept.order reached.udp.order⟩
      crossed := { reached.crossed with
        lower := { reached.crossed.lower with
          lower := model.base.link.m₁.kept (model.base.linkClock.at_target after) } }
      synced := reached.synced.imp_left mtu.trans
      linkLeft := reached.linkLeft.append_log }


/-- The public teaching call has the settings step named by its actual Link log. -/
theorem PublicCall.learnNeighbour4_steps {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {address : U32} {link : Std.Array U8 6#usize} {next : p.Iface} {told : p.Sockets}
    (ran : iface.settings.InterfaceOf.learn_neighbour4 p.link.mem p.ip.mem p.tcp p.udp
      before.ifaceState before.sockets address link = ok (next, told)) :
    (PublicCall.learnNeighbour4 (p := p) (before := before) address link next told ran : PublicCall p before
      ((before.withIface next).withSockets told)).StepsSaw model := by
  obtain ⟨_, nextModel, seen, _, saw, valid, reached, _, _⟩ :=
    PublicCall.learnNeighbour4_steps_with_arp_table reached ran
  exact ⟨nextModel, seen, saw, valid, reached⟩

#print axioms PublicCall.learnNeighbour4_steps

end StackGlue.Poll
