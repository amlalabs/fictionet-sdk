import StackProofs.Top.Glue.PollNetTraceFrame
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

Link learns the pair: the model moves by Link events alone, the ones `LearnShown` names. On bare IP there is
none. Then IP and the sockets are told that they may send, as after an ARP packet Link took: one call of IP in
the book, which logs nothing, and TCP and UDP at the histories they had. No side of a layer is crossed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes ipLayer)
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

private theorem linkClock_stage (base : PublicBase p) :
    base.linkClock.Stage = (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium).Stage :=
  LinkStagedClockLaws.cast_stage (configuredLinkStagedClockLaws p.R p.MB base.linkCfg base.mtu base.medium)
    base.linkRel.symm

/-- A list that shows Link events alone shows nothing else. -/
private theorem only_steps {β : Type} (f : PublicObservation p → Option β) (no : ∀ e, f (.linkStep e) = none)
    (events : List LinkConfigEv) : (events.map (PublicObservation.linkStep (p := p))).filterMap f = [] := by
  rw [List.filterMap_map, List.filterMap_eq_nil_iff]; exact fun e _ => no e

/-- Link events alone: the model with them added, at the IP layer the call left. -/
private theorem follows_link (model : PublicModel p) (target : U64) (events : List LinkConfigEv)
    (owed : IpOwedPoint p.R p.MB) :
    model.Follows (events.map .linkStep)
      { model with linkTarget := target, linkLog := model.linkLog ++ events, owed } := by
  have all : PublicObservation.linkSteps (events.map (PublicObservation.linkStep (p := p))) = events := by
    unfold PublicObservation.linkSteps
    rw [List.filterMap_map]
    exact List.filterMap_some
  constructor <;> first
    | rfl
    | rw [all]
    | (symm; refine (congrArg _ (only_steps _ (fun _ => rfl) events)).trans (List.append_nil _))

/-- `learnNeighbour4` shows Link events alone, the ones `LearnShown` names. IP and the sockets are told that
they may send, as after an ARP packet Link took. -/
theorem PublicCall.learnNeighbour4_shows {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {address : U32} {link : Std.Array U8 6#usize} {next : Stack p.R p.MB} {told : p.Sockets}
      (ran : Stack.learn_neighbour4 (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
        before.ifaceState.stack before.sockets address link = ok (next, told)) :
    ∃ after events, LearnShown before.ifaceState.stack.link.medium before.ifaceState.stack next address link events ∧
      (PublicCall.learnNeighbour4 (p := p) (before := before) address link next told ran : PublicCall p before
        ((before.withStack next).withSockets told)).Valid p model after (events.map .linkStep) ∧
      PublicReached p ((before.withStack next).withSockets told) after ∧
      ((ipLayer p.R p.MB).unblocked before.ifaceState.stack.ip = ok next.ip ∧
        (socketUpper p.tcp p.udp).unblocked before.sockets = ok told) := by
  have lower := reached.lower.lower
  have ready := reached.lower.ready
  have whole := callNow_eq_of_le_max_instant_ms reached.lower.maxTime
  have wide := stack_learn_neighbour4_unlimited ran
  have frame := stack_learn_neighbour4_frame ran
  obtain ⟨toldIp, heard⟩ := stack_learn_neighbour4_told ran
  obtain ⟨target, early, stage, ip, clock⟩ : ∃ target, target.val ≤ before.ifaceState.stack.last_now.val ∧
      model.base.linkClock.Stage (unlimitedStack before.ifaceState.stack).link target model.linkLog model.linkEvents ∧
      IpNativeUnifiedRel model.base.ipCfg [] [] [] publicInitialSix model.base.ipStart
        before.ifaceState.stack.ip model.ipLog model.ipEvents ∧
      before.ifaceState.stack.ip.host.now.val ≤ Machines.callTime before.ifaceState.stack.last_now := by
    rcases lower with ⟨stage, early, ip, clock⟩ | ⟨rel, ip, clock⟩
    · exact ⟨_, by rw [whole.2] at early; exact early, stage, ip, clock⟩
    · exact ⟨_, ready.linkClock, model.base.linkClock.of_rel rel, ip, clock⟩
  rw [linkClock_stage] at stage
  obtain ⟨later, events, inTime, shown, after⟩ := stack_learn_neighbour4_stage stage early whole.1 wide
  rw [← linkClock_stage] at after
  -- IP: the same history, and one call of IP.
  obtain ⟨ipOut, toldIp', -, ipNext⟩ := ipNativeUnifiedRel_unblocked_spec ip
  obtain rfl : ipOut = next.ip := Library.ok_inj (toldIp'.symm.trans toldIp)
  have calls : IpCallsRan [stackCall .unblocked before.ifaceState.stack next] model.owed.ip next.ip := by
    rw [reached.lower.owed.layer]; exact .one (.unblocked toldIp)
  have follows := follows_link model later events ⟨next.ip⟩
  refine ⟨{ model with linkTarget := later, linkLog := model.linkLog ++ events, owed := ⟨next.ip⟩ }, events, ?_, ?_, ?_,
    toldIp, heard⟩
  · rw [reached.lower.medium]
    cases medium : model.base.medium with
    | Ip => rw [medium] at shown; exact shown
    | Ethernet =>
      rw [medium] at shown
      have same : unboundedReceive next.link = unboundedReceive before.ifaceState.stack.link ↔
          next.link = before.ifaceState.stack.link := by
        refine ⟨fun same => ?_, fun same => by rw [same]⟩
        have rows := congrArg
          (fun l : StackHeadlineJoin.ArrayLink => (l.neighbours, l.neighbours_used, l.neighbour_hint)) same
        simp only [unboundedReceive, Prod.mk.injEq] at rows
        rw [frame, rows.1, rows.2.1, rows.2.2]
      exact shown.imp fun _ => And.imp_right (Or.imp (And.imp_left same.mp) (And.imp_left (mt same.mpr)))
  · have none_ : ∀ {β : Type} (f : PublicObservation p → Option β), (∀ e, f (.linkStep e) = none) →
        (events.map (PublicObservation.linkStep (p := p))).filterMap f = [] := fun f no => only_steps f no events
    constructor
    case follows => exact follows
    case device => exact none_ _ fun _ => rfl
    case ipSteps =>
      exact ⟨[⟨⟨.own, [_]⟩, model, model⟩], rfl,
        .own follows calls rfl rfl rfl List.prefix_rfl⟩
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
    obtain ⟨host', clears', tcpNext⟩ := tcp_unblocked_at_mtu (one := before.sockets.tcp) reached.tcp.1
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
    clear heard ran wide
    subst same
    generalize next.link.neighbours = rows, next.link.neighbours_used = used,
      next.link.neighbour_hint = hint at frame
    subst frame
    exact { reached with
      lower := { reached.lower with
        lower := .inl ⟨after, by rw [whole.2]; exact inTime, ipNext, clock⟩
        ready := ⟨ready.linkDue, ready.linkClock, ready.ipClock⟩
        sources := { reached.lower.sources with }
        installed := reached.lower.installed.of_same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        owed := ⟨rfl⟩ }
      tcp := ⟨tcpNext, reached.tcp.2⟩
      udp := ⟨PublicSourceHistory.OnRows.carrier ⟨udpNext.lookups, q, tagged, udpNext.state⟩ table
          udpNext.aligned.source_positions,
        ⟨q, tagged, udpNext.state, udpNext.aligned⟩, ⟨owing, by simpa using udpNext.ledger, udpNext.owing⟩, rooms⟩
      crossed := { reached.crossed with
        lower := { reached.crossed.lower with
          lower := model.base.link.m₁.kept (model.base.linkClock.at_target after) } }
      synced := reached.synced.imp_left fun synced => mtu.trans synced
      linkLeft := reached.linkLeft.append_log }

#print axioms PublicCall.learnNeighbour4_shows

end StackGlue.Poll
