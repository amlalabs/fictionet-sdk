import LinkLayer.Effect.PrepareClock
import StackProofs.Top.Glue.InsidePlace
import StackProofs.Top.Glue.LinkSettledSends
import StackProofs.Top.Glue.LowerAt
import StackProofs.Top.Glue.LowerStepNothing
import StackProofs.Top.Glue.PollPublicLinkPrepared
import StackProofs.Top.Glue.PollPublicPollJoinEgress
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollRefusedLoopRun
import StackProofs.Top.Glue.PollRoutesClock
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerPrepare

/-! # The states an egress loop goes through

At each some model reaches the state, and no wait of Link's is over once Link is told the time of the poll. `PublicLoopState`
holds between two phases, `PublicLowerState` where a frame of the layers below may go, and `PublicTurnState` where a transport
may send. Each part of the loop leads from one to the next. Where a transport may send Link is settled
(`PublicTurnState.link_settled`), and IP reads its routes at the clock of the stack (`PublicTurnState.routes_now`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- No wait of Link's is over once it is told the time of the stack. -/
abbrev LinkAtRest (state : p.State) : Prop := RestsAt state.ifaceState.stack.last_now state.ifaceState.stack.link

/-- Some model reaches the state, and the state is ready for a turn of the transports. In one that sends, a report of IP
`finds` its place. -/
def PublicTurnState (p : PublicProfile) (isIp : Bool) (state : p.State) (finds : Prop := True) : Prop :=
  (∃ m, PublicPollAt p state m ∧ PublicAtTurn p isIp state m finds) ∧
    ∃ start, LinkSettled state.ifaceState.stack.last_now start state.ifaceState.stack.link

/-- The same between two phases, where the clock of Link may be behind. -/
def PublicLoopState (p : PublicProfile) (isIp : Bool) (state : p.State) : Prop :=
  (∃ m, PublicPollAt p state m ∧ PublicSynced p state m ∧ isIp = isIpMediumBool m.base.medium) ∧ LinkAtRest state

/-- And Link and IP may send: what IP owes the host itself is settled. -/
def PublicLowerState (p : PublicProfile) (isIp : Bool) (state : p.State) : Prop :=
  PublicLoopState p isIp state ∧ InsideSettled state.ifaceState.stack

variable {isIp : Bool} {now : fictionet_core.Time} {state s after out : p.State} {finds : Prop}

/-- The egress loop starts to count its turns inside the host. -/
theorem PublicLoopState.begun : PublicLoopState p isIp state → PublicLoopState p isIp state.begun
  | ⟨⟨m, at_, synced, medium⟩, rests⟩ => ⟨⟨m, at_.withTurns _ _, synced, medium⟩, rests⟩

/-- Where Link is settled its clock is the stack's. -/
theorem PublicLowerReached.settled_clock {i : p.Iface} {m : PublicModel p} (there : PublicLowerReached p i m) {start}
    (settled : LinkSettled i.stack.last_now start i.stack.link) : i.stack.link.now = i.stack.last_now := by
  have low := stack_time_half there.maxTime
  have reached := settled.reached
  have most := there.ready.linkClock
  exact UScalar.eq_of_val_eq (by omega)

namespace PublicTurnState

theorem between : PublicTurnState p isIp state finds → PublicLoopState p isIp state
  | ⟨⟨m, at_, turn⟩, _, settled⟩ => ⟨⟨m, at_, turn.synced, turn.medium⟩, settled.rests⟩

/-- It is ready for a turn that sends nothing too. -/
theorem unsent : PublicTurnState p isIp state finds → PublicTurnState p isIp state False
  | ⟨⟨m, at_, turn⟩, settled⟩ => ⟨⟨m, at_, { turn with ready := { turn.ready with head := False.elim } }⟩, settled⟩

/-- There nothing that IP owes is for the host itself. -/
theorem settled : PublicTurnState p isIp state finds → InsideSettled state.ifaceState.stack
  | ⟨⟨_, _, turn⟩, _⟩ => turn.ready.settled

theorem below (here : PublicTurnState p isIp state finds) : PublicLowerState p isIp state := ⟨here.between, here.settled⟩

/-- **Where a transport may send** Link is settled. -/
theorem link_settled (here : PublicTurnState p isIp state finds) :
    LinkSettled state.ifaceState.stack.last_now state.ifaceState.stack.link state.ifaceState.stack.link := by
  obtain ⟨⟨m, _, turn⟩, _, settled⟩ := here
  have related : LinkRelated m.base (unlimitedStack state.ifaceState.stack).link := ⟨_, _, turn.ready.lowerAt.link⟩
  exact settled.here fun ether =>
    .of_limited (related.ethernet (related.medium.symm.trans ((LinkLayerTop.limited_medium ..).trans ether)))

/-- And IP reads its routes at the clock of the stack. -/
theorem routes_now (here : PublicTurnState p isIp state finds) : IpRoutesNow state.ifaceState.stack := by
  obtain ⟨⟨_, at_, turn⟩, -⟩ := here
  obtain ⟨small, -, value⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  refine ⟨small, .of_clock fun view reads => or_iff_not_imp_left.mpr fun some_ => ?_⟩
  have routed : HasRoutes state.ifaceState.stack.ip := by
    obtain ⟨_, _, is4⟩ := reads.routes4
    obtain ⟨_, _, is6⟩ := reads.routes6
    by_contra none_
    obtain ⟨none4, none6⟩ := not_or.mp none_
    exact some_ (by simp [is4, is6, not_not.mp none4, not_not.mp none6])
  rw [reads.stored]
  exact UScalar.eq_of_val_eq ((turn.ready.ip.settled routed).trans value)

/-- The table around TCP may change. -/
theorem table (here : PublicTurnState p isIp s finds) {next : p.TcpTable} (host : next.host = s.sockets.tcp.host) :
    PublicTurnState p isIp (s.withTcp next) finds := by
  obtain ⟨⟨m, at_, turn⟩, settled⟩ := here
  exact ⟨⟨m, at_.tcpFacade host, turn.synced.withTcp (congrArg (·.device_mtu) host), { turn.ready with }, turn.medium⟩, settled⟩

/-- The model says nothing of which side had the last frame. -/
theorem gave (here : PublicTurnState p isIp s finds) : PublicLowerState p isIp s.gaveBetween :=
  have ⟨⟨⟨m, at_, synced, medium⟩, rests⟩, settled⟩ := here.below
  ⟨⟨⟨m, at_.gaveBetween, synced, medium⟩, rests⟩, settled⟩

end PublicTurnState

/-- A round reads whether a transport is due, and gives TCP's table the clock. -/
theorem egress_round_reads_sockets {udpEmpty tcpIdle : Bool} {set : p.Sockets} {due waits : Bool}
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set)) :
    set = { s.sockets with tcp := { s.sockets.tcp with now := s.ifaceState.stack.last_now } } := by
  unfold egressRoundReads at reads
  obtain ⟨_, clock, reads⟩ := Library.bind_ok_inv reads
  cases Library.ok_inj clock
  obtain ⟨_, -, reads⟩ := Library.bind_ok_inv reads
  obtain ⟨⟨_, _⟩, waiting, reads⟩ := Library.bind_ok_inv reads
  cases Library.ok_inj reads
  split at waiting
  · cases Library.ok_inj waiting; rfl
  · obtain ⟨_, -, waiting⟩ := Library.bind_ok_inv waiting
    cases Library.ok_inj waiting; rfl

/-- What a round reads leaves the state ready for its turn. -/
theorem PublicTurnState.reads {udpEmpty tcpIdle : Bool} {set : p.Sockets} {due waits : Bool} (here : PublicTurnState p isIp s)
    (reads : egressRoundReads udpEmpty tcpIdle p.tcp p.udp s = ok (due, waits, set)) :
    PublicTurnState p isIp { s with sockets := set } := by
  rw [egress_round_reads_sockets reads]
  exact here.table (next := { s.sockets.tcp with now := s.ifaceState.stack.last_now }) rfl

/-- A packet to the host itself finds a place in a public state while turns are left. -/
theorem PublicLoopState.no_place (here : PublicLoopState p isIp s) (none_ : NoPlaceInside s.ifaceState) :
    iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns := by
  obtain ⟨⟨m, at_, -, -⟩, -⟩ := here
  obtain ⟨_, _, _, _, _, _, ip⟩ := at_.ipRel.1
  rcases none_ with spent | ⟨rq, header, len, total, run, payload, sum, refused⟩
  · exact spent
  obtain ⟨fits, _, _, place, -⟩ := ip.place run payload sum
  rcases refused with no | no
  · cases Library.ok_inj (fits.symm.trans no)
  · cases Library.ok_inj (place.symm.trans no)

/-- After a frame of the layers below that had nothing to send, Link's clock is the stack's. -/
private theorem PublicDrained.reached (drained : PublicDrained p now out) :
    min out.ifaceState.stack.last_now.val (U64.max - 1) ≤ out.ifaceState.stack.link.now.val := by
  obtain ⟨_, _, at_, -, step, -⟩ := drained
  obtain ⟨⟨_, stack, _⟩, ran, same⟩ := Library.bind_ok_inv step
  cases Library.ok_inj same
  obtain ⟨⟨_, _, prepared⟩, same⟩ := coldWildcardLowerPrepared_of_run at_.lower.ready (lower_step_nothing_prepared ran)
  rw [show stack.last_now = _ from congrArg (·.last_now) same]
  generalize none_ : (none : Option tx.LowerStep) = plan at prepared
  cases prepared with
  | idle ran => exact prepare_now_ge ran
  | link | ip => cases none_
  | refused _ _ _ _ again => exact prepare_now_ge again
  | deferred _ _ _ _ again => exact prepare_now_ge again

/-- A step that keeps TCP's MTU leads from one such state to the next. -/
private theorem PublicLoopState.step {kept : PublicModel p → PublicModel p → Prop} {told : Prop}
    (here : PublicLoopState p isIp s) (step : PublicSyncedStep p kept s out told) (rests : LinkAtRest out) :
    PublicLoopState p isIp out := by
  obtain ⟨⟨m, at_, synced, medium⟩, -⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, after, _⟩ := step m at_ synced
  exact ⟨⟨next, there, after, by rw [follows.base]; exact medium⟩, rests⟩

variable (laws : PublicPollStepLaws p)

include laws

/-- One step below the transports. -/
theorem PublicLowerState.lower_step {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip}
    {went : iface.Went} (here : PublicLowerState p isIp ⟨s, dev, set⟩)
    (run : iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (went, stack, dev')) :
    PublicLowerState p isIp ⟨{ s with stack }, dev', set⟩ := by
  obtain ⟨⟨⟨m, at_, synced, medium⟩, rests⟩, settled⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, _⟩ := laws.lowerStep (before := ⟨s, dev, set⟩) run settled m at_
  exact ⟨⟨⟨next, there, by unfold PublicSynced at *; rw [follows.base]; exact synced, by rw [follows.base]; exact medium⟩,
    lower_step_keeps_link rests_sends.toLinkDrains run rests⟩, laws.lower_settled (before := ⟨s, dev, set⟩) run at_ settled⟩

/-- The clocks before the transports' turn between two frames. -/
theorem PublicLowerState.clocks (here : PublicLowerState p isIp s) (clocked : BetweenClocked s out) :
    PublicTurnState p isIp out := by
  obtain ⟨⟨⟨m, at_, synced, medium⟩, rests⟩, settled⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, -, ready⟩ := laws.between clocked settled m at_ synced
  refine ⟨⟨next, there, synced, ready, by rw [follows.base]; exact medium⟩, ?_⟩
  obtain ⟨linked, -, -⟩ := clocked
  exact rests.advanced linked

/-- What IP owes the host itself is settled. -/
theorem PublicLoopState.inside (here : PublicLoopState p isIp s) (settles : PhaseSettles p.tcp p.udp s out) :
    PublicLowerState p isIp out := by
  obtain ⟨⟨m, at_, synced, medium⟩, rests⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, -, done, -⟩ := laws.inside settles m at_ synced
  obtain ⟨call⟩ := settles
  exact ⟨⟨⟨next, there, synced, by rw [follows.base]; exact medium⟩,
    by unfold LinkAtRest; rw [(StackEffect.Tx.SettlesInside.of_due call).beside]; exact rests⟩, done⟩

/-- **A drain that stops with nothing to send** leaves the state ready for a turn. -/
theorem PublicLowerState.drained {marked changed : Bool} (here : PublicLowerState p isIp s)
    (run : LowerDrain isIp p.driver now p.tcp p.udp s marked .Nothing out changed) : PublicTurnState p isIp out := by
  obtain ⟨⟨⟨m, at_, synced, medium⟩, rests⟩, settled⟩ := here
  obtain ⟨_, next, _, _, saw, ⟨phase, drained⟩, -⟩ := lower_drain_sent laws run at_ ⟨⟨synced, medium⟩, settled⟩
  replace drained := drained rfl
  exact ⟨⟨next, saw.there, phase.synced, drained.ready laws saw.there, phase.medium⟩,
    RestsAt.settled ((LinkSends.steps rests_sends).drain run rests) drained.reached⟩

/-- The pull phase before a phase that is taken again. -/
theorem PublicLoopState.pull_phase {quiet : Bool} {face : p.Iface} {set : p.Sockets} (here : PublicLoopState p isIp s)
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set)) :
    PublicLoopState p isIp ⟨face, s.dev, set⟩ :=
  here.step (laws.pullPhase run) (pull_phase_keeps_link rests_sends.pull run here.2)

namespace PublicTurnState

variable {went : iface.Went}

/-- One step of TCP. -/
theorem tcp_step (here : PublicTurnState p isIp s finds)
    (run : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) (may : went = .Sent → finds := by exact fun _ => trivial) :
    PublicTurnState p isIp after finds := by
  obtain ⟨⟨m, at_, turn⟩, start, settled⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready⟩, _⟩ :=
    laws.tcpStep (turn.medium.trans (by rw [at_.lower.medium])) run m at_ turn.synced turn.ready may
  exact ⟨⟨next, there, synced, ready, by rw [follows.base]; exact turn.medium⟩, start,
    tcp_step_keeps_link settled_sends.toLinkSendKeeps run settled⟩

/-- One step of UDP. -/
theorem udp_step (here : PublicTurnState p isIp s finds)
    (run : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) (may : went = .Sent → finds := by exact fun _ => trivial) :
    PublicTurnState p isIp after finds := by
  obtain ⟨⟨m, at_, turn⟩, start, settled⟩ := here
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, ⟨synced, ready⟩, _⟩ :=
    laws.udpStep (turn.medium.trans (by rw [at_.lower.medium])) run m at_ turn.synced turn.ready may
  exact ⟨⟨next, there, synced, ready, by rw [follows.base]; exact turn.medium⟩, start,
    udp_step_keeps_link settled_sends.toLinkSendKeeps run settled⟩

/-- One turn of the transports. -/
theorem turn {one due may changed marked : Bool} (here : PublicTurnState p isIp s)
    (run : iface.egress.InterfaceOf.turn isIp one p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets
      (due, may) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked)) : PublicTurnState p isIp after := by
  obtain ⟨⟨m, at_, turn⟩, start, settled⟩ := here
  obtain ⟨_, next, _, _, saw, there, _⟩ := public_turn_sent laws run at_ turn
  exact ⟨⟨next, saw.there, there⟩, start, (LinkSends.steps settled_sends).turn run settled⟩

end PublicTurnState

theorem PublicLoopState.lookups (here : PublicLoopState p isIp s) (turned : LookupsTurn p.tcp p.udp s out) :
    PublicLoopState p isIp out := here.step (laws.lookups turned) (by cases turned <;> exact here.2)

/-- A lookup put off may take its place. -/
theorem PublicLoopState.place {stack : stackOn! p.link p.ip} (here : PublicLoopState p isIp s)
    (taken : StackEffect.Tx.PlaceTaken s.ifaceState.stack stack) : PublicLoopState p isIp (s.withStack stack) :=
  here.step (laws.place taken) (taken.keeps_link rests_sends.want here.2)

/-- What the end of a phase does. -/
theorem public_loop_settles : SettleKeeps p.tcp p.udp (PublicLoopState p isIp) where
  place taken here := here.place laws taken
  lookups turned here := here.lookups laws turned
  textWaits waits here := here.step (laws.textWaits waits) here.2
  runTimers timers here := here.step (laws.runTimers timers) here.2

/-- What the end of a phase does to a fact `Held` of such states. -/
theorem public_settle_keeps {Held : p.State → Prop}
    (place : ∀ {s : p.State} {stack}, StackEffect.Tx.PlaceTaken s.ifaceState.stack stack → Held s → Held (s.withStack stack))
    (lookups : ∀ {s next : p.State}, LookupsTurn p.tcp p.udp s next → Held s → Held next)
    (textWaits : ∀ {s : p.State} {host}, fictionet_layer_tcp.Tcp.held_text_waits p.tcp.fictionet_layer_tcpmemoryMemoryInst
        s.sockets.tcp.host s.ifaceState.stack.last_now = ok host → Held s →
      Held { s with sockets := { s.sockets with tcp := { s.sockets.tcp with host } } })
    (runTimers : ∀ {s : p.State} {host}, PublicLoopState p isIp s →
      fictionet_layer_tcp.Tcp.run_timers p.tcp.fictionet_layer_tcpmemoryMemoryInst s.sockets.tcp.host
        s.ifaceState.stack.last_now = ok host → Held s →
      Held { s with sockets := { s.sockets with tcp := { s.sockets.tcp with host, touched := true } } }) :
    SettleKeeps p.tcp p.udp fun s => PublicLoopState p isIp s ∧ Held s where
  place taken held := ⟨held.1.place laws taken, place taken held.2⟩
  lookups turned held := ⟨held.1.lookups laws turned, lookups turned held.2⟩
  textWaits waits held := ⟨(public_loop_settles laws).textWaits waits held.1, textWaits waits held.2⟩
  runTimers timers held := ⟨(public_loop_settles laws).runTimers timers held.1, runTimers held.1 timers held.2⟩

theorem PublicLoopState.settle {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool} (here : PublicLoopState p isIp s)
    (run : ended.settle p.tcp p.udp s marked = ok (answer, out)) : PublicLoopState p isIp out :=
  EgressEnd.settle_keeps (public_loop_settles laws) run here

#print axioms PublicTurnState.link_settled
#print axioms PublicTurnState.routes_now
#print axioms PublicLowerState.drained
#print axioms PublicTurnState.turn

end StackGlue.Poll
