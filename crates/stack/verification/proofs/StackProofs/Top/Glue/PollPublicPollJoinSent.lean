import StackProofs.Top.Glue.PollPublicPollJoinMade
import StackProofs.Top.Glue.PollTurnDispatch

/-! # One turn of the transports, from the laws of their steps -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The TCP table around the layer may change at any time: its clock, its wake and the
marks of a turn. -/
theorem PublicPollAt.tcpFacade {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {next : p.TcpTable} (host : next.host = state.sockets.tcp.host) : PublicPollAt p (state.withTcp next) m where
  lower := at_.lower
  tcp := by have := at_.tcp; unfold PublicTcpReached at this ⊢; rw [← host] at this; exact this
  udp := ⟨⟨at_.udp.carrier.rows, at_.udp.carrier.table, at_.udp.carrier.eligible, at_.udp.carrier.aligned⟩,
    at_.udp.aligned, at_.udp.ledger, at_.udp.rooms, at_.udp.order⟩
  crossed := at_.crossed
  synced := at_.synced.imp_left (·.withTcp (congrArg (·.device_mtu) host))
  linkLeft := at_.linkLeft

/-- A write of that table alone. -/
theorem PublicPollAt.tcpFacade_ran {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m)
    {next : p.TcpTable} (host : next.host = state.sockets.tcp.host) {e : PublicModel p → Prop} (extra : e m)
    (kept : SocketsKept state.sockets (state.withTcp next).sockets := by exact ⟨⟨id, id, id⟩, rfl, rfl⟩) :
    PublicQuiet p state (state.withTcp next) m (PublicNoSteps p) e :=
  PublicPollRan.madeNone at_
    ⟨m, [], .refl m, ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here => nomatch here),
      rfl, .of_none rfl rfl kept (.same host),
        .same rfl rfl rfl rfl (congrArg (·.micros) host), at_.tcpFacade host, extra, .same⟩

/-- How many packets stayed inside the host in this egress is not in the model. -/
theorem PublicPollAt.withTurns_ran {state : p.State} {m : PublicModel p} (at_ : PublicPollAt p state m) (local_turns : U8)
    (sent : Bool) {e : PublicModel p → Prop} (extra : e m) :
    PublicQuiet p state { state with ifaceState := { state.ifaceState with local_turns, stack.sent := sent } } m (PublicNoSteps p) e :=
  PublicPollRan.madeNone at_
    ⟨m, [], .refl m, ⟨rfl, rfl⟩, rfl, (fun _ here => nomatch here), (fun _ here => nomatch here), (fun _ here => nomatch here),
      rfl, .of_none rfl rfl (.refl _), .same rfl rfl rfl rfl, at_.withTurns _ _, extra, .same⟩

/-- What holds at a transport turn, besides the state. -/
structure PublicAtTurn (p : PublicProfile) (isIp : Bool) (state : p.State) (m : PublicModel p) (finds : Prop := True) : Prop where
  synced : PublicSynced p state m
  ready : PublicTurnReady p state m finds
  medium : isIp = isIpMediumBool m.base.medium

/-- The end of a TCP turn writes the table's marks and its wake, and not the layer. -/
theorem public_egress_done {before after : p.TcpTable} {active : Bool}
    (done : sockets.tcp.TcpSockets.egress_done p.tcp before active = ok after) :
    after.host = before.host ∧ after.touched = true ∧ after.reported = before.reported ∧
      after.entries = before.entries := by
  unfold sockets.tcp.TcpSockets.egress_done at done
  split at done
  · obtain rfl := Library.ok_inj done
    exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, done⟩ := Library.bind_ok_inv done
    obtain rfl := Library.ok_inj done
    exact ⟨rfl, rfl, rfl, rfl⟩

variable (laws : PublicPollStepLaws p) {now : fictionet_core.Time} {isIp : Bool} {m : PublicModel p}

include laws

/-- One step of TCP, with its one step of IP. -/
theorem tcp_one {a b : p.State} {went : iface.Went} {finds : Prop}
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
      ok (went, b.toTuple)) (at_ : PublicPollAt p a m) (turn : PublicAtTurn p isIp a m finds)
    (goes : went = .Sent → finds := by exact fun _ => trivial) :
    ∃ calls, tcpStepCalls p.driver p.tcp p.udp isIp now a.ifaceState a.dev a.sockets = ok calls ∧
      PublicSent p now a b m (· = [⟨.tcp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩])
          (PublicAtTurn p isIp b · finds) := by
  obtain ⟨calls, made, chain⟩ := tcpStepCalls_ran ran
  refine ⟨calls, made, PublicPollRan.booked (w := PublicTcpStepMade p ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩ calls m)
      (steps := [⟨.tcp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩])
    at_ ?_ (by rw [ipCallsOf_one]; exact chain) rfl
    (fun _ _ h => ⟨{ h.1 with ready := { h.1.ready with } },
      { h.2 with gave := fun unit among => { h.2.gave unit among with } }⟩) fun saw made sent =>
      transport_row at_ turn.synced turn.ready saw.there saw.follows rfl (made.ends at_ saw.there saw.follows)
          (fun _ _ => made.alone) made.inside (fun _ is => by cases is; exact made.gave) made.tcp sent
        (NoFrameCame.sent.unread saw.device saw.frames)⟩
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here, sent, _, _, unit, _,
    gave, native⟩ :=
    laws.tcpStep (turn.medium.trans (by rw [at_.lower.medium])) ran m at_ turn.synced turn.ready goes
  exact ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there,
    ⟨here.1, here.2, by rw [follows.base]; exact turn.medium⟩, by
      exact PublicSentStill.by_ sent (by rw [ipCallsOf_one]; exact fun call here => (tcpStepCalls_asks made call here).still), .of_turn at_ gave native made⟩

/-- One step of UDP, with its one step of IP. -/
theorem udp_one {a b : p.State} {went : iface.Went} {finds : Prop}
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
      ok (went, b.toTuple)) (at_ : PublicPollAt p a m) (turn : PublicAtTurn p isIp a m finds)
    (goes : went = .Sent → finds := by exact fun _ => trivial) :
    ∃ calls, udpStepCalls p.driver p.tcp p.udp isIp now a.ifaceState a.dev a.sockets = ok calls ∧
      PublicSent p now a b m (· = [⟨.udp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩])
          (PublicAtTurn p isIp b · finds) := by
  obtain ⟨calls, made, chain⟩ := udpStepCalls_ran ran
  refine ⟨calls, made, PublicPollRan.booked (w := PublicUdpStepMade p ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩ calls m) (steps := [⟨.udp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩])
    at_ ?_ (by rw [ipCallsOf_one]; exact chain) rfl
    (fun _ _ h => ⟨{ h.1 with ready := { h.1.ready with } }, h.2⟩) fun saw made sent =>
      transport_row at_ turn.synced turn.ready saw.there saw.follows rfl (made.ends at_ saw.there saw.follows)
          (fun _ is => by cases is) made.2.2.2.2 (fun _ is => by cases is) (made.2.2.1.trans (List.append_nil _).symm) sent
        (NoFrameCame.sent.unread saw.device saw.frames)⟩
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here, sent, _, _, unit, _,
    gave, native⟩ :=
    laws.udpStep (turn.medium.trans (by rw [at_.lower.medium])) ran m at_ turn.synced turn.ready goes
  exact ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there,
    ⟨here.1, here.2, by rw [follows.base]; exact turn.medium⟩, by
      exact PublicSentStill.by_ sent (by rw [ipCallsOf_one]; exact fun call here => (udpStepCalls_asks made call here).still), .of_turn at_ gave native made⟩

omit laws in
/-- A write of TCP's table around the layer, at a turn. -/
private theorem facade_turn {a : p.State} {next : p.TcpTable} (host : next.host = a.sockets.tcp.host)
    (at_ : PublicPollAt p a m) (turn : PublicAtTurn p isIp a m)
    (kept : SocketsKept a.sockets (a.withTcp next).sockets := by exact ⟨⟨id, id, id⟩, rfl, rfl⟩) :
    PublicSent p now a (a.withTcp next) m (PublicNoSteps p) (PublicAtTurn p isIp (a.withTcp next)) :=
  .quiet (at_.tcpFacade_ran host
    ⟨turn.synced.withTcp (congrArg (·.device_mtu) host), { turn.ready with }, turn.medium⟩ kept)

private theorem tcp_run_sent {udpMay sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went} (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set sent s' dev' set' finalSent went)
    (at_ : PublicPollAt p ⟨s, dev, set⟩ m) (turn : PublicAtTurn p isIp ⟨s, dev, set⟩ m) :
    PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩)
      (PublicAtTurn p isIp ⟨s', dev', set'⟩) := by
  induction run generalizing m with
  | @stop s s' dev dev' set set' _ _ unsent step =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    exact ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made (.inl unsent)
  | @sentIdle s s' dev dev' set set' _ wake step idle later =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    have listed : PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩)
        (PublicAtTurn p isIp ⟨s', dev', set'⟩) := ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made
          (.inr (.inr ⟨_, idle, later⟩))
    exact listed.thenNone fun _ _ at_ turn => facade_turn (a := ⟨s', dev', set'⟩) (next := { set'.tcp with due_at := wake }) rfl at_ turn
  | @sentYield s s' dev dev' set set' _ wake step _ _ yield =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    have listed : PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩)
        (PublicAtTurn p isIp ⟨s', dev', set'⟩) := ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made
          (.inr (.inl yield))
    exact listed.thenNone fun _ _ at_ turn => facade_turn (a := ⟨s', dev', set'⟩) (next := { set'.tcp with due_at := wake }) rfl at_ turn
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ wake _ step idle due alone _ ih =>
    obtain ⟨calls, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) step at_ turn
    refine (ran.thenNone fun _ _ at_ turn => facade_turn (a := ⟨mid, midDev, midSet⟩)
      (next := { midSet.tcp with due_at := wake }) rfl at_ turn).then (fun _ _ at_ turn => ih at_ turn) ?_
    rintro _ _ rfl then_
    exact .sent (after := ⟨mid, midDev, midSet⟩) step made idle due alone then_

private theorem udp_run_sent {tcpDue sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went} (run : UdpTurnRun isIp p.driver p.tcp p.udp now tcpDue s dev set sent s' dev' set' finalSent went)
    (at_ : PublicPollAt p ⟨s, dev, set⟩ m) (turn : PublicAtTurn p isIp ⟨s, dev, set⟩ m) :
    PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (UdpTurnSteps p isIp now tcpDue ⟨s, dev, set⟩)
      (PublicAtTurn p isIp ⟨s', dev', set'⟩) := by
  induction run generalizing m with
  | @stop s s' dev dev' set set' _ _ unsent step =>
    obtain ⟨_, made, ran⟩ := udp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    exact ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made (.inl unsent)
  | @sentYield s s' dev dev' set set' _ step yield =>
    obtain ⟨_, made, ran⟩ := udp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    exact ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made (.inr yield)
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step alone _ ih =>
    obtain ⟨calls, made, ran⟩ := udp_one laws (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) step at_ turn
    refine ran.then (fun _ _ at_ turn => ih at_ turn) ?_
    rintro _ _ rfl then_
    exact .sent (after := ⟨mid, midDev, midSet⟩) step made alone then_

private theorem tcp_turn_sent {udpMay changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets udpMay changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) (at_ : PublicPollAt p s m) (turn : PublicAtTurn p isIp s m) :
    PublicSent p now s s' m (TcpTurnSteps p isIp now udpMay s) (PublicAtTurn p isIp s') := by
  obtain ⟨_, _, _⟩ := s'
  obtain ⟨_, _, _, run, done, rfl, _⟩ := tcp_turn_to_run run
  obtain ⟨host, touched, reported, entries⟩ := public_egress_done done
  exact (tcp_run_sent laws run at_ turn).thenNone fun _ _ at_ turn =>
    facade_turn host at_ turn ⟨⟨id, fun _ => touched, fun was => reported.trans was⟩, entries, rfl⟩

private theorem udp_turn_sent {tcpDue changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets tcpDue changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) (at_ : PublicPollAt p s m) (turn : PublicAtTurn p isIp s m) :
    PublicSent p now s s' m (UdpTurnSteps p isIp now tcpDue s) (PublicAtTurn p isIp s') := by
  obtain ⟨_, _, _⟩ := s'
  obtain ⟨_, run, _⟩ := udp_turn_to_run run
  exact udp_run_sent laws run at_ turn

omit laws in
/-- A leg of a turn makes its steps where it is asked. -/
private theorem leg_sent {asked changed marked : Bool} {leg} {s out : p.State} {went : iface.Went}
    {Made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (run : (if asked then leg else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)) =
      ok (went, out.ifaceState, out.dev, out.sockets, marked)) (at_ : PublicPollAt p s m) (turn : PublicAtTurn p isIp s m)
    (sent : leg = ok (went, out.ifaceState, out.dev, out.sockets, marked) →
      PublicSent p now s out m Made (PublicAtTurn p isIp out)) :
    PublicSent p now s out m (StepsWhen (asked = true) Made) (PublicAtTurn p isIp out) := by
  cases asked with
  | true => exact (sent run).map fun _ made => ⟨fun _ => made, fun no => (no rfl).elim⟩
  | false =>
    cases s; cases out; cases Library.ok_inj run
    exact (PublicSent.still at_ turn).map fun _ none_ => ⟨nofun, fun _ => none_⟩

omit laws in
/-- The second leg goes where the first gave nothing. -/
private theorem second_sent {first went : iface.Went} {asked changed marked : Bool}
    {leg : Result (iface.Went × p.Iface × p.D × p.Sockets × Bool)} {s out : p.State}
    {Made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (run : (match first with
      | .Nothing => if asked then leg else ok (.Nothing, s.ifaceState, s.dev, s.sockets, changed)
      | other => ok (other, s.ifaceState, s.dev, s.sockets, changed)) = ok (went, out.ifaceState, out.dev, out.sockets, marked))
    (at_ : PublicPollAt p s m) (turn : PublicAtTurn p isIp s m)
    (sent : leg = ok (went, out.ifaceState, out.dev, out.sockets, marked) →
      PublicSent p now s out m Made (PublicAtTurn p isIp out)) :
    PublicSent p now s out m (StepsWhen (first = .Nothing ∧ asked = true) Made) (PublicAtTurn p isIp out) := by
  cases first with
  | Nothing =>
    exact (leg_sent run at_ turn sent).map fun _ made => ⟨fun yes => made.1 yes.2, fun no => made.2 fun yes => no ⟨rfl, yes⟩⟩
  | _ =>
    cases s; cases out; cases Library.ok_inj run
    exact (PublicSent.still at_ turn).map fun _ none_ => ⟨nofun, fun _ => none_⟩

/-- **One native turn of the transports**: the steps of both, and the list of them. A turn of `one` packet has one. -/
theorem public_turn_sent {start after : p.State} {one due may changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp one p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev start.sockets
      (due, may) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked))
    (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    PublicSent p now start after m (TurnSteps p isIp one now due may changed start) (PublicAtTurn p isIp after) := by
  cases order : start.ifaceState.stack.turn with
  | First =>
    rw [turn_tcp_first (tcpFirst := order)] at run
    obtain ⟨⟨_, face, dev, set, _⟩, first, second⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at second
    exact (leg_sent (out := ⟨face, dev, set⟩) first at_ turn fun ran => tcp_turn_sent laws ran at_ turn).then
      (fun _ _ at_ turn => second_sent (s := ⟨face, dev, set⟩) second at_ turn fun ran => udp_turn_sent laws ran at_ turn)
      fun _ _ tcp udp => .tcpFirst (mid := ⟨face, dev, set⟩) order first tcp udp
  | Second =>
    rw [turn_udp_first (udpFirst := order)] at run
    obtain ⟨⟨_, face, dev, set, _⟩, first, second⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at second
    exact (leg_sent (out := ⟨face, dev, set⟩) first at_ turn fun ran => udp_turn_sent laws ran at_ turn).then
      (fun _ _ at_ turn => second_sent (s := ⟨face, dev, set⟩) second at_ turn fun ran => tcp_turn_sent laws ran at_ turn)
      fun _ _ udp tcp => .udpFirst (mid := ⟨face, dev, set⟩) order first udp tcp

#print axioms public_turn_sent

end StackGlue.Poll
