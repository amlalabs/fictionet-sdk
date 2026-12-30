import StackProofs.Top.Glue.PollPublicPollJoinMade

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
    at_.udp.aligned, at_.udp.ledger, at_.udp.rooms, at_.udp.queues, at_.udp.order⟩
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

/-- What holds at a transport turn, besides the state. -/
structure PublicAtTurn (p : PublicProfile) (isIp : Bool) (state : p.State) (m : PublicModel p) : Prop where
  synced : PublicSynced p state m
  ready : PublicTurnReady p state m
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

variable (laws : PublicPollStepLaws p) {now : time.Instant} {isIp : Bool} {m : PublicModel p}

include laws

/-- One step of TCP, with its one step of IP. -/
private theorem tcp_one {a b : p.State} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
      ok (went, b.toTuple)) (at_ : PublicPollAt p a m) (turn : PublicAtTurn p isIp a m) :
    ∃ calls, tcpStepCalls p.driver p.tcp isIp now a.ifaceState.stack a.dev a.sockets.tcp.host = ok calls ∧
      PublicSent p now a b m (· = [⟨.tcp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩]) (PublicAtTurn p isIp b) := by
  obtain ⟨calls, made, chain⟩ := tcpStepCalls_ran ran
  obtain ⟨cap, _, _⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have still := asks_still cap chain (tcpStepCalls_asks made) at_.lower.ready.ipClock
  refine ⟨calls, made, PublicPollRan.booked (w := PublicTcpStepMade p calls m) (steps := [⟨.tcp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩])
    at_ ?_ (by rw [ipCallsOf_one]; exact chain) rfl
    (fun _ _ h => ⟨⟨h.1.synced, h.1.ready, h.1.medium⟩, h.2⟩) fun saw made =>
      transport_row at_ turn.synced turn.ready saw.there saw.follows rfl (made.ends at_ saw.there saw.follows) (fun _ _ => made.2.2)
        (NoFrameCame.sent.unread saw.device saw.frames)⟩
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here, sent, _, _, unit, _,
    gave, native⟩ :=
    laws.tcpStep (turn.medium.trans (by rw [at_.lower.medium])) ran m at_ turn.synced turn.ready
  exact ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there,
    ⟨here.1, here.2, by rw [follows.base]; exact turn.medium⟩, by
      unfold PublicSentBy
      rw [ipCallsOf_one, ipCallsSent_still still, List.append_nil]; exact sent, .of_turn at_ gave native made⟩

private theorem udp_one {a b : p.State} {went : iface.Went}
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a.ifaceState now a.dev a.sockets =
      ok (went, b.toTuple)) (at_ : PublicPollAt p a m) (turn : PublicAtTurn p isIp a m) :
    ∃ calls, udpStepCalls p.driver p.udp isIp now a.ifaceState.stack a.dev a.sockets.udp.udp = ok calls ∧
      PublicSent p now a b m (· = [⟨.udp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩]) (PublicAtTurn p isIp b) := by
  obtain ⟨calls, made, chain⟩ := udpStepCalls_ran ran
  obtain ⟨cap, _, _⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have still := asks_still cap chain (udpStepCalls_asks made) at_.lower.ready.ipClock
  refine ⟨calls, made, PublicPollRan.booked (w := PublicUdpStepMade p ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩ calls m) (steps := [⟨.udp ⟨a.ifaceState, a.sockets, b.ifaceState, b.sockets⟩, calls⟩])
    at_ ?_ (by rw [ipCallsOf_one]; exact chain) rfl
    (fun _ _ h => ⟨⟨h.1.synced, h.1.ready, h.1.medium⟩, h.2⟩) fun saw made =>
      transport_row at_ turn.synced turn.ready saw.there saw.follows rfl (made.ends at_ saw.there saw.follows) (fun _ is => by cases is)
        (NoFrameCame.sent.unread saw.device saw.frames)⟩
  obtain ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there, here, sent, _, _, unit, _,
    gave, native⟩ :=
    laws.udpStep (turn.medium.trans (by rw [at_.lower.medium])) ran m at_ turn.synced turn.ready
  exact ⟨next, seen, follows, dev, frames, bypass, read, over, limit, quiet, timed, there,
    ⟨here.1, here.2, by rw [follows.base]; exact turn.medium⟩, by
      unfold PublicSentBy
      rw [ipCallsOf_one, ipCallsSent_still still, List.append_nil]; exact sent, .of_turn at_ gave native made⟩

omit laws in
/-- A write of TCP's table around the layer, at a turn. -/
private theorem facade_turn {a : p.State} {next : p.TcpTable} (host : next.host = a.sockets.tcp.host)
    (at_ : PublicPollAt p a m) (turn : PublicAtTurn p isIp a m)
    (kept : SocketsKept a.sockets (a.withTcp next).sockets := by exact ⟨⟨id, id, id⟩, rfl, rfl⟩) :
    PublicSent p now a (a.withTcp next) m (PublicNoSteps p) (PublicAtTurn p isIp (a.withTcp next)) :=
  .quiet (at_.tcpFacade_ran host
    ⟨turn.synced.withTcp (congrArg (·.device_mtu) host), turn.ready,
      turn.medium⟩ kept)

private theorem tcp_run_sent {udpMay sent finalSent : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {went : iface.Went} (run : TcpTurnRun isIp p.driver p.tcp p.udp now udpMay s dev set sent s' dev' set' finalSent went)
    (at_ : PublicPollAt p ⟨s, dev, set⟩ m) (turn : PublicAtTurn p isIp ⟨s, dev, set⟩ m) :
    PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩)
      (PublicAtTurn p isIp ⟨s', dev', set'⟩) := by
  induction run generalizing m with
  | @stop s s' dev dev' set set' _ _ unsent step =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    exact ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made (.inl unsent)
  | @sentIdle s s' dev dev' set set' _ wake step idle some_ later =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    have listed : PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩)
        (PublicAtTurn p isIp ⟨s', dev', set'⟩) := ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made
          (.inr (.inr ⟨_, idle, some_, later⟩))
    exact listed.thenNone fun _ _ at_ turn => facade_turn (a := ⟨s', dev', set'⟩) (next := { set'.tcp with due_at := wake }) rfl at_ turn
  | @sentYieldWake s s' dev dev' set set' _ wake step _ _ _ yield =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    have listed : PublicSent p now ⟨s, dev, set⟩ ⟨s', dev', set'⟩ m (TcpTurnSteps p isIp now udpMay ⟨s, dev, set⟩)
        (PublicAtTurn p isIp ⟨s', dev', set'⟩) := ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made
          (.inr (.inl yield))
    exact listed.thenNone fun _ _ at_ turn => facade_turn (a := ⟨s', dev', set'⟩) (next := { set'.tcp with due_at := wake }) rfl at_ turn
  | @sentYield s s' dev dev' set set' _ step _ yield =>
    obtain ⟨_, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨s', dev', set'⟩) step at_ turn
    exact ran.map fun _ h => h ▸ .last (after := ⟨s', dev', set'⟩) step made (.inr (.inl yield))
  | @sentMoreWake s mid _ dev midDev _ set midSet _ _ _ wake _ step idle some_ due alone _ ih =>
    obtain ⟨calls, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) step at_ turn
    refine (ran.thenNone fun _ _ at_ turn => facade_turn (a := ⟨mid, midDev, midSet⟩)
      (next := { midSet.tcp with due_at := wake }) rfl at_ turn).then (fun _ _ at_ turn => ih at_ turn) ?_
    rintro _ _ rfl then_
    exact .sent (after := ⟨mid, midDev, midSet⟩) step made idle (.inr due) alone (by rw [ite_eq_right some_]; exact then_)
  | @sentMore s mid _ dev midDev _ set midSet _ _ _ _ step idle alone _ ih =>
    obtain ⟨calls, made, ran⟩ := tcp_one laws (a := ⟨s, dev, set⟩) (b := ⟨mid, midDev, midSet⟩) step at_ turn
    refine ran.then (fun _ _ at_ turn => ih at_ turn) ?_
    rintro _ _ rfl then_
    exact .sent (after := ⟨mid, midDev, midSet⟩) step made idle (.inl rfl) alone (by rw [ite_eq_left rfl]; exact then_)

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
  obtain ⟨set, _, table, run, done, out, _⟩ := tcp_turn_to_run run
  have state : (⟨s'.ifaceState, s'.dev, set⟩ : p.State).withTcp table = s' := by
    cases s'; cases out; rfl
  obtain ⟨host, touched, reported, entries⟩ := public_egress_done done
  have whole := (tcp_run_sent laws run at_ turn).thenNone fun _ _ at_ turn =>
    facade_turn (next := table) host at_ turn ⟨⟨id, fun _ => touched, fun was => reported.trans was⟩, entries, rfl⟩
  rw [state] at whole
  exact whole

private theorem udp_turn_sent {tcpDue changed changed' : Bool} {s s' : p.State} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets tcpDue changed =
      ok (went, s'.ifaceState, s'.dev, s'.sockets, changed')) (at_ : PublicPollAt p s m) (turn : PublicAtTurn p isIp s m) :
    PublicSent p now s s' m (UdpTurnSteps p isIp now tcpDue s) (PublicAtTurn p isIp s') := by
  obtain ⟨_, run, _⟩ := udp_turn_to_run run
  exact udp_run_sent laws run at_ turn

/-- **One native turn of the transports**: any number of steps of both, and the list of them. -/
theorem public_turn_sent {start after : p.State} {due may changed marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev start.sockets
      (due, may) changed = ok (went, after.ifaceState, after.dev, after.sockets, marked))
    (at_ : PublicPollAt p start m) (turn : PublicAtTurn p isIp start m) :
    PublicSent p now start after m (TurnSteps p isIp now due may changed start) (PublicAtTurn p isIp after) := by
  unfold iface.egress.InterfaceOf.turn at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨first, order, run⟩ := Library.bind_ok_inv run
  cases first with
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨i, d, set, ch, went₁⟩, one, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨half, ranA⟩ :
        (if due then iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev start.sockets
          may changed else ok (.Nothing, start.ifaceState, start.dev, start.sockets, changed)) = ok (went₁, i, d, set, ch) ∧
        PublicSent p now start ⟨i, d, set⟩ m (StepsWhen (due = true) (TcpTurnSteps p isIp now may start))
          (PublicAtTurn p isIp ⟨i, d, set⟩) := by
      cases due with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at one ⊢
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (PublicSent.still at_ turn).map fun _ h => ⟨nofun, fun _ => h⟩⟩
      | true =>
        simp only [↓reduceIte] at one ⊢
        obtain ⟨⟨_, _, _, _, _⟩, ran, one⟩ := Library.bind_ok_inv one
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at one
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        exact ⟨ran, (tcp_turn_sent laws (s' := ⟨_, _, _⟩) ran at_ turn).map fun _ h =>
          ⟨fun _ => h, fun no => (no trivial).elim⟩⟩
    refine ranA.then (made₂ := StepsWhen (went₁ = .Nothing ∧ may = true) (UdpTurnSteps p isIp now false ⟨i, d, set⟩))
      (fun m' _ at_ turn => ?_) fun _ _ a b => .tcpFirst (mid := ⟨i, d, set⟩) order half a b
    have stays (no : ¬ (went₁ = .Nothing ∧ may = true)) (same : (⟨i, d, set⟩ : p.State) = after) :
        PublicSent p now ⟨i, d, set⟩ after m'
          (StepsWhen (went₁ = .Nothing ∧ may = true) (UdpTurnSteps p isIp now false ⟨i, d, set⟩)) (PublicAtTurn p isIp after) :=
      same ▸ (PublicSent.still at_ turn).map fun _ h => ⟨fun yes => (no yes).elim, fun _ => h⟩
    cases went₁ with
    | Nothing =>
      cases may with
      | true =>
        simp only [↓reduceIte] at run
        exact (udp_turn_sent laws (s := ⟨i, d, set⟩) run at_ turn).map fun _ h => ⟨fun _ => h, fun no => (no ⟨rfl, rfl⟩).elim⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, rfl, rfl, rfl, _⟩ := run
        exact stays (by exact nofun) rfl
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl, rfl, _⟩ := run
      exact stays (by exact nofun) rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨⟨i, d, set, ch, went₁⟩, one, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨half, ranA⟩ :
        (if may then iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev start.sockets
          due changed else ok (.Nothing, start.ifaceState, start.dev, start.sockets, changed)) = ok (went₁, i, d, set, ch) ∧
        PublicSent p now start ⟨i, d, set⟩ m (StepsWhen (may = true) (UdpTurnSteps p isIp now due start))
          (PublicAtTurn p isIp ⟨i, d, set⟩) := by
      cases may with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at one ⊢
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (PublicSent.still at_ turn).map fun _ h => ⟨nofun, fun _ => h⟩⟩
      | true =>
        simp only [↓reduceIte] at one ⊢
        obtain ⟨⟨_, _, _, _, _⟩, ran, one⟩ := Library.bind_ok_inv one
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at one
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one
        exact ⟨ran, (udp_turn_sent laws (s' := ⟨_, _, _⟩) ran at_ turn).map fun _ h =>
          ⟨fun _ => h, fun no => (no trivial).elim⟩⟩
    refine ranA.then (made₂ := StepsWhen (went₁ = .Nothing ∧ due = true) (TcpTurnSteps p isIp now false ⟨i, d, set⟩))
      (fun m' _ at_ turn => ?_) fun _ _ a b => .udpFirst (mid := ⟨i, d, set⟩) order half a b
    have stays (no : ¬ (went₁ = .Nothing ∧ due = true)) (same : (⟨i, d, set⟩ : p.State) = after) :
        PublicSent p now ⟨i, d, set⟩ after m'
          (StepsWhen (went₁ = .Nothing ∧ due = true) (TcpTurnSteps p isIp now false ⟨i, d, set⟩)) (PublicAtTurn p isIp after) :=
      same ▸ (PublicSent.still at_ turn).map fun _ h => ⟨fun yes => (no yes).elim, fun _ => h⟩
    cases went₁ with
    | Nothing =>
      cases due with
      | true =>
        simp only [↓reduceIte] at run
        exact (tcp_turn_sent laws (s := ⟨i, d, set⟩) run at_ turn).map fun _ h => ⟨fun _ => h, fun no => (no ⟨rfl, rfl⟩).elim⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
        obtain ⟨_, rfl, rfl, rfl, _⟩ := run
        exact stays (by exact nofun) rfl
    | Sent | Retry | Full =>
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, rfl, rfl, _⟩ := run
      exact stays (by exact nofun) rfl

#print axioms public_turn_sent

end StackGlue.Poll
