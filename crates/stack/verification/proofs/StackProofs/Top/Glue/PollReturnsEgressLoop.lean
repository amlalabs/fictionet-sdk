import StackProofs.Top.Glue.PollEgressKeepsCopy
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkPolls
import StackProofs.Top.Glue.PollRankLowerReady
import StackProofs.Top.Glue.PollReturnsEgressTurn
import StackProofs.Top.Glue.PollReturnsLive
import StackProofs.Top.Glue.PollReturnsSettle
import StackProofs.Top.Glue.PollReturnsUdpFirsts
import StackProofs.Top.Glue.PollReturnsUdpPull
import StackProofs.Top.Glue.PollUdpSourceCacheTransportEgress
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst

/-! # The egress loop returns

A round that goes on leaves less to do, and so does a phase that is taken again. What is left has an order without
endless descent (`egressLeft`), so the loops end. A phase is also taken again in three other cases, and each leaves less
of something else.

* Lookups were put off. They have their turn once in a loop, and then all may have more to do.
* Link owes IP a notice. The pull phase before the next phase takes it, and Link has fewer to give at one time.
* UDP gave no datagram and still wants a poll now. That cannot follow a pull: it leaves a datagram that can go, or none
  to send now.

IP can also have a message to send behind one it dropped: then IP has less to do, and that is part of what is left. A
phase that spent the turns inside the host goes on only for IP or Link, whose work a transport without room left as it was.

A pull phase that copies IP's addresses may give the transports work. Only a notice of Link changes the addresses, so no
copy follows a pull phase that found none, but for the first. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- UDP has a datagram waiting, and may want a poll now although it gives none. -/
private def UdpWants (tick : U64) (s : p.State) : Prop :=
  sockets.udp.UdpSockets.waiting p.udp s.sockets.udp = ok true ∧
    ¬ UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick s.sockets.udp.udp

/-- UDP's reports, pulled between two rounds. -/
private theorem InEgress.pulled (steps : TransportSteps p) {s : p.State} (live : InEgress b Holds tick s) :
    ∃ set, udpPulled p.udp s = ok set ∧ InEgress b Holds tick (s.withSockets set) ∧
      egressLeft tick (s.withSockets set) ≤ egressLeft tick s := by
  obtain ⟨m, stands⟩ := live
  obtain ⟨_, _, run, _⟩ := udp_pull_returns_tables p s.ifaceState.stack.last_now stands.reached.pollTables
  obtain ⟨le, _⟩ := steps.udpPull stands.reached.pollTables.udp run
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ :=
    public_poll_step_laws p |>.udpPull run m stands.reached stands.synced
  rw [stands.clock] at le
  exact ⟨_, by simp only [udpPulled, StackEffect.last_now_eq, run, Std.bind_ok, Std.uncurry_apply_pair],
    ⟨after, follows.base.trans stands.base, there, synced, stands.holds, stands.clock⟩, egressLeft_le rfl le_rfl (Nat.add_le_add_left le _)⟩

/-- The pull after a retry, made or left out. -/
private theorem InEgress.pull_after_retry (steps : TransportSteps p) {s : p.State} (live : InEgress b Holds tick s) :
    ∃ set, pullAfterRetry p.udp s = ok set ∧ InEgress b Holds tick (s.withSockets set) ∧
      egressLeft tick (s.withSockets set) ≤ egressLeft tick s := by
  unfold pullAfterRetry
  obtain ⟨first, order⟩ : ∃ first, tx.Stack.tcp_first p.link.mem p.ip.mem s.ifaceState.stack = ok first := by
    simp only [StackEffect.Tx.tcp_first_eq]; cases s.ifaceState.stack.turn <;> exact ⟨_, rfl⟩
  rw [order, Std.bind_ok]
  cases first with
  | false => exact ⟨_, rfl, live, le_rfl⟩
  | true =>
    exact live.pulled steps

/-- Less is left to do. Or no more is, IP is as it was, and IP can send a message, Link owes
one a notice, or UDP wants a poll. -/
private def Resumes (tick : U64) (s out : p.State) : Prop :=
  egressLeft tick out < egressLeft tick s ∨
    (IpStays s out ∧ (StackEffect.owesNow out.ifaceState.stack = ok true ∨ UdpWants tick s))

/-- What the end of the rounds says of the work left, where another phase may follow. -/
private def LeavesLess (tick : U64) (s out : p.State) : EgressEnd → Prop
  | .full => True
  | .spent => StackEffect.goesOn p.udp out.ifaceState.stack out.sockets.udp.udp false = ok true → Resumes tick s out
  | .again => egressLeft tick out < egressLeft tick s
  | .quiet asked => StackEffect.goesOn p.udp out.ifaceState.stack out.sockets.udp.udp asked = ok true →
      Resumes tick s out

private theorem LeavesLess.of_lt {s out : p.State} (less : egressLeft tick out < egressLeft tick s) :
    ∀ ended, LeavesLess tick s out ended
  | .full => trivial
  | .again => less
  | .spent | .quiet _ => fun _ => .inl less

/-- **One round**: a turn of the transports, and after a retry the frames of Link and IP. -/
theorem AtTurn.round (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (udpEmpty tcpIdle before : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ result,
      egressRound (isIpMediumBool b.medium) udpEmpty tcpIdle p.driver now p.tcp p.udp s before = ok result ∧
      match result with
      | .next out _ => AtTurn b Holds tick out ∧ egressLeft tick out < egressLeft tick s
      | .stop out _ ended => InEgress b Holds tick out ∧ egressLeft tick out ≤ egressLeft tick s ∧
          LeavesLess tick s out ended := by
  unfold egressRound egressRoundBody
  simp only [StackEffect.last_now_eq, Std.bind_ok]
  obtain ⟨due, asked⟩ : ∃ due, (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due p.tcp
      { s.sockets.tcp with now := s.ifaceState.stack.last_now } s.ifaceState.stack.last_now) = ok due := by
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨waits, waiting, waited⟩ : ∃ waits, (if udpEmpty then ok (s.sockets.udp, false) else do
      let waiting ← if core.option.Option.is_none s.sockets.udp.udp.send_error then
        sockets.udp.UdpSockets.waiting p.udp s.sockets.udp else ok false
      ok (s.sockets.udp, waiting)) = ok (s.sockets.udp, waits) ∧
      (waits = true → sockets.udp.UdpSockets.waiting p.udp s.sockets.udp = ok true) := by
    obtain ⟨_, stands, _⟩ := at_
    obtain ⟨waits, asked⟩ := udp_waiting_returns_tables p stands.reached.pollTables
    split
    · exact ⟨_, rfl, nofun⟩
    · split
      · rw [asked, Std.bind_ok]; exact ⟨_, rfl, fun is => is ▸ rfl⟩
      · rw [Std.bind_ok]; exact ⟨_, rfl, nofun⟩
  have clock : s.ifaceState.stack.last_now = tick := by obtain ⟨_, stands, _⟩ := at_; exact stands.clock
  have clocked := at_.facade (next := { s.sockets.tcp with now := s.ifaceState.stack.last_now }) rfl
  have same : egressLeft tick (s.withTcp { s.sockets.tcp with now := s.ifaceState.stack.last_now }) =
    egressLeft tick s := rfl
  simp only [asked, waiting, Std.bind_ok, Std.uncurry_apply_pair]
  split
  swap
  · exact ⟨_, rfl, clocked.between, same.le, fun on =>
      .inr ⟨⟨rfl, rfl⟩, .inl ((StackEffect.goesOn_true on).resolve_right (nomatch ·.1))⟩⟩
  obtain ⟨went, next, marked, turned, live, work⟩ := clocked.turn steps sends now due waits before
  unfold WorkAfter at work
  rw [same] at work
  dsimp only [EgressState.withTcp] at turned
  simp only [turned, Std.bind_ok, Std.uncurry_apply_pair]
  cases went with
  | Sent => exact ⟨_, rfl, live, work.2.1 (.inl rfl)⟩
  | Nothing =>
    refine ⟨_, rfl, live.between, work.1, fun on => ?_⟩
    refine (work.2.2.1 rfl).symm.imp_right fun ⟨kept, none_⟩ => ⟨⟨congrArg (·.ip) kept, congrArg (·.last_now) kept⟩, ?_⟩
    refine (StackEffect.goesOn_true on).imp_right fun ⟨asked, wake⟩ => ⟨waited asked, fun settled => ?_⟩
    exact settled _ (clock ▸ none_ asked) wake
  | Full =>
    refine ⟨_, rfl, live.between, work.1, ?_⟩
    unfold EgressEnd.ofTurn
    split
    · exact fun on => (work.2.2.2 rfl).symm.imp_right fun stays =>
        ⟨stays, .inl ((StackEffect.goesOn_true on).resolve_right (nomatch ·.1))⟩
    · trivial
  | Retry =>
    have fewer := work.2.1 (.inr rfl)
    have start := live.below
    obtain ⟨low, stack, dev, lowered, live⟩ := start.lower_step sends now
    have fewer : egressLeft tick ⟨{ next.ifaceState with stack }, dev, next.sockets⟩ < egressLeft tick s :=
      (egressLeft_le (s := next) (next := ⟨{ next.ifaceState with stack }, dev, next.sockets⟩) rfl
        ((AtLower.steps sends now next.ifaceState next.sockets).ip_left start lowered) le_rfl).trans_lt fewer
    simp only [lowered, Std.bind_ok, Std.uncurry_apply_pair]
    cases low with
    | Retry | Nothing => exact ⟨_, rfl, live.1, fewer.le, fewer⟩
    | Full =>
      obtain ⟨set, pulled, live, le⟩ := live.1.pull_after_retry steps
      exact ⟨_, pullAfterRetry_then pulled rfl, live, (le.trans_lt fewer).le, trivial⟩
    | Sent =>
      have start := live
      obtain ⟨stack', dev', continues, changed, drained, live, ready⟩ := live.drain sends now true
      have ran := lower_drain_of_run (ifaceState := { next.ifaceState with stack }) drained
      dsimp only at ran
      simp only [ran, Std.bind_ok, Std.uncurry_apply_pair]
      obtain ⟨set, pulled, after, le⟩ := live.1.pull_after_retry steps
      have fewer := (le.trans (egressLeft_le (s := ⟨{ next.ifaceState with stack }, dev, next.sockets⟩)
        (next := ⟨{ next.ifaceState with stack := stack' }, dev', next.sockets⟩) rfl
        ((AtLower.steps sends now next.ifaceState next.sockets).drain_ip_left start drained) le_rfl)).trans_lt fewer
      cases continues with
      | false => exact ⟨_, pullAfterRetry_then pulled rfl, after, fewer.le, trivial⟩
      | true =>
        obtain ⟨m, stands⟩ := after
        exact ⟨_, pullAfterRetry_then pulled rfl, ⟨m, stands, ready rfl _ _ stands.reached⟩, fewer⟩

private theorem AtTurn.rounds (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (udpEmpty tcpIdle before : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ out changed ended,
      UntilRun (egressRound (isIpMediumBool b.medium) udpEmpty tcpIdle p.driver now p.tcp p.udp) s before out changed ended ∧
      InEgress b Holds tick out ∧ egressLeft tick out ≤ egressLeft tick s ∧
      LeavesLess tick s out ended := by
  induction left : egressLeft tick s using WellFoundedLT.induction generalizing s before with
  | _ n again =>
  subst left
  obtain ⟨result, run, after⟩ := at_.round steps sends now udpEmpty tcpIdle before
  cases result with
  | stop out changed ended => exact ⟨out, changed, ended, .stop run, after⟩
  | next mid changed =>
    obtain ⟨live, fewer⟩ := after
    obtain ⟨out, marked, ended, rest, live', le, _⟩ := again _ fewer changed live rfl
    exact ⟨out, marked, ended, .next run rest, live', le.trans fewer.le, .of_lt (le.trans_lt fewer) _⟩

private theorem InEgress.step {s next : p.State} (live : InEgress b Holds tick s)
    (step : PublicSyncedStep p PublicNoneSent s next) (dev : next.dev = s.dev)
    (clock : next.ifaceState.stack.last_now = s.ifaceState.stack.last_now) : InEgress b Holds tick next := by
  obtain ⟨m, stands⟩ := live
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ := step m stands.reached stands.synced
  exact ⟨after, follows.base.trans stands.base, there, synced, dev ▸ stands.holds, clock.trans stands.clock⟩

/-- IP and the sockets hear that they may send. -/
private theorem InEgress.told {s : p.State} (live : InEgress b Holds tick s) (lookups : Lookups) : ∃ stack set,
    StackEffect.linkTook p.tcp p.udp { s.ifaceState.stack with lookups } s.sockets = ok (stack, set) ∧
      InEgress b Holds tick ⟨{ s.ifaceState with stack }, s.dev, set⟩ := by
  obtain ⟨_, stands⟩ := id live
  obtain ⟨ip, told⟩ := IpLayerTop.unblocked_returns (StackEffect.stackMem p.ip) s.ifaceState.stack.ip
  obtain ⟨set, heard, _⟩ := stands.reached.pollTables.unblocked
  exact ⟨_, _, StackEffect.link_took_of told heard,
    live.step ((public_poll_step_laws p).lookups (.told lookups told heard)) rfl rfl⟩

/-- At a full device, TCP's two calls. -/
private theorem InEgress.held_text {s : p.State} (live : InEgress b Holds tick s) : ∃ set,
    StackEffect.heldTextWaits p.tcp s.ifaceState.stack.last_now s.sockets = ok set ∧
      InEgress b Holds tick (s.withSockets set) := by
  have laws := public_poll_step_laws p
  unfold StackEffect.heldTextWaits sockets.tcp.TcpSockets.egress_due
  rw [Std.bind_ok]
  split
  · obtain ⟨_, stands⟩ := id live
    obtain ⟨held, _, waits, -⟩ := TcpTop.held_text_waits_step
      (PublicPollAt.tcpLive stands.reached stands.synced).1 s.ifaceState.stack.last_now
    have waited := live.step (laws.textWaits waits).sent rfl rfl
    obtain ⟨_, stands⟩ := id waited
    obtain ⟨_, _, timers, -⟩ := TcpLayerTopJoin.run_timers_keeps_settle
      s.ifaceState.stack.last_now (PublicPollAt.tcpLive stands.reached stands.synced).1
    exact ⟨_, by rw [waits, Std.bind_ok]; erw [timers]; exact Std.bind_ok .., waited.step
      (laws.runTimers (before := s.withTcp { s.sockets.tcp with host := held }) timers).sent rfl rfl⟩
  · exact ⟨_, rfl, live⟩

/-- What a phase does last leaves a live state. -/
private theorem InEgress.settled {s out : p.State} (live : InEgress b Holds tick s) {marked : Bool} {ended : EgressEnd}
    {answer : Bool × Bool} (run : ended.settle p.tcp p.udp s marked = ok (answer, out)) : InEgress b Holds tick out := by
  refine live.step ((public_poll_step_laws p).settle run) (EgressEnd.settle_dev run) ?_
  obtain ⟨_, _, same, _⟩ := EgressEnd.settle_iface run
  rw [same]

private theorem InEgress.quiet_returns {s : p.State} (live : InEgress b Holds tick s) (marked asked : Bool) :
    ∃ answer out, (EgressEnd.quiet asked).settle p.tcp p.udp s marked = ok (answer, out) := by
  obtain ⟨resume, goes⟩ : ∃ resume,
      StackEffect.goesOn p.udp s.ifaceState.stack s.sockets.udp.udp asked = ok resume := by
    obtain ⟨_, stands⟩ := live
    obtain ⟨_, run⟩ := UdpLayerTop.udp_wake_returns p.storage.udpLayer.rows
      stands.reached.pollTables.udp.count
    obtain ⟨⟨_, _, _, queue⟩, -⟩ := stands.reached.ip_reached
    obtain ⟨_, front, -⟩ := IpLayerQueue.front_spec (StackEffect.stackMem p.ip) _ _ queue.inv.owed
    obtain ⟨_, ready⟩ := IpEffect.ready_runs (now := s.ifaceState.stack.last_now) front
    simp only [StackEffect.goesOn, StackEffect.owesNow, ready, Std.bind_ok]
    split
    · exact ⟨_, rfl⟩
    · split
      · rw [show fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake _ _ = _
          from run, Std.bind_ok]
        exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  obtain ⟨_, _, took, _⟩ := live.told .Now
  unfold EgressEnd.settle
  dsimp only
  rw [StackEffect.quiet_eq, goes, Std.bind_ok, took]
  split
  · exact ⟨_, _, Std.bind_ok ..⟩
  · split <;> (simp only [bind_tc_ok, Std.bind_ok]; exact ⟨_, _, rfl⟩)

private theorem InEgress.full_returns {s : p.State} (live : InEgress b Holds tick s) (marked : Bool) :
    ∃ answer out, EgressEnd.full.settle p.tcp p.udp s marked = ok (answer, out) := by
  obtain ⟨stack, set, took, live⟩ : ∃ stack set, (if s.ifaceState.stack.lookups = .PutOff then
      Stack.link_took p.link.mem p.ip.mem (sockets.SocketSet.Insts.Fictionet_stackUpper p.tcp p.udp)
        { s.ifaceState.stack with lookups := .Last } s.sockets
      else ok ({ s.ifaceState.stack with lookups := .Last }, s.sockets)) = ok (stack, set) ∧
      InEgress b Holds tick ⟨{ s.ifaceState with stack }, s.dev, set⟩ := by
    split
    · exact live.told .Last
    · rename_i on
      exact ⟨_, _, rfl, live.step ((public_poll_step_laws p).lookups (.turn .Last (absurd · on))) rfl rfl⟩
  obtain ⟨_, held, _⟩ := live.held_text
  unfold EgressEnd.settle
  dsimp only at held
  rw [StackEffect.full_eq]
  dsimp only
  simp only [took, Std.bind_ok, Std.uncurry_apply_pair, held]
  exact ⟨_, _, rfl⟩

/-- What a phase does last returns. -/
private theorem InEgress.settle {s : p.State} (live : InEgress b Holds tick s) (marked : Bool) (ended : EgressEnd) :
    ∃ answer out, ended.settle p.tcp p.udp s marked = ok (answer, out) ∧ InEgress b Holds tick out := by
  suffices returns : ∃ answer out, ended.settle p.tcp p.udp s marked = ok (answer, out) by
    obtain ⟨answer, out, run⟩ := returns
    exact ⟨answer, out, run, live.settled run⟩
  cases ended with
  | again => exact ⟨_, _, rfl⟩
  | quiet asked => exact live.quiet_returns marked asked
  | full => exact live.full_returns marked
  | spent =>
    obtain ⟨⟨_, goes⟩, _, quiet⟩ := live.quiet_returns marked false
    have left := live.settled quiet
    obtain ⟨⟨_, _, _⟩, ran, same⟩ := Library.bind_ok_inv quiet
    cases Library.ok_inj same
    cases goes with
    | true => exact ⟨_, _, by simp only [EgressEnd.settle, ran, Std.bind_ok, ↓reduceIte]; rfl⟩
    | false =>
      obtain ⟨_, _, full⟩ := left.full_returns marked
      exact ⟨_, _, by simp only [EgressEnd.settle, ran, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]; exact full⟩

/-- The rounds leave the lookups the turn that they have. -/
private theorem rounds_keep_now {isIp : Bool} {now : time.Instant} :
    EgressStepsKeep (fun (s : p.Iface) _ => s.stack.lookups = .Now) isIp p.driver now p.tcp p.udp :=
  ⟨⟨fun ran => (tcp_step_send_kept ran).2, fun ran => (udp_step_send_kept ran).2⟩,
    lower_step_keeps_lookups_now⟩

/-- A phase: what IP owes the host itself, the drain, and rounds until the egress is blocked. Where another follows, the
lookups got their turn, or they kept it and less is left to do. -/
private theorem InEgress.phase (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost)
    (now : time.Instant) (udpEmpty tcpIdle before : Bool) {s : p.State} (live : InEgress b Holds tick s) : ∃ out changed resume,
      PhaseRun p.driver now p.tcp p.udp (isIpMediumBool b.medium) udpEmpty tcpIdle s before out changed resume ∧
      InEgress b Holds tick out ∧ (resume = true →
        s.ifaceState.stack.lookups ≠ .Now ∧ out.ifaceState.stack.lookups = .Now ∨
        (s.ifaceState.stack.lookups = .Now → out.ifaceState.stack.lookups = .Now) ∧
        egressLeft tick out ≤ egressLeft tick s ∧
        (egressLeft tick out < egressLeft tick s ∨ out.ifaceState.stack.link.owed_up_len > 0#usize ∨ UdpWants tick s)) := by
  obtain ⟨ip, set, settles, live, first⟩ := live.settles
  have most := first.elim (·.le) (·.2)
  have start := live
  have lower := AtLower.steps (b := b) (tick := tick) sends now s.ifaceState set
  obtain ⟨stack, dev, continues, changed, drained, live, ready⟩ := live.drain sends now before
  have lessIp := egressLeft_le (tick := tick) (s := { s.withIp ip with sockets := set })
    (next := ⟨{ s.ifaceState with stack }, dev, set⟩) rfl (lower.drain_ip_left start drained) le_rfl
  have drain := lessIp.trans most
  cases continues with
  | false =>
    obtain ⟨⟨_, _⟩, out, settled, live⟩ := live.1.settle changed .full
    obtain rfl := EgressEnd.full_stops settled
    exact ⟨out, _, false, ⟨_, _, _, _, settles, .full drained, settled⟩, live, nofun⟩
  | true =>
    have dropped := lower.drain_owes_lt start drained
    obtain ⟨⟨m, stands⟩, -⟩ := live
    obtain ⟨mid, marked, ended, rounds, live, le, less⟩ :=
      AtTurn.rounds steps sends now udpEmpty tcpIdle changed ⟨m, stands, ready rfl _ _ stands.reached⟩
    obtain ⟨⟨_, resume⟩, out, settled, live⟩ := live.settle marked ended
    refine ⟨out, _, resume, ⟨_, _, _, _, settles, .ready drained rounds, settled⟩, live, fun on => ?_⟩
    subst on
    have kept := rounds_keep_now (p := p) (isIp := isIpMediumBool b.medium) (now := now)
    have turn (has : s.ifaceState.stack.lookups = .Now) := kept.rounds rounds (kept.drain drained has)
    have quieted {asked answer : Bool}
        (settled : (EgressEnd.quiet asked).settle p.tcp p.udp mid marked = ok ((answer, true), out))
        (less : StackEffect.goesOn p.udp mid.ifaceState.stack mid.sockets.udp.udp asked = ok true →
          Resumes tick ⟨{ s.ifaceState with stack }, dev, set⟩ mid) :
        s.ifaceState.stack.lookups ≠ .Now ∧ out.ifaceState.stack.lookups = .Now ∨
        (s.ifaceState.stack.lookups = .Now → out.ifaceState.stack.lookups = .Now) ∧
        egressLeft tick out ≤ egressLeft tick s ∧
        (egressLeft tick out < egressLeft tick s ∨ out.ifaceState.stack.link.owed_up_len > 0#usize ∨ UdpWants tick s) := by
      obtain ⟨⟨_, _, _⟩, ran, settled⟩ := Library.bind_ok_inv settled
      cases Library.ok_inj settled
      obtain ⟨goes, -, rfl, rfl⟩ | ⟨-, off, _, took, -, rfl⟩ | ⟨-, -, same, -⟩ := StackEffect.quiet_ran ran
      · refine .inr ⟨turn, le.trans drain, ?_⟩
        rcases less goes with fewer | ⟨same, owes | wants⟩
        · exact .inl (fewer.trans_le drain)
        · obtain ⟨sends, asked, owes⟩ := Library.bind_ok_inv owes
          rw [same.1, same.2] at asked
          cases sends with
          | true => exact .inl (le.trans_lt ((egressLeft_ip (s := { s.withIp ip with sockets := set })
              (next := ⟨{ s.ifaceState with stack }, dev, set⟩) rfl (dropped asked)).trans_le most))
          | false => exact .inr (.inl (by simpa using Library.ok_inj owes))
        · rcases first with fewer | ⟨rfl, -⟩
          · exact .inl ((le.trans lessIp).trans_lt fewer)
          · exact .inr (.inr wants)
      · obtain ⟨_, _, _, rfl⟩ := StackEffect.link_took_ran took
        exact .inl ⟨fun has => (nomatch off.symm.trans (turn has)), rfl⟩
      · cases same
    cases ended with
    | full => cases EgressEnd.full_stops settled
    | again => cases Library.ok_inj settled; exact .inr ⟨turn, le.trans drain, .inl (less.trans_le drain)⟩
    | spent =>
      obtain ⟨-, settled⟩ | ⟨_, _, -, settled⟩ := EgressEnd.spent_ran settled
      · exact quieted settled less
      · cases EgressEnd.full_stops settled
    | quiet asked => exact quieted settled less

/-- What is left to do: the turn of the lookups, the notices of Link, of which one it owes counts more than one it may
still owe, then the rest. -/
private noncomputable def resumeLeft (tick : U64) (s : p.State) : ℕ ×ₗ ℕ ×ₗ EgressLeft :=
  let link := s.ifaceState.stack.link
  toLex (if s.ifaceState.stack.lookups = .Now then 0 else 1,
    toLex (2 * LinkDriven.pullsLeft tick link + if link.owed_up_len = 0#usize then 1 else 0, egressLeft tick s))

/-- **A pull phase and a phase taken again** leave the copy of IP's addresses current. If it was current before, a phase
that asks for one more leaves less to do. -/
private theorem InEgress.again (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost)
    (premises : PollPremises p) (now : time.Instant) {s : p.State} (live : InEgress b Holds tick s) :
    ∃ quiet face set out changed resume,
      iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s.ifaceState s.sockets = ok (quiet, face, set) ∧
      PhaseRun p.driver now p.tcp p.udp (isIpMediumBool b.medium) false false ⟨face, s.dev, set⟩ true out changed
        resume ∧
      (InEgress b Holds tick out ∧ CopyCurrent out.ifaceState.stack) ∧
      (CopyCurrent s.ifaceState.stack → resume = true → resumeLeft tick out < resumeLeft tick s) := by
  obtain ⟨m, base, reached, synced, holds, rfl⟩ := live
  obtain ⟨quiet, face, set, pulled, _, base', reached', synced'⟩ := PollLive.pull_phase ⟨m, base, reached, synced⟩
    premises
  obtain ⟨current, left⟩ := pull_phase_left pulled (reached.link_counted _)
  have clock := (pull_phase_keeps_ready p.tcp p.udp pulled reached.lower.ready).2.1
  obtain ⟨out, changed, resume, phase, live, work⟩ :=
    InEgress.phase steps sends now false false true ⟨_, base', reached', synced', holds, clock⟩
  refine ⟨quiet, face, set, out, changed, resume, pulled, phase, ⟨live, egress_steps_keep_copy.phase phase current⟩,
    fun current on => ?_⟩
  have link_less {left left' : ℕ} {rest rest' : EgressLeft} {turn turn' : ℕ} (turns : turn ≤ turn')
      (less : toLex (left, rest) < toLex (left', rest')) :
      toLex (turn, toLex (left, rest)) < toLex (turn', toLex (left', rest')) :=
    Prod.Lex.toLex_strictMono (Prod.mk_lt_mk.mpr (.inr ⟨turns, less⟩))
  rcases work on with ⟨before, after⟩ | ⟨turn, most, less⟩
  · rw [pull_phase_keeps_lookups pulled] at before
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; rw [ite_eq_left after, ite_eq_right before]; exact Nat.zero_lt_one))
  rw [pull_phase_keeps_lookups pulled] at turn
  have lookups : (if out.ifaceState.stack.lookups = .Now then 0 else 1) ≤
      if s.ifaceState.stack.lookups = .Now then 0 else 1 := by
    by_cases has : s.ifaceState.stack.lookups = .Now
    · rw [ite_eq_left (turn has), ite_eq_left has]
    · rw [ite_eq_right has]; split <;> omega
  refine link_less lookups ?_
  have kept {n : Nat} (counted : LinkDriven.NoticesLeft s.ifaceState.stack.last_now n face.stack.link) :
      LinkDriven.pullsLeft s.ifaceState.stack.last_now out.ifaceState.stack.link ≤ n := by
    have := (link_counts n).steps.phase phase (clock.symm ▸ counted)
    obtain ⟨_, stands⟩ := live
    exact (stands.clock ▸ this).most
  rcases left current with ⟨_, fewer, counted⟩ | quiet
  · have := kept counted
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; split <;> split <;> omega))
  have pulls := kept quiet.counted
  by_cases owed : out.ifaceState.stack.link.owed_up_len = 0#usize
  swap
  · exact Prod.Lex.toLex_lt_toLex.mpr (.inl (by dsimp only; rw [ite_eq_right owed, ite_eq_left quiet.none_]; omega))
  refine Prod.Lex.toLex_strictMono (Prod.mk_lt_mk.mpr (.inr ⟨by rw [ite_eq_left owed, ite_eq_left quiet.none_]; omega, ?_⟩))
  -- Only the transports gave up their reports.
  obtain ⟨tcp, udp⟩ := pull_transports_left p.storage.tcpLayer quiet.reports
  have same : face.local_turns = s.ifaceState.local_turns := by
    obtain ⟨_, _, _, _, _, calls⟩ := pull_phase_calls pulled
    rw [calls.returned]
  have ip : ipLeft face.stack ≤ ipLeft s.ifaceState.stack := by unfold ipLeft; rw [quiet.ip]
  have work : egressLeft s.ifaceState.stack.last_now ⟨face, s.dev, set⟩ ≤ egressLeft s.ifaceState.stack.last_now s ∧
      ¬ UdpWants s.ifaceState.stack.last_now (⟨face, s.dev, set⟩ : p.State) := by
    rcases udp with ⟨kept, waits⟩ | ⟨_, run⟩
    · refine ⟨egressLeft_le same ip (Nat.add_le_add tcp (Nat.le_of_eq (congrArg (udpWork p _) kept))), fun wants => ?_⟩
      have := wants.1
      dsimp only at this
      rw [kept, waits] at this
      exact Bool.noConfusion (Library.ok_inj this)
    · obtain ⟨le, settles⟩ := steps.udpPull reached.pollTables.udp run
      exact ⟨egressLeft_le same ip (Nat.add_le_add tcp le), fun wants => wants.2 (settles reached'.firsts_outbound)⟩
  rcases less with fell | notice | wants
  · exact fell.trans_le work.1
  · exact absurd notice (by rw [owed]; exact lt_irrefl _)
  · exact absurd wants work.2

/-- The count of the packets that stay inside starts anew. -/
private theorem InEgress.begun {s : p.State} (live : InEgress b Holds tick s) : InEgress b Holds tick s.begun := by
  obtain ⟨m, stands⟩ := live
  exact ⟨m, { stands with reached := stands.reached.withTurns _ }⟩

/-- **The egress loop returns**, and leaves a live state. -/
theorem InEgress.loop (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost)
    (premises : PollPremises p) (now : time.Instant) (udpEmpty before : Bool) {s : p.State} (live : InEgress b Holds tick s) : ∃ changed out,
      iface.egress.InterfaceOf.egress_loop (isIpMediumBool b.medium) p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev
        s.sockets before udpEmpty = ok (changed, EgressState.toTuple out) ∧ InEgress b Holds tick out := by
  obtain ⟨idle, choice⟩ : ∃ idle, EgressQueueChoice p.tcp s udpEmpty idle := by
    cases udpEmpty with
    | true => exact ⟨false, rfl⟩
    | false => exact ⟨!decide (s.ifaceState.stack.last_now ≥ s.sockets.tcp.due_at), s.ifaceState.stack.last_now, rfl, by
        unfold sockets.tcp.TcpSockets.egress_due; rw [Bool.not_not]⟩
  obtain ⟨mid, changed, resume, phase, live, _⟩ := live.begun.phase steps sends now udpEmpty idle before
  cases resume with
  | false => exact ⟨changed, mid, egress_loop_iff.mpr ⟨idle, mid, false, choice, phase, rfl⟩, live⟩
  | true =>
    obtain ⟨out, resumed, live⟩ : ∃ out, ResumeRun p.driver now p.tcp p.udp (isIpMediumBool b.medium) mid out ∧
        InEgress b Holds tick out := by
      -- The first pull phase may copy IP's addresses. From then on each phase that asks for one more leaves less.
      obtain ⟨_, _, _, first, _, resume, pulled, phase, live, _⟩ := live.again steps sends premises now
      cases resume with
      | false => exact ⟨first, .stop pulled phase, live.1⟩
      | true =>
        obtain ⟨out, rest, live⟩ := ResumeRun.of_progress wellFounded_lt
          (fun s => InEgress b Holds tick s ∧ CopyCurrent s.ifaceState.stack) (resumeLeft tick)
          (fun _ live => by
            obtain ⟨_, _, _, _, _, _, pulled, phase, there, less⟩ := live.1.again steps sends premises now
            exact ⟨_, _, _, _, _, _, pulled, phase, there, less live.2⟩) live
        exact ⟨out, .again pulled phase rest, live.1⟩
    exact ⟨changed, out, egress_loop_iff.mpr ⟨idle, mid, true, choice, phase, resumed⟩, live⟩

/-- A loop that returned left a live state, whatever the caller's memory does with another list of addresses. -/
theorem InEgress.looped (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) {now : time.Instant}
    {udpEmpty before changed : Bool} {s out : p.State} (live : InEgress b Holds tick s)
    (run : EgressLoopRun p.driver now p.tcp p.udp (isIpMediumBool b.medium) udpEmpty s out before changed) :
    InEgress b Holds tick out := by
  refine run.keeps (Rel := fun a c => InEgress b Holds tick a → InEgress b Holds tick c)
    (fun first next => next ∘ first)
    (fun pulled live => ?_) (fun phase live => ?_) live.begun
  · obtain ⟨m, base, reached, synced, holds, clock⟩ := live
    obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ :=
      public_poll_step_laws p |>.pullPhase pulled m reached synced
    exact ⟨after, follows.base.trans base, there, synced, holds,
      (pull_phase_keeps_ready p.tcp p.udp pulled reached.lower.ready).2.1.trans clock⟩
  · obtain ⟨_, _, _, again, live, _⟩ := live.phase steps sends now _ _ _
    obtain rfl := EgressState.toTuple_inj
      (Library.ok_pair_inj ((egress_phase_of_run again).symm.trans (egress_phase_of_run phase))).2
    exact live

end StackGlue.Poll
