import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollRankLowerReady
import StackProofs.Top.Glue.PollReturnsEgressTurn
import StackProofs.Top.Glue.PollReturnsUdpFirsts
import StackProofs.Top.Glue.PollReturnsUdpPull
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst

/-! # The egress loop returns

A round that goes on leaves the transports less to do, and so does a phase that is taken again. The
work of both is a number, so the loops end. A phase is also taken again when IP can send a message
behind one it dropped: then the transports have no more to do than before, and IP less. It is taken
again when UDP gave no datagram and still wants a poll now. That cannot follow a pull that left UDP as
much to do as before: such a pull leaves a datagram that can go, or none to send now. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- UDP's reports, pulled between two rounds. The transports have less to do, or UDP is settled. -/
private theorem InEgress.pull (steps : TransportSteps p) {s : p.State} (live : InEgress b Holds tick s) :
    ∃ handed next, sockets.udp.UdpSockets.pull_all p.udp s.sockets.udp s.ifaceState.stack.last_now = ok (handed, next) ∧
      InEgress b Holds tick (s.withUdp next) ∧ egressLeft b tick (s.withUdp next) ≤ egressLeft b tick s ∧
      (egressLeft b tick (s.withUdp next) < egressLeft b tick s ∨
        UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick next.udp) := by
  obtain ⟨m, stands⟩ := live
  obtain ⟨handed, next, run, _⟩ := udp_pull_returns_tables p s.ifaceState.stack.last_now stands.reached.pollTables
  obtain ⟨le, settles⟩ := steps.udpPull stands.tick_small stands.reached.pollTables.udp run
  obtain ⟨after, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ :=
    public_poll_step_laws p |>.udpPull run m stands.reached stands.synced
  have settled := settles there.firsts_outbound
  rw [stands.clock, stands.base] at le settled
  exact ⟨handed, next, run, ⟨after, follows.base.trans stands.base, there, synced, stands.holds, stands.clock⟩,
    Nat.add_le_add_left le _, settled.imp_left (Nat.add_lt_add_left · _)⟩

/-- The pull before a phase is taken again. -/
private theorem InEgress.pulled (steps : TransportSteps p) {s : p.State} (live : InEgress b Holds tick s) :
    ∃ set, udpPulled p.udp s = ok set ∧ InEgress b Holds tick (s.withSockets set) ∧
      egressLeft b tick (s.withSockets set) ≤ egressLeft b tick s ∧
      (egressLeft b tick (s.withSockets set) < egressLeft b tick s ∨
        UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick set.udp.udp) := by
  obtain ⟨_, _, run, live, le, settled⟩ := live.pull steps
  exact ⟨_, by simp only [udpPulled, StackEffect.last_now_eq, run, Std.bind_ok, Std.uncurry_apply_pair], live, le, settled⟩

/-- The pull after a retry, made or left out. -/
private theorem InEgress.pull_after_retry (steps : TransportSteps p) {s : p.State} (live : InEgress b Holds tick s) :
    ∃ set, pullAfterRetry p.udp s = ok set ∧ InEgress b Holds tick (s.withSockets set) ∧
      egressLeft b tick (s.withSockets set) ≤ egressLeft b tick s := by
  unfold pullAfterRetry
  obtain ⟨first, order⟩ : ∃ first, tx.Stack.tcp_first s.ifaceState.stack = ok first := by
    simp only [StackEffect.Tx.tcp_first_eq]; cases s.ifaceState.stack.turn <;> exact ⟨_, rfl⟩
  rw [order, Std.bind_ok]
  cases first with
  | false => exact ⟨_, rfl, live, Nat.le_refl _⟩
  | true =>
    obtain ⟨set, run, live, le, _⟩ := live.pulled steps
    exact ⟨set, run, live, le⟩

/-- The transports have less to do. Or they have no more, the stack is as it was, and IP can send a
message or UDP was not settled. -/
private def Resumes (b : PublicBase p) (tick : U64) (s out : p.State) : Prop :=
  egressLeft b tick out < egressLeft b tick s ∨
    (out.ifaceState.stack = s.ifaceState.stack ∧ (StackEffect.owesNow out.ifaceState.stack = true ∨
      ¬ UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick s.sockets.udp.udp))

/-- What is left to do: of the transports, then of IP. -/
private noncomputable def phaseLeft (b : PublicBase p) (tick : U64) (s : p.State) : Nat × Nat :=
  (egressLeft b tick s, ipLeft s.ifaceState.stack)

private abbrev Less : Nat × Nat → Nat × Nat → Prop := Prod.Lex (· < ·) (· < ·)

/-- **One round**: a turn of the transports, and after a retry the frames of Link and IP. -/
theorem AtTurn.round (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (udpEmpty tcpIdle before : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ result,
      egressRound (isIpMediumBool b.medium) udpEmpty tcpIdle p.driver now p.tcp p.udp s before = ok result ∧
      match result with
      | .next out _ => AtTurn b Holds tick out ∧ egressLeft b tick out < egressLeft b tick s
      | .stop out _ ended => InEgress b Holds tick out ∧ egressLeft b tick out ≤ egressLeft b tick s ∧
          (ended.resumes = true → Resumes b tick s out) := by
  unfold egressRound egressRoundBody
  simp only [StackEffect.last_now_eq, Std.bind_ok]
  obtain ⟨due, asked⟩ : ∃ due, (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due p.tcp
      { s.sockets.tcp with now := s.ifaceState.stack.last_now } s.ifaceState.stack.last_now) = ok due := by
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨waits, waiting⟩ : ∃ waits, (if udpEmpty then ok (s.sockets.udp, false) else do
      let waiting ← if core.option.Option.is_none s.sockets.udp.udp.send_error then
        sockets.udp.UdpSockets.waiting p.udp s.sockets.udp else ok false
      ok (s.sockets.udp, waiting)) = ok (s.sockets.udp, waits) := by
    obtain ⟨_, stands, _⟩ := at_
    obtain ⟨waits, asked⟩ := udp_waiting_returns_tables p stands.reached.pollTables
    split
    · exact ⟨_, rfl⟩
    · split
      · rw [asked, Std.bind_ok]; exact ⟨_, rfl⟩
      · rw [Std.bind_ok]; exact ⟨_, rfl⟩
  have clock : s.ifaceState.stack.last_now = tick := by obtain ⟨_, stands, _⟩ := at_; exact stands.clock
  have clocked := at_.facade (next := { s.sockets.tcp with now := s.ifaceState.stack.last_now }) rfl
  have same : egressLeft b tick (s.withTcp { s.sockets.tcp with now := s.ifaceState.stack.last_now }) = egressLeft b tick s := rfl
  simp only [asked, waiting, Std.bind_ok, Std.uncurry_apply_pair]
  split
  swap
  · exact ⟨_, rfl, clocked.between, Nat.le_of_eq same, fun owes => .inr ⟨rfl, .inl owes⟩⟩
  obtain ⟨went, next, marked, turned, live, work⟩ := clocked.turn steps sends now due waits before
  rw [same] at work
  dsimp only [EgressState.withTcp] at turned
  simp only [turned, Std.bind_ok, Std.uncurry_apply_pair]
  cases went with
  | Sent => exact ⟨_, rfl, live, work.2.1 (.inl rfl)⟩
  | Nothing =>
    obtain ⟨resume, goes⟩ : ∃ resume, StackEffect.goesOn p.udp next.ifaceState.stack next.sockets.udp.udp waits = ok resume := by
      obtain ⟨_, stands, _⟩ := live
      obtain ⟨wake, run⟩ := udp_wake_returns (udpRowsOkOfLawful p.storage.udpLayer.rows) stands.reached.pollTables.udp.count
      unfold StackEffect.goesOn
      split
      · exact ⟨_, rfl⟩
      · split
        · refine ⟨decide (wake = 0#u64), ?_⟩
          exact (congrArg (fun result : Result U64 =>
            Std.bind result (fun atWake => ok (decide (atWake = 0#u64)))) run).trans (Std.bind_ok _ _)
        · exact ⟨_, rfl⟩
    simp only [goes, Std.bind_ok]
    refine ⟨_, rfl, live.between, work.1, ?_⟩
    rintro rfl
    refine (work.2.2 rfl).symm.imp_right fun ⟨kept, none_⟩ => ⟨kept, ?_⟩
    refine (StackEffect.goesOn_true goes).imp_right fun ⟨asked, wake⟩ settled => ?_
    exact settled _ (clock ▸ none_ asked) wake
  | Full => exact ⟨_, rfl, live.between, work.1, nofun⟩
  | Retry =>
    have fewer := work.2.1 (.inr rfl)
    obtain ⟨low, stack, dev, lowered, live⟩ := live.between.lower_step sends now
    simp only [lowered, Std.bind_ok, Std.uncurry_apply_pair]
    cases low with
    | Retry | Nothing => exact ⟨_, rfl, live, Nat.le_of_lt fewer, fun _ => .inl fewer⟩
    | Full =>
      obtain ⟨set, pulled, live, le⟩ := live.pull_after_retry steps
      exact ⟨_, pullAfterRetry_then pulled rfl, live, Nat.le_of_lt (Nat.lt_of_le_of_lt le fewer), nofun⟩
    | Sent =>
      obtain ⟨stack', dev', continues, changed, drained, live, ready⟩ := live.drain sends now true
      have ran := lower_drain_of_run (ifaceState := { next.ifaceState with stack }) drained
      dsimp only at ran
      simp only [ran, Std.bind_ok, Std.uncurry_apply_pair]
      obtain ⟨set, pulled, live, le⟩ := live.pull_after_retry steps
      have fewer := Nat.lt_of_le_of_lt le fewer
      cases continues with
      | false => exact ⟨_, pullAfterRetry_then pulled rfl, live, Nat.le_of_lt fewer, nofun⟩
      | true =>
        obtain ⟨m, stands⟩ := live
        exact ⟨_, pullAfterRetry_then pulled rfl, ⟨m, stands, ready rfl _ _ stands.reached⟩, fewer⟩

private theorem AtTurn.rounds (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (udpEmpty tcpIdle before : Bool) {s : p.State} (at_ : AtTurn b Holds tick s) : ∃ out changed ended,
      UntilRun (egressRound (isIpMediumBool b.medium) udpEmpty tcpIdle p.driver now p.tcp p.udp) s before out changed ended ∧
      InEgress b Holds tick out ∧ egressLeft b tick out ≤ egressLeft b tick s ∧
      (ended.resumes = true → Resumes b tick s out) := by
  induction left : egressLeft b tick s using Nat.strong_induction_on generalizing s before with
  | _ n again =>
  subst left
  obtain ⟨result, run, after⟩ := at_.round steps sends now udpEmpty tcpIdle before
  cases result with
  | stop out changed ended => exact ⟨out, changed, ended, .stop run, after⟩
  | next mid changed =>
    obtain ⟨live, fewer⟩ := after
    obtain ⟨out, marked, ended, rest, live', le, _⟩ := again _ fewer changed live rfl
    exact ⟨out, marked, ended, .next run rest, live', by omega, fun _ => .inl (by omega)⟩

/-- What a phase does last. -/
private theorem InEgress.settle {s : p.State} (live : InEgress b Holds tick s) : ∀ ended : EgressEnd, ∃ out,
    ended.settle p.tcp s = ok out ∧ InEgress b Holds tick out
  | .quiet _ => ⟨s, rfl, live⟩
  | .full => by
    obtain ⟨m, stands⟩ := live
    obtain ⟨host, _, waits, _⟩ := TcpTop.held_text_waits_step
      (stands.reached.tcpLive stands.synced).1 s.ifaceState.stack.last_now
    obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, _⟩ :=
      public_poll_step_laws p |>.textWaits waits m stands.reached stands.synced
    simp only [EgressEnd.settle, StackEffect.heldTextWaits, sockets.tcp.TcpSockets.egress_due, waits, Std.bind_ok]
    split
    · exact ⟨_, rfl, next, follows.base.trans stands.base, there, synced, stands.holds, stands.clock⟩
    · exact ⟨_, rfl, m, stands⟩

/-- A phase: the drain, and rounds until the egress is blocked. -/
private theorem InEgress.phase (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (udpEmpty tcpIdle before : Bool) {s : p.State} (live : InEgress b Holds tick s) : ∃ out changed resume,
      PhaseRun p.driver now p.tcp p.udp (isIpMediumBool b.medium) udpEmpty tcpIdle s before out changed resume ∧
      InEgress b Holds tick out ∧ (resume = true → egressLeft b tick out ≤ egressLeft b tick s ∧
        (Less (phaseLeft b tick out) (phaseLeft b tick s) ∨
          ¬ UdpLayerTop.UdpSettled p.udp.fictionet_layer_udpmemoryMemoryInst tick s.sockets.udp.udp)) := by
  have retrans := live.retrans_pos
  obtain ⟨stack, dev, continues, changed, drained, live, ready⟩ := live.drain sends now before
  cases continues with
  | false =>
    obtain ⟨ip, ended, live⟩ := live.expire
    obtain ⟨out, settled, live⟩ := live.settle .full
    exact ⟨out, changed, false, ⟨_, _, .full drained ended, settled, rfl⟩, live, nofun⟩
  | true =>
    obtain ⟨m, stands⟩ := live
    obtain ⟨mid, marked, ended, rounds, live, le, resumes⟩ :=
      AtTurn.rounds steps sends now udpEmpty tcpIdle changed ⟨m, stands, ready rfl _ _ stands.reached⟩
    obtain ⟨out, settled, live⟩ := live.settle ended
    refine ⟨out, marked, ended.resumes, ⟨mid, ended, .ready drained rounds, settled, rfl⟩, live, fun on => ?_⟩
    cases ended with | full => cases on | quiet => ?_
    obtain rfl := Library.ok_inj settled
    refine ⟨le, ?_⟩
    rcases resumes on with less | ⟨same, owes | unsettled⟩
    · exact .inl (.left _ _ less)
    · left
      rcases Nat.lt_or_eq_of_le le with less | equal
      · exact .left _ _ less
      · dsimp only at same
        have fell := lower_drain_owes_burst_lt retrans drained (same ▸ owes)
        rw [← same] at fell
        exact Prod.lex_def.mpr (.inr ⟨equal, fell⟩)
    · exact .inr unsettled

/-- **The egress loop returns**, and leaves a live state. -/
theorem InEgress.loop (steps : TransportSteps p) (sends : DeviceSends p.driver Holds b.frameMost) (now : time.Instant)
    (udpEmpty before : Bool) {s : p.State} (live : InEgress b Holds tick s) : ∃ changed out,
      iface.egress.InterfaceOf.egress_loop (isIpMediumBool b.medium) p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets before
        udpEmpty = ok (changed, EgressState.toTuple out) ∧ InEgress b Holds tick out := by
  obtain ⟨idle, choice⟩ : ∃ idle, EgressQueueChoice p.tcp s udpEmpty idle := by
    cases udpEmpty with
    | true => exact ⟨false, rfl⟩
    | false => exact ⟨!decide (s.ifaceState.stack.last_now ≥ s.sockets.tcp.due_at), s.ifaceState.stack.last_now, rfl, by
        unfold sockets.tcp.TcpSockets.egress_due; rw [Bool.not_not]⟩
  obtain ⟨mid, changed, resume, phase, live, _⟩ := live.phase steps sends now udpEmpty idle before
  cases resume with
  | false => exact ⟨changed, mid, egress_loop_iff.mpr ⟨idle, mid, false, choice, phase, rfl⟩, live⟩
  | true =>
    obtain ⟨out, resumed, live⟩ := ResumeRun.of_progress (below := Less) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
      (driver := p.driver) (now := now) (tcp := p.tcp) (udp := p.udp) (isIp := isIpMediumBool b.medium) (udpEmpty := udpEmpty)
      (tcpIdle := idle) (InEgress b Holds tick) (phaseLeft b tick) (fun start live => by
        obtain ⟨set, pulled, live, le, settled⟩ := live.pulled steps
        obtain ⟨out, changed, resume, phase, live, less⟩ := live.phase steps sends now udpEmpty idle true
        refine ⟨set, out, changed, resume, pulled, phase, live, fun on => ?_⟩
        obtain ⟨most, less⟩ := less on
        rcases settled with fell | settled
        · exact .left _ _ (Nat.lt_of_le_of_lt most fell)
        rcases Prod.lex_def.mp (less.resolve_right (· settled)) with less | ⟨same, less⟩
        · exact .left _ _ (Nat.lt_of_lt_of_le less le)
        · rcases Nat.lt_or_eq_of_le (Nat.le_trans (Nat.le_of_eq same) le) with fewer | equal
          · exact .left _ _ fewer
          · exact Prod.lex_def.mpr (.inr ⟨equal, less⟩)) live
    exact ⟨changed, out, egress_loop_iff.mpr ⟨idle, mid, true, choice, phase, resumed⟩, live⟩

#print axioms InEgress.loop

end StackGlue.Poll
