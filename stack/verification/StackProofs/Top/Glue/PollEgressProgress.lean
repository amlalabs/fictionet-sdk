import StackProofs.Top.Glue.PollPublicRun

/-! Progress premises for the actual poll loops and their use at the public boundary. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp udpEmpty tcpIdle : Bool}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The rank obligation on a fixed mode and its live states. A resume edge
includes the pre-pull and the entire blocking phase. Its rank is a pair: the
egress resumes after work of the transports, or after IP dropped a message. -/
def PollEgressRank
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (live : State → Prop) : Prop :=
  ∃ (roundRank : State → Bool → Nat) (resumeRank : State → Nat × Nat),
    (∀ start out before after, live start →
      egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.next out after) →
      roundRank out after < roundRank start before) ∧
    (∀ start ready out changed, live start →
      pullAfterRetry udp start = ok ready →
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle
        { start with sockets := ready } true out changed true →
      Prod.Lex (· < ·) (· < ·) (resumeRank out) (resumeRank start))

/-- Local totality and preservation needed to use the rank. The lower drain
returns either backpressure or a complete network-only drain. -/
structure EgressCalls
    (driver : device.Device D) (now : time.Instant)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (isIp udpEmpty tcpIdle : Bool) (live : State → Prop) : Prop where
  lower : ∀ start before, live start →
    ∃ stack dev continues changed,
      LowerDrain driver now start.ifaceState.stack start.dev before stack dev continues changed ∧
      live { start with ifaceState := { start.ifaceState with stack }, dev }
  /-- The reassemblies past their deadline end when the device refuses a frame of the drain. -/
  expire : ∀ start, live start →
    ∃ ip, fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem R MB) start.ifaceState.stack.ip start.ifaceState.stack.last_now = ok ip ∧
      live (start.withIp ip)
  round : ∀ start before, live start →
    ∃ next, egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok next ∧
      match next with
      | .next out _ | .stop out _ _ => live out
  pull : ∀ start, live start →
    ∃ ready, pullAfterRetry udp start = ok ready ∧ live { start with sockets := ready }

/-- The inner loop has a rank of the typed socket set. A blocking phase that
asks for another resume ends on a transport retry, which lowers that rank, or
with a message IP can send now. If the transports did nothing before that, the
lower drain left the message, and `burst` fell. The pre-pull only reduces
transport work. -/
theorem poll_egress_rank_of_transport_work
    {live : State → Prop} (calls : EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live)
    (work : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr → Nat) (burst : Stack R MB → Nat)
    (continues : ∀ start out before after, live start →
      egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.next out after) →
      work out.sockets < work start.sockets)
    (retry : ∀ start out before after, live start →
      egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.stop out after true) →
      work out.sockets < work start.sockets ∨ (work out.sockets ≤ work start.sockets ∧
        out.ifaceState.stack = start.ifaceState.stack ∧ StackEffect.owesNow out.ifaceState.stack = true))
    (drained : ∀ start stack dev before changed, live start →
      LowerDrain driver now start.ifaceState.stack start.dev before stack dev true changed →
      StackEffect.owesNow stack = true → burst stack < burst start.ifaceState.stack)
    (pull : ∀ start ready, live start → pullAfterRetry udp start = ok ready →
      work ready ≤ work start.sockets) :
    PollEgressRank driver now tcp udp isIp udpEmpty tcpIdle live := by
  refine ⟨fun state _ => work state.sockets, fun state => (work state.sockets, burst state.ifaceState.stack), continues, ?_⟩
  intro start ready out changed initial pulled phase
  obtain ⟨read, actual, kept⟩ := calls.pull start initial
  have same := Library.ok_inj (actual.symm.trans pulled)
  subst read
  cases phase with
  | ready lower rounds =>
    obtain ⟨_, _, _, _, drain, preserved⟩ := calls.lower { start with sockets := ready } true kept
    have equal := Library.ok_inj
      ((lower_drain_of_run (ifaceState := start.ifaceState) drain).symm.trans (lower_drain_of_run (ifaceState := start.ifaceState) lower))
    have stackEq := congrArg (fun result => result.2.1.stack) equal
    have devEq := congrArg (fun result => result.2.2.1) equal
    dsimp at stackEq devEq
    rw [stackEq, devEq] at preserved
    have during : ∀ {s w o f again},
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s w o f again →
        again = true → live s → work o.sockets < work s.sockets ∨ (work o.sockets ≤ work s.sockets ∧
          o.ifaceState.stack = s.ifaceState.stack ∧ StackEffect.owesNow o.ifaceState.stack = true) := by
      intro s w o f again run
      induction run with
      | stop done =>
        rintro rfl hs
        exact retry _ _ _ _ hs done
      | next advanced _ ih =>
        intro again hs
        obtain ⟨actual, ran, preserved⟩ := calls.round _ _ hs
        have same := Library.ok_inj (ran.symm.trans advanced)
        subst actual
        have less := continues _ _ _ _ hs advanced
        exact .inl ((ih again preserved).elim (Nat.lt_trans · less) (Nat.lt_of_le_of_lt ·.1 less))
    have le := pull start ready initial pulled
    rcases during rounds rfl preserved with less | ⟨same, stack, owes⟩
    · exact .left _ _ (Nat.lt_of_lt_of_le less le)
    · rcases Nat.lt_or_eq_of_le (Nat.le_trans same le) with less | equal
      · exact .left _ _ less
      · dsimp only at stack
        have fell := drained { start with sockets := ready } _ _ _ _ kept lower (stack ▸ owes)
        rw [← stack] at fell
        exact Prod.lex_def.mpr (.inr ⟨equal, fell⟩)

#print axioms poll_egress_rank_of_transport_work

private theorem live_blocking_phase
    {live : State → Prop} (calls : EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live)
    (roundRank : State → Bool → Nat)
    (smaller : ∀ start out before after, live start →
      egressRound isIp udpEmpty tcpIdle driver now tcp udp start before = ok (.next out after) →
      roundRank out after < roundRank start before)
    {start : State} (before : Bool) (initial : live start) :
    ∃ out changed resume,
      UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume ∧ live out := by
  obtain ⟨stack, dev, continues, changed, drained, preserved⟩ := calls.lower start before initial
  cases continues with
  | false =>
    obtain ⟨_, ended, preserved⟩ := calls.expire _ preserved
    exact ⟨_, changed, false, .full drained ended, preserved⟩
  | true =>
    have ranked := UntilRun.of_progress (below := Nat.lt) Nat.lt_wfRel.wf
      (step := egressRound isIp udpEmpty tcpIdle driver now tcp udp) (fun s _ => live s) roundRank
    obtain ⟨out, marked, resume, rounds, kept⟩ := ranked (by
      intro s marked hs
      obtain ⟨step, ran, kept⟩ := calls.round s marked hs
      cases step with
      | next out after => exact ⟨_, ran, kept, smaller s out marked after hs ran⟩
      | stop out after resume => exact ⟨_, ran, kept⟩) _ changed preserved
    exact ⟨out, marked, resume, .ready drained rounds, kept⟩

/-- Successful egress with a final live state follows from the selected queue
mode, local call progress and the one rank obligation. -/
theorem egress_loop_of_ranked_progress
    {live : State → Prop} {start : State} (before : Bool)
    (choice : EgressQueueChoice tcp start udpEmpty tcpIdle)
    (initial : live start)
    (calls : EgressCalls driver now tcp udp isIp udpEmpty tcpIdle live)
    (rank : PollEgressRank driver now tcp udp isIp udpEmpty tcpIdle live) :
    ∃ out changed, EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed ∧ live out := by
  obtain ⟨roundRank, resumeRank, smallerRound, smallerResume⟩ := rank
  obtain ⟨mid, changed, resume, blocked, kept⟩ := live_blocking_phase calls roundRank smallerRound before initial
  cases resume with
  | false => exact ⟨mid, changed, ⟨tcpIdle, mid, false, choice, blocked, rfl⟩, kept⟩
  | true =>
    have progress : ∀ state, live state →
        ∃ ready out marked again, pullAfterRetry udp state = ok ready ∧
          UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle { state with sockets := ready }
            true out marked again ∧ live out ∧ (again = true → Prod.Lex (· < ·) (· < ·) (resumeRank out) (resumeRank state)) := by
      intro state stateLive
      obtain ⟨ready, pulled, preserved⟩ := calls.pull state stateLive
      obtain ⟨out, marked, again, phase, finished⟩ :=
        live_blocking_phase calls roundRank smallerRound true preserved
      refine ⟨ready, out, marked, again, pulled, phase, finished, ?_⟩
      rintro rfl
      exact smallerResume state ready out marked stateLive pulled phase
    obtain ⟨out, resumed, final⟩ := ResumeRun.of_progress (below := Prod.Lex (· < ·) (· < ·))
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf live resumeRank progress kept
    exact ⟨out, changed, ⟨tcpIdle, mid, true, choice, blocked, resumed⟩, final⟩

/-- Run public poll once the actual pre-egress path has supplied its live
state, and the socket close sweep succeeds on the completed egress state. -/
theorem public_poll_of_ranked_progress
    {live : State → Prop} {start : State} {timestamp : time.Instant}
    {input : PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr}
    (prepared : pollBeforeEgress driver tcp udp start timestamp = ok input)
    (choice : EgressQueueChoice tcp input.state input.udpEmpty tcpIdle)
    (initial : live input.state)
    (calls : EgressCalls driver input.now tcp udp input.isIp input.udpEmpty tcpIdle live)
    (rank : PollEgressRank driver input.now tcp udp input.isIp input.udpEmpty tcpIdle live)
    (sweep : ∀ mid changed, EgressLoopRun driver input.now tcp udp input.isIp input.udpEmpty
      input.state mid input.received changed → live mid →
      ∃ swept outSockets, sockets.upper.SocketSet.finish_egress_poll tcp udp mid.sockets = ok (swept, outSockets) ∧
        live { mid with sockets := outSockets }) :
    ∃ out answer, iface.InterfaceOf.poll driver tcp udp
      start.ifaceState timestamp start.dev start.sockets = ok (answer, out.toTuple) ∧ live out := by
  obtain ⟨mid, changed, loop, kept⟩ := egress_loop_of_ranked_progress input.received choice initial calls rank
  obtain ⟨swept, sockets, closed, preserved⟩ := sweep mid changed loop kept
  have result : ∃ answer, iface.poll_result_of (changed || swept) = ok answer := by
    cases changed <;> cases swept <;> exact ⟨_, rfl⟩
  obtain ⟨answer, marked⟩ := result
  let out := { mid with sockets }
  exact ⟨out, answer, (public_poll_run_iff driver tcp udp start out timestamp answer).2
    ⟨input, mid, changed, swept, prepared, loop, closed, marked, rfl, rfl⟩, preserved⟩

#print axioms egress_loop_of_ranked_progress
#print axioms public_poll_of_ranked_progress

end StackGlue.Poll
