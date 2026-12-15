import StackProofs.Top.Glue.PollMultiPoll
import StackProofs.Top.Glue.PollTurnDispatch
import StackProofs.Top.Glue.PollTcpTurn
import StackProofs.Top.Glue.PollUdpTurn

/-! The native poll retains the interface context initialized by construction. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem advance_time_keeps_context
    {before after : iface.InterfaceOf R MB} {timestamp effective : time.Instant}
    (run : iface.InterfaceOf.advance_time before timestamp = ok (effective, after)) :
    after.cx = before.cx := by
  unfold iface.InterfaceOf.advance_time at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases (Library.ok_pair_inj run).2
    rfl
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    rfl

private theorem routes_due_keeps_context {before after : iface.InterfaceOf R MB}
    (run : iface.InterfaceOf.routes_due before = ok after) : after.cx = before.cx := by
  unfold iface.InterfaceOf.routes_due at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem pull_phase_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {empty : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp before sockets = ok (empty, after, written)) :
    after.cx = before.cx := by
  unfold iface.InterfaceOf.pull_phase at run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      rfl
    · cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      rfl
  · cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
    rfl

private theorem ReceiveLoopRun.keeps_context
    {before : iface.InterfaceOf R MB} {dev : D} {sockets : Sockets}
    {isIp acquiring received : Bool} {out : Bool × iface.InterfaceOf R MB × D × Sockets}
    (run : ReceiveLoopRun isIp acquiring driver tcp udp now before dev sockets received out) :
    out.2.1.cx = before.cx := by
  induction run with
  | stop => rfl
  | step _ _ _ _ ih => exact ih

private theorem receive_frames_keeps_context
    {before after : iface.InterfaceOf R MB} {dev dev' : D} {sockets written : Sockets}
    {isIp acquiring received : Bool}
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp before now dev sockets =
      ok (received, after, dev', written)) :
    after.cx = before.cx :=
  ((receive_frames_loop_iff isIp acquiring driver tcp udp now before dev sockets false _).mp run).keeps_context

/-- Clock advance, route changes, receive, report pulls and socket sync all
retain the interface context used by native TCP MTU synchronization. -/
theorem poll_before_egress_keeps_context {start : State} {timestamp : time.Instant} {input : Input}
    (run : pollBeforeEgress driver tcp udp start timestamp = ok input) :
    input.state.ifaceState.cx = start.ifaceState.cx := by
  have receivePull : ∀ {isIp : Bool} {ready : State} {tick : time.Instant},
      (do
        let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false
          driver tcp udp ready.ifaceState tick ready.dev ready.sockets
        let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase tcp udp state sockets
        ok (PollEgressInput.mk ⟨state, dev, sockets⟩ tick isIp received udpEmpty)) = ok input →
      input.state.ifaceState.cx = ready.ifaceState.cx := by
    intro _ _ _ run
    obtain ⟨⟨_, _, _, _⟩, receive, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _, _⟩, pull, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact (pull_phase_keeps_context pull).trans (receive_frames_keeps_context receive)
  unfold pollBeforeEgress at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  obtain ⟨configured, routes, run⟩ := Library.bind_ok_inv run
  have timeContext := advance_time_keeps_context advance
  have context : configured.cx = start.ifaceState.cx := by
    split at routes
    · exact (routes_due_keeps_context routes).trans timeContext
    · cases Library.ok_inj routes
      exact timeContext
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨bootstrap, _, run⟩ := Library.bind_ok_inv run
    cases bootstrap with
    | false =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact (receivePull run).trans context
    | true =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _, _⟩, prePull, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _, _⟩, receive, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _, _⟩, postPull, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact (pull_phase_keeps_context postPull).trans ((receive_frames_keeps_context receive).trans
        ((pull_phase_keeps_context prePull).trans context))
  · exact (receivePull run).trans context

#print axioms poll_before_egress_keeps_context

private theorem tcp_step_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp before now dev sockets =
      ok (went, after, dev', written)) : after.cx = before.cx := by
  unfold iface.egress.InterfaceOf.tcp_step at run
  cases isIp <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at run <;>
    obtain ⟨⟨action, _, _⟩, _, run⟩ := Library.bind_ok_inv run <;>
    cases action <;> simp only [uncurry_apply_pair] at run
  all_goals first
    | cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      rfl
    | obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run <;>
        cases (Prod.mk.inj (Library.ok_pair_inj run).2).1 <;> rfl

private theorem udp_step_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp before now dev sockets =
      ok (went, after, dev', written)) : after.cx = before.cx := by
  unfold iface.egress.InterfaceOf.udp_step at run
  cases isIp <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at run <;>
    obtain ⟨⟨action, _, _⟩, _, run⟩ := Library.bind_ok_inv run <;>
    cases action <;> simp only [uncurry_apply_pair] at run
  all_goals first
    | cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
      rfl
    | obtain ⟨⟨sent, _, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases sent <;> simp only [Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] at run <;>
        cases (Prod.mk.inj (Library.ok_pair_inj run).2).1 <;> rfl

private theorem tcp_turn_run_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp waits sent finalSent : Bool} {went : iface.Went}
    (run : TcpTurnRun isIp driver tcp udp now waits before dev sockets sent after dev' written finalSent went) :
    after.cx = before.cx := by
  induction run with
  | stop _ step | sentIdle step _ _ _ | sentYieldWake step _ _ _ _ | sentYield step _ _ =>
    exact tcp_step_keeps_context step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih =>
    exact ih.trans (tcp_step_keeps_context step)

private theorem udp_turn_run_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due sent finalSent : Bool} {went : iface.Went}
    (run : UdpTurnRun isIp driver tcp udp now due before dev sockets sent after dev' written finalSent went) :
    after.cx = before.cx := by
  induction run with
  | stop _ step | sentYield step _ => exact udp_step_keeps_context step
  | sentMore step _ _ ih => exact ih.trans (udp_step_keeps_context step)

private theorem tcp_leg_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due waits prior marked : Bool} {went : iface.Went}
    (run : (if due then iface.egress.InterfaceOf.tcp_turn isIp driver tcp udp before now dev sockets waits prior
      else ok (.Nothing, before, dev, sockets, prior)) = ok (went, after, dev', written, marked)) :
    after.cx = before.cx := by
  cases due with
  | false =>
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
    rfl
  | true =>
    obtain ⟨_, _, _, steps, _, _, _⟩ := tcp_turn_to_run run
    exact tcp_turn_run_keeps_context steps

private theorem udp_leg_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due waits prior marked : Bool} {went : iface.Went}
    (run : (if waits then iface.egress.InterfaceOf.udp_turn isIp driver tcp udp before now dev sockets due prior
      else ok (.Nothing, before, dev, sockets, prior)) = ok (went, after, dev', written, marked)) :
    after.cx = before.cx := by
  cases waits with
  | false =>
    cases (Prod.mk.inj (Library.ok_pair_inj run).2).1
    rfl
  | true =>
    obtain ⟨_, steps, _⟩ := udp_turn_to_run run
    exact udp_turn_run_keeps_context steps

private theorem turn_keeps_context {before after : iface.InterfaceOf R MB}
    {sockets written : Sockets} {dev dev' : D} {isIp due waits prior marked : Bool} {went : iface.Went}
    (run : iface.egress.InterfaceOf.turn isIp driver tcp udp before now dev sockets (due, waits) prior =
      ok (went, after, dev', written, marked)) :
    after.cx = before.cx := by
  cases turn : before.stack.turn with
  | First =>
    rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at run
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    have kept := tcp_leg_keeps_context ran
    cases first with
    | Nothing => exact (udp_leg_keeps_context (due := false) rest).trans kept
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact kept
  | Second =>
    rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ turn] at run
    obtain ⟨⟨first, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
    have kept := udp_leg_keeps_context ran
    cases first with
    | Nothing => exact (tcp_leg_keeps_context (waits := false) rest).trans kept
    | Sent | Retry | Full =>
      cases Library.ok_inj rest
      exact kept

private theorem lower_drain_keeps_context {before after : iface.InterfaceOf R MB}
    {dev dev' : D} {prior continues marked : Bool}
    (run : iface.egress.InterfaceOf.lower_drain driver before now dev prior = ok (continues, after, dev', marked)) :
    after.cx = before.cx := by
  have lowered := lower_drain_to_run run
  have eq := Library.ok_inj ((lower_drain_of_run lowered).symm.trans run)
  exact (congrArg (fun result => result.2.1.cx) eq).symm

private theorem round_keeps_context {before : State} {advance : EgressAdvance State}
    {isIp udpEmpty tcpIdle prior : Bool}
    (run : egressRound isIp udpEmpty tcpIdle driver now tcp udp before prior = ok advance) :
    match advance with
    | .next after _ | .stop after _ _ => after.ifaceState.cx = before.ifaceState.cx := by
  unfold egressRound egressRoundBody at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, waits⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  by_cases enabled : (due || waits) = true
  · simp only [enabled, ↓reduceIte] at run
    obtain ⟨⟨went, _, _, _, _⟩, turn, run⟩ := Library.bind_ok_inv run
    have kept := turn_keeps_context turn
    cases went with
    | Nothing | Sent | Full =>
      cases Library.ok_inj run
      exact kept
    | Retry =>
      obtain ⟨⟨lower, _, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases lower with
      | Nothing | Retry | Full =>
        cases Library.ok_inj run
        exact kept
      | Sent =>
        obtain ⟨⟨continues, _, _, _⟩, drain, run⟩ := Library.bind_ok_inv run
        have drained := (lower_drain_keeps_context drain).trans kept
        cases continues with
        | false =>
          cases Library.ok_inj run
          exact drained
        | true =>
          obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
          cases tcpFirst with
          | false =>
            cases Library.ok_inj run
            exact drained
          | true =>
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            exact drained
  · simp only [enabled] at run
    cases Library.ok_inj run
    rfl

private theorem until_keeps_context {before after : State}
    {isIp udpEmpty tcpIdle prior marked resume : Bool}
    (run : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) before prior after marked resume) :
    after.ifaceState.cx = before.ifaceState.cx := by
  induction run with
  | stop ran => exact round_keeps_context ran
  | next ran _ ih => exact ih.trans (round_keeps_context ran)

private theorem blocking_keeps_context {before after : State}
    {isIp udpEmpty tcpIdle prior marked resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle before prior after marked resume) :
    after.ifaceState.cx = before.ifaceState.cx := by
  cases run with
  | full => rfl
  | ready _ rounds =>
    have kept := until_keeps_context rounds
    exact kept

private theorem resume_keeps_context {before after : State} {isIp udpEmpty tcpIdle : Bool}
    (run : ResumeRun driver now tcp udp isIp udpEmpty tcpIdle before after) :
    after.ifaceState.cx = before.ifaceState.cx := by
  induction run with
  | @stop before _ ready _ _ phase =>
    have kept := blocking_keeps_context (egress_phase_to_run (start := { before with sockets := ready }) phase)
    exact kept
  | @again before _ _ ready _ _ phase _ ih =>
    have kept := blocking_keeps_context (egress_phase_to_run (start := { before with sockets := ready }) phase)
    exact ih.trans kept

/-- A complete native poll continues to use the context from its input. -/
theorem public_poll_keeps_context {before after : State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll driver tcp udp before.ifaceState timestamp before.dev before.sockets =
      ok (answer, after.toTuple)) :
    after.ifaceState.cx = before.ifaceState.cx := by
  obtain ⟨input, mid, _, _, entered, loop, _, _, final, _⟩ :=
    (public_poll_run_iff driver tcp udp before after timestamp answer).mp run
  obtain ⟨_, ready, resume, _, blocking, tail⟩ := loop
  have context := (blocking_keeps_context blocking).trans (poll_before_egress_keeps_context entered)
  rw [← final]
  cases resume with
  | false => exact tail ▸ context
  | true => exact (resume_keeps_context tail).trans context

#print axioms public_poll_keeps_context

/-- Thread the constructor's context through every successful native poll. -/
theorem poll_sequence_keeps_context {before after : State} {calls : List (time.Instant × iface.PollResult)}
    (run : PollSequence driver tcp udp before calls after) :
    after.ifaceState.cx = before.ifaceState.cx := by
  induction run with
  | nil => rfl
  | cons step _ ih => exact ih.trans (public_poll_keeps_context step)

#print axioms poll_sequence_keeps_context

end StackGlue.Poll
