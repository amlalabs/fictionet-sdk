import StackProofs.Top.Glue.PollNetTraceIpBeforeRan
import StackProofs.Top.Glue.PollNetTraceIpRoundsRan
import StackProofs.Top.Glue.PollNetTraceIpSteps
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Top.Glue.PollPublicPollEquations

/-! # Every public call that returned has its list of steps

`PublicCall.IpSteps.one` says there is at most one. Here it exists, and its calls, one after the
other, take IP from where the call found it to where the call left it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The clock of the interface is no part of IP. -/
private theorem advance_ip {s timed : p.Iface} {timestamp eff : time.Instant}
    (run : iface.InterfaceOf.advance_time s timestamp = ok (eff, timed)) : timed.stack.ip = s.stack.ip := by
  rw [iface_advance_time_stack run]

theorem poll_steps {start out : p.State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.InterfaceOf.poll p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ steps, PollSteps p start timestamp steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨input, mid, _, _, before, loop, _, _, last, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp start out timestamp answer).mp run
  obtain ⟨eff, timed, cfg, _, first, _, advance, owed, entry, receive, ran₂⟩ := poll_before_egress_steps before
  obtain ⟨_, routes, ran₁⟩ := routes_steps owed
  obtain ⟨_, egress, ran₃⟩ := egress_steps loop
  refine ⟨_, ⟨eff, timed, cfg, _, first, input, _, _, _, advance, owed, entry, before, routes, receive, egress, rfl⟩, ?_⟩
  rw [← advance_ip advance, ← last]
  exact (ran₁.steps ran₂).steps ran₃

/-- The test, the sync and the read of the bootstrap are the native `prepare_sockets_bootstrap`. -/
theorem prepared_of_parts {cfg : p.Iface} {before synced first : p.Sockets} {needs active : Bool}
    (test : facade.needs_config_sync before.config_gen cfg.stack.config_gen = ok needs)
    (sync : (if needs then iface.InterfaceOf.sync_sockets_slow p.tcp p.udp cfg before else ok before) = ok synced)
    (refresh : sockets.upper.SocketSet.refresh_ipv4_bootstrap p.tcp p.udp synced = ok (active, first)) :
    iface.InterfaceOf.prepare_sockets_bootstrap p.tcp p.udp cfg before = ok (active, first) := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap
  rw [StackEffect.config_gen_eq, Std.bind_ok, test, Std.bind_ok]
  exact ((congrArg (Std.bind · _) sync).trans (bind_ok _ _)).trans refresh

theorem poll_egress_steps {start out : p.State} {timestamp : time.Instant} {answer : iface.PollResult}
    (run : iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ steps, PollEgressSteps p start timestamp steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, native⟩ :=
    (standalone_egress_run_iff p.driver p.tcp p.udp).mp run
  obtain ⟨_, routes, ran₁⟩ := routes_steps native.routes
  obtain ⟨_, egress, ran₃⟩ := egress_steps native.loop
  obtain ⟨_, first, _, sockets_, pull, ran₂⟩ : ∃ acquiring first steps,
      EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now) acquiring first ∧
      PullSteps p cfg.stack first steps ∧ IpCallsRan (ipCallsOf steps) cfg.stack.ip entry.ifaceState.stack.ip := by
    cases native.entered with
    | matched same pull =>
      obtain ⟨_, made, ran⟩ := pull_phase_steps pull
      exact ⟨_, _, _, .matched same, made, ran⟩
    | regular other boot sync pull =>
      obtain ⟨_, made, ran⟩ := pull_phase_steps pull
      exact ⟨_, _, _, .regular other boot sync, made, ran⟩
    | acquiring other boot test sync refresh pull _ =>
      obtain ⟨_, made, ran⟩ := pull_phase_steps pull
      have prepare := prepared_of_parts test sync refresh
      exact ⟨_, _, _, .acquiring other boot prepare, made, ran⟩
  refine ⟨_, ⟨eff, timed, cfg, synced, isIp, entry, mid, changed, swept, answer, out, _, first, _, _, _, native, sockets_,
    routes, pull, egress, rfl⟩, ?_⟩
  rw [← advance_ip native.advance, show out.ifaceState = mid.ifaceState from congrArg (·.ifaceState) native.final]
  exact (ran₁.steps ran₂).steps ran₃

/-- The one frame and the pull after it. -/
private theorem single_frame_steps {acquiring active : Bool} {eff : time.Instant} {ready out : p.State}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult}
    (run : IngressSingleReceive p.driver p.tcp p.udp acquiring active eff ready frame answer out) :
    ∃ steps, SingleFrameSteps p acquiring active eff ready steps ∧
      IpCallsRan (ipCallsOf steps) ready.ifaceState.stack.ip out.ifaceState.stack.ip := by
  cases run with
  | empty none_ => exact ⟨[], .empty none_, .none _⟩
  | @frame octets _ _ _ _ _ _ _ _ _ _ _ _ _ taken _ enter deliver leave _ pull _ _ =>
    obtain ⟨calls, made, ran₂⟩ := deliver_frame_calls deliver
    obtain ⟨_, pulled, ran₄⟩ := pull_phase_steps pull
    refine ⟨_, .frame taken enter made deliver leave pulled, ?_⟩
    cases acquiring with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at enter leave ⊢
      obtain rfl := Library.ok_inj enter
      obtain rfl := Library.ok_inj leave
      exact (ran₂.step (kind := .frame octets)).steps ran₄
    | true =>
      simp only [↓reduceIte] at enter leave ⊢
      have whole := (acquiring_steps enter).steps ((ran₂.step (kind := .frame octets)).steps
        ((acquiring_steps leave).steps ran₄))
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using whole

theorem poll_ingress_single_steps {start out : p.State} {timestamp : time.Instant} {answer : iface.PollIngressSingleResult}
    (run : iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp start.ifaceState timestamp start.dev
      start.sockets = ok (answer, out.toTuple)) :
    ∃ steps, PollIngressSingleSteps p start timestamp steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip out.ifaceState.stack.ip := by
  obtain ⟨eff, timed, cfg, acquiring, active, ready, frame, native⟩ := ingress_single_run_iff.mp run
  obtain ⟨_, routes, ran₁⟩ := routes_steps native.routes
  obtain ⟨_, single, ran₃⟩ := single_frame_steps native.receive
  obtain ⟨first, _, sockets_, pull, ran₂⟩ : ∃ first steps,
      EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now) acquiring first ∧
      PullSteps p cfg.stack first steps ∧ IpCallsRan (ipCallsOf steps) cfg.stack.ip ready.ifaceState.stack.ip := by
    cases native.entry with
    | matched same pull =>
      obtain ⟨_, made, ran⟩ := pull_phase_steps pull
      exact ⟨_, _, .matched same, made, ran⟩
    | regular other boot sync pull =>
      obtain ⟨_, made, ran⟩ := pull_phase_steps pull
      exact ⟨_, _, .regular other boot sync, made, ran⟩
    | acquiring other boot prepare pull _ =>
      obtain ⟨_, made, ran⟩ := pull_phase_steps pull
      exact ⟨_, _, .acquiring other boot prepare, made, ran⟩
  refine ⟨_, ⟨eff, timed, cfg, acquiring, active, ready, frame, answer, out, first, _, _, _, native, sockets_, routes, pull,
    single, rfl⟩, ?_⟩
  rw [← advance_ip native.advance]
  exact (ran₁.steps ran₂).steps ran₃

theorem poll_maintenance_steps {start out : p.Iface} {timestamp : time.Instant} {ss ss' : p.Sockets}
    (run : iface.InterfaceOf.poll_maintenance p.tcp p.udp start timestamp ss = ok (out, ss')) :
    ∃ steps, PollMaintenanceSteps p start timestamp steps ∧ IpCallsRan (ipCallsOf steps) start.stack.ip out.stack.ip := by
  rw [poll_maintenance_eq] at run
  obtain ⟨⟨eff, timed⟩, advance, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨cfg, owed, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, stack, _⟩, maintained, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold Stack.poll_maintenance_now at maintained
  obtain ⟨⟨_, drained, _⟩, pull, maintained⟩ := Library.bind_ok_inv maintained
  simp only [uncurry_apply_pair] at maintained
  obtain ⟨⟨_, _⟩, copied, maintained⟩ := Library.bind_ok_inv maintained
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at maintained
  obtain ⟨_, rfl, _⟩ := maintained
  obtain ⟨_, routes, ran₁⟩ := routes_steps owed
  obtain ⟨calls, made, ran₂⟩ := stack_pull_calls pull
  refine ⟨_, ⟨eff, timed, cfg, _, calls, advance, owed, routes, made, rfl⟩, ?_⟩
  rw [← advance_ip advance]
  exact ran₁.steps ((sync6_ip copied).symm ▸ ran₂.step (kind := .pull))

#print axioms poll_steps
#print axioms poll_egress_steps
#print axioms poll_ingress_single_steps
#print axioms poll_maintenance_steps

end StackGlue.Poll
