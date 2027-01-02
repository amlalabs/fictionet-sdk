import StackProofs.Top.Glue.PollNetTraceIpReceiveRan
import StackProofs.Top.Glue.PollNetTraceIpParts
import StackProofs.Top.Glue.Maintenance
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Effect.Iface.RoutesDue

/-! # The steps before the egress loop make the calls listed for them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem ipCallsOf_append {im : IpMemory} {T : Type} (a b : List (IpStepMade im T)) :
    ipCallsOf (a ++ b) = ipCallsOf a ++ ipCallsOf b :=
  List.flatMap_append

theorem IpCallsRan.steps {im : IpMemory} {T : Type} {a b : List (IpStepMade im T)}
    {ip middle after : StackEffect.StackIp im}
    (first : IpCallsRan (ipCallsOf a) ip middle) (then_ : IpCallsRan (ipCallsOf b) middle after) :
    IpCallsRan (ipCallsOf (a ++ b)) ip after := by rw [ipCallsOf_append]; exact first.trans then_

theorem IpCallsRan.step {im : IpMemory} {T : Type} {kind : IpStepKind T} {calls : List (IpCallAt im)}
    {ip after : StackEffect.StackIp im} (ran : IpCallsRan calls ip after) : IpCallsRan (ipCallsOf [⟨kind, calls⟩]) ip after := by
  simpa only [ipCallsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil] using ran

/-- The copy of IP's addresses is no call of IP. -/
theorem sync6_ip {im : IpMemory} {s s' : stackOn! lm im} {changed : Bool} (run : Stack.sync6 lm.mem im.mem s = ok (changed, s')) :
    s'.ip = s.ip := by
  rw [StackGlue.sync6_readback_eq] at run
  obtain ⟨conf, _, run⟩ := Library.bind_ok_inv run
  split at run
  · rw [← (Library.ok_pair_inj run).2]
  · obtain ⟨cached, copied, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact (copied_preserves_layers copied).2.1

theorem pull_phase_steps {s next : p.Iface} {set set' : p.Sockets} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp s set = ok (quiet, next, set')) :
    ∃ steps, PullSteps p s.stack set steps ∧ IpCallsRan (ipCallsOf steps) s.stack.ip next.stack.ip := by
  unfold iface.InterfaceOf.pull_phase at run
  obtain ⟨⟨changed, stack, pulled⟩, maintained, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have same : next.stack = stack := by
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        simp only [ok.injEq, Prod.mk.injEq] at run
        rw [← run.2.1]
      · simp only [ok.injEq, Prod.mk.injEq] at run
        rw [← run.2.1]
    · simp only [ok.injEq, Prod.mk.injEq] at run
      rw [← run.2.1]
  unfold Stack.poll_maintenance_now at maintained
  obtain ⟨⟨_, drained, _⟩, pull, maintained⟩ := Library.bind_ok_inv maintained
  simp only [uncurry_apply_pair] at maintained
  obtain ⟨⟨_, _⟩, copied, maintained⟩ := Library.bind_ok_inv maintained
  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at maintained
  obtain ⟨_, rfl, _⟩ := maintained
  obtain ⟨calls, made, ran⟩ := stack_pull_calls pull
  rw [same, sync6_ip copied]
  exact ⟨_, ⟨calls, made, rfl⟩, ran.step⟩

theorem routes_steps {timed cfg : p.Iface}
    (run : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    ∃ steps, RoutesSteps p timed cfg steps ∧ IpCallsRan (ipCallsOf steps) timed.stack.ip cfg.stack.ip := by
  unfold RoutesSteps
  by_cases owed : timed.changed = true
  · simp only [ite_eq_left owed] at run ⊢
    rw [StackEffect.routes_due_eq] at run
    obtain ⟨⟨accepted, stack⟩, configured, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    exact ⟨_, ⟨accepted, configured, rfl⟩, (IpCallsRan.one (.configure configured)).step⟩
  · simp only [ite_eq_right owed] at run ⊢
    obtain rfl := Library.ok_inj run
    exact ⟨[], rfl, .none _⟩

theorem acquiring_steps {on : Bool} {s s' : stackOn! p.link p.ip} (run : Stack.set_acquiring4 p.link.mem p.ip.mem s on = ok s') :
    IpCallsRan (ipCallsOf [acquiringStep p on s s']) s.ip s'.ip := by
  refine IpCallsRan.step (IpCallsRan.one ?_)
  unfold Stack.set_acquiring4 at run
  cases medium : s.link.medium <;> rw [medium] at run <;>
    (obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
     obtain rfl := Library.ok_inj run
     exact .acquiring told)

/-- The receive loop, on the branch of its medium. -/
theorem receive_frames_steps {isIp acquiring received : Bool} {now : fictionet_core.Time} {start after : p.State}
    (medium : acquiring = false → isIp = isIpMediumBool start.ifaceState.stack.link.medium)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now
      start.dev start.sockets = ok (received, after.toTuple)) :
    ∃ steps, FrameSteps p isIp acquiring now start steps ∧
      IpCallsRan (ipCallsOf steps) start.ifaceState.stack.ip after.ifaceState.stack.ip := by
  have loop := (receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now start.ifaceState start.dev
    start.sockets false (received, after.toTuple)).1 run
  suffices whole : ∀ {s : p.Iface} {dev : p.D} {set : p.Sockets} {marked : Bool}
      {out : Bool × p.Iface × p.D × p.Sockets},
      ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s dev set marked out →
      (acquiring = false → isIp = isIpMediumBool s.stack.link.medium) →
      ∃ steps, FrameSteps p isIp acquiring now ⟨s, dev, set⟩ steps ∧
        IpCallsRan (ipCallsOf steps) s.stack.ip out.2.1.stack.ip from whole loop medium
  intro s dev set marked out loop medium
  induction loop with
  | stop none_ => exact ⟨[], .stop none_, .none _⟩
  | @step s stack _ _ _ set _ _ frame _ taken delivered released _ ih =>
    have branch : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
        (isIp = false → s.stack.link.medium = .Ethernet) := fun plain => by
      obtain ⟨bare, ether, _⟩ := medium_of_isIpMediumBool (medium plain)
      exact ⟨bare, ether⟩
    obtain ⟨calls, made, ran⟩ := deliver_branch_calls branch delivered
    have kept : stack.link.medium = s.stack.link.medium :=
      (deliver_frame_keeps_fields (socketUpper p.tcp p.udp)
        ((deliver_branch_eq isIp acquiring p.tcp p.udp s.stack set frame branch).symm.trans delivered)).2.2.2
    obtain ⟨rest, then_, after_⟩ := ih fun plain => by
      change isIp = isIpMediumBool stack.link.medium
      rw [kept]; exact medium plain
    exact ⟨_, .frame taken made delivered released then_, (ran.step (kind := .frame _ _)).steps after_⟩

#print axioms pull_phase_steps
#print axioms routes_steps
#print axioms acquiring_steps
#print axioms receive_frames_steps

end StackGlue.Poll
