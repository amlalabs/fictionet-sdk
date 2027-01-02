import StackProofs.Top.Glue.PollNetTraceIpPoll
import StackProofs.Top.Glue.PollNetTraceIpPartsRan
import StackProofs.Top.Glue.PollUdpColdWildcardPublicPrefixSources
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Iface.RoutesDue

/-! # A poll up to its egress loop makes the calls listed for it

The two tests that choose the branch, the generation and then the bootstrap of the sockets the
poll was given, are read off its own native run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

local notation "Input" => PollEgressInput p.link p.ip p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr

theorem routes_keep_medium {timed cfg : p.Iface}
    (run : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg) :
    cfg.stack.link.medium = timed.stack.link.medium := by
  cases owed : timed.changed with
  | false => rw [owed] at run; rw [← Library.ok_inj run]
  | true =>
    rw [owed] at run
    change iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed = ok cfg at run
    rw [StackEffect.routes_due_eq] at run
    obtain ⟨⟨accepted, _⟩, configured, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    cases accepted with
    | false => rw [(stack_configure_native_refused configured).1]
    | true => exact (stack_configure_factor configured).2.1.1

/-- The frames and the pull after them, on the plain branch. -/
private theorem plain_steps {cfg : p.Iface} {eff : fictionet_core.Time} {dev : p.D} {set : p.Sockets} {isIp : Bool} {input : Input}
    (medium : isIp = isIpMediumBool cfg.stack.link.medium)
    (run : (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp cfg set
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames isIp false p.link.mem p.ip.mem p.driver p.tcp p.udp
        state eff dev sockets
      let (udpEmpty, state, sockets) ← iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp state sockets
      ok (⟨⟨state, dev, sockets⟩, eff, isIp, received, udpEmpty⟩ : Input)) = ok input) :
    ∃ steps, ReceiveSteps p cfg eff dev set false input steps ∧
      IpCallsRan (ipCallsOf steps) cfg.stack.ip input.state.ifaceState.stack.ip := by
  obtain ⟨⟨_, ready, pulled0⟩, firstPull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨received, i, d, rx⟩, frames, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨quiet, final, last⟩, pulled, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨_, first_, ran0⟩ := pull_phase_steps firstPull
  have medium0 : isIp = isIpMediumBool ready.stack.link.medium := by
    rw [pull_phase_keeps_medium p.tcp p.udp firstPull]; exact medium
  obtain ⟨_, taken, ran⟩ := receive_frames_steps (start := ⟨ready, dev, pulled0⟩) (after := ⟨i, d, rx⟩) (fun _ => medium0) frames
  obtain ⟨_, pull_, after⟩ := pull_phase_steps pulled
  refine ⟨_, .regular (rx := ⟨i, d, rx⟩) (by rw [medium]; exact (stack_is_ip_medium_spec cfg.stack).1)
    firstPull first_ frames taken pulled pull_, ?_⟩
  simpa only [List.append_assoc] using (ran0.steps ran).steps after

/-- The branch of a socket that acquires its address. -/
private theorem acquiring_branch_steps {cfg : p.Iface} {eff : fictionet_core.Time} {dev : p.D} {first : p.Sockets} {input : Input}
    (run : (do
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp cfg first
      let (active, sockets) ← iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp state sockets
      let stack ← Stack.set_acquiring4 p.link.mem p.ip.mem state.stack active
      let (received, state, dev, sockets) ← iface.ingress.InterfaceOf.receive_frames false true p.link.mem p.ip.mem p.driver p.tcp p.udp
        { state with stack } eff dev sockets
      let stack ← Stack.set_acquiring4 p.link.mem p.ip.mem state.stack false
      let (_, state, sockets) ← iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp { state with stack } sockets
      let isIp ← Stack.is_ip_medium p.link.mem p.ip.mem state.stack
      ok (⟨⟨state, dev, sockets⟩, eff, isIp, received, false⟩ : Input)) = ok input) :
    ∃ steps, ReceiveSteps p cfg eff dev first true input steps ∧
      IpCallsRan (ipCallsOf steps) cfg.stack.ip input.state.ifaceState.stack.ip := by
  obtain ⟨⟨_, ready, pulled⟩, firstPull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨active, waiting⟩, again, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨opened, enter, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨received, i, d, rx⟩, frames, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨closed, leave, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, final, last⟩, lastPull, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, medium, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨_, first_, ran₁⟩ := pull_phase_steps firstPull
  obtain ⟨_, taken, ran₃⟩ := receive_frames_steps (start := ⟨{ ready with stack := opened }, dev, waiting⟩)
    (after := ⟨i, d, rx⟩) (acquiring := true) (by exact nofun) frames
  obtain ⟨_, last_, ran₅⟩ := pull_phase_steps lastPull
  refine ⟨_, .acquiring (rx := ⟨i, d, rx⟩) firstPull first_ again enter frames taken leave lastPull last_ medium, ?_⟩
  have whole := (ran₁.steps (acquiring_steps enter)).steps (ran₃.steps ((acquiring_steps leave).steps ran₅))
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using whole

/-- **`poll` up to its egress loop**, on the branch its own tests choose. -/
theorem poll_before_egress_steps {start : p.State} {timestamp : fictionet_core.Time} {input : Input}
    (run : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input) :
    ∃ eff timed cfg acquiring first steps,
      iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed) ∧
      (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg ∧
      EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first ∧ ReceiveSteps p cfg eff start.dev first acquiring input steps ∧
      IpCallsRan (ipCallsOf steps) cfg.stack.ip input.state.ifaceState.stack.ip := by
  unfold pollBeforeEgress at run
  obtain ⟨isIp, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨eff, timed, clocked⟩, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨advance, rfl⟩ := advance_clocks_inv clock
  simp only [uncurry_apply_pair] at run
  obtain ⟨cfg, routes, run⟩ := Library.bind_ok_inv run
  have medium : isIp = isIpMediumBool cfg.stack.link.medium := by
    rw [routes_keep_medium routes, iface_advance_time_stack advance]
    exact Library.ok_inj (read.symm.trans (stack_is_ip_medium_spec start.ifaceState.stack).1)
  rw [StackEffect.config_gen_eq, Std.bind_ok] at run
  by_cases same : (clockedSockets start.sockets timed.stack.last_now timed.clockMicros).config_gen =
      cfg.stack.config_gen
  · rw [same] at run
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, made, ran⟩ := plain_steps medium run
    exact ⟨eff, timed, cfg, false, _, _, advance, routes, .matched same, made, ran⟩
  rw [bne_iff_ne.mpr same] at run
  simp only [↓reduceIte] at run
  obtain ⟨boot, has, run⟩ := Library.bind_ok_inv run
  cases boot with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨synced, sync, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, made, ran⟩ := plain_steps medium run
    exact ⟨eff, timed, cfg, false, _, _, advance, routes, .regular same has sync, made, ran⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨_, first⟩, prepare, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, made, ran⟩ := acquiring_branch_steps run
    exact ⟨eff, timed, cfg, true, _, _, advance, routes, .acquiring same has prepare, made, ran⟩

#print axioms poll_before_egress_steps

end StackGlue.Poll
