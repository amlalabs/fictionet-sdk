import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceWriteProducerRun
import StackProofs.Top.Glue.PollNetTraceIpPoll
import StackProofs.Top.Glue.PollConfiguredNativeHooks
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive
import StackProofs.Effect.Stack.ConfigGen

/-! # The walk of a poll before its egress loop

A pull, a configure and an acquisition leave the device alone, and no call of IP that they or an
arrival make writes a frame. The receive loop takes and releases each frame, up to the first time
the device has none. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

open private receiveAndPull acquisitionBeforeEgress from StackProofs.Top.Glue.PollPublicRun
open private receive_run release_run from StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderReceive

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-! ## Calls of IP that write nothing -/

section Quiet

variable {im : IpMemory} {U : Type} {up : Upper U}

private theorem drain_quiet {now : U64} {link : lm.State} {ip : StackEffect.StackIp im} {u : U}
    {calls : List (IpCallAt im)} (made : DrainCalls up now link ip u calls) : ipCallsWriting calls = [] := by
  induction made with
  | stop => rfl
  | taken _ _ _ ih => exact ih
  | notice _ _ _ _ _ _ ih => exact ih

theorem PullCalls.quiet {s : stackOn! lm im} {u : U} {calls : List (IpCallAt im)} (made : PullCalls up s u calls) :
    ipCallsWriting calls = [] := by
  unfold PullCalls at made
  split at made
  · exact drain_quiet made
  · rw [made]; rfl

private theorem error_quiet {ip : StackEffect.StackIp im} {u : U} {now : U64} {calls : List (IpCallAt im)}
    (made : errorTakenCalls up ip u now = ok calls) : ipCallsWriting calls = [] := by
  unfold errorTakenCalls at made
  obtain ⟨⟨lesson, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases lesson with
  | none => cases Library.ok_inj made; rfl
  | some _ => obtain ⟨_, _, made⟩ := Library.bind_ok_inv made; cases Library.ok_inj made; rfl

private theorem held_quiet {ip : StackEffect.StackIp im} {u : U} {now : U64} {calls : List (IpCallAt im)}
    (made : heldCalls up ip u now = ok calls) : ipCallsWriting calls = [] := by
  unfold heldCalls at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
  obtain ⟨_, lesson, made⟩ := Library.bind_ok_inv made
  cases Library.ok_inj made
  exact (error_quiet lesson : ipCallsWriting _ = [])

private theorem packet_quiet {ip : StackEffect.StackIp im} {u : U} {now : U64} {packet : _}
    {calls : List (IpCallAt im)} (made : packetCalls up ip u now packet = ok calls) : ipCallsWriting calls = [] := by
  unfold packetCalls at made
  obtain ⟨_, _, made⟩ := StackEffect.RouteTold.of_run made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Done => cases Library.ok_inj made; rfl
  | Refused _ => cases Library.ok_inj made; rfl
  | Held =>
    obtain ⟨_, held, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    have none_ := held_quiet held
    exact none_
  | Up _ =>
    obtain ⟨error, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨⟨why, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    obtain ⟨rest, lesson, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made
    have none_ : ipCallsWriting rest = [] := by
      cases error with
      | true => exact error_quiet (by simpa using lesson)
      | false => cases Library.ok_inj lesson; rfl
    change ipCallsWriting (_ ++ _) = []
    rw [ipCallsWriting_append, none_, List.append_nil]
    cases why <;> rfl

theorem frameCalls_quiet {s : stackOn! lm im} {u : U} {frame : Slice U8} {calls : List (IpCallAt im)}
    (made : frameCalls up s u frame = ok calls) : ipCallsWriting calls = [] := by
  unfold frameCalls at made
  obtain ⟨⟨answer, _⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases answer with
  | Up _ => exact packet_quiet made
  | Done => obtain ⟨_, _, made⟩ := Library.bind_ok_inv made; cases Library.ok_inj made; rfl
  | Held => cases Library.ok_inj made; rfl
  | Refused _ => cases Library.ok_inj made; rfl

end Quiet

variable {p : PublicProfile} {now : fictionet_core.Time}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)
local notation "Entries" => List (PublicDeviceEntry p.D)

/-! ## Steps that leave the device alone -/

/-- Each step walks by leaving the device as it is. -/
def StillSteps (steps : Steps) : Prop := ∀ dev : p.D, ∀ now, StepsProduced p now steps dev [] [] dev

theorem StillSteps.one {kind : IpStepKind p.TransportTurn} {calls : List (IpCallAt p.ip)}
    (kind_ : kind = .own ∨ kind = .routes ∨ (∃ on, kind = .acquiring on) ∨ kind = .pull ∨ (∃ turn, kind = .settle turn) ∨
        (∃ turn, kind = .lookups turn) ∨ kind = .clocks)
    (none_ : ipCallsWriting calls = []) : StillSteps (p := p) [⟨kind, calls⟩] := fun dev _ =>
  .one (.still dev kind_ none_)

theorem RoutesSteps.no_device {timed cfg : p.Iface} {steps : Steps} (made : RoutesSteps p timed cfg steps) :
    StillSteps steps := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, _, rfl⟩ := made; exact .one (.inr (.inl rfl)) rfl
  · rw [made]; exact fun dev _ => .done dev

theorem PullSteps.no_device {s : stackOn! p.link p.ip} {set : p.Sockets} {steps : Steps} (made : PullSteps p s set steps) :
    StillSteps steps := by
  obtain ⟨_, made, rfl⟩ := made
  exact .one (.inr (.inr (.inr (.inl rfl)))) made.quiet

theorem acquiringStep_still (on : Bool) (before after : stackOn! p.link p.ip) :
    StillSteps [acquiringStep p on before after] := .one (.inr (.inr (.inl ⟨_, rfl⟩))) rfl

/-- Steps before a walk that leave the device alone. -/
theorem ProducedRun.after {front steps : Steps} {dev next : p.D} {again : Entries → Entries → Prop}
    (run : ProducedRun p now steps dev next again) (before : StillSteps front) :
    ProducedRun p now (front ++ steps) dev next again :=
  let ⟨entries, device, walk, all⟩ := run
  ⟨entries, device, (before dev now).append walk, all⟩

/-- Steps before and after a walk that leave the device alone. -/
theorem ProducedRun.within {front steps back : Steps} {dev next : p.D} {again : Entries → Entries → Prop}
    (run : ProducedRun p now steps dev next again) (before : StillSteps front) (after : StillSteps back) :
    ProducedRun p now (front ++ steps ++ back) dev next again := by
  obtain ⟨entries, device, walk, all⟩ := run.after before
  refine ⟨entries, device, ?_, all⟩
  simpa only [List.append_nil] using walk.append (after next now)

theorem StillSteps.nil : StillSteps (p := p) [] := fun dev _ => .done dev

/-! ## The receive loop -/

/-- A frame taken and released. -/
theorem frame_walked {dev lent next : p.D} {frame : Slice U8} {turn : p.TransportTurn} {calls : List (IpCallAt p.ip)}
    (receive : p.driver.receive dev now = ok (some frame, lent)) (release : p.driver.release lent = ok next)
    (none_ : ipCallsWriting calls = []) : ProducedRun p now [⟨.frame frame turn, calls⟩] dev next fun a b => ∃ mid,
      (recordingDevice p.driver).receive (dev, a) now = ok (some frame, lent, mid) ∧
      (recordingDevice p.driver).release (lent, mid) = ok (next, b) :=
  ⟨_, _, .one (.frame (limit := core.num.Usize.MAX) receive release none_),
    fun l => ⟨_, receive_run receive l, by rw [release_run release, List.append_assoc]; rfl⟩⟩

theorem receive_frames_walked {isIp acquiring received : Bool} {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}
    {steps : Steps}
    (returned : iface.ingress.InterfaceOf.receive_frames isIp acquiring p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set =
      ok (received, s', dev', set')) (made : FrameSteps p isIp acquiring now ⟨s, dev, set⟩ steps) :
    ProducedRun p now steps dev dev' fun a b =>
      iface.ingress.InterfaceOf.receive_frames isIp acquiring p.link.mem p.ip.mem (recordingDevice p.driver) p.tcp p.udp s now (dev, a)
        set = ok (received, s', (dev', b), set') := by
  have loop {s : p.Iface} {dev : p.D} {set : p.Sockets} {before : Bool} {result : Bool × p.Iface × p.D × p.Sockets}
      (run : ReceiveLoopRun isIp acquiring p.driver p.tcp p.udp now s dev set before result) {steps : Steps}
      (made : FrameSteps p isIp acquiring now ⟨s, dev, set⟩ steps) :
      ProducedRun p now steps dev result.2.2.1 fun a b =>
        ReceiveLoopRun isIp acquiring (recordingDevice p.driver) p.tcp p.udp now s (dev, a) set before
          (result.1, result.2.1, (result.2.2.1, b), result.2.2.2) := by
    induction run generalizing steps with
    | stop none_ =>
      cases made with
      | stop => exact ⟨_, _, .nothing none_ (.done _), fun l => .stop (receive_run none_ l)⟩
      | frame taken => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
    | step some_ delivered release _ ih =>
      cases made with
      | stop none_ => cases (Library.ok_pair_inj (none_.symm.trans some_)).1
      | frame taken calls delivered' release' then_ =>
        obtain ⟨same, rfl⟩ := Library.ok_pair_inj (some_.symm.trans taken)
        cases same
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (delivered.symm.trans delivered')
        obtain rfl := Library.ok_inj (release.symm.trans release')
        exact (frame_walked some_ release (frameCalls_quiet calls)).then (ih then_)
          fun _ _ _ ⟨_, taken, released⟩ rest => .step taken delivered released rest
  exact (loop ((receive_frames_loop_iff isIp acquiring p.driver p.tcp p.udp now s dev set false _).1 returned) made).imp
    fun a _ again => (receive_frames_loop_iff isIp acquiring (recordingDevice p.driver) p.tcp p.udp now s (dev, a) set
      false _).2 again

private theorem regular_walked {cfg : p.Iface} {eff : fictionet_core.Time} {dev : p.D} {first : p.Sockets} {input : _}
    {steps : Steps} (made : ReceiveSteps p cfg eff dev first false input steps) : input.now = eff ∧
    ProducedRun p eff steps dev input.state.dev fun a b =>
      receiveAndPull (recordingDevice p.driver) p.tcp p.udp input.isIp ⟨cfg, (dev, a), first⟩ eff =
        ok (input.recorded b) := by
  cases made with
  | regular _ firstPull first_ ran taken pulled pull =>
    have walked := (receive_frames_walked ran taken).within first_.no_device pull.no_device
    refine ⟨rfl, ?_⟩
    simp only [List.append_assoc] at walked ⊢
    refine walked.imp fun _ _ again => ?_
    unfold receiveAndPull
    simp only [firstPull, again, pulled, Std.bind_ok, uncurry_apply_pair]

private theorem acquiring_walked {cfg : p.Iface} {eff : fictionet_core.Time} {dev : p.D} {set first : p.Sockets}
    {active : Bool} {input : _} {steps : Steps}
    (prepare : iface.InterfaceOf.prepare_sockets_bootstrap p.link.mem p.ip.mem p.tcp p.udp cfg set =
      ok (active, first)) (made : ReceiveSteps p cfg eff dev first true input steps) : input.now = eff ∧
    ProducedRun p eff steps dev input.state.dev fun a b =>
      acquisitionBeforeEgress (recordingDevice p.driver) p.tcp p.udp ⟨cfg, (dev, a), set⟩ eff =
        ok (input.recorded b) := by
  cases made with
  | @acquiring active' _ _ _ _ _ _ _ ready _ open_ closed rx _ _ _ firstPull first_ again_ enter ran taken leave
      lastPull last_ medium =>
    have front {a b : Steps} (x : StillSteps a) (y : StillSteps b) : StillSteps (a ++ b) := fun dev now =>
      (x dev now).append (y dev now)
    have walked := (receive_frames_walked ran taken).within (front first_.no_device
      (acquiringStep_still active' ready.stack open_))
      (front (acquiringStep_still false rx.ifaceState.stack closed) last_.no_device)
    refine ⟨rfl, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at walked ⊢
    refine walked.imp fun _ _ again => ?_
    unfold acquisitionBeforeEgress
    simp only [prepare, firstPull, again_, enter, again, leave, lastPull, medium, Std.bind_ok, uncurry_apply_pair]

/-- All of a poll before egress. -/
theorem poll_before_egress_walked {start : p.State} {timestamp : fictionet_core.Time} {input : _} {eff : fictionet_core.Time}
    {timed cfg : p.Iface} {acquiring : Bool} {first : p.Sockets} {routes receive : Steps}
    (returned : pollBeforeEgress p.driver p.tcp p.udp start timestamp = ok input)
    (advance : iface.InterfaceOf.advance_time p.link.mem p.ip.mem start.ifaceState timestamp = ok (eff, timed))
    (owed : (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg)
    (entry : EntrySockets p cfg (clockedSockets start.sockets timed.stack.last_now timed.clockMicros) acquiring first)
    (routes_ : RoutesSteps p timed cfg routes)
    (receive_ : ReceiveSteps p cfg eff start.dev first acquiring input receive) : input.now = eff ∧
    ProducedRun p eff (routes ++ receive) start.dev input.state.dev fun a b =>
      pollBeforeEgress (recordingDevice p.driver) p.tcp p.udp (start.recorded a) timestamp = ok (input.recorded b) := by
  have isIp : Stack.is_ip_medium p.link.mem p.ip.mem start.ifaceState.stack = ok input.isIp := by
    rw [(pollBeforeEgress_medium_and_isIp returned).2.1]; exact (stack_is_ip_medium_spec _).1
  have read : Stack.impl.config_gen p.link.mem p.ip.mem cfg.stack = ok cfg.stack.config_gen := StackEffect.config_gen_eq _
  have whole {steps : Steps} {again : Entries → Entries → Prop} (run : ProducedRun p eff steps start.dev input.state.dev
      again) : ProducedRun p eff (routes ++ steps) start.dev input.state.dev again := by
    simpa only [List.append_nil] using run.within routes_.no_device StillSteps.nil
  unfold pollBeforeEgress
  simp only [isIp, advance_clocks_ok start.sockets advance, owed, read, Std.bind_ok, uncurry_apply_pair]
  cases entry with
  | matched generation =>
    obtain ⟨same, walked⟩ := regular_walked receive_
    refine ⟨same, whole (walked.imp fun _ _ again => ?_)⟩
    rw [clockedSockets_config_gen] at generation
    simp only [generation, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact again
  | regular generation bootstrap sync =>
    obtain ⟨same, walked⟩ := regular_walked receive_
    refine ⟨same, whole (walked.imp fun _ _ again => ?_)⟩
    rw [clockedSockets_config_gen] at generation
    have differs : (start.sockets.config_gen != cfg.stack.config_gen) = true := by simpa using generation
    simp only [differs, bootstrap, sync, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact again
  | acquiring generation bootstrap prepare =>
    obtain ⟨same, walked⟩ := acquiring_walked prepare receive_
    refine ⟨same, whole (walked.imp fun _ _ again => ?_)⟩
    rw [clockedSockets_config_gen] at generation
    have differs : (start.sockets.config_gen != cfg.stack.config_gen) = true := by simpa using generation
    simp only [differs, bootstrap, Std.bind_ok, ↓reduceIte]
    exact again

#print axioms receive_frames_walked
#print axioms poll_before_egress_walked

end StackGlue.Poll
