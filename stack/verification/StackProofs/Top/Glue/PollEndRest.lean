import StackProofs.Top.Glue.PollEgressSkipped
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollRankUdp

/-! # A layer at rest where the egress loop ends

`EgressLoopAnswered.rests`: when no step of the loop answered Full, `Rest` holds of the stack the loop left. A layer's
proof gives `RestKept`: the step below the transports that had nothing to send leaves the stack so, and what a transport
sends after it keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

/-- A step that had nothing to send only prepared. -/
theorem lower_step_nothing_prepared {R MB : Usize} {D : Type} {driver : device.Device D} {s next : Stack R MB}
    {dev dev' : D} (run : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Nothing, next, dev')) :
    tx.Stack.prepare_lower s = ok (none, next) := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, _⟩, prepared, run⟩ := Library.bind_ok_inv run
  cases plan with
  | none => cases Library.ok_inj run; exact prepared
  | some =>
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨buffer, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases buffer with
    | none => cases Library.ok_inj run
    | some =>
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run

/-- What a layer's proof gives for `EgressLoopAnswered.rests`. -/
structure RestKept (p : PublicProfile) (isIp : Bool) (now : time.Instant) (Rest : Stack p.R p.MB → Prop) : Prop where
  lower : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : Stack p.R p.MB},
    PublicLoopState p isIp ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.driver s.stack now dev = ok (.Nothing, stack, dev') → Rest stack
  tcp : ∀ {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}, Rest a.stack →
    iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp a now dev set = ok (.Sent, b, dev', set') → Rest b.stack
  udp : ∀ {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets}, Rest a.stack →
    iface.egress.InterfaceOf.udp_step isIp p.driver p.tcp p.udp a now dev set = ok (.Sent, b, dev', set') → Rest b.stack

variable {Rest : Stack p.R p.MB → Prop} (kept : RestKept p isIp now Rest)

include kept

section transports

variable {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}

private theorem tcp_step_rests (rests : Rest a.stack) (on : went = .Sent ∨ went = .Nothing)
    (step : iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set')) :
    Rest b.stack := by
  rcases on with rfl | rfl
  · exact kept.tcp rests step
  · rwa [tcp_step_nothing_keeps_stack step]

private theorem udp_step_rests (rests : Rest a.stack) (on : went = .Sent ∨ went = .Nothing)
    (step : iface.egress.InterfaceOf.udp_step isIp p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set')) :
    Rest b.stack := by
  rcases on with rfl | rfl
  · exact kept.udp rests step
  · rwa [(udp_step_nothing_keeps_stack step).1]

private theorem tcp_turn_rests {may x y : Bool} (rests : Rest a.stack) (on : went = .Sent ∨ went = .Nothing)
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.driver p.tcp p.udp a now dev set may x =
      ok (went, b, dev', set', y)) : Rest b.stack := by
  obtain ⟨_, _, _, steps, -⟩ := tcp_turn_to_run run
  clear run
  generalize false = sent at steps
  induction steps with
  | stop _ step => exact tcp_step_rests kept rests on step
  | sentIdle step | sentYieldWake step | sentYield step => exact tcp_step_rests kept rests (.inl rfl) step
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih => exact ih (tcp_step_rests kept rests (.inl rfl) step) on

private theorem udp_turn_rests {due x y : Bool} (rests : Rest a.stack) (on : went = .Sent ∨ went = .Nothing)
    (run : iface.egress.InterfaceOf.udp_turn isIp p.driver p.tcp p.udp a now dev set due x =
      ok (went, b, dev', set', y)) : Rest b.stack := by
  obtain ⟨_, steps, -⟩ := udp_turn_to_run run
  clear run
  generalize false = sent at steps
  induction steps with
  | stop _ step => exact udp_step_rests kept rests on step
  | sentYield step => exact udp_step_rests kept rests (.inl rfl) step
  | sentMore step _ _ ih => exact ih (udp_step_rests kept rests (.inl rfl) step) on

/-- A turn that sent, or had nothing to send. -/
private theorem turn_rests {due may x y : Bool} (rests : Rest a.stack) (on : went = .Sent ∨ went = .Nothing)
    (run : iface.egress.InterfaceOf.turn isIp p.driver p.tcp p.udp a now dev set (due, may) x =
      ok (went, b, dev', set', y)) : Rest b.stack := by
  cases due with
  | false =>
    rw [turn_tcp_skipped_eq ⟨a, dev, set⟩ may x] at run
    cases may with
    | false => cases Library.ok_inj run; exact rests
    | true => exact udp_turn_rests kept rests on run
  | true =>
    cases first : a.stack.turn with
    | First =>
      rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      cases one with
      | Sent | Retry | Full => cases Library.ok_inj rest; exact tcp_turn_rests kept rests on ran
      | Nothing =>
        have half := tcp_turn_rests kept rests (.inr rfl) ran
        cases may with
        | false => cases Library.ok_inj rest; exact half
        | true => exact udp_turn_rests kept half on rest
    | Second =>
      rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      have half (on : one = .Sent ∨ one = .Nothing) : Rest i.stack := by
        cases may with
        | false => cases Library.ok_inj ran; exact rests
        | true => exact udp_turn_rests kept rests on ran
      cases one with
      | Sent | Retry | Full => cases Library.ok_inj rest; exact half on
      | Nothing => exact tcp_turn_rests kept (half (.inr rfl)) on rest

end transports

variable (laws : PublicPollStepLaws p)

include laws

private theorem drained_rests {s : p.Iface} {stack stack' : Stack p.R p.MB} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    (on : continues = true) (here : PublicLoopState p isIp ⟨{ s with stack }, dev, set⟩) : Rest stack' := by
  induction run with
  | idle step => exact kept.lower (s := { s with stack := _ }) here step
  | retry step => exact (lower_step_not_retry _ _ _ _ _ _ step).elim
  | blocked => cases on
  | sent step _ ih => exact ih on (here.lower_step laws (s := { s with stack := _ }) step)

private theorem loop_rests :
    LoopKept p isIp udpEmpty tcpIdle now (fun _ => True) (fun s => Rest s.ifaceState.stack) where
  lower := fun _ _ _ => trivial
  drained := fun {s _ _ _ _} here _ drain => drained_rests kept laws (s := s.ifaceState) drain rfl here
  pull := fun _ _ => trivial
  pullTurn := fun rests _ => rests
  quiet := fun _ _ => trivial
  turn := fun _ rests _ run _ => ⟨trivial, fun sent => turn_rests kept rests (.inl sent) run⟩

/-- **Where a loop ends in which no step answered Full**, `Rest` holds, and the layers below have nothing to do now. -/
theorem EgressLoopAnswered.rests {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) :
    PublicLoopState p isIp out ∧ StackEffect.owesNow out.ifaceState.stack = false ∧ Rest out.ifaceState.stack := by
  obtain ⟨public_, _, _, _, ended⟩ := run.last_round laws none here (Between := fun _ _ => True)
    ⟨fun _ _ => loop_rests kept laws, fun _ _ _ => trivial⟩ fun _ _ => trivial
  obtain ⟨quiet, _, _, _, _, _, carried, _, _, last⟩ := ended.cases
  refine ⟨public_, quiet, ?_⟩
  obtain ⟨_, rfl⟩ | ⟨_, _, turn⟩ := last
  · exact carried
  · exact turn_rests kept carried (.inr rfl) turn

#print axioms EgressLoopAnswered.rests

end StackGlue.Poll
