import StackProofs.Top.Glue.PollEgressSkipped
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollRankUdp

/-! # A layer at rest where the egress loop ends

`EgressLoopAnswered.rests`: when no step of the loop answered Full, `Rest` holds of the stack the loop left. A layer's
proof gives `RestKept`: the step below the transports that had nothing to send leaves the stack so, and a transport that
sends after it, or that the device refuses, keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}

/-- What a layer's proof gives for `EgressLoopAnswered.rests`. -/
structure RestKept (p : PublicProfile) (isIp : Bool) (now : time.Instant) (Rest : stackOn! p.link p.ip → Prop) : Prop where
  lower : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip},
    PublicLowerState p isIp ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Nothing, stack, dev') → Rest stack
  tcp : ∀ {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}, Rest a.stack →
    went = .Sent ∨ went = .Full →
    iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set') → Rest b.stack
  udp : ∀ {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}, Rest a.stack →
    went = .Sent ∨ went = .Full →
    iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set') → Rest b.stack
  /-- The turn of the lookups may change. -/
  lookups : ∀ {s : stackOn! p.link p.ip} {lookups : Lookups}, Rest s → Rest { s with lookups }

variable {Rest : stackOn! p.link p.ip → Prop} (kept : RestKept p isIp now Rest)

include kept

section transports

variable {a b : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went}

theorem tcp_step_rests (rests : Rest a.stack)
    (step : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set'))
    (on : went ≠ .Retry) :
    Rest b.stack := by
  cases went with
  | Sent => exact kept.tcp rests (.inl rfl) step
  | Full => exact kept.tcp rests (.inr rfl) step
  | Nothing => rwa [tcp_step_nothing_keeps_stack step]
  | Retry => exact (on rfl).elim

theorem udp_step_rests (rests : Rest a.stack)
    (step : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set = ok (went, b, dev', set'))
    (on : went ≠ .Retry) :
    Rest b.stack := by
  cases went with
  | Sent => exact kept.udp rests (.inl rfl) step
  | Full => exact kept.udp rests (.inr rfl) step
  | Nothing => rwa [(udp_step_nothing_keeps_stack step).1]
  | Retry => exact (on rfl).elim

private theorem tcp_turn_rests {may x y : Bool} (rests : Rest a.stack)
    (run : iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set may x =
      ok (went, b, dev', set', y)) (on : went ≠ .Retry) : Rest b.stack := by
  obtain ⟨_, _, _, steps, -⟩ := tcp_turn_to_run run
  clear run
  generalize false = sent at steps
  induction steps with
  | stop _ step => exact tcp_step_rests kept rests step on
  | sentIdle step | sentYieldWake step | sentYield step => exact tcp_step_rests kept rests step nofun
  | sentMoreWake step _ _ _ _ _ ih | sentMore step _ _ _ ih => exact ih (tcp_step_rests kept rests step nofun) on

private theorem udp_turn_rests {due x y : Bool} (rests : Rest a.stack)
    (run : iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set due x =
      ok (went, b, dev', set', y)) (on : went ≠ .Retry) : Rest b.stack := by
  obtain ⟨_, steps, -⟩ := udp_turn_to_run run
  clear run
  generalize false = sent at steps
  induction steps with
  | stop _ step => exact udp_step_rests kept rests step on
  | sentYield step => exact udp_step_rests kept rests step nofun
  | sentMore step _ _ ih => exact ih (udp_step_rests kept rests step nofun) on

/-- A turn that sent, had nothing to send, or met a full device. -/
theorem turn_rests {due may x y : Bool} (rests : Rest a.stack)
    (run : iface.egress.InterfaceOf.turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp a now dev set (due, may) x =
      ok (went, b, dev', set', y)) (on : went ≠ .Retry) : Rest b.stack := by
  cases due with
  | false =>
    rw [turn_tcp_skipped_eq ⟨a, dev, set⟩ may x] at run
    cases may with
    | false => cases Library.ok_inj run; exact rests
    | true => exact udp_turn_rests kept rests run on
  | true =>
    cases first : a.stack.turn with
    | First =>
      rw [turn_tcp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, _, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      cases one with
      | Sent | Retry | Full => cases Library.ok_inj rest; exact tcp_turn_rests kept rests ran on
      | Nothing =>
        have half := tcp_turn_rests kept rests ran nofun
        cases may with
        | false => cases Library.ok_inj rest; exact half
        | true => exact udp_turn_rests kept half rest on
    | Second =>
      rw [turn_udp_first_eq _ _ _ _ _ _ _ _ _ _ _ first] at run
      obtain ⟨⟨one, i, _, _, _⟩, ran, rest⟩ := Library.bind_ok_inv run
      have half (on : one ≠ .Retry) : Rest i.stack := by
        cases may with
        | false => cases Library.ok_inj ran; exact rests
        | true => exact udp_turn_rests kept rests ran on
      cases one with
      | Sent | Retry | Full => cases Library.ok_inj rest; exact half on
      | Nothing => exact tcp_turn_rests kept (half nofun) rest on

end transports

variable (laws : PublicPollStepLaws p)

include laws

/-- `Rest` holds after a drain that goes on. -/
theorem drained_rests {s : p.Iface} {stack stack' : stackOn! p.link p.ip} {dev dev' : p.D} {set : p.Sockets}
    {marked continues changed : Bool} (run : LowerDrain p.driver now stack dev marked stack' dev' continues changed)
    (on : continues = true) (here : PublicLowerState p isIp ⟨{ s with stack }, dev, set⟩) : Rest stack' := by
  induction run with
  | idle step => exact kept.lower (s := { s with stack := _ }) here step
  | retry step => exact (lower_step_not_retry _ _ _ _ _ _ step).elim
  | blocked => cases on
  | sent step _ ih => exact ih on (here.lower_step laws (s := { s with stack := _ }) step)

/-- A phase of the loop: `Rest` holds where a turn of the transports starts. -/
theorem RestKept.loop :
    LoopKept p isIp udpEmpty tcpIdle now (fun _ => True) (fun s => Rest s.ifaceState.stack) where
  lower := fun _ _ _ => trivial
  drained := fun {s _ _ _ _} here _ drain => drained_rests kept laws (s := s.ifaceState) drain rfl here
  pull := fun _ _ => trivial
  pullTurn := fun rests _ => rests
  quiet := fun _ _ => trivial
  turn := fun _ rests _ run => ⟨trivial, fun sent => turn_rests kept rests run (by simp [sent])⟩
  inside := fun _ _ _ => trivial

omit laws in
/-- Where the rounds stopped with nothing more to send, `Rest` holds, and the layers below have nothing to do now. -/
theorem QuietRound.rests {mid : p.State}
    (ended : QuietRound p isIp udpEmpty tcpIdle now (fun s => Rest s.ifaceState.stack) mid) :
    StackEffect.owesNow mid.ifaceState.stack = ok false ∧ Rest mid.ifaceState.stack := by
  obtain ⟨quiet, _, _, _, _, _, carried, _, _, ⟨_, rfl⟩ | ⟨_, _, turn⟩⟩ := ended.cases
  · exact ⟨quiet, carried⟩
  · exact ⟨quiet, turn_rests kept carried turn nofun⟩

omit laws in
/-- And where they stopped with the turns inside the host spent. -/
theorem SpentRound.rests {mid : p.State}
    (spent : SpentRound p isIp udpEmpty tcpIdle now (fun s => Rest s.ifaceState.stack) mid) : Rest mid.ifaceState.stack :=
  have ⟨_, _, _, _, _, _, _, _, carried, _, turn⟩ := spent.cases
  turn_rests kept carried turn nofun

omit laws in
theorem StoppedRound.rests {mid : p.State} {last : EgressEnd}
    (stopped : StoppedRound p isIp udpEmpty tcpIdle now (fun s => Rest s.ifaceState.stack) mid last) :
    StackEffect.owesNow mid.ifaceState.stack = ok false ∧ Rest mid.ifaceState.stack := by
  cases last with
  | quiet => exact QuietRound.rests kept stopped
  | spent => exact ⟨stopped.2, stopped.1.rests kept⟩
  | _ => exact stopped.elim

/-- **Where a loop ends of which the device refused nothing**, `Rest` holds, and the layers below have nothing to do now,
whether or not a packet to the host itself waits for the next poll. -/
theorem EgressLoopAnswered.rests {start out : p.State} {before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (none : noFull = true) (here : PublicLoopState p isIp start) :
    PublicLoopState p isIp out ∧ StackEffect.owesNow out.ifaceState.stack = ok false ∧ Rest out.ifaceState.stack := by
  have loop : LoopCarries p isIp now (fun _ _ => True) (fun _ s => Rest s.ifaceState.stack) :=
    ⟨fun _ _ => RestKept.loop kept laws, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  refine ⟨(run.keeps laws here loop fun _ _ => trivial).1, ?_⟩
  subst none
  obtain ⟨_, _, ⟨_, ended, rfl⟩ | ⟨_, _, _, _, -, -, settled, ⟨-, no⟩ | ⟨rfl, spent⟩⟩⟩ := run.ends laws here loop fun _ _ => trivial
  · exact ⟨(ended.rests kept).1, kept.lookups (ended.rests kept).2⟩
  · cases no
  · obtain ⟨off, same⟩ := EgressEnd.spent_stops settled
    rw [same]
    exact ⟨(StackEffect.goesOn_false off).1, kept.lookups (spent.rests kept)⟩

#print axioms StoppedRound.rests
#print axioms EgressLoopAnswered.rests

end StackGlue.Poll
