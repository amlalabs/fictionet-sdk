import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # What a poll carries holds where each step of TCP starts

`PollKept` walks through a poll by its runs. Here is the same walk over the steps that a poll lists: each step of TCP that gave
IP a segment started at a state that public calls reach, ready for a turn of the transports, and the fact held there
(`PollKept.tcp_steps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {medium : fictionet_layer_link.Medium}
  {Entered Synced : stackOn! p.link p.ip → p.Sockets → Prop} {Held : p.State → Prop} {isIp udpEmpty tcpIdle before : Bool}
  {now : fictionet_core.Time} {start : p.State} {steps a b : List (IpStepMade p.ip p.TransportTurn)}

/-- Each step of TCP that gave IP a segment started where a step of a turn may, and the fact held there. -/
def TcpStepsAt (Held : p.State → Prop) (steps : List (IpStepMade p.ip p.TransportTurn)) : Prop :=
  ∀ step ∈ steps, ∀ turn, step.kind = .tcp turn → ipCallsUnits step.calls ≠ [] →
    ∃ isIp dev, TurnKept.At Held isIp ⟨turn.iface, dev, turn.sockets⟩

namespace TcpStepsAt

private theorem append (first : TcpStepsAt Held a) (second : TcpStepsAt Held b) : TcpStepsAt Held (a ++ b) :=
  List.forall_mem_append.mpr ⟨first, second⟩

private theorem when {asked : Prop} {made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (steps_ : StepsWhen asked made steps) (one : asked → made steps → TcpStepsAt Held steps) :
    TcpStepsAt Held steps := by
  by_cases yes : asked
  · exact one yes (steps_.1 yes)
  · rw [steps_.2 yes]; exact fun _ mem => nomatch mem

private theorem of_no_turns (none_ : NoTurns steps) : TcpStepsAt Held steps := fun step mem _ is => by
  have := none_ step mem
  rw [is] at this
  cases this

private theorem of_lower {s : p.State} (made : LowerStepMade p now s steps) : TcpStepsAt Held steps := by
  obtain ⟨_, _, _, _, -, -, rfl⟩ := made
  exact List.forall_mem_singleton.mpr fun _ is => by cases is

private theorem of_udp {due : Bool} {s : p.State} (made : UdpTurnSteps p isIp now due s steps) :
    TcpStepsAt Held steps := by
  induction made with
  | last => exact List.forall_mem_singleton.mpr fun _ is => by cases is
  | sent _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨fun _ is => by (cases is), ih⟩

end TcpStepsAt

open TcpStepsAt

namespace TurnKept

variable (kept : TurnKept p Held)

include kept

private theorem tcp_steps {may : Bool} (made : TcpTurnSteps p isIp now may start steps) :
    At Held isIp start → TcpStepsAt Held steps := by
  induction made with
  | last => exact fun at_ => List.forall_mem_singleton.mpr fun _ is _ => by cases is; exact ⟨_, _, at_⟩
  | @sent _ after wake _ _ ran _ _ _ _ _ ih =>
    refine fun at_ => List.forall_mem_cons.mpr ⟨fun _ is _ => by cases is; exact ⟨_, _, at_⟩, ih ?_⟩
    exact kept.around (next := { after.sockets.tcp with due_at := wake }) (kept.tcp_one at_ ran) rfl

private theorem turn_steps {one due may changed : Bool} (made : TurnSteps p isIp one now due may changed start steps)
    (at_ : At Held isIp start) : TcpStepsAt Held steps := by
  cases made with
  | tcpFirst _ _ tcp udp => exact .append (.when tcp fun _ made => kept.tcp_steps made at_) (.when udp fun _ => .of_udp)
  | @udpFirst mid _ _ _ _ _ ran udp tcp =>
    refine .append (.when udp fun _ => .of_udp) (.when tcp fun _ made => kept.tcp_steps made ?_)
    split at ran
    · exact kept.udp_turn at_ ran
    · cases mid; cases Library.ok_inj ran; exact at_

end TurnKept

namespace PhaseKept

variable (kept : PhaseKept p medium Held) (kind : isIp = isIpMediumBool medium)

include kept

private theorem between_steps {s : p.State} (made : BetweenSteps p isIp now s steps) (here : PublicLowerState p isIp s)
    (held : Held s) : TcpStepsAt Held steps := by
  cases made with
  | still => exact fun _ mem => nomatch mem
  | turn _ _ _ clocked made =>
    exact List.forall_mem_cons.mpr ⟨fun _ is => by (cases is),
      kept.turn_steps made ⟨here.clocks (public_poll_step_laws p) clocked, kept.clocks here held clocked⟩⟩

private theorem round_steps (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps)
    (here : PublicTurnState p isIp start) (held : Held start) : TcpStepsAt Held steps := by
  cases made with
  | idle => exact fun _ mem => nomatch mem
  | turn _ _ made => exact kept.turn_steps made (kept.around ⟨here, held⟩ rfl)

include kind

private theorem drain_steps {s : p.State} (made : DrainSteps p isIp now s steps) :
    PublicLowerState p isIp s → Held s → TcpStepsAt Held steps := by
  have one {s : p.State} {steps} (made : DrainStepMade p isIp now s steps) (here : PublicLowerState p isIp s) (held : Held s) :
      TcpStepsAt Held steps := by
    obtain ⟨_, _, _, _, -, between, lower, rfl⟩ := made
    exact .append (.when between fun _ made => kept.between_steps made here held) (.when lower fun _ => .of_lower)
  induction made with
  | last _ _ made => exact one made
  | next ran _ made _ ih =>
    intro here held
    have ⟨there, carried, _⟩ :=
      (kept.loop (udpEmpty := false) (tcpIdle := false) kind).step (public_poll_step_laws p) ran here held
    exact .append (one made here held) (ih there carried)

private theorem rounds_steps (made : RoundsSteps p isIp udpEmpty tcpIdle now start before steps) :
    PublicTurnState p isIp start → Held start → TcpStepsAt Held steps := by
  induction made with
  | stop _ made => exact kept.round_steps made
  | next advanced made _ ih =>
    intro here held
    obtain ⟨_, round, -⟩ := egress_round_answered advanced
    have ⟨there, carried⟩ := round_next (public_poll_step_laws p) (kept.loop kind) here held round
    exact .append (kept.round_steps made here held) (ih there carried)

private theorem phase_steps (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps)
    (here : PublicLoopState p isIp start) (held : Held start) : TcpStepsAt Held steps := by
  obtain ⟨_, _, _, _, _, _, _, _, settles, -, ⟨_, _, _, _, _, drained, drain, rounds, rfl⟩, -, -, rfl⟩ := made
  have laws := public_poll_step_laws p
  replace held := kept.inside here held settles
  replace here := here.inside laws settles
  refine .append (a := [_]) (List.forall_mem_singleton.mpr fun _ is => by cases is)
    (.append (.append (kept.drain_steps kind drain here held) (.when rounds fun nothing made => ?_))
      (List.forall_mem_singleton.mpr fun _ is => by cases is))
  subst nothing
  exact kept.rounds_steps kind made (here.drained laws drained)
    ((kept.loop (udpEmpty := udpEmpty) (tcpIdle := tcpIdle) kind).drain laws drained here held).2.1

end PhaseKept

namespace PollKept

variable {Held : stackOn! p.link p.ip → p.Sockets → Prop} (kept : PollKept p medium Entered Synced Held)

include kept

private theorem resume_steps (kind : isIp = isIpMediumBool medium) (made : ResumeSteps p isIp now start steps) :
    PublicLoopState p isIp start → Held start.ifaceState.stack start.sockets →
      TcpStepsAt (fun s => Held s.ifaceState.stack s.sockets) steps := by
  have laws := public_poll_step_laws p
  induction made with
  | stop pulled listed _ made =>
    exact fun here held => .append (.of_no_turns listed.no_turns)
      (kept.toPhaseKept.phase_steps kind made (here.pull_phase laws pulled) (kept.pull (kept.synced held) pulled))
  | again pulled listed phase made _ ih =>
    intro here held
    have here := here.pull_phase laws pulled
    have held := kept.pull (kept.synced held) pulled
    obtain ⟨_, answered, -⟩ := until_blocked_answered phase
    obtain ⟨there, last, -⟩ := answered.keeps laws (kept.carries kind) here held
    exact .append (.append (.of_no_turns listed.no_turns) (kept.toPhaseKept.phase_steps kind made here held)) (ih there last)

private theorem egress_steps (kind : isIp = isIpMediumBool medium) (made : EgressSteps p isIp udpEmpty now start before steps)
    (here : PublicLoopState p isIp start) (held : Held start.ifaceState.stack start.sockets) :
    TcpStepsAt (fun s => Held s.ifaceState.stack s.sockets) steps := by
  replace held := kept.begun held
  obtain ⟨_, _, _, _, _, _, -, blocking, phase, resumed, rfl⟩ := made
  obtain ⟨_, answered, -⟩ := until_blocked_answered blocking
  obtain ⟨there, last, -⟩ := answered.keeps (public_poll_step_laws p) (kept.carries kind) here.begun held
  exact .append (kept.toPhaseKept.phase_steps kind phase here.begun held)
    (.when resumed fun _ made => kept.resume_steps kind made there last)

/-- **In every public call** the fact holds where a step of TCP starts. -/
theorem tcp_steps {before after : p.State} {m : PublicModel p} {call : PublicCall p before after} (listed : call.IpSteps steps)
    (reached : PublicReached p before m) (is : m.base.medium = medium)
    (entered : ∀ {timestamp eff timed cfg},
      iface.InterfaceOf.advance_time p.link.mem p.ip.mem before.ifaceState timestamp = ok (eff, timed) →
      (if timed.changed then iface.InterfaceOf.routes_due p.link.mem p.ip.mem timed else ok timed) = ok cfg →
      Entered cfg.stack (clockedSockets before.sockets timed.stack.last_now timed.clockMicros)) :
    TcpStepsAt (fun s => Held s.ifaceState.stack s.sockets) steps := by
  have looped {timestamp isIp udpEmpty received now start steps}
      (begun : LoopBegun p before timestamp isIp udpEmpty received now start)
      (made : EgressSteps p isIp udpEmpty now start received steps) :
      TcpStepsAt (fun s => Held s.ifaceState.stack s.sockets) steps :=
    have ⟨kind, here⟩ := begun.public_ reached
    kept.egress_steps (is ▸ kind) made here (kept.loop_begun entered begun)
  have quiet := listed.no_turns
  cases call with
  | poll =>
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, entry, routes, receive, egress, rfl⟩ := listed
    exact .append (.append (.of_no_turns routes.no_turns) (.of_no_turns receive.no_turns)) (looped (.poll entry) egress)
  | pollEgress =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, run, -, routes, pull, egress, rfl⟩ := listed
    exact .append (.append (.of_no_turns routes.no_turns) (.of_no_turns pull.no_turns)) (looped (.egress run) egress)
  | _ => exact .of_no_turns quiet

end PollKept

end StackGlue.Poll
