import StackProofs.Top.Glue.PollKept
import StackProofs.Top.Glue.PollNetTraceTurnStarts

/-! # What a poll carries holds where each step of TCP starts

`PollKept` walks through a poll by its runs. Here is the same walk over the steps that a poll lists: each step of TCP
started at a state that public calls reach, where the layers below had nothing more to send and the fact held
(`PollKept.tcp_steps`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {medium : fictionet_layer_link.Medium} {Rest : stackOn! p.link p.ip → Prop}
  {Entered Synced : stackOn! p.link p.ip → p.Sockets → Prop} {Held : p.State → Prop} {isIp udpEmpty tcpIdle before : Bool}
  {now : fictionet_core.Time} {start : p.State} {steps a b : List (IpStepMade p.ip p.TransportTurn)}

/-- Each step of TCP started where a step of a turn may, and the fact held there. -/
def TcpStepsAt (Rest : stackOn! p.link p.ip → Prop) (Held : p.State → Prop)
    (steps : List (IpStepMade p.ip p.TransportTurn)) : Prop :=
  ∀ step ∈ steps, ∀ turn, step.kind = .tcp turn →
    ∃ isIp dev, TurnKept.At Rest Held isIp .Nothing ⟨turn.iface, dev, turn.sockets⟩

namespace TcpStepsAt

private theorem append (first : TcpStepsAt Rest Held a) (second : TcpStepsAt Rest Held b) : TcpStepsAt Rest Held (a ++ b) :=
  List.forall_mem_append.mpr ⟨first, second⟩

private theorem when {asked : Prop} {made : List (IpStepMade p.ip p.TransportTurn) → Prop}
    (steps_ : StepsWhen asked made steps) (one : asked → made steps → TcpStepsAt Rest Held steps) :
    TcpStepsAt Rest Held steps := by
  by_cases yes : asked
  · exact one yes (steps_.1 yes)
  · rw [steps_.2 yes]; exact fun _ mem => nomatch mem

private theorem of_no_turns (none_ : NoTurns steps) : TcpStepsAt Rest Held steps := fun step mem _ is => by
  have := none_ step mem
  rw [is] at this
  cases this

private theorem of_lower {s : p.State} (made : LowerSteps p now s steps) : TcpStepsAt Rest Held steps := by
  induction made with
  | last => exact List.forall_mem_singleton.mpr fun _ is => by cases is
  | next _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨fun _ is => by (cases is), ih⟩

private theorem of_retry {s : p.State} (made : RetrySteps p now s steps) : TcpStepsAt Rest Held steps := by
  cases made with
  | last => exact List.forall_mem_singleton.mpr fun _ is => by cases is
  | drain _ _ then_ => exact List.forall_mem_cons.mpr ⟨fun _ is => by (cases is), of_lower then_⟩

private theorem of_udp {due : Bool} {s : p.State} (made : UdpTurnSteps p isIp now due s steps) :
    TcpStepsAt Rest Held steps := by
  induction made with
  | last => exact List.forall_mem_singleton.mpr fun _ is => by cases is
  | sent _ _ _ _ ih => exact List.forall_mem_cons.mpr ⟨fun _ is => by (cases is), ih⟩

end TcpStepsAt

open TcpStepsAt

namespace TurnKept

variable (kept : TurnKept p Rest Held)

include kept

private theorem tcp_steps {may : Bool} (made : TcpTurnSteps p isIp now may start steps) :
    At Rest Held isIp .Nothing start → TcpStepsAt Rest Held steps := by
  induction made with
  | last => exact fun at_ => List.forall_mem_singleton.mpr fun _ is => by cases is; exact ⟨_, _, at_⟩
  | @sent _ after wake _ _ ran _ _ _ _ _ ih =>
    refine fun at_ => List.forall_mem_cons.mpr ⟨fun _ is => by cases is; exact ⟨_, _, at_⟩, ih ?_⟩
    exact (kept.around (next := { after.sockets.tcp with due_at := wake }) (kept.tcp_one at_ ran) rfl).sent

private theorem turn_steps {due may changed : Bool} (made : TurnSteps p isIp now due may changed start steps)
    (at_ : At Rest Held isIp .Nothing start) : TcpStepsAt Rest Held steps := by
  cases made with
  | tcpFirst _ _ tcp udp => exact .append (.when tcp fun _ made => kept.tcp_steps made at_) (.when udp fun _ => .of_udp)
  | udpFirst _ ran udp tcp =>
    refine .append (.when udp fun _ => .of_udp) (.when tcp fun ⟨nothing, _⟩ made => ?_)
    subst nothing
    exact kept.tcp_steps made (kept.udp_leg at_ ran)

end TurnKept

namespace PhaseKept

variable (kept : PhaseKept p medium Rest Held) (kind : isIp = isIpMediumBool medium)

include kept

private theorem round_steps (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps)
    (here : PublicTurnState p isIp start) (held : Held start) (rests : Rest start.ifaceState.stack) :
    TcpStepsAt Rest Held steps := by
  cases made with
  | idle => exact fun _ mem => nomatch mem
  | turn _ _ _ made waited =>
    exact .append (kept.turn_steps made (kept.around ⟨here, held, fun _ => rests⟩ rfl)) (.when waited fun _ => .of_retry)

include kind

private theorem rounds_steps (made : RoundsSteps p isIp udpEmpty tcpIdle now start before steps) :
    PublicTurnState p isIp start → Held start ∧ Rest start.ifaceState.stack →
      TcpStepsAt Rest Held steps := by
  induction made with
  | stop _ made => exact fun here held => kept.round_steps made here held.1 held.2
  | next advanced made _ ih =>
    intro here held
    obtain ⟨_, round, -⟩ := egress_round_answered advanced
    have laws := public_poll_step_laws p
    exact .append (kept.round_steps made here held.1 held.2)
      (ih (here.next laws round) (round_next laws (kept.loop kind) here held round))

private theorem phase_steps (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps)
    (here : PublicLoopState p isIp start) (held : Held start) : TcpStepsAt Rest Held steps := by
  obtain ⟨_, _, _, _, _, _, _, _, settles, -, first, -, -, rfl⟩ := made
  replace held := kept.inside here held settles
  replace here := here.inside (public_poll_step_laws p) settles
  refine .append (a := [_]) (List.forall_mem_singleton.mpr fun _ is => by cases is)
    (.append ?_ (List.forall_mem_singleton.mpr fun _ is => by cases is))
  cases first with
  | full _ made => exact .of_lower made
  | ready drained made rounds =>
    exact .append (.of_lower made) (kept.rounds_steps kind rounds (here.drained (public_poll_step_laws p) drained)
      ((kept.loop (udpEmpty := udpEmpty) (tcpIdle := tcpIdle) kind).drained here held drained))

end PhaseKept

namespace PollKept

variable {Held : stackOn! p.link p.ip → p.Sockets → Prop} (kept : PollKept p medium Rest Entered Synced Held)

include kept

private theorem resume_steps (kind : isIp = isIpMediumBool medium) (made : ResumeSteps p isIp now start steps) :
    PublicLoopState p isIp start → Held start.ifaceState.stack start.sockets →
      TcpStepsAt Rest (fun s => Held s.ifaceState.stack s.sockets) steps := by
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
    TcpStepsAt Rest (fun s => Held s.ifaceState.stack s.sockets) steps := by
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
    TcpStepsAt Rest (fun s => Held s.ifaceState.stack s.sockets) steps := by
  have looped {timestamp isIp udpEmpty received now start steps}
      (begun : LoopBegun p before timestamp isIp udpEmpty received now start)
      (made : EgressSteps p isIp udpEmpty now start received steps) :
      TcpStepsAt Rest (fun s => Held s.ifaceState.stack s.sockets) steps :=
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
