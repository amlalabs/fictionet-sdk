import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollFixedDeviceContext
import StackProofs.Top.Glue.PollNetTraceIpSteps

/-! # The interface that each step of a poll that can write, and each turn of its lookups, starts with

A poll applies the settings asked for before its first lower step and its first step of a transport, and from there on
only the stack of the interface changes (`apart`). So each such step starts with the settings and the clock that the
interface has after the poll, and with none left to apply (`PublicCall.IpSteps.turn_starts`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
  {steps a b : List (IpStepMade p.R p.MB p.TransportTurn)}

/-- No step took a frame, and each step with native states started with the settings and the clock of `s`. -/
def TurnsAlong (s : p.Iface) (steps : List (IpStepMade p.R p.MB p.TransportTurn)) : Prop :=
  ∀ step ∈ steps, (∀ octets, step.kind ≠ .frame octets) ∧ ∀ turn, step.kind.states = some turn → apart turn.iface = apart s

/-- No step has native states. -/
def NoTurns (steps : List (IpStepMade p.R p.MB p.TransportTurn)) : Prop := ∀ step ∈ steps, step.kind.states = none

namespace TurnsAlong

variable {s : p.Iface}

theorem append (first : TurnsAlong s a) (second : TurnsAlong s b) : TurnsAlong s (a ++ b) :=
  List.forall_mem_append.mpr ⟨first, second⟩

theorem after {start : p.Iface} (kept : TurnsAlong s steps) (before : apart s = apart start) : TurnsAlong start steps :=
  fun step mem => (kept step mem).imp_right fun same turn is => (same turn is).trans before

theorem when {asked : Prop} {made : List (IpStepMade p.R p.MB p.TransportTurn) → Prop}
    (steps_ : StepsWhen asked made steps) (one : asked → made steps → TurnsAlong s steps) : TurnsAlong s steps := by
  by_cases yes : asked
  · exact one yes (steps_.1 yes)
  · rw [steps_.2 yes]; exact fun _ mem => nomatch mem

end TurnsAlong

/-! ## The steps that cannot write -/

theorem NoTurns.append (first : NoTurns a) (second : NoTurns b) : NoTurns (a ++ b) :=
  List.forall_mem_append.mpr ⟨first, second⟩

theorem PullSteps.no_turns {s : stackOn! p.link p.R p.MB} {set : p.Sockets} (made : PullSteps p s set steps) :
    NoTurns steps := by
  obtain ⟨_, -, rfl⟩ := made
  simp [NoTurns]

theorem RoutesSteps.no_turns {timed cfg : p.Iface} (made : RoutesSteps p timed cfg steps) :
    NoTurns steps := by
  unfold RoutesSteps at made
  split at made
  · obtain ⟨_, -, rfl⟩ := made; simp [NoTurns]
  · subst made; simp [NoTurns]

private theorem FrameSteps.no_turns {acquiring : Bool} {s : p.State}
    (made : FrameSteps p isIp acquiring now s steps) : NoTurns steps := by
  induction made with
  | stop => simp [NoTurns]
  | frame _ _ _ _ _ ih => simpa [NoTurns] using ih

theorem ReceiveSteps.no_turns {cfg : p.Iface} {dev : p.D} {first : p.Sockets} {acquiring : Bool} {input}
    (made : ReceiveSteps p cfg now dev first acquiring input steps) : NoTurns steps := by
  cases made with
  | regular _ _ before _ frames _ pull => exact (before.no_turns.append frames.no_turns).append pull.no_turns
  | acquiring _ before _ _ _ frames _ _ after =>
    exact (before.no_turns.append (List.forall_mem_cons.mpr ⟨rfl, frames.no_turns⟩)).append
      (List.forall_mem_cons.mpr ⟨rfl, after.no_turns⟩)

private theorem SingleFrameSteps.no_turns {acquiring active : Bool} {ready : p.State}
    (made : SingleFrameSteps p acquiring active now ready steps) : NoTurns steps := by
  cases made with
  | empty => simp [NoTurns]
  | frame _ _ _ _ _ pull =>
    have pull := pull.no_turns
    cases acquiring <;> simp_all [NoTurns, acquiringStep]

/-! ## The egress loop -/

private theorem PullSteps.along {s : stackOn! p.link p.R p.MB} {set : p.Sockets} (made : PullSteps p s set steps) (face : p.Iface) :
    TurnsAlong face steps := by
  obtain ⟨_, -, rfl⟩ := made
  simp [TurnsAlong]

private theorem along_kept (s : p.Iface) :
    EgressLoopKeep (fun (next : p.Iface) _ => apart next = apart s) isIp p.driver now p.tcp p.udp where
  lower_step _ along := along
  tcp_step ran along := (tcp_step_keeps_apart ran).trans along
  udp_step ran along := (udp_step_keeps_apart ran).trans along
  lookups := fun ⟨_, _, same, _⟩ along => same ▸ along
  expire _ along := along

private theorem LowerSteps.along {s : p.State} (made : LowerSteps p now s steps) : TurnsAlong s.ifaceState steps := by
  induction made with
  | last => simp [TurnsAlong]
  | sent ran _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨nofun, fun turn is => by cases is; exact rfl⟩, ih.after rfl⟩

private theorem TcpTurnSteps.along {may : Bool} {s : p.State} (made : TcpTurnSteps p isIp now may s steps) :
    TurnsAlong s.ifaceState steps := by
  induction made with
  | last => simp [TurnsAlong]
  | @sent s after wake _ _ ran _ _ _ _ _ ih =>
    refine List.forall_mem_cons.mpr ⟨⟨nofun, fun turn is => by cases is; exact rfl⟩, ih.after ?_⟩
    rw [apply_ite EgressState.ifaceState]
    exact (ite_self _).symm ▸ tcp_step_keeps_apart ran

private theorem UdpTurnSteps.along {due : Bool} {s : p.State} (made : UdpTurnSteps p isIp now due s steps) :
    TurnsAlong s.ifaceState steps := by
  induction made with
  | last => simp [TurnsAlong]
  | sent ran _ _ _ ih =>
    exact List.forall_mem_cons.mpr ⟨⟨nofun, fun turn is => by cases is; exact rfl⟩,
      ih.after (udp_step_keeps_apart ran)⟩

private theorem TurnSteps.along {due may changed : Bool} {start : p.State}
    (made : TurnSteps p isIp now due may changed start steps) : TurnsAlong start.ifaceState steps := by
  cases made with
  | tcpFirst _ ran tcp udp =>
    refine .append (.when tcp fun _ made => made.along) (.when udp fun _ made => made.along.after ?_)
    split at ran
    · exact (along_kept _).tcpTurn ran rfl
    · rw [(Prod.mk.inj (Library.ok_pair_inj ran).2).1]
  | udpFirst _ ran udp tcp =>
    refine .append (.when udp fun _ made => made.along) (.when tcp fun _ made => made.along.after ?_)
    split at ran
    · exact (along_kept _).udpTurn ran rfl
    · rw [(Prod.mk.inj (Library.ok_pair_inj ran).2).1]

private theorem RoundSteps.along {start : p.State} {before : Bool}
    (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong start.ifaceState steps := by
  cases made with
  | idle => simp [TurnsAlong]
  | turn _ _ ran made waited =>
    exact .append made.along (.when waited fun _ made => made.along.after ((along_kept _).turn ran rfl))

private theorem RoundsSteps.along {start : p.State} {before : Bool}
    (made : RoundsSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong start.ifaceState steps := by
  induction made with
  | stop _ made => exact made.along
  | next advanced made _ ih => exact .append made.along (ih.after ((along_kept _).round advanced rfl))

private theorem UntilBlockedSteps.along {start : p.State} {before : Bool}
    (made : UntilBlockedSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong start.ifaceState steps := by
  cases made with
  | full _ made _ => exact .append made.along (by simp [TurnsAlong])
  | ready drained made rounds =>
    exact .append made.along (rounds.along.after ((along_kept (isIp := isIp) _).drain drained rfl))

private theorem PhaseSteps.along {start : p.State} {before : Bool}
    (made : PhaseSteps p isIp udpEmpty tcpIdle now start before steps) : TurnsAlong start.ifaceState steps := by
  obtain ⟨_, _, _, _, _, _, _, run, first, -, -, rfl⟩ := made
  refine .append first.along (List.forall_mem_singleton.mpr ⟨nofun, fun turn is => ?_⟩)
  cases is
  cases run with
  | full => rfl
  | ready drained turns => exact (along_kept (isIp := isIp) _).rounds turns ((along_kept (isIp := isIp) _).drain drained rfl)

private theorem ResumeSteps.along {start : p.State} (made : ResumeSteps p isIp now start steps) :
    TurnsAlong start.ifaceState steps := by
  induction made with
  | stop pulled listed _ made =>
    exact .append (listed.along _) (made.along.after (pull_phase_keeps_apart pulled))
  | again pulled listed phase made _ ih =>
    exact .append (.append (listed.along _) (made.along.after (pull_phase_keeps_apart pulled)))
      (ih.after (((along_kept _).phase phase rfl).trans (pull_phase_keeps_apart pulled)))

/-- No step of the egress loop took a frame, and each started with the settings and the clock of the interface. -/
theorem EgressSteps.along {start : p.State} {before : Bool}
    (made : EgressSteps p isIp udpEmpty now start before steps) : TurnsAlong start.ifaceState steps := by
  obtain ⟨_, _, _, _, _, _, -, blocking, phase, resumed, rfl⟩ := made
  exact .append phase.along (.when resumed fun _ made => made.along.after ((along_kept _).phase blocking rfl))

/-! ## The polls and the other calls -/

/-- What a step that can write starts with in a call that ends with the interface `after`. -/
structure TurnStarts (after : p.Iface) (turn : p.TransportTurn) : Prop where
  apart : apart turn.iface = apart after
  settled : after.changed = false

private theorem PollSteps.starts {before after : p.State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.InterfaceOf.poll p.link.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) (made : PollSteps p before timestamp steps) :
    ∀ step ∈ steps, ∀ turn, step.kind.states = some turn → TurnStarts after.ifaceState turn := by
  obtain ⟨_, _, _, _, _, input, _, _, _, -, -, -, entered, routes, receive, egress, rfl⟩ := made
  obtain ⟨_, _, _, _, entered', loop, _, _, final, _⟩ :=
    (public_poll_run_iff p.driver p.tcp p.udp before after timestamp answer).mp ran
  obtain rfl := Library.ok_inj (entered.symm.trans entered')
  intro step mem turn is
  rcases List.mem_append.mp mem with early | mem
  · exact nomatch (routes.no_turns.append receive.no_turns step early).symm.trans is
  exact ⟨((egress.along step mem).2 turn is).trans (final ▸ egress_loop_run_keeps_apart loop).symm,
    (public_poll_settles ran).2⟩

private theorem PollEgressSteps.starts {before after : p.State} {timestamp : time.Instant} {answer : iface.PollResult}
    (ran : iface.egress.InterfaceOf.poll_egress p.link.mem p.driver p.tcp p.udp before.ifaceState timestamp before.dev
      before.sockets = ok (answer, after.toTuple)) (made : PollEgressSteps p before timestamp steps) :
    ∀ step ∈ steps, ∀ turn, step.kind.states = some turn → TurnStarts after.ifaceState turn := by
  obtain ⟨_, _, cfg, _, _, ⟨entry, _, _⟩, _, _, _, _, out, _, _, _, _, _, run, -, routes, pull, egress, rfl⟩ := made
  obtain rfl : out = after := by
    have same := (standalone_egress_run_iff p.driver p.tcp p.udp).mpr ⟨_, _, _, _, _, _, _, _, _, run⟩
    cases out; cases after
    cases Library.ok_inj (same.symm.trans ran)
    rfl
  have entered : apart entry = apart cfg := by
    cases run.entered with
    | matched _ pull | regular _ _ _ pull | acquiring _ _ _ _ _ pull _ => exact pull_phase_keeps_apart pull
  have looped := egress_loop_run_keeps_apart run.loop
  rw [run.final]
  intro step mem turn is
  rcases List.mem_append.mp mem with early | mem
  · exact nomatch (routes.no_turns.append pull.no_turns step early).symm.trans is
  exact ⟨((egress.along step mem).2 turn is).trans looped.symm,
    (congrArg (·.2.1) (looped.trans entered)).trans (due_routes_settle run.routes)⟩

/-- **Each step of a public call that can write has the settings and the clock of the interface after the call**, and
none of the settings is left to apply. -/
theorem PublicCall.IpSteps.turn_starts {before after : p.State} {call : PublicCall p before after}
    (listed : call.IpSteps steps) {step : IpStepMade p.R p.MB p.TransportTurn} (mem : step ∈ steps) {turn : p.TransportTurn}
    (is : step.kind.states = some turn) : TurnStarts after.ifaceState turn := by
  have never (no : NoTurns steps) : False := nomatch (no step mem).symm.trans is
  cases call with
  | poll _ _ _ ran => exact PollSteps.starts ran listed step mem turn is
  | pollEgress _ _ _ ran => exact PollEgressSteps.starts ran listed step mem turn is
  | pollIngressSingle =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, routes, pull, single, rfl⟩ := listed
    exact (never ((routes.no_turns.append pull.no_turns).append single.no_turns)).elim
  | setIpAddrs =>
    obtain ⟨_, _, _, -, taking, telling, rfl⟩ := listed
    refine (never (NoTurns.append ?_ ?_)).elim
    · rcases taking with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, -, -, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> simp [NoTurns]
    · rcases telling with ⟨-, rfl⟩ | ⟨-, _, -, pull⟩
      · simp [NoTurns]
      · exact pull.no_turns
  | _ => cases listed; exact (never (by simp [NoTurns])).elim

end StackGlue.Poll
