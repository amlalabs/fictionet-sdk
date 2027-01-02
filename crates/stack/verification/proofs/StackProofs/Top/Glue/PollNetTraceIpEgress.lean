import StackProofs.Top.Glue.PollNetTraceIpEnd
import StackProofs.Top.Glue.PollNetTraceIpParts

/-! # The steps of the egress loop that can call IP

The rounds, the phase that runs until the device is full, and the resume after a retry, each
over the native equation of that part of the loop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : fictionet_core.Time)

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- Which of the transports a round finds due: TCP by its timers, UDP by its queue. -/
def RoundDue (start : p.State) (due waits : Bool) : Prop :=
  (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due p.tcp
    { start.sockets.tcp with now := start.ifaceState.stack.last_now } start.ifaceState.stack.last_now) = ok due ∧
  (if udpEmpty then ok false else if core.option.Option.is_none start.sockets.udp.udp.send_error then
    sockets.udp.UdpSockets.waiting p.udp start.sockets.udp else ok false) = ok waits

/-- One round: a turn, where a transport is due. `before` is the mark of a change the round began with. -/
inductive RoundSteps (start : p.State) (before : Bool) : Steps → Prop
  | idle (due : RoundDue p udpEmpty tcpIdle start false false) : RoundSteps start before []
  | turn {due waits : Bool} {steps : Steps} (asks : RoundDue p udpEmpty tcpIdle start due waits) (active : (due || waits) = true)
      (made : TurnSteps p isIp false now due waits before
        (start.withTcp { start.sockets.tcp with now := start.ifaceState.stack.last_now }) steps) : RoundSteps start before steps

/-- The rounds, up to the one that stopped. -/
inductive RoundsSteps : p.State → Bool → Steps → Prop
  | stop {start out : p.State} {before changed : Bool} {ended : EgressEnd} {steps : Steps}
      (done : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start before = ok (.stop out changed ended))
      (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps) : RoundsSteps start before steps
  | next {start mid : p.State} {before after : Bool} {steps rest : Steps}
      (advanced : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start before = ok (.next mid after))
      (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps) (then_ : RoundsSteps mid after rest) :
      RoundsSteps start before (steps ++ rest)

/-- `egress_until_blocked` between its first call and its last: the drain, and then the rounds where it ended with nothing more
to send. -/
def UntilBlockedSteps (start : p.State) (before : Bool) (steps : Steps) : Prop :=
  ∃ went mid changed drain rounds, LowerDrain isIp p.driver now p.tcp p.udp start before went mid changed ∧
    DrainSteps p isIp now start drain ∧
    StepsWhen (went = .Nothing) (RoundsSteps p isIp udpEmpty tcpIdle now mid changed) rounds ∧ steps = drain ++ rounds

/-- The step that settles what IP owes the host itself. -/
abbrev settleStep (start settled : p.State) : IpStepMade p.ip p.TransportTurn :=
  ⟨.settle ⟨start.ifaceState, start.sockets, settled.ifaceState, settled.sockets⟩,
    [stackCall .settles start.ifaceState.stack settled.ifaceState.stack]⟩

/-- The turn of the lookups as a step. -/
abbrev lookupsStep (s out : p.State) (calls : List (IpCallAt p.ip)) : IpStepMade p.ip p.TransportTurn :=
  ⟨.lookups ⟨s.ifaceState, s.sockets, out.ifaceState, out.sockets⟩, calls⟩

/-- `egress_until_blocked`, with what it settles first and the turn of the lookups that ends it. -/
def PhaseSteps (start : p.State) (before : Bool) (steps : Steps) : Prop :=
  ∃ settled mid marked ended answer out first calls,
    PhaseSettles p.tcp p.udp start settled ∧
    UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle settled before mid marked ended ∧
    UntilBlockedSteps p isIp udpEmpty tcpIdle now settled before first ∧
    ended.settle p.tcp p.udp mid marked = ok (answer, out) ∧
    ended.ipCalls p.udp mid = ok calls ∧ steps = settleStep p start settled :: first ++ [lookupsStep p mid out calls]

/-- `resume_egress`: a pull phase and a phase over all queues, for as long as one ends with something to do. -/
inductive ResumeSteps : p.State → Steps → Prop
  | stop {start finish : p.State} {face : p.Iface} {set : p.Sockets} {quiet changed : Bool} {pull steps : Steps}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp start.ifaceState start.sockets = ok (quiet, face, set))
      (listed : PullSteps p start.ifaceState.stack start.sockets pull)
      (phase : PhaseRun p.driver now p.tcp p.udp isIp false false ⟨face, start.dev, set⟩ true finish changed false)
      (made : PhaseSteps p isIp false false now ⟨face, start.dev, set⟩ true steps) : ResumeSteps start (pull ++ steps)
  | again {start mid : p.State} {face : p.Iface} {set : p.Sockets} {quiet changed : Bool} {pull steps rest : Steps}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.ip.mem p.tcp p.udp start.ifaceState start.sockets = ok (quiet, face, set))
      (listed : PullSteps p start.ifaceState.stack start.sockets pull)
      (phase : PhaseRun p.driver now p.tcp p.udp isIp false false ⟨face, start.dev, set⟩ true mid changed true)
      (made : PhaseSteps p isIp false false now ⟨face, start.dev, set⟩ true steps)
      (then_ : ResumeSteps mid rest) : ResumeSteps start (pull ++ steps ++ rest)

/-- `egress_loop`. -/
def EgressSteps (start : p.State) (before : Bool) (steps : Steps) : Prop :=
  ∃ idle mid changed resume first rest, EgressQueueChoice p.tcp start udpEmpty idle ∧
    PhaseRun p.driver now p.tcp p.udp isIp udpEmpty idle start.begun before mid changed resume ∧
    PhaseSteps p isIp udpEmpty idle now start.begun before first ∧
    StepsWhen (resume = true) (ResumeSteps p isIp now mid) rest ∧ steps = first ++ rest

end StackGlue.Poll
