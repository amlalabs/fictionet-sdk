import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollNetTraceIpEnd
import StackProofs.Top.Glue.PollNetTraceIpParts

/-! # The steps of the egress loop that can call IP

The rounds, the phase that runs until the device is full, and the resume after a retry, each
over the native equation of that part of the loop. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable (p : PublicProfile) (isIp udpEmpty tcpIdle : Bool) (now : time.Instant)

local notation "Steps" => List (IpStepMade p.R p.MB p.TransportTurn)

/-- Which of the transports a round finds due: TCP by its timers, UDP by its queue. -/
def RoundDue (start : p.State) (due waits : Bool) : Prop :=
  (if tcpIdle then ok false else sockets.tcp.TcpSockets.egress_due p.tcp
    { start.sockets.tcp with now := start.ifaceState.stack.last_now } start.ifaceState.stack.last_now) = ok due ∧
  (if udpEmpty then ok false else if core.option.Option.is_none start.sockets.udp.udp.send_error then
    sockets.udp.UdpSockets.waiting p.udp start.sockets.udp else ok false) = ok waits

/-- One round: the turn and, when a transport's unit had to wait, the lower step and the whole drain
that follows it if it sent. `before` is the mark of a change the round began with. -/
inductive RoundSteps (start : p.State) (before : Bool) : Steps → Prop
  | idle (due : RoundDue p udpEmpty tcpIdle start false false) : RoundSteps start before []
  | turn {due waits marked : Bool} {went : iface.Went} {after : p.State} {turn lower : Steps}
      (asks : RoundDue p udpEmpty tcpIdle start due waits) (active : (due || waits) = true)
      (ran : iface.egress.InterfaceOf.turn isIp p.link.mem p.driver p.tcp p.udp start.ifaceState now start.dev
        { start.sockets with tcp := { start.sockets.tcp with now := start.ifaceState.stack.last_now } } (due, waits)
          before = ok (went, after.ifaceState, after.dev, after.sockets, marked))
      (made : TurnSteps p isIp now due waits before
        (start.withTcp { start.sockets.tcp with now := start.ifaceState.stack.last_now }) turn)
      (waited : StepsWhen (went = .Retry) (LowerSteps p now after) lower) :
      RoundSteps start before (turn ++ lower)

/-- The rounds, up to the one that stopped. -/
inductive RoundsSteps : p.State → Bool → Steps → Prop
  | stop {start out : p.State} {before changed : Bool} {ended : EgressEnd} {steps : Steps}
      (done : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start before = ok (.stop out changed ended))
      (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps) : RoundsSteps start before steps
  | next {start mid : p.State} {before after : Bool} {steps rest : Steps}
      (advanced : egressRound isIp udpEmpty tcpIdle p.driver now p.tcp p.udp start before = ok (.next mid after))
      (made : RoundSteps p isIp udpEmpty tcpIdle now start before steps) (then_ : RoundsSteps mid after rest) :
      RoundsSteps start before (steps ++ rest)

/-- `egress_until_blocked` up to its last call: the lower drain, then the rounds, or the end of the overdue
reassemblies when the device was full. -/
inductive UntilBlockedSteps (start : p.State) (before : Bool) : Steps → Prop
  | full {stack : stackOn! p.link p.R p.MB} {ip : StackEffect.StackIp p.R p.MB} {dev : p.D} {changed : Bool} {lower : Steps}
      (drained : LowerDrain p.driver now start.ifaceState.stack start.dev before stack dev false changed)
      (made : LowerSteps p now start lower)
      (ended : fictionet_layer_ip.Ip.expire (StackEffect.Tx.ipMem p.R p.MB) stack.ip stack.last_now = ok ip) :
      UntilBlockedSteps start before (lower ++ [⟨.expire, [⟨.expire, stack.last_now, stack.ip, ip⟩]⟩])
  | ready {stack : stackOn! p.link p.R p.MB} {dev : p.D} {changed : Bool} {lower rounds : Steps}
      (drained : LowerDrain p.driver now start.ifaceState.stack start.dev before stack dev true changed)
      (made : LowerSteps p now start lower)
      (then_ : RoundsSteps p isIp udpEmpty tcpIdle now ⟨{ start.ifaceState with stack }, dev, start.sockets⟩ changed
        rounds) : UntilBlockedSteps start before (lower ++ rounds)

/-- `egress_until_blocked`, with the turn of the lookups that ends it. -/
def PhaseSteps (start : p.State) (before : Bool) (steps : Steps) : Prop :=
  ∃ mid marked ended answer out first calls,
    UntilBlockedRun p.driver now p.tcp p.udp isIp udpEmpty tcpIdle start before mid marked ended ∧
    UntilBlockedSteps p isIp udpEmpty tcpIdle now start before first ∧
    ended.settle p.tcp p.udp mid marked = ok (answer, out) ∧ ended.ipCalls p.udp mid = ok calls ∧
    steps = first ++ [⟨.lookups ⟨mid.ifaceState, mid.sockets, out.ifaceState, out.sockets⟩, calls⟩]

/-- `resume_egress`: a pull phase and a phase over all queues, for as long as one ends with something to do. -/
inductive ResumeSteps : p.State → Steps → Prop
  | stop {start finish : p.State} {face : p.Iface} {set : p.Sockets} {quiet changed : Bool} {pull steps : Steps}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.tcp p.udp start.ifaceState start.sockets = ok (quiet, face, set))
      (listed : PullSteps p start.ifaceState.stack start.sockets pull)
      (phase : PhaseRun p.driver now p.tcp p.udp isIp false false ⟨face, start.dev, set⟩ true finish changed false)
      (made : PhaseSteps p isIp false false now ⟨face, start.dev, set⟩ true steps) : ResumeSteps start (pull ++ steps)
  | again {start mid : p.State} {face : p.Iface} {set : p.Sockets} {quiet changed : Bool} {pull steps rest : Steps}
      (pulled : iface.InterfaceOf.pull_phase p.link.mem p.tcp p.udp start.ifaceState start.sockets = ok (quiet, face, set))
      (listed : PullSteps p start.ifaceState.stack start.sockets pull)
      (phase : PhaseRun p.driver now p.tcp p.udp isIp false false ⟨face, start.dev, set⟩ true mid changed true)
      (made : PhaseSteps p isIp false false now ⟨face, start.dev, set⟩ true steps)
      (then_ : ResumeSteps mid rest) : ResumeSteps start (pull ++ steps ++ rest)

/-- `egress_loop`. -/
def EgressSteps (start : p.State) (before : Bool) (steps : Steps) : Prop :=
  ∃ idle mid changed resume first rest, EgressQueueChoice p.tcp start udpEmpty idle ∧
    PhaseRun p.driver now p.tcp p.udp isIp udpEmpty idle start before mid changed resume ∧
    PhaseSteps p isIp udpEmpty idle now start before first ∧
    StepsWhen (resume = true) (ResumeSteps p isIp now mid) rest ∧ steps = first ++ rest

end StackGlue.Poll
