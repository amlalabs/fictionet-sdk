import StackProofs.Top.Glue.PollBetween
import StackProofs.Top.Glue.PollNetTraceIpReceive
import StackProofs.Top.Glue.PollNetTraceIpLower
import StackProofs.Top.Glue.PollNetTraceIpTransport
import StackProofs.Acceptance.PublicProfile
import StackProofs.Top.Glue.PollReceiveLoopRefine
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollPublicIngressSingleRun
import StackProofs.Top.Glue.PollPublicStandaloneEgressRun
import StackProofs.Effect.Iface.Asked

/-! # Which step of a poll made which call of IP

A poll is a run of native steps. Those that can call IP are listed here in the order the code
takes them, each with the calls it made, none left out: a step that made no call is there
with an empty list. The other steps of a poll (its clock, the syncs of the sockets, their
sweeps and the pulls of the transports alone) never call IP. Every relation below is over the
literal native equations, so a native run has one such list. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- What one step of a transport, or a lower step, started from and what it returned: the interface and the sockets. -/
structure TransportTurnAt (Iface Sockets : Type) where
  iface : Iface
  sockets : Sockets
  nextIface : Iface
  nextSockets : Sockets

abbrev PublicProfile.TransportTurn (p : PublicProfile) : Type := TransportTurnAt p.Iface p.Sockets

/-- A step that can call IP. -/
inductive IpStepKind (T : Type) where
  /-- A public call that is one call of IP. -/
  | own
  /-- The `configure` an interface owes. -/
  | routes
  | acquiring (on : Bool)
  /-- A frame that was taken, with the native states before and after it. -/
  | frame (octets : Slice U8) (turn : T)
  | pull
  /-- IP's clock is set before the transports' turn between two frames of the layers below. -/
  | clocks
  /-- A lower step, a step of TCP or one of UDP, with the native state it started from and the one it returned. -/
  | lower (turn : T)
  /-- What IP owes the host itself, at the head of a phase of egress, with the native states before and after it. -/
  | settle (turn : T)
  /-- The turn of the lookups at the end of a phase of egress, with the native states before and after it. -/
  | lookups (turn : T)
  | tcp (turn : T)
  | udp (turn : T)

/-- The native states of a transport's step. -/
@[simp] def IpStepKind.turn {T : Type} : IpStepKind T → Option T
  | .tcp turn | .udp turn => some turn
  | _ => none

/-- The native states of a step that can write a frame or change what a transport has. -/
@[simp] def IpStepKind.states {T : Type} : IpStepKind T → Option T
  | .settle turn | .lower turn | .lookups turn | .tcp turn | .udp turn => some turn
  | _ => none

/-- A step that neither writes a frame, nor takes one, nor changes what a transport has. -/
@[simp] def IpStepKind.plain {T : Type} : IpStepKind T → Bool
  | .own | .routes | .acquiring _ | .pull | .clocks => true
  | _ => false

theorem IpStepKind.states_of_plain {T : Type} {kind : IpStepKind T} (is : kind.plain = true) : kind.states = none := by
  cases kind <;> first | rfl | cases is

theorem IpStepKind.states_of_turn {T : Type} {kind : IpStepKind T} {turn : T} (is : kind.turn = some turn) :
    kind.states = some turn := by
  cases kind <;> cases is <;> rfl

/-- A step, and the calls of IP it made, in order. -/
structure IpStepMade (im : IpMemory) (T : Type) where
  kind : IpStepKind T
  calls : List (IpCallAt im)

/-- Every call of the steps, in order. -/
def ipCallsOf {im : IpMemory} {T : Type} (steps : List (IpStepMade im T)) : List (IpCallAt im) := steps.flatMap (·.calls)

/-- The steps made when `asked` holds, and none when it does not. -/
def StepsWhen {im : IpMemory} {T : Type} (asked : Prop) (made : List (IpStepMade im T) → Prop)
    (steps : List (IpStepMade im T)) : Prop :=
  (asked → made steps) ∧ (¬ asked → steps = [])

variable (p : PublicProfile)

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- One call of the stack on IP as a whole, at the stack's last clock. -/
def stackCall {im : IpMemory} (op : IpOp) (before after : stackOn! lm im) : IpCallAt im :=
  ⟨op, before.last_now, before.ip, after.ip⟩

/-- The configure, when the interface was marked, with the settings it owes and IP's answer. -/
def RoutesSteps (timed cfg : p.Iface) (steps : Steps) : Prop :=
  if timed.changed then
    ∃ accepted, Stack.configure p.link.mem p.ip.mem timed.stack timed.cx.asked.v4 timed.cx.asked.n4 timed.cx.asked.v6
        timed.cx.asked.n6 timed.cx.asked.routing = ok (accepted, cfg.stack) ∧
      steps = [⟨.routes, [stackCall (.configure timed.cx.asked.v4 timed.cx.asked.n4 timed.cx.asked.v6
        timed.cx.asked.n6 timed.cx.asked.routing accepted) timed.stack cfg.stack]⟩]
  else steps = []

/-- `Stack.set_acquiring4`: IP is told so on Ethernet, and on bare IP that no address is acquired,
whatever was asked. -/
def acquiringStep (on : Bool) (before after : stackOn! p.link p.ip) : IpStepMade p.ip p.TransportTurn :=
  ⟨.acquiring on, [stackCall (.acquiring (on && !isIpMediumBool before.link.medium)) before after]⟩

/-- A pull of Link, with the sockets as they were when it began. -/
def PullSteps (s : stackOn! p.link p.ip) (set : p.Sockets) (steps : Steps) : Prop :=
  ∃ calls, PullCalls (socketUpper p.tcp p.udp) s set calls ∧ steps = [⟨.pull, calls⟩]

/-- The receive loop: a step for each frame the device gave, delivered by the loop's own branch:
the general one while an address is acquired, else the one of the medium. Each makes the calls
of `frameCalls` (`branchFrameCalls_eq`). -/
inductive FrameSteps (isIp acquiring : Bool) (now : fictionet_core.Time) : p.State → Steps → Prop
  | stop {s : p.State} {dev : p.D} (none_ : p.driver.receive s.dev now = ok (none, dev)) : FrameSteps isIp acquiring now s []
  | frame {s : p.State} {frame : Slice U8} {lent released : p.D} {stack : stackOn! p.link p.ip} {set : p.Sockets}
      {calls : List (IpCallAt p.ip)} {rest : Steps}
      (taken : p.driver.receive s.dev now = ok (some frame, lent))
      (made : frameCalls (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets frame = ok calls)
      (delivered : deliverForBranch isIp acquiring p.tcp p.udp s.ifaceState.stack s.sockets frame = ok (stack, set))
      (release : p.driver.release lent = ok released)
      (then_ : FrameSteps isIp acquiring now ⟨{ s.ifaceState with stack }, released, set⟩ rest) :
      FrameSteps isIp acquiring now s (⟨.frame frame ⟨s.ifaceState, s.sockets, { s.ifaceState with stack }, set⟩, calls⟩ :: rest)

/-- A lower step from `s` that left the stack `after`. It touches no socket. -/
abbrev lowerStep (s : p.State) (after : stackOn! p.link p.ip) (calls : List (IpCallAt p.ip)) :
    IpStepMade p.ip p.TransportTurn :=
  ⟨.lower ⟨s.ifaceState, s.sockets, { s.ifaceState with stack := after }, s.sockets⟩, calls⟩

/-- One lower step, and the calls it made. -/
def LowerStepMade (now : fictionet_core.Time) (s : p.State) (steps : Steps) : Prop :=
  ∃ went after dev calls,
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.ifaceState.stack now s.dev = ok (went, after, dev) ∧
    lowerStepCalls p.driver now s.ifaceState.stack s.dev = ok calls ∧ steps = [lowerStep p s after calls]

variable (isIp : Bool)

/-- TCP's part of a turn: steps for as long as each sent, TCP is due at once, and UDP does
not wait for the turn. -/
inductive TcpTurnSteps (now : fictionet_core.Time) (udpMay : Bool) : p.State → Steps → Prop
  | last {s after : p.State} {went : iface.Went} {calls : List (IpCallAt p.ip)}
      (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (went, after.toTuple))
      (made : tcpStepCalls p.driver p.tcp p.udp isIp now s.ifaceState s.dev s.sockets = ok calls)
      (ends : went ≠ .Sent ∨ udpMay = true ∨ ∃ wake, fictionet_layer_tcp.Tcp.idle_wake
        p.tcp.fictionet_layer_tcpmemoryMemoryInst after.sockets.tcp.host = ok wake ∧ wake > after.sockets.tcp.now) :
      TcpTurnSteps now udpMay s [⟨.tcp ⟨s.ifaceState, s.sockets, after.ifaceState, after.sockets⟩, calls⟩]
  | sent {s after : p.State} {wake : U64} {calls : List (IpCallAt p.ip)} {rest : Steps}
      (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (.Sent, after.toTuple))
      (made : tcpStepCalls p.driver p.tcp p.udp isIp now s.ifaceState s.dev s.sockets = ok calls)
      (idle : fictionet_layer_tcp.Tcp.idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst
        after.sockets.tcp.host = ok wake)
      (due : ¬ wake > after.sockets.tcp.now) (alone : udpMay = false)
      (then_ : TcpTurnSteps now udpMay (after.withTcp { after.sockets.tcp with due_at := wake }) rest) :
      TcpTurnSteps now udpMay s (⟨.tcp ⟨s.ifaceState, s.sockets, after.ifaceState, after.sockets⟩, calls⟩ :: rest)

/-- UDP's part of a turn: steps for as long as each sent and TCP does not wait for the turn. -/
inductive UdpTurnSteps (now : fictionet_core.Time) (tcpDue : Bool) : p.State → Steps → Prop
  | last {s after : p.State} {went : iface.Went} {calls : List (IpCallAt p.ip)}
      (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (went, after.toTuple))
      (made : udpStepCalls p.driver p.tcp p.udp isIp now s.ifaceState s.dev s.sockets = ok calls)
      (ends : went ≠ .Sent ∨ tcpDue = true) : UdpTurnSteps now tcpDue s [⟨.udp ⟨s.ifaceState, s.sockets, after.ifaceState, after.sockets⟩, calls⟩]
  | sent {s after : p.State} {calls : List (IpCallAt p.ip)} {rest : Steps}
      (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
        ok (.Sent, after.toTuple))
      (made : udpStepCalls p.driver p.tcp p.udp isIp now s.ifaceState s.dev s.sockets = ok calls)
      (alone : tcpDue = false) (then_ : UdpTurnSteps now tcpDue after rest) :
      UdpTurnSteps now tcpDue s (⟨.udp ⟨s.ifaceState, s.sockets, after.ifaceState, after.sockets⟩, calls⟩ :: rest)

/-- A turn: the transport whose turn it is, if it has something due, and then the other one
if it has and the first had nothing more. A turn of `one` packet ends at its first. -/
inductive TurnSteps (one : Bool) (now : fictionet_core.Time) (due may changed : Bool) (start : p.State) : Steps → Prop
  | tcpFirst {mid : p.State} {went : iface.Went} {first second : Steps} {marked : Bool}
      (order : start.ifaceState.stack.turn = .First)
      (ran : (if due then iface.egress.InterfaceOf.tcp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
        start.sockets (one || may) changed else ok (.Nothing, start.ifaceState, start.dev, start.sockets, changed)) =
          ok (went, mid.ifaceState, mid.dev, mid.sockets, marked))
      (tcp : StepsWhen (due = true) (TcpTurnSteps p isIp now (one || may) start) first)
      (udp : StepsWhen (went = .Nothing ∧ (!(one && marked) && may) = true) (UdpTurnSteps p isIp now one mid) second) :
      TurnSteps one now due may changed start (first ++ second)
  | udpFirst {mid : p.State} {went : iface.Went} {first second : Steps} {marked : Bool}
      (order : start.ifaceState.stack.turn = .Second)
      (ran : (if may then iface.egress.InterfaceOf.udp_turn isIp p.link.mem p.ip.mem p.driver p.tcp p.udp start.ifaceState now start.dev
        start.sockets (one || due) changed else ok (.Nothing, start.ifaceState, start.dev, start.sockets, changed)) =
          ok (went, mid.ifaceState, mid.dev, mid.sockets, marked))
      (udp : StepsWhen (may = true) (UdpTurnSteps p isIp now (one || due) start) first)
      (tcp : StepsWhen (went = .Nothing ∧ due = true) (TcpTurnSteps p isIp now one mid) second) :
      TurnSteps one now due may changed start (first ++ second)

/-- The transports' turn between two frames of the layers below: every clock is set first, and nothing is done where nothing is
due or the host has given itself enough. -/
inductive BetweenSteps (now : fictionet_core.Time) (s : p.State) : Steps → Prop
  | still {due} (asks : transportsAsk p.tcp p.udp s = ok due)
      (none_ : (due.1 || due.2) = true → iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns) : BetweenSteps now s []
  | turn {due} {start : p.State} {steps : Steps} (asks : transportsAsk p.tcp p.udp s = ok due) (some_ : (due.1 || due.2) = true)
      (left : ¬ iface.egress.LOCAL_TURN_LIMIT ≤ s.ifaceState.local_turns) (clocked : BetweenClocked s start)
      (made : TurnSteps p isIp true now due.1 due.2 false start steps) :
      BetweenSteps now s (⟨.clocks, [stackCall .clocks s.ifaceState.stack start.ifaceState.stack]⟩ :: steps)

/-- One step of the drain: the transports' turn, where the last frame was one of the layers below, and one such frame where
that turn gave nothing. -/
def DrainStepMade (now : fictionet_core.Time) (s : p.State) (steps : Steps) : Prop :=
  ∃ went mid between lower, transportsFirst isIp p.driver now p.tcp p.udp s = ok (went, mid) ∧
    StepsWhen (s.ifaceState.stack.own_last = true) (BetweenSteps p isIp now s) between ∧
    StepsWhen (went = .Nothing) (LowerStepMade p now mid) lower ∧ steps = between ++ lower

/-- The drain, from its first step: another after each one that goes on, up to the one that does not. -/
inductive DrainSteps (now : fictionet_core.Time) : p.State → Steps → Prop
  | last {s out : p.State} {went : iface.Went} {steps : Steps}
      (ran : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) (ends : ¬ GoesOn went out.ifaceState.stack)
      (made : DrainStepMade p isIp now s steps) : DrainSteps now s steps
  | next {s out : p.State} {went : iface.Went} {steps rest : Steps}
      (ran : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) (goes : GoesOn went out.ifaceState.stack)
      (made : DrainStepMade p isIp now s steps) (then_ : DrainSteps now out rest) : DrainSteps now s (steps ++ rest)

end StackGlue.Poll
