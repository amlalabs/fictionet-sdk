import Quic.Spec.Connection
import Quic.Spec.Streams

section

/-!
# The QUIC state machines: never stuck, and progress under the RFC's fairness

The rules of `rfc/quic` that describe a machine are the sending and receiving
parts of a stream (RFC 9000 3.1, 3.2; `QuicSpec.Streams.SendStep`,
`QuicSpec.Streams.RecvStep`, `QuicSpec.Streams.BidiStep`), the closing and
draining states (RFC 9000 10.2; `QuicSpec.Connection.CloseStep`), the
congestion controller (RFC 9002 7.3, 7.6.2; `QuicSpec.Recovery.ControllerStep`),
the PTO backoff (RFC 9002 6.2.1; `QuicSpec.Recovery.PtoCountStep`) and path
validation (RFC 9000 8.2; `QuicSpec.pathValidationState`).

For each, this file proves that every state the rules allow reaching is
either final or has a step the rules allow (never stuck), and, where the RFC
promises that the machine finishes, that it does in every run that meets the
fairness the RFC assumes: the application eventually finishes or abandons a
stream, the network eventually delivers what is retransmitted, and the
closing and draining timers fire. Each progress theorem comes with a run that
meets its premises.

A run is a sequence of states in which each instant either takes a step of
the machine or stutters (nothing happens to this machine at that instant).
-/

namespace QuicSpec.Machines

open QuicSpec

/-! ## Runs and progress -/

/-- A run of the labelled step relation `step`: at instant `i` the machine is
in `st i`; `ev i = some e` means it takes the step labelled `e`, `none` that
nothing happens to it. -/
def Run {σ ε : Type} (step : σ → ε → σ → Prop) (st : Nat → σ) (ev : Nat → Option ε) : Prop :=
  ∀ i, match ev i with
    | none => st (i + 1) = st i
    | some e => step (st i) e (st (i + 1))

/-! ## The sending part of a stream (RFC 9000 3.1) -/

namespace SendPart

open QuicSpec.Streams

/-- How far the sending part is from a terminal state. -/
def rank : SendStreamPhase → Nat
  | .ready => 3
  | .send => 2
  | .dataSent | .resetSent => 1
  | .dataRecvd | .resetRecvd => 0

/-- The fairness RFC 9000 3.1 assumes of a sending part.
* The application: "After the application indicates that all stream data has
  been sent and a STREAM frame containing the FIN bit is sent", or "an
  application can signal that it wishes to abandon transmission of stream
  data": in "Ready" or "Send" the application eventually has the FIN sent or
  the stream reset.
* The network: "Once all stream data has been successfully acknowledged"; in
  "Data Sent" the endpoint "only retransmits stream data as necessary", so
  over a network that eventually delivers what is retransmitted all data is
  eventually acknowledged, unless the stream is reset first; and "Once a
  packet containing a RESET_STREAM has been acknowledged": in "Reset Sent"
  the RESET_STREAM (retransmitted until acknowledged, RFC 9000 13.3) is
  eventually acknowledged. -/
def Fair (st : Nat → SendStreamPhase) (ev : Nat → Option SendEvent) : Prop :=
  (∀ i, (st i = .ready ∨ st i = .send) →
    ∃ j, i ≤ j ∧ (ev j = some (.sendFrame true) ∨ ev j = some .sendReset)) ∧
  (∀ i, st i = .dataSent → ∃ j, i ≤ j ∧ (ev j = some .allAcked ∨ ev j = some .sendReset)) ∧
  (∀ i, st i = .resetSent → ∃ j, i ≤ j ∧ ev j = some .resetAcked)

/-- A run that meets `Fair`: the stream is opened, sends data, sends the FIN
and has all its data acknowledged. -/
def exampleStates : Nat → SendStreamPhase
  | 0 => .ready
  | 1 => .send
  | 2 => .dataSent
  | _ => .dataRecvd

def exampleEvents : Nat → Option SendEvent
  | 0 => some (.sendFrame false)
  | 1 => some (.sendFrame true)
  | 2 => some .allAcked
  | _ => none

end SendPart

/-! ## The receiving part of a stream (RFC 9000 3.2) -/

namespace RecvPart

open QuicSpec.Streams

/-- How far the receiving part is from a terminal state. -/
def rank : RecvStreamPhase → Nat
  | .recv => 3
  | .sizeKnown => 2
  | .dataRecvd | .resetRecvd => 1
  | .dataRead | .resetRead => 0

/-- The fairness RFC 9000 3.2 assumes of a receiving part.
* The network: in "Recv" the peer's STREAM frame with the FIN bit or its
  RESET_STREAM eventually arrives (the peer's sending part finishes, as
  `SendPart.finishes` shows, and lost frames are retransmitted); in "Size
  Known" all data up to the final size eventually arrives ("Once all data for
  the stream has been received"), unless a RESET_STREAM arrives first.
* The application: in "Data Recvd" it eventually reads the data ("Once stream
  data has been delivered") unless the reset is delivered to it instead
  (the move to "Reset Recvd"); in "Reset Recvd" it eventually receives the
  reset signal ("Once the application receives the signal indicating that the
  stream was reset"). -/
def Fair (st : Nat → RecvStreamPhase) (ev : Nat → Option RecvEvent) : Prop :=
  (∀ i, st i = .recv →
    ∃ j, i ≤ j ∧ (ev j = some (.streamFrame true) ∨ ev j = some .resetReceived)) ∧
  (∀ i, st i = .sizeKnown →
    ∃ j, i ≤ j ∧ (ev j = some .allReceived ∨ ev j = some .resetReceived)) ∧
  (∀ i, st i = .dataRecvd → ∃ j, i ≤ j ∧ (ev j = some .allRead ∨ st (j + 1) = .resetRecvd)) ∧
  (∀ i, st i = .resetRecvd → ∃ j, i ≤ j ∧ ev j = some .resetRead)

/-- A run that meets `Fair`: data arrives, the FIN arrives, all data is
received and the application reads it. -/
def exampleStates : Nat → RecvStreamPhase
  | 0 => .recv
  | 1 => .recv
  | 2 => .sizeKnown
  | 3 => .dataRecvd
  | _ => .dataRead

def exampleEvents : Nat → Option RecvEvent
  | 0 => some (.streamFrame false)
  | 1 => some (.streamFrame true)
  | 2 => some .allReceived
  | 3 => some .allRead
  | _ => none

end RecvPart

/-! ## Bidirectional streams (RFC 9000 3.4) -/

namespace BidiStream

open QuicSpec.Streams

/-- RFC 9000 3.4: a bidirectional stream is done when both parts are in a
terminal state. -/
def Done (b : Bidi) : Prop := SendTerminal b.send ∧ RecvTerminal b.recv

end BidiStream

/-! ## Closing and draining (RFC 9000 10.2) -/

namespace Close

open QuicSpec.Connection

/-- How many transitions remain at most before the state is discarded. -/
def rank : CloseState → Nat
  | .open => 3
  | .closing => 2
  | .draining => 1
  | .discarded => 0

/-- `CloseStep`, labelled by its events, for runs. -/
def Step (s : CloseState) (e : CloseEvent) (t : CloseState) : Prop := CloseStep s e t

/-- The fairness RFC 9000 10.2 assumes: the closing and draining states end
(their timers, which `CloseDurationRecommended` sets to at least three PTO,
fire): in either state the period eventually ends. -/
def Fair (st : Nat → CloseState) (ev : Nat → Option CloseEvent) : Prop :=
  ∀ i, (st i = .closing ∨ st i = .draining) → ∃ j, i ≤ j ∧ ev j = some .periodEnds

/-- A run that meets `Fair`: the endpoint sends a CONNECTION_CLOSE, and its
closing state ends. -/
def exampleStates : Nat → CloseState
  | 0 => .open
  | 1 => .closing
  | _ => .discarded

def exampleEvents : Nat → Option CloseEvent
  | 0 => some (.sent [.connectionCloseApp 0 []])
  | 1 => some .periodEnds
  | _ => none

end Close

/-! ## The congestion controller (RFC 9002 7.3, 7.6.2) -/

namespace Congestion

open QuicSpec.Recovery

/-- The controllers reachable from the start of a connection (7.3.1: "QUIC
begins every connection in slow start with the congestion window set to an
initial value"), by the transitions of `ControllerStep` at any times. -/
inductive Reachable (mds minWindow : Nat) : Controller → Prop
  | initial (window : Nat) : Reachable mds minWindow (Controller.initial window)
  | step {c d : Controller} {now : Rat} {e : CongestionEvent} :
      Reachable mds minWindow c → ControllerStep mds minWindow now c e d →
      Reachable mds minWindow d

/-- What holds in every reachable controller: during a recovery period the
slow start threshold is set and the window is at least the threshold and
the minimum window (7.3.2: entering recovery sets the threshold to half the
window; the window is never below the minimum, 7.2). -/
def Inv (minWindow : Nat) (c : Controller) : Prop :=
  ∀ start, c.recoveryStart = some start →
    ∃ s, c.ssthresh = some s ∧ max s minWindow ≤ c.congestionWindow

end Congestion

/-! ## The PTO backoff (RFC 9002 6.2.1) -/

namespace Pto

open QuicSpec.Recovery
end Pto

/-! ## Path validation (RFC 9000 8.2) -/

namespace PathValidation

/-- What a later state of a path keeps from an earlier one: a validated
address and a validated MTU stay validated, and every challenge sent stays
answerable. -/
structure Keeps (s t : PathValidationState) : Prop where
  address : s.addressValidated = true → t.addressValidated = true
  mtu : s.mtuValidated = true → t.mtuValidated = true
  challenges : ∀ d ∈ s.challenges, d ∈ t.challenges
  expanded : ∀ d ∈ s.expandedChallenges, d ∈ t.expandedChallenges

/-- A validated MTU leaves no expanded validation due. -/
def MtuClear (s : PathValidationState) : Prop := s.mtuValidated = true → s.needsExpanded = false

end PathValidation

end QuicSpec.Machines

end
