import Aeneas

/- TCP lifecycle and stream obligations from RFC 9293, sections 3.3, 3.4,
   3.5, 3.6 and 3.10: https://www.rfc-editor.org/rfc/rfc9293.html.
   Pending is the engine's timed application admission state, before a TCB
   receives its retained SYN. Actions below are semantic events after the
   header, checksum, sequence and acknowledgment checks defined here.
   One segment may induce several ordered semantic actions. -/
namespace TcpSpec

inductive State
  | closed | pending | listen | synSent | synReceived | established
  | finWaitOne | finWaitTwo | closeWait | closing | lastAck | timeWait
  deriving DecidableEq

inductive Action
  | activeOpen | passiveOpen | request | accept | reject | pendingTimeout
  | syn | synAck | ackSyn | close | fin | ackFin | finAck
  | reset | abort | userTimeout | retransmit | timeWaitTimeout
  | send | receive | duplicate | unacceptable
  deriving DecidableEq

def synchronized : State → Bool
  | .established | .finWaitOne | .finWaitTwo | .closeWait
  | .closing | .lastAck | .timeWait => true
  | _ => false

def writable : State → Bool
  | .established | .closeWait => true
  | _ => false

def readable : State → Bool
  | .established | .finWaitOne | .finWaitTwo => true
  | _ => false

/- This is a lifecycle relation, rather than a replacement for segment
   validation. The guards on semantic actions are part of ValidSegment. -/
inductive Lifecycle : State → Action → State → Prop
  | active : Lifecycle .closed .activeOpen .synSent
  | passive : Lifecycle .closed .passiveOpen .listen
  | request : Lifecycle .closed .request .pending
  | accept : Lifecycle .pending .accept .synReceived
  | reject : Lifecycle .pending .reject .closed
  | expire : Lifecycle .pending .pendingTimeout .closed
  | listenSyn : Lifecycle .listen .syn .synReceived
  | simultaneous : Lifecycle .synSent .syn .synReceived
  | synAck : Lifecycle .synSent .synAck .established
  | ackSyn : Lifecycle .synReceived .ackSyn .established
  | listenClose : Lifecycle .listen .close .closed
  | sentClose : Lifecycle .synSent .close .closed
  | receivedClose : Lifecycle .synReceived .close .finWaitOne
  | close : Lifecycle .established .close .finWaitOne
  | closeWait : Lifecycle .closeWait .close .lastAck
  | peerFin : Lifecycle .established .fin .closeWait
  | handshakeFin : Lifecycle .synReceived .fin .closeWait
  | simultaneousFin : Lifecycle .finWaitOne .fin .closing
  | ownFinAck : Lifecycle .finWaitOne .ackFin .finWaitTwo
  | bothFinAck : Lifecycle .finWaitOne .finAck .timeWait
  | waitingFin : Lifecycle .finWaitTwo .fin .timeWait
  | closingAck : Lifecycle .closing .ackFin .timeWait
  | lastAck : Lifecycle .lastAck .ackFin .closed
  | timeWait : Lifecycle .timeWait .timeWaitTimeout .closed
  | repeatedFin : Lifecycle .timeWait .fin .timeWait
  | reset (s) (h : synchronized s ∨ s = .synSent ∨ s = .synReceived) : Lifecycle s .reset .closed
  | resetListen : Lifecycle .listen .reset .listen
  | resetClosed : Lifecycle .closed .reset .closed
  | passiveReset : Lifecycle .synReceived .reset .listen
  | abort (s) : Lifecycle s .abort .closed
  | timeout (s) : Lifecycle s .userTimeout .closed
  | retransmit (s) (h : s = .synSent ∨ s = .synReceived ∨ synchronized s) :
      Lifecycle s .retransmit s
  | send (s) (h : writable s) : Lifecycle s .send s
  | receive (s) (h : readable s) : Lifecycle s .receive s
  | duplicate (s) (h : synchronized s) : Lifecycle s .duplicate s
  | unacceptable (s) (h : s ≠ .pending) : Lifecycle s .unacceptable s

def modulus : Nat := 2^32
def wireSeq (absolute : Nat) : Nat := absolute % modulus
def distance (first last : Nat) : Nat := (last + modulus - first) % modulus

structure Segment where
  sequence : Nat
  acknowledgment : Option Nat
  syn : Bool
  fin : Bool
  rst : Bool
  window : Nat
  bytes : List UInt8
  checksumValid : Bool

def segmentLength (p : Segment) : Nat :=
  p.bytes.length + (if p.syn then 1 else 0) + (if p.fin then 1 else 0)

structure Tcb where
  state : State
  sndUna : Nat
  sndNext : Nat
  sndWindow : Nat
  rcvNext : Nat
  rcvWindow : Nat

/- Sequence numbers are on the wire modulo the sequence space; the TCB's
   lifted counters disambiguate successive wraps. No acceptable window
   crosses half of the sequence space. -/
def inWindow (t : Tcb) (seq : Nat) : Prop :=
  distance (wireSeq t.rcvNext) seq < t.rcvWindow ∧ t.rcvWindow < 2^31

def acceptable (t : Tcb) (p : Segment) : Prop :=
  if segmentLength p = 0 then
    if t.rcvWindow = 0 then p.sequence = wireSeq t.rcvNext
    else inWindow t p.sequence
  else t.rcvWindow > 0 ∧
    (inWindow t p.sequence ∨ inWindow t (wireSeq (p.sequence + segmentLength p - 1)))

def acknowledgesSyn (t : Tcb) (p : Segment) : Prop :=
  ∃ ack, p.acknowledgment = some (wireSeq ack) ∧ t.sndUna < ack ∧ ack ≤ t.sndNext

def ValidSegment (t : Tcb) (p : Segment) (action : Action) : Prop :=
  p.checksumValid ∧
  match action with
  | .syn => p.syn ∧ ¬p.rst ∧ p.acknowledgment = none
  | .synAck => p.syn ∧ ¬p.rst ∧ acknowledgesSyn t p
  | .ackSyn => ¬p.syn ∧ ¬p.rst ∧ acceptable t p ∧ acknowledgesSyn t p
  | .ackFin => ¬p.rst ∧ acceptable t p ∧
      p.acknowledgment = some (wireSeq t.sndNext) ∧ t.sndUna < t.sndNext
  | .finAck => p.fin ∧ ¬p.rst ∧ acceptable t p ∧
      wireSeq (p.sequence + p.bytes.length) = wireSeq t.rcvNext ∧
      p.acknowledgment = some (wireSeq t.sndNext) ∧ t.sndUna < t.sndNext
  | .reset => p.rst ∧ (p.sequence = wireSeq t.rcvNext ∨
      (t.state = .synSent ∧ acknowledgesSyn t p))
  | .fin => p.fin ∧ ¬p.rst ∧ acceptable t p ∧
      wireSeq (p.sequence + p.bytes.length) = wireSeq t.rcvNext
  | .receive => ¬p.syn ∧ ¬p.rst ∧ p.acknowledgment.isSome ∧ acceptable t p
  | .duplicate => ¬p.syn ∧ ¬p.rst ∧ ¬acceptable t p
  | .unacceptable => ¬acceptable t p
  | _ => False

/- Each synchronized segment is processed in RFC order: sequence check,
   reset, SYN, ACK, urgent data, text, FIN. A complete refinement must
   establish these semantic actions from the actual smoltcp execution. -/
def SegmentStep (t : Tcb) (p : Segment) (action : Action) (after : State) : Prop :=
  ValidSegment t p action ∧ Lifecycle t.state action after

/- Out-of-order reassembly retains the first byte at an accepted position.
   When the bounded store is full, the arriving byte is discarded; existing
   out-of-order bytes are retained. Loss and duplication do not alter them. -/
def retain (capacity : Nat) (held : List (Nat × UInt8)) (position : Nat) (byte : UInt8) :
    List (Nat × UInt8) :=
  if held.any (fun entry => entry.1 == position) then held
  else if held.length < capacity then held ++ [(position, byte)] else held

structure Stream where
  sent : List UInt8
  ready : List UInt8
  delivered : List UInt8
  readCredit : Nat

def ConservesBytes (s : Stream) : Prop :=
  ∃ rest, s.sent = s.delivered ++ (s.ready ++ rest)

inductive Delivery : Stream → List UInt8 → Stream → Prop
  | take (s : Stream) (bytes rest : List UInt8)
      (contiguous : s.ready = bytes ++ rest) (credit : bytes.length ≤ s.readCredit) :
      Delivery s bytes { s with
        ready := rest
        delivered := s.delivered ++ bytes
        readCredit := s.readCredit - bytes.length }

def ReliableDelivery (s : Stream) : Prop := s.delivered.IsPrefix s.sent

/- These are the remaining full-engine statements. They are obligations,
   not proved claims. The step and observation arguments must be instantiated
   with the full Aeneas extraction when that extraction succeeds. -/
inductive Trace : State → List Action → State → Prop
  | nil (s) : Trace s [] s
  | cons (s middle final action actions) :
      Lifecycle s action middle → Trace middle actions final → Trace s (action :: actions) final

def FullRefinement {Implementation Input Output : Type}
    (step : Implementation → Input → Option (Output × Implementation))
    (observe : Implementation → State) (actions : Implementation → Input → List Action) : Prop :=
  ∀ before input output after, step before input = some (output, after) →
    Trace (observe before) (actions before input) (observe after)

def BytePreservation {Implementation : Type}
    (reachable : Implementation → Prop) (stream : Implementation → Stream) : Prop :=
  ∀ s, reachable s → ReliableDelivery (stream s)

def EventuallyDelivered (sent delivered : Nat → List UInt8) : Prop :=
  ∀ n, ∃ m, (sent n).IsPrefix (delivered m)

end TcpSpec
