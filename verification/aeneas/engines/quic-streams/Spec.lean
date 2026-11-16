module
public import Mathlib.Logic.Relation
@[expose] public section

namespace QuicStreamSpec

/-- RFC 9000 section 3.1. Disabled denotes a half absent on a unidirectional stream. -/
inductive SendState where
  | disabled | ready | send | dataSent | dataReceived | resetSent | resetReceived
  deriving DecidableEq

inductive SendMessage where
  | data | finish | acknowledge | reset | acknowledgeReset
  deriving DecidableEq

/-- Only these messages advance a sending half. Other internal notifications
are ignored; permission to release a wire frame is specified separately. -/
def Advances (s : SendState) (m : SendMessage) : Prop :=
  match m with
  | .data | .finish => s ∈ [.ready, .send]
  | .acknowledge => s = .dataSent
  | .reset => s ∈ [.ready, .send, .dataSent]
  | .acknowledgeReset => s = .resetSent

inductive SendStep : SendState → SendMessage → SendState → Prop where
  | data (h : s ∈ [SendState.ready, .send]) : SendStep s .data .send
  | finish (h : s ∈ [SendState.ready, .send]) : SendStep s .finish .dataSent
  | acknowledge : SendStep .dataSent .acknowledge .dataReceived
  | reset (h : s ∈ [SendState.ready, .send, .dataSent]) : SendStep s .reset .resetSent
  | acknowledgeReset : SendStep .resetSent .acknowledgeReset .resetReceived
  | ignore (h : ¬ Advances s m) : SendStep s m s

/-- RFC 9000 section 3.2 separates knowing a size, receiving every byte,
and the application consuming those bytes or a reset notification. -/
inductive ReceiveState where
  | disabled | receive | sizeKnown | dataReceived | dataRead | resetReceived | resetRead
  deriving DecidableEq

inductive ReceiveMessage where
  | fin | complete | read | reset | readReset
  deriving DecidableEq

inductive ReceiveStep : ReceiveState → ReceiveMessage → ReceiveState → Prop where
  | fin : ReceiveStep .receive .fin .sizeKnown
  | complete : ReceiveStep .sizeKnown .complete .dataReceived
  | read : ReceiveStep .dataReceived .read .dataRead
  | reset (h : s ∈ [ReceiveState.receive, .sizeKnown, .dataReceived]) :
      ReceiveStep s .reset .resetReceived
  | readReset : ReceiveStep .resetReceived .readReset .resetRead

structure Stream where
  id : Nat
  send : SendState
  receive : ReceiveState
  written : Nat
  emitted : Nat
  acknowledged : Nat
  writeCredit : Nat
  peerLimit : Nat
  read : Nat
  readCredit : Nat
  high : Nat
  finalSize : Option Nat
  receiveLimit : Nat
  receiveMaximum : Nat
  receiveBytes : Nat → Option UInt8
  sendBytes : Nat → Option UInt8
  finishing : Bool
  stopped : Bool

structure Machine where
  streams : List Stream
  peerMaxData : Nat
  claimed : Nat
  receiveMaxData : Nat
  receiveMaximum : Nat
  received : Nat
  closed : Bool
  nextNames : Nat → Nat
  nameLimit : Nat → Nat

/-- RFC 9000 sections 4.1 and 4.5 count highest offsets, including final
sizes from resets. Retransmitting an offset consumes no additional credit. -/
def FlowControl (s : Machine) : Prop :=
  s.claimed ≤ s.peerMaxData ∧
  (s.streams.map fun t => t.emitted).sum ≤ s.claimed ∧
  s.received = (s.streams.map fun t => t.high).sum ∧
  s.received ≤ s.receiveMaxData ∧
  ∀ t ∈ s.streams,
    t.emitted ≤ t.written ∧ t.written + t.writeCredit ≤ t.peerLimit ∧
    t.acknowledged ≤ t.emitted ∧ t.read ≤ t.high ∧ t.high ≤ t.receiveLimit

inductive Action where
  | grant (more : Nat)
  | write (bytes : List UInt8)
  | finish
  | transmit (offset : Nat) (bytes : List UInt8) (fin : Bool)
  | resetSend
  | receive (offset : Nat) (bytes : List UInt8) (fin : Bool)
  | resetReceive (finalSize : Nat)
  | deliver (bytes : List UInt8)
  | endRead
  | readReset
  | read (more : Nat)
  | maxStreamData (maximum : Nat)
  | acknowledge (endOffset : Nat) (fin : Bool)
  | acknowledgeReset
  | lost
  | open (kind : Nat)
  | maxData (maximum : Nat)
  | maxStreams (kind maximum : Nat)
  | close
  | idle
  | stop
  | advertiseData
  | advertiseStreamData

def ConsistentSize (s : Stream) (endOffset : Nat) (final : Bool) : Prop :=
  endOffset < 2^62 ∧
  (∀ size, s.finalSize = some size → endOffset ≤ size ∧ (final → endOffset = size)) ∧
  (final → s.high ≤ endOffset)

/-- A relation on application operations and authenticated transport actions,
from RFC 9000 sections 2.2, 2.4, 3, 4 and 19.4 through 19.11. -/
inductive StreamStep : Stream → Action → Stream → Prop where
  | grant (live : s.send ∈ [.ready, .send])
      (accepting : s.finishing = false)
      (streamCredit : s.written + s.writeCredit + more ≤ s.peerLimit) :
      StreamStep s (.grant more) { s with writeCredit := s.writeCredit + more }
  | write (live : s.send ∈ [.ready, .send]) (credit : bytes.length ≤ s.writeCredit)
      (accepting : s.finishing = false)
      (content : ∀ i b, bytes[i]? = some b → t.sendBytes (s.written + i) = some b)
      (old : ∀ i, i < s.written → t.sendBytes i = s.sendBytes i)
      (unchanged : { t with sendBytes := s.sendBytes } =
        { s with written := s.written + bytes.length, writeCredit := s.writeCredit - bytes.length }) :
      StreamStep s (.write bytes) t
  | finish (live : s.send ∈ [.ready, .send]) :
      StreamStep s .finish { s with finishing := true, writeCredit := 0 }
  | transmit (live : s.send ∈ [.ready, .send, .dataSent])
      (range : offset + bytes.length ≤ s.written)
      (content : ∀ i b, bytes[i]? = some b → s.sendBytes (offset + i) = some b)
      (final : fin = true → offset + bytes.length = s.written)
      (finished : fin = true → s.finishing = true)
      (allowed : SendStep s.send (if fin then .finish else .data) phase) :
      StreamStep s (.transmit offset bytes fin)
        { s with emitted := max s.emitted (offset + bytes.length), send := phase }
  | resetSend (live : s.send ∈ [.ready, .send, .dataSent]) :
      StreamStep s .resetSend
        { s with send := .resetSent, written := s.emitted, writeCredit := 0 }
  | receive (enabled : s.receive ≠ .disabled)
      (size : ConsistentSize s (offset + bytes.length) fin)
      (credit : offset + bytes.length ≤ s.receiveLimit)
      (first : ∀ i b, s.receiveBytes i = some b → t.receiveBytes i = some b)
      (insert : ∀ i b, bytes[i]? = some b → s.receiveBytes (offset+i) = none →
        t.receiveBytes (offset+i) = some b)
      (high : t.high = max s.high (offset + bytes.length))
      (final : t.finalSize = if fin then some (offset + bytes.length) else s.finalSize)
      (phase : t.receive = s.receive ∨ ReceiveStep s.receive .fin t.receive ∨
        ReceiveStep s.receive .complete t.receive ∨
        ∃ middle, ReceiveStep s.receive .fin middle ∧ ReceiveStep middle .complete t.receive)
      (unchanged : { t with receive := s.receive, high := s.high, finalSize := s.finalSize, receiveBytes := s.receiveBytes } = s) :
      StreamStep s (.receive offset bytes fin) t
  | resetReceive (enabled : s.receive ≠ .disabled)
      (size : ConsistentSize s finalSize true) (credit : finalSize ≤ s.receiveLimit)
      (phase : ReceiveStep s.receive .reset .resetReceived) :
      StreamStep s (.resetReceive finalSize)
        { s with receive := .resetReceived, high := finalSize,
                 finalSize := some finalSize, read := finalSize }
  | deliver (live : s.receive ∈ [.receive, .sizeKnown, .dataReceived])
      (credit : bytes.length ≤ s.readCredit)
      (ordered : ∀ i b, bytes[i]? = some b → s.receiveBytes (s.read+i) = some b)
      (range : s.read + bytes.length ≤ s.high) :
      StreamStep s (.deliver bytes)
        { s with read := s.read + bytes.length, readCredit := s.readCredit - bytes.length,
                 receiveMaximum := if s.receive = .receive then min (2^62-1) (s.receiveMaximum + bytes.length)
                                   else s.receiveMaximum }
  | stop (live : s.receive ∈ [.receive, .sizeKnown]) :
      StreamStep s .stop { s with stopped := true }
  | discard (complete : s.receive = .dataReceived) :
      StreamStep s .stop { s with stopped := true, read := s.high, receive := .dataRead }
  | advertiseStreamData (live : s.receive = .receive) :
      StreamStep s .advertiseStreamData { s with receiveLimit := s.receiveMaximum }
  | endRead (size : s.finalSize = some s.read) (phase : s.receive = .dataReceived) :
      StreamStep s .endRead { s with receive := .dataRead }
  | readReset (phase : s.receive = .resetReceived) :
      StreamStep s .readReset { s with receive := .resetRead }
  | read : StreamStep s (.read more) { s with readCredit := min (2^64-1) (s.readCredit + more) }
  | maxStreamData (range : maximum < 2^62) :
      StreamStep s (.maxStreamData maximum) { s with peerLimit := max s.peerLimit maximum }
  | acknowledge (range : s.acknowledged ≤ endOffset ∧ endOffset ≤ s.emitted)
      (allowed : phase = s.send ∨
        (fin = true ∧ endOffset = s.written ∧ SendStep s.send .acknowledge phase)) :
      StreamStep s (.acknowledge endOffset fin) { s with acknowledged := endOffset, send := phase }
  | acknowledgeReset (phase : s.send = .resetSent) :
      StreamStep s .acknowledgeReset { s with send := .resetReceived }
  | lost : StreamStep s .lost s

/-- Credit reserved by any child is unavailable to every other child. -/
inductive MachineStep : Machine → Nat → Action → Machine → Prop where
  | stream (shape : s.streams = before ++ current :: after)
      (step : StreamStep current action next)
      (claimed : nextClaimed = s.claimed + next.writeCredit + next.written -
        current.writeCredit - current.written)
      (sendCredit : nextClaimed ≤ s.peerMaxData)
      (received : nextReceived = s.received + next.high - current.high)
      (receiveCredit : nextReceived ≤ s.receiveMaxData)
      (receiveLimit : nextLimit = min (2^62-1) (s.receiveMaximum + next.read - current.read)) :
      MachineStep s current.id action
        { s with streams := before ++ next :: after, claimed := nextClaimed,
                 received := nextReceived, receiveMaximum := nextLimit }
  | open (kindBound : kind < 4) (nonempty : count > 0)
      (limit : s.nextNames kind + count ≤ s.nameLimit kind)
      (names : created.map Stream.id = (List.range count).map (fun n => 4 * (s.nextNames kind + n) + kind))
      (initial : ∀ t ∈ created, t.written = 0 ∧ t.emitted = 0 ∧ t.acknowledged = 0 ∧
        t.writeCredit = 0 ∧ t.read = 0 ∧ t.high = 0 ∧ t.finalSize = none ∧
        t.send ∈ [.disabled, .ready] ∧ t.receive ∈ [.disabled, .receive]) :
      MachineStep s (4 * s.nextNames kind + kind) (.open kind)
        { s with streams := s.streams ++ created,
                 nextNames := fun k => if k = kind then s.nextNames k + count else s.nextNames k }
  | maxData (range : maximum < 2^62) :
      MachineStep s 0 (.maxData maximum) { s with peerMaxData := max s.peerMaxData maximum }
  | maxStreams (kindBound : kind < 4) (range : maximum ≤ 2^60) :
      MachineStep s 0 (.maxStreams kind maximum)
        { s with nameLimit := fun k => if k = kind then max (s.nameLimit k) maximum else s.nameLimit k }
  | close : MachineStep s 0 .close { s with closed := true }
  | advertiseData : MachineStep s 0 .advertiseData { s with receiveMaxData := s.receiveMaximum }
  | idle (id : Nat) : MachineStep s id .idle s
  | closed (id : Nat) (ended : s.closed = true) : MachineStep s id action s

def Run (s t : Machine) : Prop :=
  Relation.ReflTransGen (fun s t => ∃ id action, MachineStep s id action t) s t

/-- RFC 9000 sections 2.1 and 4.6: each of four types has an independent
monotone sequence, and opening a peer name also opens all lower names of its type. -/
def OpenNames (previous : List Nat) (created : List Nat) (kind maximum : Nat) : Prop :=
  kind < 4 ∧ (previous ++ created).Pairwise (· < ·) ∧
  ∀ id ∈ created, id % 4 = kind ∧ id / 4 < maximum ∧ id < 2^62

def NoReuse (names : List Nat) : Prop := names.Pairwise (· ≠ ·)

end QuicStreamSpec
