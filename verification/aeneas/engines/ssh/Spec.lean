module
public import Mathlib.Tactic
@[expose] public section

namespace SshSpec

/- RFC 4253 sections 4, 7, 9 and 10; RFC 4252 section 5. -/
inductive Phase where
  | version | algorithms | exchange | newKeys | service | authentication | connection | closed
  deriving DecidableEq

inductive Message where
  | version | algorithms | exchange | newKeys | service | authentication
  | authenticated | connection | ignore | disconnect
  deriving DecidableEq

inductive PhaseStep : Phase → Message → Phase → Prop where
  | version : PhaseStep .version .version .algorithms
  | algorithms : PhaseStep .algorithms .algorithms .exchange
  | exchange : PhaseStep .exchange .exchange .newKeys
  | newKeys (resume) (h : resume = .service ∨ resume = .authentication ∨ resume = .connection) :
      PhaseStep .newKeys .newKeys resume
  | service : PhaseStep .service .service .authentication
  | authentication : PhaseStep .authentication .authentication .authentication
  | authenticated : PhaseStep .authentication .authenticated .connection
  | connection : PhaseStep .connection .connection .connection
  | rekey (phase) (h : phase = .service ∨ phase = .authentication ∨ phase = .connection) :
      PhaseStep phase .algorithms .exchange
  | ignore (phase) (hv : phase ≠ .version) (hc : phase ≠ .closed) : PhaseStep phase .ignore phase
  | disconnect (phase) (h : phase ≠ .closed) : PhaseStep phase .disconnect .closed

def limit : Nat := 2 ^ 32 - 1


/- SSH windows reserve bytes when the application writes. Emission consumes
   that reservation in packets no larger than the peer's packet limit. -/
def sendCapacity : Nat := 4096
def receiveCapacity : Nat := 4096
def payloadCapacity : Nat := 35016

structure Channel where
  localId : Nat
  peer : Nat
  send : Nat
  receive : Nat
  packet : Nat
  credit : Nat
  queued : Nat
  buffered : Nat
  adjust : Nat
  readCredit : Nat
  sentEof : Bool
  receivedEof : Bool
  sentClose : Bool
  started : Bool
  deriving DecidableEq

def Bounded (c : Channel) : Prop := c.send ≤ limit ∧ c.receive ≤ limit

def Credit (c : Channel) : Prop :=
  c.credit ≤ c.send ∧ c.queued + c.credit ≤ sendCapacity ∧
  c.send + c.queued ≤ limit ∧
  c.receive + c.buffered + c.adjust ≤ receiveCapacity

inductive ChannelMessage where
  | adjust (bytes : Nat)
  | data (bytes : Nat)
  | extendedData (bytes kind : Nat)
  | send (bytes : Nat)
  | emit (bytes : Nat)
  | writable (more : Nat)
  | read (more : Nat)
  | delivered (bytes : Nat)
  | consumed (bytes : Nat)
  | eof | sendEof | sendClose | close | reset
  | request (starts accepted : Bool)

inductive ChannelStep (maxPacket : Nat) : Channel → ChannelMessage → Option Channel → Prop where
  | adjust (c bytes) (h : c.send + c.queued + bytes ≤ limit) :
      ChannelStep maxPacket c (.adjust bytes) (some { c with send := c.send + bytes })
  | data (c bytes) (he : c.receivedEof = false) (hc : c.sentClose = false)
      (hw : bytes ≤ c.receive) (hp : bytes ≤ maxPacket) :
      ChannelStep maxPacket c (.data bytes)
        (some { c with receive := c.receive - bytes, buffered := c.buffered + bytes })
  | extendedData (c bytes kind) (he : c.receivedEof = false) (hc : c.sentClose = false)
      (hw : bytes ≤ c.receive) (hp : bytes ≤ maxPacket) :
      ChannelStep maxPacket c (.extendedData bytes kind)
        (some { c with receive := c.receive - bytes, buffered := c.buffered + bytes })
  | send (c bytes) (he : c.sentEof = false) (hc : c.sentClose = false)
      (hw : bytes ≤ c.credit) :
      ChannelStep maxPacket c (.send bytes)
        (some { c with send := c.send - bytes, credit := c.credit - bytes, queued := c.queued + bytes })
  | emit (c bytes) (hw : bytes ≤ c.queued) (hp : bytes ≤ c.packet) :
      ChannelStep maxPacket c (.emit bytes) (some { c with queued := c.queued - bytes })
  | writable (c more) (hw : c.credit + more ≤ c.send)
      (hb : c.queued + c.credit + more ≤ sendCapacity) :
      ChannelStep maxPacket c (.writable more) (some { c with credit := c.credit + more })
  | read (c more) :
      ChannelStep maxPacket c (.read more)
        (some { c with readCredit := min (2^64-1) (c.readCredit + more) })
  | delivered (c bytes) (hw : bytes ≤ c.readCredit) (hb : bytes ≤ c.buffered)
      (hc : c.sentClose = false) :
      ChannelStep maxPacket c (.delivered bytes)
        (some { c with
          readCredit := c.readCredit - bytes, buffered := c.buffered - bytes,
          adjust := c.adjust + bytes })
  | deliveredClosed (c bytes) (hw : bytes ≤ c.readCredit) (hb : bytes ≤ c.buffered)
      (hc : c.sentClose = true) :
      ChannelStep maxPacket c (.delivered bytes)
        (some { c with readCredit := c.readCredit - bytes, buffered := c.buffered - bytes })
  | consumed (c bytes) (h : c.receive + bytes ≤ limit) (ha : bytes ≤ c.adjust) :
      ChannelStep maxPacket c (.consumed bytes)
        (some { c with receive := c.receive + bytes, adjust := c.adjust - bytes })
  | eof (c) (h : c.receivedEof = false) :
      ChannelStep maxPacket c .eof (some { c with receivedEof := true })
  | sendEof (c) (he : c.sentEof = false) (hc : c.sentClose = false) :
      ChannelStep maxPacket c .sendEof (some { c with sentEof := true, credit := 0 })
  | sendClose (c) (h : c.sentClose = false) :
      ChannelStep maxPacket c .sendClose (some { c with sentClose := true, credit := 0 })
  | close (c) : ChannelStep maxPacket c .close none
  | reset (c) :
      ChannelStep maxPacket c .reset (some { c with
        sentClose := true,
        credit := 0, queued := 0, buffered := 0, adjust := 0 })
  | request (c starts accepted) (hc : c.sentClose = false)
      (hs : accepted = false ∨ starts = false ∨ c.started = false) :
      ChannelStep maxPacket c (.request starts accepted)
        (some { c with started := c.started || (starts && accepted) })

structure Pending where
  id : Nat
  owner : Option Nat
  deadline : Nat
  reported : Bool
  answer : Option Bool
  bytes : Nat
  deriving DecidableEq

def decideQuestion (password : Bool) (now id : Nat) (accepted : Bool) (q : Pending) : Pending :=
  if q.owner.isNone = password ∧ q.id = id ∧ q.reported = true ∧ q.answer = none ∧ now < q.deadline
  then { q with answer := some accepted } else q

def answer (password : Bool) (now id : Nat) (accepted : Bool) (pending : List Pending) : List Pending :=
  pending.map (decideQuestion password now id accepted)

def timedOut (now : Nat) (q : Pending) : Bool :=
  q.answer.isNone && decide (q.deadline ≤ now)

def authenticationExpired (now : Nat) (pending : List Pending) : Bool :=
  pending.any (fun q => q.owner.isNone && timedOut now q)

def ownerExpired (now : Nat) (owner : Option Nat) (pending : List Pending) : Bool :=
  pending.any (fun q => q.owner == owner && timedOut now q)

def expire (now : Nat) (pending : List Pending) : List Pending :=
  if authenticationExpired now pending then []
  else pending.filter (fun q => !ownerExpired now q.owner pending)

structure State where
  phase : Phase
  resume : Phase
  authenticated : Bool
  receivedNewKeys : Bool
  sentNewKeys : Bool
  channels : List Channel
  receiveWindow : Nat
  receivePacket : Nat
  capacity : Nat
  pending : List Pending
  nextChannel : Nat
  nextPending : Nat
  now : Nat
  timeout : Nat

def Invariant (s : State) : Prop :=
  s.channels.length ≤ s.capacity ∧ s.pending.length ≤ s.capacity ∧
  (s.pending.map Pending.bytes).sum ≤ payloadCapacity ∧
  s.channels.Pairwise (fun a b => a.localId ≠ b.localId ∧ a.peer ≠ b.peer) ∧
  s.pending.Pairwise (fun a b => a.id ≠ b.id) ∧
  (∀ c ∈ s.channels, Bounded c ∧ Credit c ∧ c.localId < s.nextChannel) ∧
  (∀ q ∈ s.pending, q.id < s.nextPending) ∧
  (s.phase = .connection → s.authenticated = true ∧
    s.receivedNewKeys = true ∧ s.sentNewKeys = true)

inductive PhaseEffect : State → Message → State → Prop where
  | phase (s next message) (h : PhaseStep s.phase message next)
      (hn : message = .newKeys → next = s.resume)
      (ha : message = .authenticated → s.phase = .authentication)
      (hc : message = .connection → s.authenticated = true) :
      PhaseEffect s message { s with
        phase := next,
        authenticated := s.authenticated || (message == .authenticated),
        receivedNewKeys := s.receivedNewKeys || (message == .newKeys),
        sentNewKeys := s.sentNewKeys || (message == .exchange),
        resume := if message == .algorithms && s.phase != .algorithms then s.phase else s.resume }

inductive Open : State → Channel → State → Prop where
  | session (s c) (hp : s.phase = .connection) (ha : s.authenticated = true)
      (hr : s.receivedNewKeys = true) (hs : s.sentNewKeys = true)
      (hc : s.channels.length < s.capacity) (hw : Bounded c ∧ Credit c)
      (hn : ∀ old ∈ s.channels, old.peer ≠ c.peer ∧ old.localId < s.nextChannel)
      (hi : c.localId = s.nextChannel) (hl : s.nextChannel ≤ limit)
      (hm : 0 < c.packet) (he : c.receive = s.receiveWindow)
      (hz : c.credit = 0 ∧ c.queued = 0 ∧ c.buffered = 0 ∧ c.adjust = 0 ∧ c.readCredit = 0)
      (hf : c.sentEof = false ∧ c.receivedEof = false ∧ c.sentClose = false ∧ c.started = false) :
      Open s c { s with channels := s.channels ++ [c], nextChannel := s.nextChannel + 1 }

inductive Input where
  | transport (message : Message)
  | question (owner : Option Nat) (bytes : Nat)
  | reported (id : Nat)
  | decision (password : Bool) (id : Nat) (accepted : Bool)
  | passwordResult (id : Nat)
  | requestResult (id : Nat) (starts : Bool)
  | tick (now : Nat)
  | open (channel : Channel)
  | channel (localId : Nat) (message : ChannelMessage)
  | globalRequest
  | error

/- Decisions only fill a named slot. Pulling its wire reply completes the
   authentication or request. Timeout removes unanswered questions and
   closes their owner; an authentication timeout closes the transport. -/
inductive Step : State → Input → State → Prop where
  | transport (s next message) (h : PhaseEffect s message next)
      (hm : message ≠ .connection ∧ message ≠ .authentication ∧ message ≠ .authenticated) :
      Step s (.transport message) next
  | question (s owner bytes) (hc : s.pending.length < s.capacity)
      (hb : (s.pending.map Pending.bytes).sum + bytes ≤ payloadCapacity)
      (ht : 0 < s.timeout) (hn : s.nextPending < 2^64-1)
      (hd : s.now + s.timeout ≤ 2^64-1)
      (hp : match owner with
        | none => s.phase = .authentication
        | some id => ∃ c ∈ s.channels, c.localId = id ∧ c.sentClose = false) :
      Step s (.question owner bytes) { s with
        nextPending := s.nextPending + 1,
        pending := s.pending ++ [{
          id := s.nextPending, owner,
          deadline := s.now + s.timeout, reported := false, answer := none, bytes }] }
  | reported (s id) :
      Step s (.reported id) { s with pending := s.pending.map (fun q =>
        if q.id = id then { q with reported := true } else q) }
  | decision (s password id accepted) :
      Step s (.decision password id accepted) { s with pending := answer password s.now id accepted s.pending }
  | passwordResult (s q accepted) (hq : q ∈ s.pending) (ho : q.owner = none)
      (ha : q.answer = some accepted) (hp : s.phase = .authentication)
      (order : ∀ old ∈ s.pending, old.owner = none → q.id ≤ old.id) :
      Step s (.passwordResult q.id) { s with
        phase := if accepted then .connection else .authentication,
        authenticated := accepted,
        pending := s.pending.filter (fun old => old.id != q.id) }
  | requestResult (s q c next starts accepted) (hq : q ∈ s.pending)
      (ho : q.owner = some c.localId) (ha : q.answer.isSome = true)
      (hv : accepted = (q.answer == some true && (!starts || !c.started)))
      (hc : c ∈ s.channels)
      (order : ∀ old ∈ s.pending, old.owner = q.owner → q.id ≤ old.id)
      (step : ChannelStep s.receivePacket c (.request starts accepted) (some next)) :
      Step s (.requestResult q.id starts) { s with
        pending := s.pending.filter (fun old => old.id != q.id),
        channels := s.channels.map (fun old => if old.localId = c.localId then next else old) }
  | tick (s now) (hn : s.now ≤ now) :
      Step s (.tick now) { s with
        now, pending := expire now s.pending,
        phase := if authenticationExpired now s.pending
          then .closed else s.phase,
        channels := s.channels.map (fun c =>
          if ownerExpired now (some c.localId) s.pending
          then { c with sentClose := true, credit := 0, queued := 0, buffered := 0, adjust := 0 } else c) }
  | open (s c next) (h : Open s c next) : Step s (.open c) next
  | channel (s c next message) (hp : s.phase = .connection) (ha : s.authenticated = true)
      (hm : c ∈ s.channels) (h : ChannelStep s.receivePacket c message next) :
      Step s (.channel c.localId message) { s with
        channels := s.channels.filterMap (fun old =>
          if old.localId = c.localId then next else some old) }
  | globalRequest (s) (hp : s.phase = .connection) : Step s .globalRequest s
  | error (s) : Step s .error { s with phase := .closed }

/- The representation relation includes the byte buffers, pending payload
   offsets, output cursor, framing, and protection state. -/
def FullRefinement {Implementation : Type} (represents : Implementation → State → Prop)
    (implementationStep : Implementation → Input → Implementation → Prop) : Prop :=
  ∀ before after message specBefore,
    represents before specBefore → implementationStep before message after →
    ∃ specAfter, Step specBefore message specAfter ∧ represents after specAfter

end SshSpec
