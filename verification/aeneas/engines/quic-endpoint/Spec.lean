import Aeneas

namespace QuicEndpointSpec

/- RFC 8999 section 5 supplies the routing fields without decrypting packets.
RFC 9000 sections 5.1, 5.2, 6, 8.1, 10.3 and 17.2 describe admission,
identifiers, Retry, version negotiation and stateless reset. RFC 9369 changes
the version number, long-header type assignment and Retry integrity constants.
The connection neighbor owns packet authentication, TLS, streams and recovery.
This specification describes the server side of one UDP socket. -/

abbrev Bytes := List Nat

structure Peer where
  address : Bytes
  port : Nat
  deriving DecidableEq

inductive Version where
  | one | two
  deriving DecidableEq

def versionNumber : Version → Nat
  | .one => 1
  | .two => 0x6b3343cf

def initialType : Version → Nat
  | .one => 0
  | .two => 1

def retryType : Version → Nat
  | .one => 3
  | .two => 0

def octets (width value : Nat) : Bytes :=
  (List.range width).map (fun i => value / 256 ^ (width - i - 1) % 256)

def retryPseudo (v : Version) (original destination source token : Bytes) : Bytes :=
  [original.length] ++ original ++ [0xc0 + 16 * retryType v] ++
  octets 4 (versionNumber v) ++ [destination.length] ++ destination ++
  [source.length] ++ source ++ token

inductive Phase where
  | vacant | retryReady | awaitingToken | awaitingDecision | active | draining
  | negotiationReady | resetReady
  deriving DecidableEq

inductive Message where
  | incoming | negotiate | statelessReset | open
  | challenge | controlPulled | validToken | accept | reject | peerReset | timeout | close
  deriving DecidableEq

/- This relation specifies lifecycle permissions, separately from the wire
guards and bounded storage requirements in MachineStep below. An irrelevant
or stale message is consumed without changing the lifecycle. -/
inductive PhaseStep : Phase → Message → Phase → Prop where
  | incoming : PhaseStep .vacant .incoming .awaitingDecision
  | negotiate : PhaseStep .vacant .negotiate .negotiationReady
  | statelessReset : PhaseStep .vacant .statelessReset .resetReady
  | opened : PhaseStep .vacant .open .active
  | challenge : PhaseStep .awaitingDecision .challenge .retryReady
  | retrySent : PhaseStep .retryReady .controlPulled .awaitingToken
  | validated : PhaseStep .awaitingToken .validToken .awaitingDecision
  | accepted : PhaseStep .awaitingDecision .accept .active
  | rejected : PhaseStep .awaitingDecision .reject .vacant
  | reset : PhaseStep .active .peerReset .draining
  | timeoutRetry : PhaseStep .retryReady .timeout .vacant
  | timeoutToken : PhaseStep .awaitingToken .timeout .vacant
  | timeoutDecision : PhaseStep .awaitingDecision .timeout .vacant
  | timeoutDraining : PhaseStep .draining .timeout .vacant
  | closed : PhaseStep .active .close .vacant
  | drained : PhaseStep .draining .close .vacant
  | negotiationSent : PhaseStep .negotiationReady .controlPulled .vacant
  | resetSent : PhaseStep .resetReady .controlPulled .vacant
  | abandonNegotiation : PhaseStep .negotiationReady .timeout .vacant
  | abandonReset : PhaseStep .resetReady .timeout .vacant
  | unchanged (s m)
      (irrelevant : (s, m) ∉ [
        (.vacant, .incoming), (.vacant, .negotiate),
        (.vacant, .statelessReset), (.vacant, .open),
        (.awaitingDecision, .challenge), (.retryReady, .controlPulled),
        (.awaitingToken, .validToken), (.awaitingDecision, .accept),
        (.awaitingDecision, .reject), (.active, .peerReset),
        (.retryReady, .timeout), (.awaitingToken, .timeout),
        (.awaitingDecision, .timeout), (.draining, .timeout),
        (.active, .close), (.draining, .close),
        (.negotiationReady, .controlPulled), (.resetReady, .controlPulled),
        (.negotiationReady, .timeout), (.resetReady, .timeout)]) : PhaseStep s m s

structure Packet where
  peer : Peer
  bytes : Bytes
  long : Bool
  version : Nat
  kind : Nat
  destination : Bytes
  source : Bytes
  token : Bytes
  deriving DecidableEq

def Initial (p : Packet) (v : Version) : Prop :=
  p.long = true ∧ p.version = versionNumber v ∧ p.kind = initialType v ∧
  1200 ≤ p.bytes.length ∧ 8 ≤ p.destination.length ∧ p.destination.length ≤ 20 ∧
  p.source.length ≤ 20

structure Binding where
  conn : Nat
  id : Bytes
  original : Bytes
  initial : Bytes
  remoteId : Bytes
  peer : Peer
  version : Version
  phase : Phase
  retried : Bool
  offered : Bool
  deadline : Nat
  token : Bytes
  received : Option Packet
  sending : Option Packet
  resetToken : Option (Peer × Bytes)
  resetOffered : Bool

structure State where
  connections : List Binding
  controls : List (Packet × Phase)
  /- Ghost history: a locally issued identifier keeps its connection conn
  even after the bounded implementation has removed the live binding. -/
  issued : List (Bytes × Nat)
  now : Nat
  capacity : Nat

def UniqueOwner (history : List (Bytes × Nat)) : Prop :=
  ∀ id a b, (id, a) ∈ history → (id, b) ∈ history → a = b

def Live (p : Phase) : Prop := p ≠ .vacant

def Bound (s : State) : Prop := s.connections.length + s.controls.length ≤ s.capacity

def Fresh (s : State) (b : Binding) : Prop :=
  (∀ old ∈ s.issued, old.1 ≠ b.id ∧ old.2 ≠ b.conn) ∧ b.id.length = 8

def Request (p : Packet) (b : Binding) : Prop :=
  Initial p b.version ∧ p.token = [] ∧ p.destination = b.original ∧
  p.source = b.remoteId ∧ p.peer = b.peer ∧ b.phase = .awaitingDecision ∧
  b.offered = false ∧ b.retried = false ∧ b.initial = b.original ∧
  b.received = some p ∧ b.sending = none

def ValidToken (p : Packet) (b : Binding) : Prop :=
  Initial p b.version ∧ p.destination = b.id ∧ p.source = b.remoteId ∧
  p.peer = b.peer ∧ p.token = b.token ∧ b.token.length = 32

def replace (before after : Binding) (s : State) : State :=
  { s with connections := s.connections.map (fun b => if b.conn = before.conn then after else b) }

def remove (b : Binding) (s : State) : State :=
  { s with connections := s.connections.filter (fun c => c.conn != b.conn) }

inductive Action where
  | datagram (packet : Packet)
  | offer (conn : Nat)
  | accept (conn : Nat)
  | reject (conn : Nat)
  | tick (now : Nat)
  | close (conn : Nat)
  | send (conn : Nat) (packet : Packet)
  | deliver (conn : Nat)
  | networkPull (conn : Nat)
  | reset (conn : Nat) (packet : Packet)
  | resetToken (conn : Nat) (peer : Peer) (token : Option Bytes)
  | controlPull

inductive Observation where
  | consumed
  | dropped
  | request (binding : Binding)
  | data (conn : Nat) (packet : Packet)
  | retry (conn : Nat) (version : Version) (destination source token tag : Bytes)
  | versions (peer : Peer) (destination source : Bytes) (versions : List Nat)
  | statelessReset (peer : Peer) (bytes : Bytes)
  | peerReset (conn : Nat)

/- Integrity and PRF behavior are parameters of the cryptographic neighbors.
The relation fixes which datagram the integrity tag covers, rather than
assuming that arbitrary bytes are an authenticated Retry or reset. -/
structure Crypto where
  retryIntegrity : Version → Bytes → Bytes → Prop
  resetPrf : Bytes → Bytes → Prop

def ResetMatches (b : Binding) (p : Packet) : Prop :=
  ∃ peer token, b.resetToken = some (peer, token) ∧ p.peer = peer ∧
    token.length = 16 ∧ token <:+ p.bytes ∧ 21 ≤ p.bytes.length

inductive MachineStep (crypto : Crypto) : State → Action → Observation → State → Prop where
  | admit (s b p) (fresh : Fresh s b) (room : s.connections.length + s.controls.length < s.capacity)
      (initial : Request p b) :
      MachineStep crypto s (.datagram p) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  | admitRetry (s b p) (fresh : Fresh s b) (room : s.connections.length + s.controls.length < s.capacity)
      (initial : Initial p b.version) (empty : p.token = [])
      (destination : p.destination = b.original) (source : p.source = b.remoteId)
      (peer : p.peer = b.peer) (phase : b.phase = .retryReady)
      (different : b.id ≠ b.original) (retried : b.retried = true)
      (keys : b.initial = b.id) (token : b.token.length = 32) :
      MachineStep crypto s (.datagram p) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  | challenge (s b tag) (present : b ∈ s.connections) (waiting : b.phase = .retryReady)
      (different : b.id ≠ b.original) (token : b.token.length = 32)
      (integrity : crypto.retryIntegrity b.version (retryPseudo b.version b.original b.remoteId b.id b.token) tag)
      (tagLength : tag.length = 16) :
      MachineStep crypto s (.networkPull b.conn)
        (.retry b.conn b.version b.remoteId b.id b.token tag)
        (replace b { b with phase := .awaitingToken, retried := true, initial := b.id, received := none } s)
  | validate (s b p deadline) (present : b ∈ s.connections) (waiting : b.phase = .awaitingToken)
      (timely : s.now < b.deadline) (valid : ValidToken p b) (future : s.now ≤ deadline) :
      MachineStep crypto s (.datagram p) .consumed
        (replace b { b with phase := .awaitingDecision, received := some p, deadline := deadline } s)
  | offer (s b) (present : b ∈ s.connections) (waiting : b.phase = .awaitingDecision)
      (fresh : b.offered = false) :
      MachineStep crypto s (.offer b.conn) (.request b)
        (replace b { b with offered := true } s)
  | accept (s b) (present : b ∈ s.connections) (waiting : b.phase = .awaitingDecision)
      (offered : b.offered = true) (timely : s.now < b.deadline) :
      MachineStep crypto s (.accept b.conn) .consumed (replace b { b with phase := .active } s)
  | reject (s b) (present : b ∈ s.connections) (waiting : b.phase = .awaitingDecision)
      (offered : b.offered = true) :
      MachineStep crypto s (.reject b.conn) .consumed (remove b s)
  | expired (s b now) (present : b ∈ s.connections) (due : b.deadline ≤ now)
      (phase : b.phase ∈ [.retryReady, .awaitingToken, .awaitingDecision, .draining]) :
      MachineStep crypto s (.tick now) .consumed { remove b s with now := max s.now now }
  | deliver (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.received = some p) :
      MachineStep crypto s (.deliver b.conn) (.data b.conn p)
        (replace b { b with received := none } s)
  | receive (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (destination : p.destination = b.id) (room : b.received = none)
      (version : p.long = false ∨ (p.version = versionNumber b.version ∧ p.source = b.remoteId)) :
      MachineStep crypto s (.datagram p) .consumed (replace b { b with received := some p } s)
  | receiveInitial (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (initial : Initial p b.version) (original : p.destination = b.original)
      (source : p.source = b.remoteId) (peer : p.peer = b.peer)
      (room : b.received = none) :
      MachineStep crypto s (.datagram p) .consumed (replace b { b with received := some p } s)
  | send (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (room : b.sending = none) :
      MachineStep crypto s (.send b.conn p) .consumed (replace b { b with sending := some p } s)
  | sent (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.sending = some p) :
      MachineStep crypto s (.networkPull b.conn) (.data b.conn p)
        (replace b { b with sending := none } s)
  | reset (s b p deadline) (present : b ∈ s.connections) (active : b.phase = .active)
      (valid : ResetMatches b p) (future : s.now ≤ deadline) :
      MachineStep crypto s (.datagram p) .consumed
        (replace b { b with phase := .draining, received := none, sending := none, deadline := deadline } s)
  | token (s b peer token) (present : b ∈ s.connections) (active : b.phase = .active)
      (size : ∀ bytes, token = some bytes → bytes.length = 16) :
      MachineStep crypto s (.resetToken b.conn peer token) .consumed
        (replace b { b with resetToken := token.map (fun bytes => (peer, bytes)) } s)
  | reportReset (s b) (present : b ∈ s.connections) (draining : b.phase = .draining)
      (fresh : b.resetOffered = false) :
      MachineStep crypto s (.deliver b.conn) (.peerReset b.conn)
        (replace b { b with resetOffered := true } s)
  | close (s b) (present : b ∈ s.connections) (phase : b.phase ∈ [.active, .draining]) :
      MachineStep crypto s (.close b.conn) .consumed (remove b s)
  | retainNegotiation (s p) (long : p.long = true) (unknown : p.version ∉ [0, 1, 0x6b3343cf])
      (large : 1200 ≤ p.bytes.length) (room : s.connections.length + s.controls.length < s.capacity) :
      MachineStep crypto s (.datagram p)
        .consumed { s with controls := s.controls ++ [(p, .negotiationReady)] }
  | negotiate (s p) (held : (p, .negotiationReady) ∈ s.controls) :
      MachineStep crypto s .controlPull (.versions p.peer p.source p.destination [1, 0x6b3343cf])
        { s with controls := s.controls.erase (p, .negotiationReady) }
  | retainReset (s p) (short : p.long = false)
      (unknown : ∀ b ∈ s.connections, b.id ≠ p.destination)
      (issued : ∃ conn, (p.destination, conn) ∈ s.issued)
      (large : 21 < p.bytes.length) (room : s.connections.length + s.controls.length < s.capacity) :
      MachineStep crypto s (.datagram p) .consumed { s with controls := s.controls ++ [(p, .resetReady)] }
  | statelessReset (s p response token) (held : (p, .resetReady) ∈ s.controls)
      (prf : crypto.resetPrf p.destination token) (size : 21 ≤ response.length)
      (shrinks : response.length < p.bytes.length) (suffix : token <:+ response)
      (tokenLength : token.length = 16)
      (shortHeader : ∃ first rest, response = first :: rest ∧ 64 ≤ first ∧ first < 128) :
      MachineStep crypto s .controlPull (.statelessReset p.peer response)
        { s with controls := s.controls.erase (p, .resetReady) }
  | drop (s p) : MachineStep crypto s (.datagram p) .dropped s
  | staleAccept (s conn) (dead : ∀ b ∈ s.connections, b.conn ≠ conn) :
      MachineStep crypto s (.accept conn) .consumed s
  | staleReject (s conn) (dead : ∀ b ∈ s.connections, b.conn ≠ conn) :
      MachineStep crypto s (.reject conn) .consumed s

/- Proof targets for arbitrary complete translated engine histories. -/
def Refines {Implementation : Type} (abstraction : Implementation → State)
    (implementationStep : Implementation → Action → Observation → Implementation → Prop)
    (crypto : Crypto) : Prop :=
  ∀ before action observation after,
    implementationStep before action observation after →
    MachineStep crypto (abstraction before) action observation (abstraction after)

def RoutesToOneConnection (s : State) : Prop :=
  ∀ a ∈ s.connections, ∀ b ∈ s.connections,
    Live a.phase → Live b.phase → a.id = b.id → a.conn = b.conn

def NeverRebinds (history : List State) : Prop :=
  ∀ s ∈ history, ∀ t ∈ history, ∀ id a b,
    (id, a) ∈ s.issued → (id, b) ∈ t.issued → a = b

end QuicEndpointSpec
