import Std

namespace QuicEndpointSpec

/- RFC 9000 sections 5.2 and 5.3: this is the endpoint at one UDP socket,
including both client and server roles. Active means handed to a connection,
not handshake complete. Packet authentication, recovery, frame processing,
path validation and transport parameters belong to the connection neighbor.
Vacant is absence from the table. Negotiation and reset reserve control rows.
The endpoint has no stream, packet number, or connection ID rotation window.
All definitions below are specifications, independent of a Rust translation. -/

/- RFC 9000 section 17: wire octets and network peers. -/
abbrev Bytes := List Nat

/- RFC 9000 sections 5.2 and 9: the remote UDP address includes its port. -/
structure Peer where
  address : Bytes
  port : Nat
  deriving DecidableEq

/- RFC 9000 section 15; RFC 9369 section 3.1. -/
inductive Version where
  | one | two
  deriving DecidableEq

/- RFC 9000 section 15; RFC 9369 section 3.1. -/
def versionNumber : Version → Nat
  | .one => 1
  | .two => 0x6b3343cf

/- RFC 9000 section 17.2; RFC 9369 section 3.2. -/
def initialType : Version → Nat
  | .one => 0
  | .two => 1

/- RFC 9000 section 17.2.5; RFC 9369 section 3.2. -/
def retryType : Version → Nat
  | .one => 3
  | .two => 0

/- RFC 9000 section 17.2: integers in network byte order. -/
def octets (width value : Nat) : Bytes :=
  (List.range width).map (fun i => value / 256 ^ (width - i - 1) % 256)

/- RFC 9000 section 17.2.5 refers to RFC 9001 section 5.8 for this key;
RFC 9369 section 3.3.3 replaces it for version two. -/
def retryKey : Version → Bytes
  | .one => octets 16 0xbe0c690b9f66575a1d766b54e368c84e
  | .two => octets 16 0x8fb4b01b56ac48e260fbcbcead7ccc92

/- RFC 9000 section 17.2.5 and RFC 9001 section 5.8;
RFC 9369 section 3.3.3 supplies the version two nonce. -/
def retryNonce : Version → Bytes
  | .one => octets 12 0x461599d35d632bf2239825bb
  | .two => octets 12 0xd86969bc2d7c6d9990efb04a

/- RFC 9000 sections 5, 6, 8.1.2 and 10.3: endpoint lifecycle names match
the table in the engine. Pending is an application admission decision. -/
inductive Phase where
  | vacant | retry | retrying | pending | active | draining | negotiation | reset
  deriving DecidableEq

/- RFC 9000 sections 5.3, 6.1, 8.1.2 and 10.3: lifecycle signals.
Incoming followed by challenge implements the optional server Retry. -/
inductive Signal where
  | incoming | negotiate | statelessReset | open | challenge | sent | validated
  | accept | reject | peerReset | expire | close
  deriving DecidableEq

/- RFC 9000 sections 5.2, 6.1, 8.1.2, 10.2.2 and 10.3: all lifecycle
transitions. Stale signals have no effect; wire permissions are in Operation. -/
def transition : Phase → Signal → Phase
  | .vacant, .incoming => .pending
  | .vacant, .negotiate => .negotiation
  | .vacant, .statelessReset => .reset
  | .vacant, .open => .active
  | .pending, .challenge => .retry
  | .retry, .sent => .retrying
  | .retrying, .validated => .pending
  | .pending, .accept => .active
  | .active, .peerReset => .draining
  | .pending, .reject | .retry, .expire | .retrying, .expire
  | .pending, .expire | .draining, .expire | .active, .close
  | .draining, .close | .negotiation, .expire | .reset, .expire
  | .negotiation, .sent | .reset, .sent => .vacant
  | state, _ => state

/- RFC 9000 sections 17.2, 17.2.1, 17.2.2, 17.2.5 and 17.3:
parsed routing fields, plus the original datagram. Protected payload stays
opaque. The decoder must establish correspondence of these fields to bytes;
the Retry and negotiation predicates additionally specify their wire image. -/
structure Packet where
  peer : Peer
  bytes : Bytes
  first : Nat
  version : Nat
  destination : Bytes
  source : Bytes
  token : Bytes
  tag : Bytes
  versions : List Nat
  deriving DecidableEq

/- RFC 9000 section 17: every wire element is an octet. -/
def Wire (bytes : Bytes) : Prop := ∀ byte ∈ bytes, byte < 256

/- RFC 9000 sections 17.2 and 17.3: the header form bit. -/
def Long (p : Packet) : Prop := 128 ≤ p.first

/- RFC 9000 section 17.2; RFC 9369 section 3.2: the two type bits. -/
def Kind (p : Packet) : Nat := p.first / 16 % 4

/- RFC 9000 sections 17.2 and 17.3: header invariants for supported versions.
Version negotiation is deliberately outside the twenty byte ID restriction.
The UDP length bound is the engine's admitted datagram domain. -/
def Header (p : Packet) : Prop :=
  Wire p.bytes ∧ Wire p.destination ∧ Wire p.source ∧ p.first < 256 ∧
  p.first / 64 % 2 = 1 ∧ p.bytes ≠ [] ∧ p.bytes.length ≤ 65527 ∧
  p.destination.length ≤ 20 ∧ p.source.length ≤ 20 ∧
  (¬ Long p → p.destination.length = 8 ∧ 21 ≤ p.bytes.length)

/- RFC 9000 sections 5.2.2, 17.2.2 and 14.1; RFC 9369 section 3.2.
The eight byte minimum is for a new client selected destination, not every
Initial routed to an existing connection after a server changes its ID. -/
def Initial (p : Packet) (v : Version) : Prop :=
  Header p ∧ Long p ∧ p.version = versionNumber v ∧ Kind p = initialType v ∧
  1200 ≤ p.bytes.length

/- RFC 9000 section 17.2.5: Retry has no length or packet number field. -/
def retryBody (p : Packet) : Bytes :=
  [p.first] ++ octets 4 p.version ++ [p.destination.length] ++ p.destination ++
    [p.source.length] ++ p.source ++ p.token

/- RFC 9000 section 17.2.5 refers to RFC 9001 section 5.8: the original
destination ID is authenticated as a prefix, not transmitted in the Retry. -/
def retryPseudo (original : Bytes) (p : Packet) : Bytes :=
  [original.length] ++ original ++ retryBody p

/- RFC 9000 sections 8.1.4 and 10.3.2; RFC 9369 section 3.3.3:
relations supplied by cryptographic neighbors. No unforgeability, entropy,
constant time behavior or collision freedom is assumed as a theorem. -/
structure Crypto where
  retryIntegrity : Bytes → Bytes → Bytes → Bytes → Prop
  resetPrf : Bytes → Bytes → Prop

/- RFC 9000 sections 17.2.5.1 and 17.2.5.2: full Retry wire and integrity
conditions. Unused low bits may have any value. -/
def RetryPacket (crypto : Crypto) (v : Version) (original : Bytes) (p : Packet) : Prop :=
  Header p ∧ Long p ∧ p.version = versionNumber v ∧ Kind p = retryType v ∧
  p.source ≠ original ∧ p.token ≠ [] ∧ Wire p.token ∧ p.tag.length = 16 ∧
  p.bytes = retryBody p ++ p.tag ∧
  crypto.retryIntegrity (retryKey v) (retryNonce v) (retryPseudo original p) p.tag

/- RFC 9000 section 17.2.1: zero version, both IDs echoed, every advertised
version supported, no packet number, whole datagram, and invariant ID lengths. -/
def NegotiationPacket (trigger response : Packet) : Prop :=
  response.peer = trigger.peer ∧ 128 ≤ response.first ∧ response.first < 256 ∧
  response.version = 0 ∧ response.destination = trigger.source ∧
  response.source = trigger.destination ∧ response.versions = [1, 0x6b3343cf] ∧
  response.bytes = [response.first] ++ octets 4 0 ++
    [response.destination.length] ++ response.destination ++
    [response.source.length] ++ response.source ++
    response.versions.flatMap (octets 4)

/- RFC 9000 sections 5.1, 5.2, 6.2, 8.1.2, 9 and 10.3:
one connection's endpoint state. Restart retains an accepted client control
packet until the connection neighbor pulls its new Initial parameters. -/
structure Binding where
  conn : Nat
  id : Bytes
  original : Bytes
  initial : Bytes
  remoteId : Bytes
  peer : Peer
  version : Version
  phase : Phase
  client : Bool
  authenticated : Bool
  negotiated : Bool
  retried : Bool
  offered : Bool
  deadline : Nat
  token : Bytes
  received : Option Packet
  sending : Option Packet
  restart : Option Packet
  resetToken : Option (Peer × Bytes)
  resetOffered : Bool

/- RFC 9000 sections 5.1 and 10.3.2: issued is ghost history under one reset
secret; it survives closing and expiry. Restarting an endpoint requires a new
secret. Capacity and admission deadlines are local resource policy (5.2.2). -/
structure State where
  connections : List Binding
  controls : List (Packet × Phase)
  issued : List (Bytes × Nat)
  now : Nat
  capacity : Nat

/- RFC 9000 sections 5.2.2 and 21.2: bounded admission and control storage. -/
def Bound (s : State) : Prop := s.connections.length + s.controls.length ≤ s.capacity

/- RFC 9000 sections 5.1 and 10.3.2: an ID cannot name two connections under
the same reset secret, including connections whose table row was released. -/
def UniqueOwner (history : List (Bytes × Nat)) : Prop :=
  ∀ id a b, (id, a) ∈ history → (id, b) ∈ history → a = b

/- RFC 9000 sections 5.1 and 10.3.2: the engine uses eight byte local IDs.
Freshness is over the entire endpoint lifetime, not just live rows. -/
def Fresh (s : State) (b : Binding) : Prop :=
  (∀ old ∈ s.issued, old.1 ≠ b.id ∧ old.2 ≠ b.conn) ∧ b.id.length = 8 ∧ Wire b.id

/- RFC 9000 section 5.2: local ID lookup precedes the server's original ID
alias. An alias is only for long headers at the original remote address. -/
def Routes (s : State) (p : Packet) (b : Binding) : Prop :=
  b ∈ s.connections ∧
  (p.destination = b.id ∨
    (Long p ∧ b.client = false ∧ p.peer = b.peer ∧ p.destination = b.original ∧
      ∀ other ∈ s.connections, other.id ≠ p.destination))

/- RFC 9000 section 10.3.1: only installed tokens for recently used, unretired
peer IDs may be checked. ResetToken installation is this neighbor contract;
retirement sends none. Address and suffix both participate, regardless of
header form or destination ID. -/
def ResetMatches (b : Binding) (p : Packet) : Prop :=
  b.phase = .active ∧ ∃ token,
    b.resetToken = some (p.peer, token) ∧ token.length = 16 ∧
    token <:+ p.bytes ∧ 21 ≤ p.bytes.length ∧ Wire p.bytes

/- RFC 9000 section 10.3.1: a matching reset cannot be routed as ordinary data. -/
def NoReset (s : State) (p : Packet) : Prop :=
  ∀ b ∈ s.connections, ¬ ResetMatches b p

/- RFC 9000 sections 5.2 and 8.1.2: initial server row before the optional
Retry. These flags and queues are reset on every allocation. -/
def ServerBinding (b : Binding) (p : Packet) : Prop :=
  Initial p b.version ∧ 8 ≤ p.destination.length ∧ p.token = [] ∧
  b.original = p.destination ∧ b.remoteId = p.source ∧ b.peer = p.peer ∧
  b.client = false ∧ b.authenticated = false ∧ b.negotiated = false ∧
  b.offered = false ∧ b.resetToken = none ∧ b.resetOffered = false ∧
  b.sending = none ∧ b.restart = none

/- RFC 9000 sections 8.1.2 and 8.1.4: stateful Retry token validation binds
the token to the version, both IDs and the complete original remote address. -/
def ValidToken (b : Binding) (p : Packet) : Prop :=
  Initial p b.version ∧ p.destination = b.id ∧ p.source = b.remoteId ∧
  p.peer = b.peer ∧ p.token = b.token ∧ b.token.length = 32

/- RFC 9000 sections 5.2 and 9: routing is not packet authentication or path
validation. Servers pass changed peer addresses to the connection neighbor;
clients discard an unknown server address. Receiving cannot migrate the
stored peer or authorize sending on an unvalidated path. -/
def KnownPacket (b : Binding) (p : Packet) : Prop :=
  Header p ∧ (b.client = true → p.peer = b.peer) ∧ b.restart = none ∧
  (Long p → p.version = versionNumber b.version ∧ Kind p ≠ retryType b.version ∧
    (b.client = false ∨ b.authenticated = true → p.source = b.remoteId)) ∧
  (b.client = false → Long p → Kind p = initialType b.version → 1200 ≤ p.bytes.length)

/- RFC 9000 sections 6.2 and 17.2.5.2: authenticated traffic permanently
disables client control restarts; an accepted Retry also excludes negotiation. -/
def CanRestart (b : Binding) : Prop :=
  b.phase = .active ∧ b.client = true ∧ b.authenticated = false ∧
  b.retried = false ∧ b.restart = none

/- RFC 9000 sections 6.2, 17.2.1 and 21.12: negotiation must echo both IDs,
omit the current version and choose a mutually supported version. Multi-version
restart policy is allowed here; authenticated downgrade prevention belongs to
version_information validation in RFC 9369 section 4, outside this endpoint. -/
def ValidNegotiation (b : Binding) (p : Packet) (v : Version) : Prop :=
  CanRestart b ∧ b.negotiated = false ∧ Long p ∧ p.first < 256 ∧
  p.version = 0 ∧ p.destination = b.id ∧ p.source = b.initial ∧ p.peer = b.peer ∧
  p.versions ≠ [] ∧ (∀ version ∈ p.versions, version < 2^32) ∧
  versionNumber b.version ∉ p.versions ∧ versionNumber v ∈ p.versions

/- RFC 9000 sections 5.1 and 17.2.5.3: outbound routing and client Retry
continuation. The connection neighbor additionally owns packet number and
handshake message preservation, anti-amplification and path validation for
opaque application datagrams; these are not endpoint state variables. -/
def SendAllowed (b : Binding) (p : Packet) : Prop :=
  Header p ∧ p.destination = b.remoteId ∧
  (Long p → p.version = versionNumber b.version ∧ p.source = b.id ∧
    Kind p ≠ retryType b.version) ∧
  (b.client = true → Long p → Kind p = initialType b.version →
    1200 ≤ p.bytes.length ∧ (b.retried = true → p.token = b.token))

/- RFC 9000 sections 5.2 and 5.3: update exactly the addressed row. -/
def replace (before after : Binding) (s : State) : State :=
  { s with connections := s.connections.map (fun b => if b.conn = before.conn then after else b) }

/- RFC 9000 sections 5.3 and 10.2.2: release storage, retaining ID history. -/
def remove (b : Binding) (s : State) : State :=
  { s with connections := s.connections.filter (fun c => c.conn != b.conn) }

/- RFC 9000 sections 5.2.2 and 10.2.2: only admission and draining are timed
here. The world supplies a draining deadline at least three current PTOs away. -/
def expire (s : State) (now : Nat) : State :=
  { s with now := max s.now now, connections := s.connections.filter (fun b =>
      !(b.phase ∈ [Phase.retry, .retrying, .pending, .draining] && b.deadline ≤ max s.now now)) }

/- RFC 9000 sections 5.3, 6, 8.1.2 and 10.3: endpoint inputs and pull events,
using the names and payloads of the Rust endpoint's ports. -/
inductive Action where
  | datagram (packet : Packet)
  | open (peer : Peer) (version : Version) (initialId : Bytes)
  | offer (conn : Nat)
  | accept (conn : Nat)
  | reject (conn : Nat)
  | authenticated (conn : Nat)
  | tick (now : Nat)
  | close (conn : Nat)
  | send (conn : Nat) (packet : Packet)
  | deliver (conn : Nat)
  | networkPull (conn : Nat)
  | undecryptable (conn : Nat) (packet : Packet)
  | resetToken (conn : Nat) (peer : Peer) (token : Option Bytes)
  | controlPull
  deriving DecidableEq

/- RFC 9000 sections 5.3, 6, 8.1.2 and 10.3: sends are distinguished from
delivery to the connection neighbor. Ignored consumes an invalid/stale input
or an empty pull without changing state or producing wire output. -/
inductive Observation where
  | consumed | ignored
  | opened (binding : Binding)
  | request (binding : Binding)
  | data (conn : Nat) (packet : Packet)
  | network (conn : Nat) (packet : Packet)
  | retry (conn : Nat) (packet : Packet)
  | versions (packet : Packet)
  | statelessReset (peer : Peer) (bytes : Bytes)
  | restart (conn : Nat) (version : Version) (peerId token : Bytes)
  | peerReset (conn : Nat)

/- RFC 9000 sections 5.2, 6, 8.1.2, 9, 10.3 and 17: enabled operations.
Each constructor specifies the input, all admission guards, the sole output
and the complete state update. Resource/cryptographic failure is handled by
MachineStep, rather than by an unrestricted successful stutter constructor.
The secret is scoped to this endpoint; a deployment sharing it must preserve
the same routing ownership domain (section 21.11). -/
inductive Operation (crypto : Crypto) : State → Action → Observation → State → Prop where
  /- RFC 9000 sections 5.2.2 and 8.1: server admission without Retry. -/
  | admit (s b p) (fresh : Fresh s b)
      (room : s.connections.length + s.controls.length < s.capacity)
      (noReset : NoReset s p) (unrouted : ∀ old, ¬ Routes s p old)
      (unused : ∀ old ∈ s.issued, old.1 ≠ p.destination)
      (initial : ServerBinding b p) (phase : b.phase = .pending)
      (keys : b.initial = b.original) (retried : b.retried = false)
      (held : b.received = some p) (future : s.now < b.deadline) :
      Operation crypto s (.datagram p) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  /- RFC 9000 sections 8.1.2 and 17.2.5.1: one Retry for this attempt. -/
  | admitRetry (s b p) (fresh : Fresh s b)
      (room : s.connections.length + s.controls.length < s.capacity)
      (noReset : NoReset s p) (unrouted : ∀ old, ¬ Routes s p old)
      (unused : ∀ old ∈ s.issued, old.1 ≠ p.destination)
      (initial : ServerBinding b p) (phase : b.phase = .retry)
      (different : b.id ≠ b.original) (keys : b.initial = b.id)
      (retried : b.retried = true) (token : b.token.length = 32 ∧ Wire b.token)
      (held : b.received = none) (future : s.now < b.deadline) :
      Operation crypto s (.datagram p) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  /- RFC 9000 sections 5.3 and 7.2: client opens with a fresh initial ID. -/
  | open (s b) (fresh : Fresh s b)
      (room : s.connections.length + s.controls.length < s.capacity)
      (phase : b.phase = .active) (client : b.client = true)
      (initial : 8 ≤ b.initial.length ∧ b.initial.length ≤ 20 ∧ Wire b.initial)
      (ids : b.original = b.initial ∧ b.remoteId = b.initial)
      (flags : b.authenticated = false ∧ b.retried = false ∧ b.negotiated = false ∧
        b.offered = false ∧ b.resetOffered = false)
      (queues : b.received = none ∧ b.sending = none ∧ b.restart = none ∧ b.resetToken = none) :
      Operation crypto s (.open b.peer b.version b.initial) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  /- RFC 9000 sections 8.1.2 and 17.2.5: token and changed ID are sent once.
  The response is within the unvalidated address amplification budget. -/
  | challenge (s b p) (present : b ∈ s.connections) (waiting : b.phase = .retry)
      (retry : RetryPacket crypto b.version b.original p)
      (ids : p.destination = b.remoteId ∧ p.source = b.id)
      (token : p.token = b.token) (peer : p.peer = b.peer)
      (budget : p.bytes.length ≤ 3 * 1200) :
      Operation crypto s (.networkPull b.conn) (.retry b.conn p)
        (replace b { b with phase := .retrying } s)
  /- RFC 9000 sections 8.1.2 and 8.1.4: validation never returns to Retry. -/
  | validate (s b p deadline) (route : Routes s p b) (noReset : NoReset s p)
      (waiting : b.phase = .retrying) (valid : ValidToken b p)
      (future : s.now < deadline) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with phase := .pending, received := some p, deadline := deadline } s)
  /- RFC 9000 section 5.3: application sees each admission request once. -/
  | offer (s b) (present : b ∈ s.connections) (waiting : b.phase = .pending)
      (fresh : b.offered = false) :
      Operation crypto s (.offer b.conn) (.request b)
        (replace b { b with offered := true } s)
  /- RFC 9000 section 5.3: the client open notification is separate from data. -/
  | opened (s b) (present : b ∈ s.connections) (active : b.phase = .active)
      (client : b.client = true) (fresh : b.offered = false) :
      Operation crypto s (.offer b.conn) (.opened b)
        (replace b { b with offered := true } s)
  /- RFC 9000 sections 5.2.2 and 5.3: only an offered request can be accepted. -/
  | accept (s b) (present : b ∈ s.connections) (waiting : b.phase = .pending)
      (offered : b.offered = true) :
      Operation crypto s (.accept b.conn) .consumed (replace b { b with phase := .active } s)
  /- RFC 9000 section 5.2.2: refusal is local; the endpoint sends no reset. -/
  | reject (s b) (present : b ∈ s.connections) (waiting : b.phase = .pending)
      (offered : b.offered = true) :
      Operation crypto s (.reject b.conn) .consumed (remove b s)
  /- RFC 9000 sections 5.2.2 and 10.2.2: clock never regresses. -/
  | tick (s now) : Operation crypto s (.tick now) .consumed (expire s now)
  /- RFC 9000 sections 5.2, 7.2 and 9: retain one routed datagram, without
  accepting its protected contents or changing the stored network path. -/
  | receive (s b p) (route : Routes s p b) (noReset : NoReset s p)
      (phase : b.phase = .pending ∨ b.phase = .active)
      (valid : KnownPacket b p) (room : b.received = none) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with
          received := some p
          remoteId := if b.client && !b.authenticated && decide (128 ≤ p.first) then p.source else b.remoteId } s)
  /- RFC 9000 sections 5.3 and 5.2: only active bindings deliver data. -/
  | deliver (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.received = some p) (ordinary : b.restart = none) :
      Operation crypto s (.deliver b.conn) (.data b.conn p)
        (replace b { b with received := none } s)
  /- RFC 9000 sections 6.2 and 17.2.5.2: only an unauthenticated client
  accepts Retry, on its original path, at most once, with a nonempty token. -/
  | clientRetry (s b p) (route : Routes s p b) (noReset : NoReset s p)
      (allowed : CanRestart b) (retry : RetryPacket crypto b.version b.initial p)
      (destination : p.destination = b.id) (peer : p.peer = b.peer) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with
          initial := p.source, remoteId := p.source, token := p.token
          retried := true, restart := some p, received := some p, sending := none } s)
  /- RFC 9000 sections 6.2, 17.2.1 and 21.12; RFC 9369 section 4:
  wire negotiation requests a restart, not authenticated version agreement. -/
  | clientNegotiation (s b p v freshId) (route : Routes s p b) (noReset : NoReset s p)
      (valid : ValidNegotiation b p v) (fresh : freshId.length = 8 ∧ Wire freshId) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with
          version := v, original := freshId, initial := freshId
          remoteId := freshId, token := [], negotiated := true, restart := some p
          received := some p, sending := none } s)
  /- RFC 9000 sections 6.2 and 17.2.5.3: notify the neighbor to restart with
  the new version, keys and token. It owns preservation of packet numbers
  and the original cryptographic handshake message across Retry. -/
  | restart (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.restart = some p) :
      Operation crypto s (.deliver b.conn) (.restart b.conn b.version b.remoteId b.token)
        (replace b { b with received := none, restart := none } s)
  /- RFC 9000 sections 6.2 and 17.2.5.2: a successfully processed packet
  prevents subsequent unauthenticated control changes. -/
  | authenticated (s b) (present : b ∈ s.connections) :
      Operation crypto s (.authenticated b.conn) .consumed
        (replace b { b with authenticated := true } s)
  /- RFC 9000 sections 5.3 and 17: bounded outbound queue from the neighbor. -/
  | send (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (room : b.sending = none) (valid : SendAllowed b p) :
      Operation crypto s (.send b.conn p) .consumed
        (replace b { b with sending := some p } s)
  /- RFC 9000 sections 5.3 and 10.3.1: no network data from draining rows. -/
  | sent (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.sending = some p) :
      Operation crypto s (.networkPull b.conn) (.network b.conn p)
        (replace b { b with sending := none } s)
  /- RFC 9000 section 10.3.1: detection precedes ordinary routing, clears
  both queues, and begins draining for at least three current PTOs. -/
  | reset (s b p deadline pto) (present : b ∈ s.connections)
      (valid : ResetMatches b p) (period : 0 < pto ∧ s.now + 3 * pto ≤ deadline) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with
          phase := .draining, received := none, sending := none
          restart := none, deadline := deadline } s)
  /- RFC 9000 section 10.3.1: failed decryption must also check the entire
  datagram suffix, even when its destination routes to another connection. -/
  | undecryptable (s b p conn deadline pto) (present : b ∈ s.connections)
      (valid : ResetMatches b p) (period : 0 < pto ∧ s.now + 3 * pto ≤ deadline) :
      Operation crypto s (.undecryptable conn p) .consumed
        (replace b { b with
          phase := .draining, received := none, sending := none
          restart := none, deadline := deadline } s)
  /- RFC 9000 sections 10.3.1 and 10.3.2: install only a used, unretired
  peer ID's token; none removes it on retirement. Different IDs cannot share
  a reset token. Multiple simultaneous peer tokens are not implemented. -/
  | token (s b peer token) (present : b ∈ s.connections) (active : b.phase = .active)
      (size : ∀ bytes, token = some bytes → bytes.length = 16)
      (unique : ∀ other ∈ s.connections, other.conn ≠ b.conn →
        ∀ bytes, token = some bytes → ∀ remote, other.resetToken ≠ some (remote, bytes)) :
      Operation crypto s (.resetToken b.conn peer token) .consumed
        (replace b { b with resetToken := token.map (fun bytes => (peer, bytes)) } s)
  /- RFC 9000 sections 5.3 and 10.3.1: report reset once without sending. -/
  | reportReset (s b) (present : b ∈ s.connections) (draining : b.phase = .draining)
      (fresh : b.resetOffered = false) :
      Operation crypto s (.deliver b.conn) (.peerReset b.conn)
        (replace b { b with resetOffered := true } s)
  /- RFC 9000 sections 5.3 and 10.2.2: Closed from the connection means its
  close handling has finished; a reset's draining deadline must elapse first. -/
  | close (s b) (present : b ∈ s.connections)
      (phase : b.phase = .active ∨ (b.phase = .draining ∧ b.deadline ≤ s.now)) :
      Operation crypto s (.close b.conn) .consumed (remove b s)
  /- RFC 9000 sections 5.2.2, 6.1 and 17.2.1: no response to version zero,
  supported versions, or too small datagrams. Invariant IDs may reach 255. -/
  | retainNegotiation (s p) (long : Long p) (first : p.first < 256)
      (unknown : p.version ∉ [0, 1, 0x6b3343cf]) (version : p.version < 2^32)
      (large : 1200 ≤ p.bytes.length) (wire : Wire p.bytes ∧ Wire p.destination ∧ Wire p.source)
      (ids : p.destination.length ≤ 255 ∧ p.source.length ≤ 255)
      (noReset : NoReset s p) (unrouted : ∀ b, ¬ Routes s p b)
      (room : s.connections.length + s.controls.length < s.capacity) :
      Operation crypto s (.datagram p) .consumed
        { s with controls := s.controls ++ [(p, .negotiation)] }
  /- RFC 9000 sections 6.1, 17.2.1 and 21.3: one response consumes one
  retained datagram and is within its amplification budget. -/
  | negotiate (s p response) (held : (p, .negotiation) ∈ s.controls)
      (valid : NegotiationPacket p response) (budget : response.bytes.length ≤ 3 * p.bytes.length) :
      Operation crypto s .controlPull (.versions response)
        { s with controls := s.controls.erase (p, .negotiation) }
  /- RFC 9000 sections 10.3, 10.3.3 and 21.11: reset only an issued ID
  with no current routing owner. Never reset a live connection or an unknown
  attacker chosen ID. A short trigger must leave room for a smaller reset. -/
  | retainReset (s p) (short : ¬ Long p) (header : Header p)
      (unrouted : ∀ b, ¬ Routes s p b) (noReset : NoReset s p)
      (issued : ∃ conn, (p.destination, conn) ∈ s.issued) (large : 21 < p.bytes.length)
      (room : s.connections.length + s.controls.length < s.capacity) :
      Operation crypto s (.datagram p) .consumed
        { s with controls := s.controls ++ [(p, .reset)] }
  /- RFC 9000 sections 10.3, 10.3.2 and 10.3.3: short header fixed bits,
  minimum unpredictable prefix, PRF suffix and strict decrease prevent loops. -/
  | statelessReset (s p response token) (held : (p, .reset) ∈ s.controls)
      (prf : crypto.resetPrf p.destination token) (wire : Wire response)
      (size : 21 ≤ response.length) (shrinks : response.length < p.bytes.length)
      (suffix : token <:+ response) (tokenLength : token.length = 16)
      (shortHeader : ∃ first rest, response = first :: rest ∧ 64 ≤ first ∧ first < 128) :
      Operation crypto s .controlPull (.statelessReset p.peer response)
        { s with controls := s.controls.erase (p, .reset) }

/- RFC 9000 sections 5.2 and 5.3: an invalid input, an empty pull, resource
exhaustion or a failed cryptographic operation has no externally visible effect.
There is no arbitrary drop alternative when an operation is enabled. -/
inductive MachineStep (crypto : Crypto) : State → Action → Observation → State → Prop where
  | perform : Operation crypto s action observation after →
      MachineStep crypto s action observation after
  | ignored (disabled : ¬ ∃ observation after, Operation crypto s action observation after) :
      MachineStep crypto s action .ignored s

/- RFC 9000 sections 5.2 and 5.3: enabled means a real operation exists,
not merely that an ignored input can be consumed. -/
def Enabled (crypto : Crypto) (s : State) (action : Action) : Prop :=
  ∃ observation after, Operation crypto s action observation after

/- RFC 9000 sections 5.2 and 10.3.2: initially no connection or ID exists. -/
def initialState (capacity : Nat) : State :=
  { connections := [], controls := [], issued := [], now := 0, capacity := capacity }

/- RFC 9000 section 5.2: all state/signal pairs have a lifecycle result. -/
theorem lifecycle_total (phase : Phase) (signal : Signal) :
    ∃ after, transition phase signal = after := ⟨_, rfl⟩

/- RFC 9000 section 5.2: every input has an effect or is consumed as disabled.
The negative premise prevents ignoring an enabled mandatory operation. -/
theorem machine_total (crypto : Crypto) (s : State) (action : Action) :
    ∃ observation after, MachineStep crypto s action observation after := by
  classical
  by_cases enabled : Enabled crypto s action
  · obtain ⟨observation, after, edge⟩ := enabled
    exact ⟨observation, after, .perform edge⟩
  · exact ⟨.ignored, s, .ignored enabled⟩

/- RFC 9000 sections 5.2.2 and 21.2: empty storage is within its bound. -/
theorem initially_bounded (capacity : Nat) : Bound (initialState capacity) := by
  simp [Bound, initialState]

/- RFC 9000 sections 5.1 and 10.3.2: empty issuance history has unique owners. -/
theorem initially_unique (capacity : Nat) : UniqueOwner (initialState capacity).issued := by
  simp [UniqueOwner, initialState]

/- RFC 9000 sections 5.2.2 and 21.2: every operation preserves capacity,
including control packets sharing storage with admissions. -/
theorem operation_bounded (edge : Operation crypto s action observation after)
    (bound : Bound s) : Bound after := by
  cases edge <;>
    simp only [Bound, replace, remove, expire, List.length_map, List.length_append,
      List.length_singleton] at * <;>
    first
    | assumption
    | omega
    | exact Nat.le_trans (Nat.add_le_add_right (List.length_filter_le ..) _) bound
    | exact Nat.le_trans (Nat.add_le_add_left (List.length_erase_le ..) _) bound

/- RFC 9000 sections 5.2.2 and 21.2: ignored inputs consume no storage. -/
theorem machine_bounded (edge : MachineStep crypto s action observation after)
    (bound : Bound s) : Bound after := by
  cases edge with
  | perform edge => exact operation_bounded edge bound
  | ignored _ => exact bound

/- RFC 9000 sections 5.1 and 10.3.2: a fresh issue cannot change an ID's owner. -/
theorem fresh_preserves_owner (owners : UniqueOwner s.issued) (fresh : Fresh s b) :
    UniqueOwner (s.issued ++ [(b.id, b.conn)]) := by
  intro identifier a c ha hc
  simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at ha hc
  rcases ha with ha | ha
  · rcases hc with hc | hc
    · exact owners identifier a c ha hc
    · exact False.elim ((fresh.1 (identifier, a) ha).1 hc.1)
  · rcases hc with hc | hc
    · exact False.elim ((fresh.1 (identifier, c) hc).1 ha.1)
    · exact ha.2.trans hc.2.symm

/- RFC 9000 sections 5.1 and 10.3.2: every operation preserves unique owners. -/
theorem operation_owners (edge : Operation crypto s action observation after)
    (owners : UniqueOwner s.issued) : UniqueOwner after.issued := by
  cases edge <;> first | exact fresh_preserves_owner owners ‹Fresh _ _› | exact owners

/- RFC 9000 sections 5.1 and 10.3.2: ignored inputs cannot rebind an ID. -/
theorem machine_owners (edge : MachineStep crypto s action observation after)
    (owners : UniqueOwner s.issued) : UniqueOwner after.issued := by
  cases edge with
  | perform edge => exact operation_owners edge owners
  | ignored _ => exact owners

/- RFC 9000 section 10.3.2: expiry and close never forget issued IDs. -/
theorem history_retained (edge : MachineStep crypto s action observation after) :
    ∀ item ∈ s.issued, item ∈ after.issued := by
  cases edge with
  | ignored _ => exact fun _ member => member
  | perform edge =>
    cases edge <;> intro item member <;>
      first | exact List.mem_append_left _ member | exact member

/- RFC 9000 section 5.2: updating a row replaces every matching key and
leaves other keys alone. This lemma does not assume distinct table keys. -/
theorem replacement_lookup (member : b ∈ (replace before after s).connections)
    (key : b.conn = before.conn) : b = after := by
  obtain ⟨old, _, image⟩ := List.mem_map.mp member
  by_cases same : old.conn = before.conn
  · simpa [same] using image.symm
  · simp only [ite_eq_right same] at image
    subst b
    exact False.elim (same key)

/- RFC 9000 sections 10.2.2 and 10.3.1: draining never returns to active. -/
theorem draining_lifecycle (signal : Signal) :
    transition .draining signal = .draining ∨ transition .draining signal = .vacant := by
  cases signal <;> simp [transition]

/- RFC 9000 section 8.1.2: processing the returned Retry token cannot
challenge again. Only refusing, accepting or expiring can leave pending. -/
theorem validated_not_retry :
    transition (transition .retrying .validated) .sent = .pending := rfl

/- RFC 9000 section 10.3.1: no row for a draining connection can emit data
or Retry. The premise says all rows for the key are draining. -/
theorem draining_silent
    (draining : ∀ b ∈ s.connections, b.conn = conn → b.phase = .draining)
    (edge : MachineStep crypto s (.networkPull conn) observation after) :
    observation = .ignored := by
  cases edge with
  | ignored _ => rfl
  | perform edge =>
    cases edge with
    | challenge b _ present waiting _ _ _ _ _ =>
      have phase := draining b present rfl
      simp [phase] at waiting
    | sent b _ present active _ =>
      have phase := draining b present rfl
      simp [phase] at active

/- RFC 9000 section 17.2.1: pulling one retained negotiation trigger removes
one reservation, so it cannot generate multiple replies without another input. -/
theorem control_consumed (edge : Operation crypto s .controlPull observation after) :
    after.controls.length + 1 = s.controls.length := by
  cases edge <;>
    simp only [List.length_erase_of_mem ‹_ ∈ s.controls›] <;>
    have positive := List.length_pos_of_mem ‹_ ∈ s.controls› <;> omega

end QuicEndpointSpec
