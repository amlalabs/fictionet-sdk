import Std

namespace QuicEndpointSpec

/- RFC 9000 sections 5.2 and 5.3: this is the endpoint at one UDP socket,
including both client and server roles. Active means handed to a connection,
not handshake complete. Vacant is absence from the table. Negotiation and
reset reserve control rows. All definitions below are specifications,
independent of any translation of an implementation.

Scope. The endpoint owns what RFC 9000 assigns to datagram routing:
- the wire image of the routing fields (17.2, 17.2.1, 17.2.2, 17.2.5, 17.3);
- routing by local ID and the server's alias for the client's original
  destination ID (5.2, 5.2.1, 5.2.2, 7.2);
- server admission, address validation tokens and the optional Retry
  (8.1, 8.1.2, 8.1.3, 8.1.4, 14.1, 17.2.5);
- the client's Retry and Version Negotiation handling, including abandoning
  the attempt when no offered version is supported, and the single change
  of destination ID on the first server Initial (6.2, 7.2, 17.2.5.2;
  RFC 9368 section 2.1);
- the destination ID the endpoint sends to, which the neighbor changes when
  it processes the peer's NEW_CONNECTION_ID frames (5.1.1, 5.1.2, 19.15);
- Version Negotiation responses, only in server mode (5.2.2, 6.1, 17.2.1;
  RFC 9368 section 2.1);
- address validation tokens: kind, client address, version, expiry and
  replay limits, and the client's rule that a Retry token is never used for
  a later connection (8.1.1, 8.1.3, 8.1.4; RFC 9369 section 5);
- checking the peer's connection ID and Version Information transport
  parameters (7.3, 18.2; RFC 9368 section 4; RFC 9369 section 4);
- stateless reset detection, draining, and reset generation, including
  after the endpoint lost state, since the reset key is static (10.2, 10.3).
  How long draining lasts is a SHOULD (10.2: "These states SHOULD persist
  for at least three times the current PTO interval"), so any draining
  deadline is permitted;
- the 1200-byte rules for every datagram carrying an Initial packet, at
  any position among the coalesced packets (14.1, 12.2);
- counting the bytes received from each remote address on each connection,
  processed or discarded (8.1, 9.3);
- version 2 constants (RFC 9369 section 3).

Obligations on the connection neighbor, stated where they are used:
- packet protection, frames and recovery (RFC 9002);
- reporting the outcome of every packet it is handed before an
  unauthenticated row takes another datagram (`authenticated` or `failed`),
  so the client rules of 6.2, 7.2 and 17.2.5.2 apply from the moment a
  server packet is processed;
- path validation, migration and the per-address anti-amplification limit,
  using the validated flag and the per-address byte counts the endpoint
  reports (8.1, 9.3);
- the peer IDs it switches to: an ID the peer issued in NEW_CONNECTION_ID
  and has not asked to retire, stopping use of every ID below an increased
  Retire Prior To (5.1.2), never reusing an ID on a new path (9.5);
- the set of peer reset tokens it installs: only tokens for peer IDs it has
  used and not retired, on addresses it has recently sent to (10.3.1);
- a server expands every UDP datagram carrying an ack-eliciting Initial to
  at least 1200 bytes (14.1); the endpoint cannot see which packets are
  ack-eliciting, so it does not check this;
- a client discards, or closes with PROTOCOL_VIOLATION on, a server Initial
  with a non-empty token (17.2.2); either choice is allowed there;
- encoding and decoding the transport parameters (18.2). The values are
  the endpoint's: the neighbor sends the connection ID parameters `sentIds`
  gives (7.3) and Version Information that `SentVersionInfo` allows (RFC
  9369 section 4: an endpoint that supports version 2 "MUST send, process,
  and validate" version_information), and reports the peer's decoded
  parameters (`peerParameters`) before it completes the handshake. The
  endpoint checks them: the connection ID parameters against the IDs it
  used and received (7.3: "Endpoints MUST validate that received transport
  parameters match received connection ID values"), the four server-only
  parameters from a client and the preferred_address rules on a client
  (18.2), and Version Information against the version
  in use and, after a Version Negotiation packet, against the client's own
  version selection (RFC 9368 section 4). On failure it names the error
  the neighbor closes with (`IdError`, `VersionInfoError`). Until the
  check passes the neighbor completes no handshake and uses no other peer
  ID (`peerId`). A client Initial from an attacker cannot otherwise be told
  apart, since Initial keys are public (7.3: "an attacker cannot influence
  the choice of connection ID for a successful connection").

Left out, with reasons:
- local connection ID rotation (NEW_CONNECTION_ID that this endpoint issues,
  5.1.1): each connection keeps one local ID for its life. Supplying more is
  a SHOULD ("An endpoint SHOULD ensure that its peer has a sufficient number
  of available and unused connection IDs"). The cost is migration: the peer
  "MUST NOT reuse a connection ID when sending from more than one local
  address" (9.5) and "each new local address used for a probe requires a
  previously unused connection ID" (9.1), so with one local ID the peer can
  neither probe a new path nor migrate on purpose (9.2). Only a path change
  the peer did not start, such as NAT rebinding, still reaches the
  connection (9.3, 9.5). The peer's IDs are handled (see Scope);
- zero-length local connection IDs (5.1, 5.2.1): a static-key reset design
  "cannot provide a zero-length connection ID" and "MUST either use the
  same connection ID length for all connections or encode the length"
  (10.3.2). This endpoint uses one fixed length; eight bytes is its own
  choice, not an RFC number;
- compatible version negotiation (RFC 9368 section 2.3, a server MAY; RFC
  9369 section 4: endpoints with both versions "SHOULD support compatible
  version negotiation"): this server answers in the client's version, and
  this client lists only its Chosen Version in Available Versions, which
  RFC 9368 section 2.3 allows ("the client can disable compatible version
  negotiation by only including the Chosen Version in the Available
  Versions field"). So a client drops server long headers of another
  version (`KnownPacket`) without losing a connection a server could have
  switched;
- buffering 0-RTT before its Initial (5.2.2, a MAY);
- routing coalesced packets (12.2): the endpoint routes a datagram by its
  first packet and the neighbor processes the rest. The endpoint splits
  the long header packets by their Length fields only to find every
  Initial a datagram carries (`InitialIn`);
- sending CONNECTION_REFUSED on refusal (5.2.2) and INVALID_TOKEN after a
  bad Retry token (8.1.2): both are SHOULDs that need a protected Initial,
  which only the neighbor can build; this endpoint takes the RFC's other
  permitted choice, discarding (8.1.2: "The server can discard such a
  packet and allow the client to time out");
- using preferred_address and ECN (9.6, 13.4): connection-level features.
  The endpoint still checks a received preferred_address (18.2). -/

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

/- RFC 9000 section 16: a variable-length integer. The two high bits give
the length 2^k; non-minimal encodings are allowed ("Values do not need to be
encoded on the minimum number of bytes necessary"). -/
def VarInt (value : Nat) (encoding : Bytes) : Prop :=
  ∃ k, k < 4 ∧ value < 2 ^ (8 * 2 ^ k - 2) ∧
    encoding = octets (2 ^ k) (k * 2 ^ (8 * 2 ^ k - 2) + value)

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

/- RFC 9000 sections 5, 6, 8.1.2 and 10.3: per-row endpoint phase.
Retry and retrying are the optional server Retry (8.1.2); pending is the
application's admission decision (5.2.2); draining follows a stateless
reset (10.3.1); abandoned is a client attempt given up after a Version
Negotiation packet with no supported version (6.2; RFC 9368 section 2.1). -/
inductive Phase where
  | vacant | retry | retrying | pending | active | draining | abandoned
  | negotiation | reset
  deriving DecidableEq

/- RFC 9000 sections 6.3 and 15: reserved versions follow 0x?a?a?a?a
("Versions that follow the pattern 0x?a?a?a?a are reserved"). -/
def Reserved (v : Nat) : Prop :=
  v < 2 ^ 32 ∧ v % 16 = 10 ∧ v / 256 % 16 = 10 ∧ v / 65536 % 16 = 10 ∧
    v / 16777216 % 16 = 10

/- RFC 9000 sections 17.2, 17.2.1, 17.2.2, 17.2.5 and 17.3: routing fields
and the original datagram. Protected payload stays opaque. `Parsed` below
ties every field to the bytes. -/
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

/- RFC 9000 section 17.2; RFC 9369 section 3.2: an Initial of a supported
version. -/
def InitialKind (p : Packet) : Prop :=
  ∃ v, p.version = versionNumber v ∧ Kind p = initialType v

/- RFC 9000 section 17.2.5; RFC 9369 section 3.2: a Retry of a supported
version. -/
def RetryKind (p : Packet) : Prop :=
  ∃ v, p.version = versionNumber v ∧ Kind p = retryType v

/- RFC 9000 section 17.2 and RFC 8999 section 5.1: the version-independent
long header prefix: first byte, 32-bit version, then each connection ID
preceded by its 8-bit length. -/
def longImage (p : Packet) : Bytes :=
  [p.first] ++ octets 4 p.version ++ [p.destination.length] ++ p.destination ++
    [p.source.length] ++ p.source

/- RFC 9000 sections 17.2, 17.2.1, 17.2.2, 17.2.5 and 17.3; RFC 8999:
the parse relation from datagram bytes to routing fields. `shortLength` is
the destination ID length of short headers, which the header does not carry
(17.3): the local ID length for received packets, the peer's ID length for
sent ones.
- Long headers: the invariant prefix, then by type:
  Version Negotiation (version 0): a list of 32-bit versions (17.2.1);
  Initial: a variable-length Token Length, the token, then the rest (17.2.2);
  Retry: the token, then a 16-byte integrity tag (17.2.5);
  other types and unknown versions: no token, tag or version list.
- Short headers: the first byte, then the destination ID (17.3). -/
def Parsed (shortLength : Nat) (p : Packet) : Prop :=
  Wire p.bytes ∧ p.bytes.head? = some p.first ∧
  (Long p →
    p.version < 2 ^ 32 ∧ p.destination.length ≤ 255 ∧ p.source.length ≤ 255 ∧
    ∃ rest, p.bytes = longImage p ++ rest ∧
      (p.version = 0 → p.token = [] ∧ p.tag = [] ∧
        (∀ v ∈ p.versions, v < 2 ^ 32) ∧ rest = p.versions.flatMap (octets 4)) ∧
      (InitialKind p → p.tag = [] ∧ p.versions = [] ∧
        ∃ length body, VarInt p.token.length length ∧ rest = length ++ p.token ++ body) ∧
      (RetryKind p → p.versions = [] ∧ p.tag.length = 16 ∧ rest = p.token ++ p.tag) ∧
      (p.version ≠ 0 → ¬ InitialKind p → ¬ RetryKind p →
        p.token = [] ∧ p.tag = [] ∧ p.versions = [])) ∧
  (¬ Long p →
    p.version = 0 ∧ p.source = [] ∧ p.token = [] ∧ p.tag = [] ∧ p.versions = [] ∧
    p.destination.length = shortLength ∧ ∃ rest, p.bytes = [p.first] ++ p.destination ++ rest)

/- RFC 9000 sections 12.2, 17.2, 17.2.2, 17.2.3 and 17.2.4: a long header
packet of a supported version that carries a Length field (Initial, 0-RTT
or Handshake), taken whole from the front of a datagram. `span` is the
invariant prefix, for an Initial the Token Length and token, then the
Length field and the bytes it counts ("the length of the remainder of the
packet (that is, the Packet Number and Payload fields) in bytes"). Only
the fields of `q` are used, not `q.bytes`. -/
def LengthDelimited (q : Packet) (span : Bytes) : Prop :=
  Long q ∧ q.first < 256 ∧ q.destination.length ≤ 255 ∧ q.source.length ≤ 255 ∧
  (∃ v, q.version = versionNumber v ∧ Kind q ≠ retryType v) ∧
  ∃ (tokenField lengthField : Bytes) (length : Nat) (body : Bytes),
    (InitialKind q → ∃ n, VarInt q.token.length n ∧ tokenField = n ++ q.token) ∧
    (¬ InitialKind q → tokenField = []) ∧
    VarInt length lengthField ∧ body.length = length ∧
    span = longImage q ++ tokenField ++ lengthField ++ body

/- RFC 9000 sections 12.2 and 14.1: `InitialIn bytes q` holds when the
datagram `bytes` carries the Initial packet `q` at any position. Coalesced
packets are found by walking the Length fields of the long header packets at
the front ("Initial packets can even be coalesced with invalid packets");
a short header packet has no Length field and runs to the end of the
datagram, so no Initial follows it. -/
inductive InitialIn : Bytes → Packet → Prop where
  | here (q span rest) (delimited : LengthDelimited q span) (initial : InitialKind q) :
      InitialIn (span ++ rest) q
  | later (q r span rest) (delimited : LengthDelimited r span) (tail : InitialIn rest q) :
      InitialIn (span ++ rest) q

/- RFC 9000 section 14.1: a UDP datagram carrying an Initial packet, either
as its first packet or coalesced after others. -/
def CarriesInitial (p : Packet) : Prop :=
  (Long p ∧ InitialKind p) ∨ ∃ q, InitialIn p.bytes q

/- RFC 9000 sections 17.2 and 17.3: header invariants for supported versions.
Version negotiation is deliberately outside the twenty byte ID restriction
(17.2: "Endpoints that receive a version 1 long header with a value larger
than 20 MUST drop the packet"). The UDP bound is the admitted datagram
domain; short headers under 21 bytes are never valid (10.3). -/
def Header (p : Packet) : Prop :=
  Wire p.bytes ∧ Wire p.destination ∧ Wire p.source ∧ p.first < 256 ∧
  p.first / 64 % 2 = 1 ∧ p.bytes ≠ [] ∧ p.bytes.length ≤ 65527 ∧
  p.destination.length ≤ 20 ∧ p.source.length ≤ 20 ∧
  (¬ Long p → 21 ≤ p.bytes.length)

/- RFC 9000 sections 5.2.2, 17.2.2 and 14.1; RFC 9369 section 3.2.
The eight byte minimum is for a new client selected destination, not every
Initial routed to an existing connection after a server changes its ID. -/
def Initial (p : Packet) (v : Version) : Prop :=
  Header p ∧ Long p ∧ p.version = versionNumber v ∧ Kind p = initialType v ∧
  1200 ≤ p.bytes.length

/- RFC 9000 section 17.2.5: Retry has no length or packet number field. -/
def retryBody (p : Packet) : Bytes :=
  longImage p ++ p.token

/- RFC 9000 section 17.2.5 refers to RFC 9001 section 5.8: the original
destination ID is authenticated as a prefix, not transmitted in the Retry. -/
def retryPseudo (original : Bytes) (p : Packet) : Bytes :=
  [original.length] ++ original ++ retryBody p

/- RFC 9000 sections 8.1.3, 8.1.4, 10.3.1 and 10.3.2; RFC 9369 section
3.3.3: what the cryptographic neighbor supplies.
- `retryIntegrity key nonce pseudo tag`: the AEAD tag of RFC 9001 5.8.
- `resetToken id`: the stateless reset token for a local ID, one function of
  the static key and the ID (10.3.2: "generating the proof using a
  pseudorandom function that takes a static key and the connection ID"),
  so the token advertised for an ID and the token ending a later reset for
  it are the same value.
  Distinct eight byte local IDs get distinct tokens (10.3.2: "The same
  stateless reset token MUST NOT be used for multiple connection IDs").
- `addressToken peer version now token`: validation, at time `now`, of an
  address validation token the server issued in NEW_TOKEN for a connection
  of `version` (8.1.3, 8.1.4). `tokenOrigin` is the version a token was
  issued from; a token is never valid for another version (RFC 9369
  section 5: "Servers MUST validate the originating version of any session
  ticket or token and not accept one issued from a different version").
- `tokenKind`: how a token was provided to the client (8.1.1: "A token
  sent in a NEW_TOKEN frame or a Retry packet MUST be constructed in a way
  that allows the server to identify how it was provided to a client").
  `addressToken` accepts only NEW_TOKEN tokens, and every Retry token the
  server issues reads as a Retry token, so a Retry token presented later
  never validates an address through `addressToken`.
- `tokenAddress`: the client IP address a NEW_TOKEN token was issued to
  (8.1.4: "Tokens sent in NEW_TOKEN frames MUST include information that
  allows the server to verify that the client IP address has not changed
  from when the token was issued"). The address counts as validated only
  when it matches; a token from a changed address may still let the server
  skip Retry, but "the server MUST adhere to the anti-amplification limit"
  (8.1.4), so it leaves the address unvalidated (`ServerBinding`).
- `tokenReuse`: how many times the server accepts one NEW_TOKEN token (8.1.4:
  "servers MUST ensure that replay of tokens is prevented or limited"); one
  prevents replay, a larger bound limits it, and zero means the server
  accepts no NEW_TOKEN token.
- `equalToken`: the reset-token comparison (10.3.1).
The three secrecy MUSTs are named obligations over predicates the
cryptographic model interprets; this functional model has no adversary or
timing, so it can only name them:
- 8.1.4 and 10.3.2: "MUST be difficult to guess" (`Guessable`);
- 10.3.1: "MUST perform the comparison without leaking information about
  the value of the token" (`LeakFree`). -/
inductive TokenKind where
  | retry | newToken
  deriving DecidableEq

/- RFC 9000 sections 8.1.1, 8.1.3, 8.1.4, 10.3.1 and 10.3.2: see above. -/
structure Crypto where
  retryIntegrity : Bytes → Bytes → Bytes → Bytes → Prop
  resetToken : Bytes → Bytes
  resetTokenSize : ∀ id, (resetToken id).length = 16 ∧ Wire (resetToken id)
  resetTokenDistinct : ∀ a b, a.length = 8 → b.length = 8 → Wire a → Wire b →
    resetToken a = resetToken b → a = b
  addressToken : Peer → Version → Nat → Bytes → Bool
  tokenOrigin : Bytes → Option Version
  addressTokenVersion : ∀ peer v now token,
    addressToken peer v now token = true → tokenOrigin token = some v
  tokenKind : Bytes → Option TokenKind
  addressTokenKind : ∀ peer v now token,
    addressToken peer v now token = true → tokenKind token = some .newToken
  tokenAddress : Bytes → Option Bytes
  tokenReuse : Nat
  equalToken : Bytes → Bytes → Bool
  equalTokenCorrect : ∀ a b, equalToken a b = true ↔ a = b
  Guessable : Bytes → Prop
  resetTokenSecret : ∀ id, ¬ Guessable (resetToken id)
  LeakFree : (Bytes → Bytes → Bool) → Prop
  equalTokenLeakFree : LeakFree equalToken

/- RFC 9000 sections 17.2.5.1 and 17.2.5.2: full Retry wire and integrity
conditions. Unused low bits may have any value. -/
def RetryPacket (crypto : Crypto) (v : Version) (original : Bytes) (p : Packet) : Prop :=
  Header p ∧ Long p ∧ p.version = versionNumber v ∧ Kind p = retryType v ∧
  p.source ≠ original ∧ p.token ≠ [] ∧ Wire p.token ∧ p.tag.length = 16 ∧
  p.bytes = retryBody p ++ p.tag ∧
  crypto.retryIntegrity (retryKey v) (retryNonce v) (retryPseudo original p) p.tag

/- RFC 9000 sections 6.3 and 17.2.1; RFC 9368 section 2.1: zero version,
both IDs echoed, both versions this endpoint supports listed, in any order,
with any number of reserved versions added ("The server MAY add reserved
versions ... in Supported Version fields"), no packet number, whole
datagram, and invariant ID lengths. -/
def NegotiationPacket (trigger response : Packet) : Prop :=
  response.peer = trigger.peer ∧ 128 ≤ response.first ∧ response.first < 256 ∧
  response.version = 0 ∧ response.destination = trigger.source ∧
  response.source = trigger.destination ∧
  1 ∈ response.versions ∧ 0x6b3343cf ∈ response.versions ∧
  (∀ v ∈ response.versions, v = 1 ∨ v = 0x6b3343cf ∨ Reserved v) ∧
  response.bytes = [response.first] ++ octets 4 0 ++
    [response.destination.length] ++ response.destination ++
    [response.source.length] ++ response.source ++
    response.versions.flatMap (octets 4)

/- RFC 9000 sections 5.1, 5.2, 6.2, 7.2, 8.1, 9 and 10.3: one connection's
endpoint state.
- `restart` retains an accepted client control packet until the connection
  neighbor pulls its new Initial parameters.
- `delivered` is ghost history: the packets handed to the neighbor since the
  last restart, so a reported successful processing names a real packet.
- `validated`: the server has validated the client's address with a token
  (8.1.2, 8.1.3).
- `remoteId`: the peer's Source Connection ID from the handshake, which long
  headers must keep carrying (7.2); `sendId`: the destination ID currently
  used for sending, the same until the neighbor switches to an ID from the
  peer's NEW_CONNECTION_ID (5.1.2).
- `processing`: a packet was handed to the neighbor while the row was
  unauthenticated and its outcome is not yet reported.
- `attributed`, `reported`: per remote address, bytes of every datagram
  routed to this row from it, processed or discarded, and the total last
  reported to the neighbor (8.1: the limit is on "data received from that
  address"; 9.3 applies it to a new peer address).
- `resetTokens`: the peer's reset tokens with their remote addresses
  (10.3.1).
- `paramsChecked`: the peer's connection ID and Version Information
  transport parameters passed the checks of 7.3 and RFC 9368 section 4. -/
structure Binding where
  conn : Nat
  id : Bytes
  original : Bytes
  initial : Bytes
  remoteId : Bytes
  sendId : Bytes
  processing : Bool
  peer : Peer
  version : Version
  phase : Phase
  client : Bool
  authenticated : Bool
  negotiated : Bool
  retried : Bool
  offered : Bool
  validated : Bool
  deadline : Nat
  token : Bytes
  received : Option Packet
  sending : Option Packet
  restart : Option Packet
  delivered : List Packet
  attributed : Peer → Nat
  reported : Peer → Nat
  resetTokens : List (Peer × Bytes)
  resetOffered : Bool
  paramsChecked : Bool

/- RFC 9000 section 8.1: add a datagram's bytes to its remote address. -/
def addBytes (counts : Peer → Nat) (peer : Peer) (n : Nat) : Peer → Nat :=
  fun q => if q = peer then counts q + n else counts q

/- RFC 9000 section 6.2; RFC 9368 sections 2.1 and 4: the client's choice
of version from a list of versions. The RFC leaves the policy to the client
("it SHALL select a mutually supported version"), so any policy is allowed,
but the downgrade check must use the same one ("the client would have
selected the same version if it received a Version Negotiation packet that
listed the versions in the server's Available Versions field, plus the
Negotiated Version"). It picks a listed version, and finds one whenever any
supported version is listed. -/
structure Selection where
  select : List Nat → Option Version
  listed : ∀ l v, select l = some v → versionNumber v ∈ l
  complete : ∀ l, select l = none → ∀ v, versionNumber v ∉ l

/- RFC 9000 sections 5.1, 8.1.4 and 10.3.2: `issued` is ghost history of
every local ID under the static reset key, across endpoint restarts that
keep the key (10.3.2: "An endpoint that loses state can use the same method
to generate a valid stateless reset token"); it survives closing and expiry,
and only constrains ID choice, never a datagram's handling. `listening` is
server mode: only a server admits connections or sends Version Negotiation
(5.2.1, RFC 9368 section 2.1). `tokenUses` lists each accepted NEW_TOKEN
token once per use (8.1.4). `retryTokens` is ghost history of every token
this client accepted in a Retry, which it never opens a later connection
with (8.1.3). `selection` is the client's version choice from a Version
Negotiation list (RFC 9368 sections 2.1 and 4). `jointTokens issuer server`
is the client's knowledge that the server `issuer` and the server `server`
jointly manage address validation tokens (8.1.3). Capacity and admission
deadlines are local resource policy (5.2.2). -/
structure State where
  connections : List Binding
  controls : List (Packet × Phase)
  issued : List (Bytes × Nat)
  now : Nat
  capacity : Nat
  listening : Bool
  tokenUses : List Bytes
  retryTokens : List Bytes
  selection : Selection
  jointTokens : Bytes → Bytes → Prop

/- RFC 9000 sections 5.2.2 and 21.2: bounded admission and control storage. -/
def Bound (s : State) : Prop := s.connections.length + s.controls.length ≤ s.capacity

/- RFC 9000 sections 5.1 and 10.3.2: an ID cannot name two connections under
the same reset secret, including connections whose table row was released. -/
def UniqueOwner (history : List (Bytes × Nat)) : Prop :=
  ∀ id a b, (id, a) ∈ history → (id, b) ∈ history → a = b

/- RFC 9000 sections 5.1 and 10.3.2: the endpoint uses one fixed local ID
length ("MUST either use the same connection ID length for all
connections"); eight bytes is this endpoint's choice. Freshness is over
the entire endpoint lifetime, not just live rows. -/
def Fresh (s : State) (b : Binding) : Prop :=
  (∀ old ∈ s.issued, old.1 ≠ b.id ∧ old.2 ≠ b.conn) ∧ b.id.length = 8 ∧ Wire b.id

/- RFC 9000 section 5.2: local ID lookup precedes the server's original ID
alias. An alias is only for long headers at the original remote address. -/
def Routes (s : State) (p : Packet) (b : Binding) : Prop :=
  b ∈ s.connections ∧
  (p.destination = b.id ∨
    (Long p ∧ b.client = false ∧ p.peer = b.peer ∧ p.destination = b.original ∧
      ∀ other ∈ s.connections, other.id ≠ p.destination))

/- RFC 9000 section 10.3.1: "comparing the last 16 bytes of the datagram
with all stateless reset tokens associated with the remote address on which
the datagram was received", regardless of header form ("endpoints MUST treat
any packet ending in a valid stateless reset token as a Stateless Reset",
10.3). Only active rows hold tokens worth checking; a datagram shorter than
21 bytes is never a reset (10.3). -/
def resetHit (crypto : Crypto) (b : Binding) (p : Packet) : Bool :=
  b.phase == .active && decide (21 ≤ p.bytes.length) &&
    b.resetTokens.any (fun entry =>
      entry.1 == p.peer && crypto.equalToken entry.2 (p.bytes.drop (p.bytes.length - 16)))

/- RFC 9000 section 10.3.1: a matching reset cannot be routed as ordinary data. -/
def NoReset (crypto : Crypto) (s : State) (p : Packet) : Prop :=
  ∀ b ∈ s.connections, resetHit crypto b p = false

/- RFC 9000 sections 5.2, 8.1, 8.1.2 and 8.1.3: initial server row before
the optional Retry. These flags and queues are reset on every allocation.
A token in the Initial is validated (8.1.3: "it MUST attempt to validate the
token"); an invalid or absent token leaves the address unvalidated (RFC 9369
section 5: "results in the client address remaining unverified"), it never
causes a discard. A token is valid only for this version, at this time and
within its reuse limit, and only for the client IP address it was issued to
(8.1.4; RFC 9369 section 5); `addressToken` accepts only NEW_TOKEN tokens
(8.1.1). The token reaches the deciding application in `received`. -/
def ServerBinding (crypto : Crypto) (s : State) (b : Binding) (p : Packet) : Prop :=
  Initial p b.version ∧ Parsed 8 p ∧ 8 ≤ p.destination.length ∧
  b.original = p.destination ∧ b.remoteId = p.source ∧ b.sendId = p.source ∧
  b.peer = p.peer ∧ b.processing = false ∧
  b.client = false ∧ b.authenticated = false ∧ b.negotiated = false ∧
  b.offered = false ∧ b.resetTokens = [] ∧ b.resetOffered = false ∧
  b.sending = none ∧ b.restart = none ∧ b.delivered = [] ∧
  b.validated = (!p.token.isEmpty && crypto.addressToken p.peer b.version s.now p.token &&
    decide (crypto.tokenAddress p.token = some p.peer.address) &&
    decide (s.tokenUses.count p.token < crypto.tokenReuse)) ∧ b.paramsChecked = false ∧
  b.attributed = addBytes (fun _ => 0) p.peer p.bytes.length ∧
  b.reported = (fun _ => 0)

/- RFC 9000 section 8.1.4: an accepted NEW_TOKEN token uses up one reuse. -/
def spend (b : Binding) (p : Packet) (uses : List Bytes) : List Bytes :=
  if b.validated then uses ++ [p.token] else uses

/- RFC 9000 sections 8.1.2 and 8.1.4: stateful Retry token validation binds
the token to the version, both IDs and the complete original remote address. -/
def ValidToken (b : Binding) (p : Packet) : Prop :=
  Initial p b.version ∧ Parsed 8 p ∧ p.destination = b.id ∧ p.source = b.remoteId ∧
  p.peer = b.peer ∧ p.token = b.token ∧ b.token.length = 32

/- RFC 9000 sections 5.2, 5.2.1, 7.2 and 9: routing is not packet
authentication or path validation. Servers pass changed peer addresses to the
connection neighbor; clients discard an unknown server address. A client
discards packets of a version other than the one it selected (5.2.1). Once
the first server Initial is processed, packets with another Source
Connection ID are discarded (7.2); the server's remote ID is fixed from the
first Initial at admission. Receiving changes no routing state. A server
drops a datagram under 1200 bytes that carries an Initial anywhere in it
(14.1: "A server MUST discard an Initial packet that is carried in a UDP
datagram with a payload that is smaller than" 1200 bytes). -/
def KnownPacket (b : Binding) (p : Packet) : Prop :=
  Header p ∧ Parsed 8 p ∧ (b.client = true → p.peer = b.peer) ∧ b.restart = none ∧
  (Long p → p.version = versionNumber b.version ∧ Kind p ≠ retryType b.version ∧
    (b.client = false ∨ b.authenticated = true → p.source = b.remoteId)) ∧
  (b.client = false → CarriesInitial p → 1200 ≤ p.bytes.length)

/- RFC 9000 sections 6.2 and 17.2.5.2: authenticated traffic permanently
disables client control restarts; an accepted Retry also excludes
negotiation. While a delivered server packet awaits its outcome, the client
takes no control packet: if that packet is processed successfully, "a client
MUST discard any Version Negotiation packet if it has received and
successfully processed any other packet" and "MUST discard any subsequent
Retry packets" (17.2.5.2). -/
def CanRestart (b : Binding) : Prop :=
  b.phase = .active ∧ b.client = true ∧ b.authenticated = false ∧
  b.processing = false ∧ b.retried = false ∧ b.restart = none

/- RFC 9000 sections 6.2, 17.2.1 and 21.12; RFC 9368 sections 2.1 and 4:
negotiation must echo both IDs, omit the current version and choose a
mutually supported version by the client's selection policy. -/
def ValidNegotiation (selection : Selection) (b : Binding) (p : Packet) (v : Version) : Prop :=
  CanRestart b ∧ b.negotiated = false ∧ Parsed 8 p ∧ Long p ∧ p.first < 256 ∧
  p.version = 0 ∧ p.destination = b.id ∧ p.source = b.initial ∧ p.peer = b.peer ∧
  p.versions ≠ [] ∧ (∀ version ∈ p.versions, version < 2^32) ∧
  versionNumber b.version ∉ p.versions ∧ selection.select p.versions = some v

/- RFC 9000 section 6.2; RFC 9368 section 2.1: a Version Negotiation packet
that passes the same checks but lists no version this client supports ends
the attempt ("If it doesn't find one, it SHALL abort the connection
attempt"; 6.2: "the client MUST abandon the current connection attempt"). -/
def UnsupportedNegotiation (b : Binding) (p : Packet) : Prop :=
  CanRestart b ∧ b.negotiated = false ∧ Parsed 8 p ∧ Long p ∧ p.first < 256 ∧
  p.version = 0 ∧ p.destination = b.id ∧ p.source = b.initial ∧ p.peer = b.peer ∧
  (∀ version ∈ p.versions, version < 2^32) ∧
  ∀ v, versionNumber v ∉ p.versions

/- RFC 9000 sections 5.1, 5.1.2, 7.2, 8.1.3, 17.2.2 and 17.2.5.3: outbound
routing to the current destination ID. Server Initials carry an empty token
(17.2.2: "Initial packets sent by the server MUST set the Token Length field
to 0"). Every client Initial carries the row's token: the NEW_TOKEN token
given at open, or the Retry token that replaced it (8.1.3: "The client MUST
include the token in all Initial packets it sends, unless a Retry replaces
the token with a newer one"; 17.2.5.3). Both token rules hold for every
Initial in the datagram, coalesced ones included. A client datagram carrying
any Initial is at least 1200 bytes (14.1: "A client MUST expand the payload
of all UDP datagrams carrying Initial packets to at least" 1200 bytes). The
connection neighbor owns packet numbers, handshake message preservation,
the 1200 byte expansion of server datagrams with ack-eliciting Initials
(14.1), anti-amplification and path validation. -/
def SendAllowed (b : Binding) (p : Packet) : Prop :=
  Header p ∧ Parsed b.sendId.length p ∧ p.destination = b.sendId ∧
  (Long p → p.version = versionNumber b.version ∧ p.source = b.id ∧
    Kind p ≠ retryType b.version) ∧
  (b.client = false → Long p → Kind p = initialType b.version → p.token = []) ∧
  (b.client = false → ∀ q, InitialIn p.bytes q → q.token = []) ∧
  (b.client = true → CarriesInitial p → 1200 ≤ p.bytes.length) ∧
  (b.client = true → Long p → Kind p = initialType b.version → p.token = b.token) ∧
  (b.client = true → ∀ q, InitialIn p.bytes q → q.token = b.token)

/- RFC 9000 sections 7.3, 18.2 and 20.1; RFC 9368 section 4: the transport
errors these checks close with. -/
inductive TransportError where
  | transportParameter | protocolViolation | versionNegotiation
  deriving DecidableEq

/- RFC 9000 sections 7.3 and 18.2: the three connection ID transport
parameters and the other two server-only parameters, each absent (`none`)
or present. `statelessReset` is the stateless_reset_token value;
`preferredAddress` is the Connection ID field of a preferred_address
parameter, the only part of it the endpoint checks (18.2). -/
structure TransportIds where
  originalDestination : Option Bytes
  initialSource : Option Bytes
  retrySource : Option Bytes
  statelessReset : Option Bytes
  preferredAddress : Option Bytes
  deriving DecidableEq

/- RFC 9000 section 7.3: what this side sends. "Each endpoint includes the
value of the Source Connection ID field from the first Initial packet it
sent in the initial_source_connection_id transport parameter", which is the
local ID for both roles (`SendAllowed`). "A server includes the Destination
Connection ID field from the first Initial packet it received from the
client in the original_destination_connection_id transport parameter" (the
one before any Retry), and "If it sends a Retry packet, a server also
includes the Source Connection ID field from the Retry packet in the
retry_source_connection_id transport parameter", which is its local ID
(`challenge`). A client sends none of the server-only parameters (18.2: "A
client MUST NOT include any server-only transport parameter"). A server
"MAY" send stateless_reset_token (18.2); this server sends the token for its
local ID, the one `offer` hands over, so the peer can detect a reset of the
handshake ID (10.3). It sends no preferred_address (see the header). -/
def sentIds (crypto : Crypto) (b : Binding) : TransportIds :=
  if b.client then
    { originalDestination := none, initialSource := some b.id, retrySource := none
      statelessReset := none, preferredAddress := none }
  else
    { originalDestination := some b.original, initialSource := some b.id
      retrySource := if b.retried then some b.id else none
      statelessReset := some (crypto.resetToken b.id), preferredAddress := none }

/- RFC 9000 section 7.3: the server's retry_source_connection_id a client
expects: the Source Connection ID of the Retry it accepted, absent without
one. `clientRetry` stores that ID in `initial`. -/
def expectedRetrySource (b : Binding) : Option Bytes :=
  if b.retried then some b.initial else none

/- RFC 9000 section 7.3: "An endpoint MUST treat the absence of the
initial_source_connection_id transport parameter from either endpoint or
the absence of the original_destination_connection_id transport parameter
from the server as a connection error of type TRANSPORT_PARAMETER_ERROR". -/
def IdsMissing (b : Binding) (t : TransportIds) : Prop :=
  t.initialSource = none ∨ (b.client = true ∧ t.originalDestination = none)

/- RFC 9000 section 18.2: the cases that require TRANSPORT_PARAMETER_ERROR.
- A server receives a server-only parameter: "A client MUST NOT include any
  server-only transport parameter: original_destination_connection_id,
  preferred_address, retry_source_connection_id, or stateless_reset_token.
  A server MUST treat receipt of any of these transport parameters as a
  connection error of type TRANSPORT_PARAMETER_ERROR."
- A client receives a preferred_address that breaks its rules: "A server
  that chooses a zero-length connection ID MUST NOT provide a preferred
  address. Similarly, a server MUST NOT include a zero-length connection ID
  in this transport parameter. A client MUST treat a violation of these
  requirements as a connection error of type TRANSPORT_PARAMETER_ERROR."
  The server's chosen ID is `remoteId`, its Initial Source Connection ID. -/
def IdsForbidden (b : Binding) (t : TransportIds) : Prop :=
  (b.client = false ∧ (t.originalDestination ≠ none ∨ t.retrySource ≠ none ∨
    t.statelessReset ≠ none ∨ t.preferredAddress ≠ none)) ∨
  (b.client = true ∧ ∃ id, t.preferredAddress = some id ∧ (b.remoteId = [] ∨ id = []))

/- RFC 9000 section 7.3: the cases that are "a connection error of type
TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION": a present value that
differs from the ID in the corresponding Initial field, a missing
retry_source_connection_id after a Retry, or one present without a Retry.
The peer's Initial Source Connection ID is `remoteId`: for a server the
client's, fixed at admission; for a client the server's, taken from the
first server Initial it processed (`authenticated`). -/
def IdsMismatch (b : Binding) (t : TransportIds) : Prop :=
  (∃ x, t.initialSource = some x ∧ x ≠ b.remoteId) ∨
  (b.client = true ∧ ((∃ x, t.originalDestination = some x ∧ x ≠ b.original) ∨
    t.retrySource ≠ expectedRetrySource b))

/- RFC 9000 section 7.3: "Endpoints MUST validate that received transport
parameters match received connection ID values." -/
def IdsValid (b : Binding) (t : TransportIds) : Prop :=
  ¬ IdsMissing b t ∧ ¬ IdsForbidden b t ∧ ¬ IdsMismatch b t

/- RFC 9000 sections 7.3 and 18.2: the permitted error for invalid
connection ID parameters. Absence, server-only parameters at a server and
an invalid preferred_address at a client require TRANSPORT_PARAMETER_ERROR;
the other mismatches allow either code. -/
def IdError (b : Binding) (t : TransportIds) (code : TransportError) : Prop :=
  ((IdsMissing b t ∨ IdsForbidden b t) ∧ code = .transportParameter) ∨
  (¬ IdsMissing b t ∧ ¬ IdsForbidden b t ∧ IdsMismatch b t ∧
    (code = .transportParameter ∨ code = .protocolViolation))

/- RFC 9368 section 3: the peer's version_information transport parameter,
as decoded by the neighbor: absent, malformed ("too short or if its length
is not divisible by four"), or a Chosen Version and Available Versions. -/
inductive VersionInfoField where
  | missing | malformed
  | present (chosen : Nat) (available : List Nat)
  deriving DecidableEq

/- RFC 9368 section 3; RFC 9369 section 4: the Version Information this
side may send. Chosen Version is the version in use. A server's Available
Versions are "all the Fully Deployed Versions of this server deployment",
here 1 and 0x6b3343cf. A client's list "MUST" include the Chosen Version;
this client lists only it, which disables compatible negotiation (RFC 9368
section 2.3; see the header). Either side "MAY" add reserved versions. -/
def SentVersionInfo (b : Binding) : VersionInfoField → Prop
  | .present chosen available =>
      chosen = versionNumber b.version ∧
      (if b.client then available = [versionNumber b.version]
       else 1 ∈ available ∧ 0x6b3343cf ∈ available ∧
         ∀ v ∈ available, v = 1 ∨ v = 0x6b3343cf ∨ Reserved v)
  | _ => False

/- RFC 9368 section 4: "If that leads to a parsing failure ... the endpoint
MUST close the connection". "If an endpoint receives a Chosen Version equal
to zero, or any Available Version equal to zero, it MUST treat it as a
parsing failure. If a server receives Version Information where the Chosen
Version is not included in Available Versions, it MUST treat it as a parsing
failure." -/
def VersionInfoMalformed (b : Binding) : VersionInfoField → Prop
  | .malformed => True
  | .present chosen available =>
      chosen = 0 ∨ 0 ∈ available ∨ (b.client = false ∧ chosen ∉ available)
  | .missing => False

/- RFC 9368 section 4: the cases that require a version negotiation error.
Server: "the server MUST validate that the client's Chosen Version matches
the version in use for the connection". Client: "If a client receives
Version Information where the server's Chosen Version was not sent by the
client as part of its Available Versions" (this client sent only its own);
after acting on a Version Negotiation packet, a missing Version Information,
an empty Available Versions, or a server list from which the client "would
have selected a different version". The Negotiated Version is the version
in use, since neither side switches compatibly. -/
def VersionDowngrade (selection : Selection) (b : Binding) : VersionInfoField → Prop
  | .present chosen available =>
      if b.client then
        chosen ≠ versionNumber b.version ∨
        (b.negotiated = true ∧ (available = [] ∨
          selection.select (available ++ [versionNumber b.version]) ≠ some b.version))
      else chosen ≠ versionNumber b.version
  | .missing => b.client = true ∧ b.negotiated = true
  | .malformed => False

/- RFC 9368 section 4; RFC 9369 section 3: the permitted error for invalid
Version Information. A parsing failure "MUST use a transport error of type
TRANSPORT_PARAMETER_ERROR" for version 1, and version 2 implements version
1 "Except for a few differences", none of them error codes; a downgrade
closes with VERSION_NEGOTIATION_ERROR. -/
def VersionInfoError (selection : Selection) (b : Binding) (info : VersionInfoField)
    (code : TransportError) : Prop :=
  (VersionInfoMalformed b info ∧ code = .transportParameter) ∨
  (¬ VersionInfoMalformed b info ∧ VersionDowngrade selection b info ∧
    code = .versionNegotiation)

/- RFC 9368 section 4: a missing Version Information is allowed where no
downgrade check needs it ("Servers MAY complete the handshake even if the
Version Information is missing. Clients MUST NOT complete the handshake if
they are reacting to a Version Negotiation packet and the Version
Information is missing, but MAY do so otherwise"); completing is permitted,
so closing with a version negotiation error is permitted too. -/
def VersionInfoOptionalClose (b : Binding) (info : VersionInfoField) : Prop :=
  info = .missing ∧ (b.client = false ∨ b.negotiated = false)

/- RFC 9368 section 4: Version Information that passes every check. -/
def VersionInfoValid (selection : Selection) (b : Binding) (info : VersionInfoField) : Prop :=
  ¬ VersionInfoMalformed b info ∧ ¬ VersionDowngrade selection b info

/- RFC 9000 sections 5.2 and 5.3: update exactly the addressed row. -/
def replace (before after : Binding) (s : State) : State :=
  { s with connections := s.connections.map (fun b => if b.conn = before.conn then after else b) }

/- RFC 9000 sections 5.3 and 10.2.2: release storage, retaining ID history. -/
def remove (b : Binding) (s : State) : State :=
  { s with connections := s.connections.filter (fun c => c.conn != b.conn) }

/- RFC 9000 sections 10.2.2 and 10.3.1: every row whose token the datagram
ends in enters draining ("the endpoint MUST enter the draining period and not
send any further packets on this connection"), with its own deadline. -/
def drainReset (crypto : Crypto) (p : Packet) (deadline : Nat → Nat) (s : State) : State :=
  { s with connections := s.connections.map (fun b =>
      if resetHit crypto b p then
        { b with phase := .draining, received := none, sending := none
                 restart := none, deadline := deadline b.conn }
      else b) }

/- RFC 9000 sections 5.2.2 and 10.2.2: only admission and draining are timed
here. -/
def expire (s : State) (now : Nat) : State :=
  { s with now := max s.now now, connections := s.connections.filter (fun b =>
      !(b.phase ∈ [Phase.retry, .retrying, .pending, .draining] && b.deadline ≤ max s.now now)) }

/- RFC 9000 sections 5.3, 6, 8.1, 8.1.2 and 10.3: endpoint inputs and pull
events. -/
inductive Action where
  | datagram (packet : Packet)
  | open (peer : Peer) (version : Version) (initialId : Bytes) (token : Bytes)
      (tokenVersion : Version) (server tokenServer : Bytes)
  | offer (conn : Nat)
  | accept (conn : Nat)
  | reject (conn : Nat)
  | authenticated (conn : Nat) (packet : Packet)
  | failed (conn : Nat) (packet : Packet)
  | peerId (conn : Nat) (id : Bytes)
  | tick (now : Nat)
  | close (conn : Nat)
  | send (conn : Nat) (packet : Packet)
  | deliver (conn : Nat)
  | networkPull (conn : Nat)
  | undecryptable (conn : Nat) (packet : Packet)
  | resetTokens (conn : Nat) (tokens : List (Peer × Bytes))
  | peerParameters (conn : Nat) (ids : TransportIds) (info : VersionInfoField)
  | controlPull
  deriving DecidableEq

/- RFC 9000 sections 5.3, 6, 8.1, 8.1.2 and 10.3: sends are distinguished
from delivery to the connection neighbor. A server's request carries the
stateless_reset_token transport parameter value for the connection's ID
(18.2). `closeConnection` tells the neighbor to close with that transport
error (7.3; RFC 9368 section 4). Ignored consumes an invalid input or an empty pull without changing
routing state or producing wire output. -/
inductive Observation where
  | consumed | ignored
  | opened (binding : Binding)
  | request (binding : Binding) (resetToken : Bytes)
  | data (conn : Nat) (packet : Packet)
  | bytes (conn : Nat) (peer : Peer) (total : Nat)
  | network (conn : Nat) (packet : Packet)
  | retry (conn : Nat) (packet : Packet)
  | versions (packet : Packet)
  | statelessReset (peer : Peer) (bytes : Bytes)
  | restart (conn : Nat) (version : Version) (peerId token : Bytes) (negotiated : Bool)
  | peerReset (conn : Nat)
  | abandoned (conn : Nat)
  | closeConnection (conn : Nat) (error : TransportError)

/- RFC 9000 sections 5.2, 6, 7.2, 8.1, 9, 10.3 and 17: enabled operations.
Each constructor specifies the input, all admission guards, the sole output
and the complete state update. The secret is scoped to this endpoint; a
deployment sharing it must preserve the same routing ownership domain
(section 21.11). -/
inductive Operation (crypto : Crypto) : State → Action → Observation → State → Prop where
  /- RFC 9000 sections 5.2.2, 8.1 and 8.1.3: server admission without Retry,
  with or without an address validation token. -/
  | admit (s b p) (listening : s.listening = true) (fresh : Fresh s b)
      (room : s.connections.length + s.controls.length < s.capacity)
      (noReset : NoReset crypto s p) (unrouted : ∀ old, ¬ Routes s p old)
      (unused : ∀ old ∈ s.issued, old.1 ≠ p.destination)
      (initial : ServerBinding crypto s b p) (phase : b.phase = .pending)
      (keys : b.initial = b.original) (retried : b.retried = false)
      (held : b.received = some p) (future : s.now < b.deadline) :
      Operation crypto s (.datagram p) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)]
                 tokenUses := spend b p s.tokenUses }
  /- RFC 9000 sections 8.1.2, 8.1.3 and 17.2.5.1: a Retry in response to
  this datagram, only for an address not already validated by a token
  (8.1.3: "If the token is invalid, then the server SHOULD proceed as if the
  client did not have a validated address, including potentially sending a
  Retry packet"). The Retry token is unguessable (8.1.4) and reads as a
  Retry token (8.1.1). -/
  | admitRetry (s b p) (listening : s.listening = true) (fresh : Fresh s b)
      (room : s.connections.length + s.controls.length < s.capacity)
      (noReset : NoReset crypto s p) (unrouted : ∀ old, ¬ Routes s p old)
      (unused : ∀ old ∈ s.issued, old.1 ≠ p.destination)
      (initial : ServerBinding crypto s b p) (phase : b.phase = .retry)
      (unvalidated : b.validated = false)
      (different : b.id ≠ b.original) (keys : b.initial = b.id)
      (retried : b.retried = true)
      (token : b.token.length = 32 ∧ Wire b.token ∧ ¬ crypto.Guessable b.token ∧
        crypto.tokenKind b.token = some .retry)
      (held : b.received = none) (future : s.now < b.deadline) :
      Operation crypto s (.datagram p) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  /- RFC 9000 sections 5.3, 7.2 and 8.1.3; RFC 9369 section 5: client opens
  with a fresh initial ID and, optionally, a NEW_TOKEN token from an earlier
  connection of the same version ("Clients MUST NOT use a session ticket or
  token from a QUIC version 1 connection to initiate a QUIC version 2
  connection, or vice versa"). Never a token this client accepted in a Retry
  (8.1.3: "The client MUST NOT use the token provided in a Retry for future
  connections"; "a token obtained in a Retry packet MUST be used immediately
  during the connection attempt and cannot be used in subsequent connection
  attempts"). The token is applicable to the server: `server` names the
  server this client connects to and `tokenServer` the server that issued
  the token, and they are the same server or the client knows they share
  tokens (8.1.3: "A client MUST NOT include a token that is not applicable
  to the server that it is connecting to, unless the client has the
  knowledge that the server that issued the token and the server the client
  is connecting to are jointly managing the tokens"). -/
  | open (s b tokenVersion server tokenServer) (fresh : Fresh s b)
      (room : s.connections.length + s.controls.length < s.capacity)
      (phase : b.phase = .active) (client : b.client = true)
      (initial : 8 ≤ b.initial.length ∧ b.initial.length ≤ 20 ∧ Wire b.initial)
      (ids : b.original = b.initial ∧ b.remoteId = b.initial ∧ b.sendId = b.initial)
      (tokenFrom : b.token = [] ∨ tokenVersion = b.version) (tokenWire : Wire b.token)
      (notRetry : b.token ∉ s.retryTokens)
      (applicable : b.token = [] ∨ tokenServer = server ∨ s.jointTokens tokenServer server)
      (flags : b.authenticated = false ∧ b.retried = false ∧ b.negotiated = false ∧
        b.offered = false ∧ b.resetOffered = false ∧ b.validated = false ∧
        b.processing = false ∧ b.paramsChecked = false)
      (queues : b.received = none ∧ b.sending = none ∧ b.restart = none ∧
        b.resetTokens = [] ∧ b.delivered = [])
      (counts : b.attributed = (fun _ => 0) ∧ b.reported = (fun _ => 0)) :
      Operation crypto s
        (.open b.peer b.version b.initial b.token tokenVersion server tokenServer) .consumed
        { s with connections := s.connections ++ [b], issued := s.issued ++ [(b.id, b.conn)] }
  /- RFC 9000 sections 8.1, 8.1.2 and 17.2.5: token and changed ID are sent
  once per triggering datagram, within three times the bytes received from
  the unvalidated address. -/
  | challenge (s b p) (present : b ∈ s.connections) (waiting : b.phase = .retry)
      (retry : RetryPacket crypto b.version b.original p)
      (ids : p.destination = b.remoteId ∧ p.source = b.id)
      (token : p.token = b.token) (peer : p.peer = b.peer)
      (budget : p.bytes.length ≤ 3 * b.attributed b.peer) :
      Operation crypto s (.networkPull b.conn) (.retry b.conn p)
        (replace b { b with phase := .retrying } s)
  /- RFC 9000 section 17.2.5.1: "A server can send multiple Retry packets as
  it receives Initial or 0-RTT packets. A server MUST NOT send more than one
  Retry packet in response to a single UDP datagram." A client Initial that
  still carries the original destination ID (its Retry was lost) may arm one
  more Retry; `challenge` then sends it and disarms. -/
  | retryAgain (s b p) (route : Routes s p b) (noReset : NoReset crypto s p)
      (waiting : b.phase = .retrying) (initial : Initial p b.version) (parsed : Parsed 8 p)
      (original : p.destination = b.original) (source : p.source = b.remoteId)
      (peer : p.peer = b.peer) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with phase := .retry
                            attributed := addBytes b.attributed p.peer p.bytes.length } s)
  /- RFC 9000 section 17.2.5.1: sending another Retry is optional ("can");
  the server may instead discard such an Initial and count its bytes. -/
  | retryDiscard (s b p) (route : Routes s p b) (noReset : NoReset crypto s p)
      (waiting : b.phase = .retrying) (initial : Initial p b.version) (parsed : Parsed 8 p)
      (original : p.destination = b.original) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with attributed := addBytes b.attributed p.peer p.bytes.length } s)
  /- RFC 9000 sections 8.1.2 and 8.1.4: a valid Retry token validates the
  address; validation never returns to Retry. -/
  | validate (s b p deadline) (route : Routes s p b) (noReset : NoReset crypto s p)
      (waiting : b.phase = .retrying) (valid : ValidToken b p)
      (future : s.now < deadline) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with phase := .pending, received := some p, deadline := deadline
                            validated := true, attributed := addBytes b.attributed p.peer p.bytes.length } s)
  /- RFC 9000 sections 5.3 and 18.2: the application sees each admission
  request once, with the reset token the server advertises for this ID. -/
  | offer (s b) (present : b ∈ s.connections) (waiting : b.phase = .pending)
      (fresh : b.offered = false) :
      Operation crypto s (.offer b.conn) (.request b (crypto.resetToken b.id))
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
  /- RFC 9000 section 5.2.2: refusal removes the row and sends nothing. The
  RFC's CONNECTION_REFUSED close is a SHOULD that needs a protected Initial;
  this endpoint does not send it (see the header). -/
  | reject (s b) (present : b ∈ s.connections) (waiting : b.phase = .pending)
      (offered : b.offered = true) :
      Operation crypto s (.reject b.conn) .consumed (remove b s)
  /- RFC 9000 sections 5.2.2 and 10.2.2: clock never regresses. -/
  | tick (s now) : Operation crypto s (.tick now) .consumed (expire s now)
  /- RFC 9000 sections 5.2, 7.2, 8.1 and 9: retain one routed datagram and
  count its bytes, without accepting its protected contents or changing the
  stored path or remote ID. An unauthenticated row takes nothing while the
  outcome of a delivered packet is outstanding (see `CanRestart`). -/
  | receive (s b p) (route : Routes s p b) (noReset : NoReset crypto s p)
      (phase : b.phase = .pending ∨ b.phase = .active)
      (valid : KnownPacket b p) (room : b.received = none)
      (settled : b.processing = false) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with received := some p
                            attributed := addBytes b.attributed p.peer p.bytes.length } s)
  /- RFC 9000 sections 5.3 and 5.2: only active bindings deliver data. A
  packet handed over before authentication awaits its reported outcome. -/
  | deliver (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.received = some p) (ordinary : b.restart = none) :
      Operation crypto s (.deliver b.conn) (.data b.conn p)
        (replace b { b with received := none, delivered := b.delivered ++ [p]
                            processing := !b.authenticated } s)
  /- RFC 9000 sections 8.1 and 9.3: the neighbor learns every byte received
  from each remote address, including bytes of datagrams the endpoint
  discarded. -/
  | reportBytes (s b peer) (present : b ∈ s.connections) (active : b.phase = .active)
      (unreported : b.reported peer < b.attributed peer) :
      Operation crypto s (.deliver b.conn) (.bytes b.conn peer (b.attributed peer))
        (replace b { b with reported := fun q => if q = peer then b.attributed peer
                                                 else b.reported q } s)
  /- RFC 9000 sections 6.2, 7.2 and 17.2.5.2: only an unauthenticated client
  accepts Retry, on its original path, at most once, with a nonempty token.
  This is the first of the two destination ID changes 7.2 allows. The token
  joins the Retry token history that `open` refuses (8.1.3). -/
  | clientRetry (s b p) (route : Routes s p b) (noReset : NoReset crypto s p)
      (parsed : Parsed 8 p)
      (allowed : CanRestart b) (retry : RetryPacket crypto b.version b.initial p)
      (destination : p.destination = b.id) (peer : p.peer = b.peer) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with
          initial := p.source, remoteId := p.source, sendId := p.source, token := p.token
          retried := true, restart := some p, received := some p, sending := none
          delivered := [], attributed := addBytes b.attributed p.peer p.bytes.length }
          { s with retryTokens := s.retryTokens ++ [p.token] })
  /- RFC 9000 sections 6.2, 17.2.1 and 21.12: wire negotiation starts a new
  connection attempt with the chosen version and fresh IDs. The new
  Destination Connection ID has the same bounds as at `open` (7.2: "This
  Destination Connection ID MUST be at least 8 bytes in length"; 17.2:
  at most 20 in version 1). A token from the first version is not carried
  over (RFC 9369 section 5). -/
  | clientNegotiation (s b p v freshId) (route : Routes s p b) (noReset : NoReset crypto s p)
      (valid : ValidNegotiation s.selection b p v)
      (fresh : 8 ≤ freshId.length ∧ freshId.length ≤ 20 ∧ Wire freshId) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with
          version := v, original := freshId, initial := freshId
          remoteId := freshId, sendId := freshId, token := [], negotiated := true
          restart := some p, received := some p, sending := none, delivered := []
          attributed := addBytes b.attributed p.peer p.bytes.length } s)
  /- RFC 9000 section 6.2; RFC 9368 section 2.1: a Version Negotiation packet
  offering no supported version abandons the attempt. The row sends nothing
  more and reports the abandonment. -/
  | clientAbandon (s b p) (route : Routes s p b) (noReset : NoReset crypto s p)
      (valid : UnsupportedNegotiation b p) :
      Operation crypto s (.datagram p) .consumed
        (replace b { b with phase := .abandoned, received := none, sending := none
                            restart := none
                            attributed := addBytes b.attributed p.peer p.bytes.length } s)
  /- RFC 9000 section 6.2: the neighbor learns that the attempt is over, and
  the row is released. -/
  | reportAbandon (s b) (present : b ∈ s.connections) (abandoned : b.phase = .abandoned) :
      Operation crypto s (.deliver b.conn) (.abandoned b.conn) (remove b s)
  /- RFC 9000 sections 6.2 and 17.2.5.3; RFC 9368 section 4: notify the
  neighbor to restart with the new version, keys and token, and whether this
  attempt followed a Version Negotiation packet, which the client's
  downgrade checks need. The neighbor owns preservation of packet numbers
  and the original cryptographic handshake message across Retry. -/
  | restart (s b p) (present : b ∈ s.connections) (active : b.phase = .active)
      (held : b.restart = some p) :
      Operation crypto s (.deliver b.conn)
        (.restart b.conn b.version b.remoteId b.token b.negotiated)
        (replace b { b with received := none, restart := none } s)
  /- RFC 9000 sections 5.2, 6.2, 7.2 and 17.2.5.2: the neighbor reports a
  delivered packet it processed successfully. This disables later
  unauthenticated restarts. For a client, the first such packet is the
  server's first valid Initial, and its Source Connection ID becomes the
  destination ID ("A client MUST change the Destination Connection ID it uses
  for sending packets in response to only the first received Initial or Retry
  packet"). Taking the ID only after successful processing means an invalid
  Initial changes nothing, so there is nothing to revert (5.2). -/
  | authenticated (s b p) (present : b ∈ s.connections) (seen : p ∈ b.delivered)
      (first : b.client = true → b.authenticated = false → Long p ∧ InitialKind p) :
      Operation crypto s (.authenticated b.conn p) .consumed
        (replace b { b with
          authenticated := true, processing := false
          remoteId := if b.client && !b.authenticated then p.source else b.remoteId
          sendId := if b.client && !b.authenticated then p.source else b.sendId } s)
  /- RFC 9000 section 5.2: a client's delivered packet failed processing;
  nothing was taken from it, so the client goes on waiting for the server. -/
  | failedClient (s b p) (present : b ∈ s.connections) (client : b.client = true)
      (seen : p ∈ b.delivered) (outstanding : b.processing = true) :
      Operation crypto s (.failed b.conn p) .consumed
        (replace b { b with processing := false } s)
  /- RFC 9000 section 5.2: the server created this row and took the remote
  ID from an Initial before decrypting it. If a packet fails processing
  before any succeeded, the row is released, fully reverting what the
  Initial changed ("or fully revert any changes made during that
  processing"); a later Initial from the real client is admitted afresh. -/
  | failedServer (s b p) (present : b ∈ s.connections) (server : b.client = false)
      (seen : p ∈ b.delivered) (unauthenticated : b.authenticated = false)
      (outstanding : b.processing = true) :
      Operation crypto s (.failed b.conn p) .consumed (remove b s)
  /- RFC 9000 sections 5.1.2 and 19.15: after the handshake, the neighbor
  switches the destination ID to one the peer issued in NEW_CONNECTION_ID,
  as Retire Prior To requires ("the peer MUST stop using the corresponding
  connection IDs"). IDs are 1 to 20 bytes (19.15: "Values less than 1 and
  greater than 20 are invalid"), and a peer that uses a zero-length ID
  issues no others (19.15: "An endpoint that is sending packets with a
  zero-length Destination Connection ID MUST treat receipt of a
  NEW_CONNECTION_ID frame as a connection error"). The handshake ID kept in
  `remoteId` still checks long headers (7.2). NEW_CONNECTION_ID arrives in
  1-RTT packets, after the handshake, so the peer's connection ID parameters
  have passed the check of 7.3 by then. -/
  | peerId (s b id) (present : b ∈ s.connections) (active : b.phase = .active)
      (authenticated : b.authenticated = true) (checked : b.paramsChecked = true)
      (nonzero : b.sendId ≠ [])
      (length : 1 ≤ id.length ∧ id.length ≤ 20) (wire : Wire id) :
      Operation crypto s (.peerId b.conn id) .consumed
        (replace b { b with sendId := id } s)
  /- RFC 9000 sections 7.3 and 7.4; RFC 9368 section 4: the neighbor reports
  the peer's decoded transport parameters once, before it completes the
  handshake. A client reports them after the server's first Initial was
  processed, since they arrive in the server's Handshake packets and are
  checked against that Initial's Source Connection ID. Parameters that pass
  every check are accepted. -/
  | parametersAccepted (s b ids info) (present : b ∈ s.connections)
      (active : b.phase = .active) (unchecked : b.paramsChecked = false)
      (ready : b.client = true → b.authenticated = true)
      (idsValid : IdsValid b ids) (infoValid : VersionInfoValid s.selection b info) :
      Operation crypto s (.peerParameters b.conn ids info) .consumed
        (replace b { b with paramsChecked := true } s)
  /- RFC 9000 sections 7.3 and 18.2; RFC 9368 section 4: a failed check
  names the transport error the neighbor closes with. When several rules
  fail, any one of their errors meets the RFC; a missing Version
  Information that no check needs may still end the connection. -/
  | parametersRejected (s b ids info code) (present : b ∈ s.connections)
      (active : b.phase = .active) (unchecked : b.paramsChecked = false)
      (ready : b.client = true → b.authenticated = true)
      (failed : IdError b ids code ∨ VersionInfoError s.selection b info code ∨
        (IdsValid b ids ∧ VersionInfoOptionalClose b info ∧ code = .versionNegotiation)) :
      Operation crypto s (.peerParameters b.conn ids info) (.closeConnection b.conn code) s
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
  /- RFC 9000 sections 10.2 and 10.3.1: detection precedes ordinary routing
  (the comparison "can be performed for every inbound datagram"), and every
  matching row enters draining (10.3.1: "the endpoint MUST enter the
  draining period and not send any further packets on this connection").
  Each row's draining deadline is any value: the period's length is only a
  SHOULD (10.2: "These states SHOULD persist for at least three times the
  current PTO interval"). -/
  | reset (s p deadline) (hit : ∃ b ∈ s.connections, resetHit crypto b p = true) :
      Operation crypto s (.datagram p) .consumed (drainReset crypto p deadline s)
  /- RFC 9000 section 10.3.1: "the comparison MUST be performed when the
  first packet in an incoming datagram ... cannot be decrypted", whichever
  connection it was routed to. The draining deadline is chosen as in
  `reset`. -/
  | undecryptable (s p conn deadline) (hit : ∃ b ∈ s.connections, resetHit crypto b p = true) :
      Operation crypto s (.undecryptable conn p) .consumed (drainReset crypto p deadline s)
  /- RFC 9000 sections 10.3.1 and 10.3.2: the neighbor installs the current
  set of peer reset tokens: those for peer IDs it has used and not retired,
  with the remote addresses it recently sent to. Installing a new set drops
  retired tokens ("MUST NOT check for any stateless reset tokens associated
  with connection IDs ... that have been retired"). Duplicates are not
  refused: comparing is not required and the RFC's response is a MAY. -/
  | token (s b tokens) (present : b ∈ s.connections) (active : b.phase = .active)
      (size : ∀ entry ∈ tokens, entry.2.length = 16 ∧ Wire entry.2) :
      Operation crypto s (.resetTokens b.conn tokens) .consumed
        (replace b { b with resetTokens := tokens } s)
  /- RFC 9000 sections 5.3 and 10.3.1: report reset once without sending. -/
  | reportReset (s b) (present : b ∈ s.connections) (draining : b.phase = .draining)
      (fresh : b.resetOffered = false) :
      Operation crypto s (.deliver b.conn) (.peerReset b.conn)
        (replace b { b with resetOffered := true } s)
  /- RFC 9000 sections 5.3 and 10.2: Closed from the connection means its
  close handling has finished; a reset's draining deadline must elapse first. -/
  | close (s b) (present : b ∈ s.connections)
      (phase : b.phase = .active ∨ (b.phase = .draining ∧ b.deadline ≤ s.now)) :
      Operation crypto s (.close b.conn) .consumed (remove b s)
  /- RFC 9000 sections 5.2.2, 6.1 and 17.2.1: no response to version zero,
  supported versions, or too small datagrams. Invariant IDs may reach 255. -/
  | retainNegotiation (s p) (listening : s.listening = true)
      (parsed : Parsed 8 p) (long : Long p) (first : p.first < 256)
      (unknown : p.version ∉ [0, 1, 0x6b3343cf])
      (large : 1200 ≤ p.bytes.length)
      (noReset : NoReset crypto s p) (unrouted : ∀ b, ¬ Routes s p b)
      (room : s.connections.length + s.controls.length < s.capacity) :
      Operation crypto s (.datagram p) .consumed
        { s with controls := s.controls ++ [(p, .negotiation)] }
  /- RFC 9000 sections 6.1, 17.2.1 and 21.3: one response consumes one
  retained datagram and is within its amplification budget. -/
  | negotiate (s p response) (held : (p, Phase.negotiation) ∈ s.controls)
      (valid : NegotiationPacket p response) (budget : response.bytes.length ≤ 3 * p.bytes.length) :
      Operation crypto s .controlPull (.versions response)
        { s with controls := s.controls.erase (p, .negotiation) }
  /- RFC 9000 sections 10.3 and 10.3.3: a short header packet with no
  current routing owner may get a reset ("An endpoint MAY send a Stateless
  Reset in response to receiving a packet that it cannot associate with an
  active connection"). The endpoint needs no memory of the ID, so this works
  after it lost state, the case resets exist for (10.3). Never reset a live
  connection. A short trigger must leave room for a smaller reset. -/
  | retainReset (s p) (short : ¬ Long p) (header : Header p) (parsed : Parsed 8 p)
      (unrouted : ∀ b, ¬ Routes s p b) (noReset : NoReset crypto s p)
      (large : 21 < p.bytes.length)
      (room : s.connections.length + s.controls.length < s.capacity) :
      Operation crypto s (.datagram p) .consumed
        { s with controls := s.controls ++ [(p, .reset)] }
  /- RFC 9000 sections 10.3, 10.3.2 and 10.3.3: short header fixed bits,
  minimum unpredictable prefix, strict decrease to prevent loops, and the
  token for the trigger's destination ID, recomputed from the static key
  ("An endpoint that loses state can use the same method to generate a valid
  stateless reset token"). -/
  | statelessReset (s p response) (held : (p, Phase.reset) ∈ s.controls)
      (wire : Wire response)
      (size : 21 ≤ response.length) (shrinks : response.length < p.bytes.length)
      (suffix : crypto.resetToken p.destination <:+ response)
      (shortHeader : ∃ first rest, response = first :: rest ∧ 64 ≤ first ∧ first < 128) :
      Operation crypto s .controlPull (.statelessReset p.peer response)
        { s with controls := s.controls.erase (p, .reset) }
  /- RFC 9000 sections 5.2.2 and 10.3: a retained control may be released
  without a response ("A server MAY limit the number of packets to which it
  responds with a Version Negotiation packet"; "An endpoint MAY send a
  Stateless Reset"). -/
  | dropControl (s p phase) (held : (p, phase) ∈ s.controls) :
      Operation crypto s .controlPull .consumed
        { s with controls := s.controls.erase (p, phase) }

/- RFC 9000 sections 5.2 and 5.3: enabled means a real operation exists,
not merely that an ignored input can be consumed. -/
def Enabled (crypto : Crypto) (s : State) (action : Action) : Prop :=
  ∃ observation after, Operation crypto s action observation after

/- RFC 9000 sections 5.2, 5.3 and 8.1: an invalid input, an empty pull,
resource exhaustion or a failed cryptographic operation has no externally
visible effect. A discarded datagram that routes to a connection still
counts toward its attributed bytes (8.1: "This includes datagrams that
contain packets that are successfully processed and datagrams that contain
packets that are all discarded"). There is no arbitrary drop alternative when
an operation is enabled. -/
inductive MachineStep (crypto : Crypto) : State → Action → Observation → State → Prop where
  | perform : Operation crypto s action observation after →
      MachineStep crypto s action observation after
  | dropped (disabled : ¬ Enabled crypto s (.datagram p)) (route : Routes s p b) :
      MachineStep crypto s (.datagram p) .ignored
        (replace b { b with attributed := addBytes b.attributed p.peer p.bytes.length } s)
  | ignored (disabled : ¬ Enabled crypto s action)
      (unattributed : ∀ p b, action = .datagram p → ¬ Routes s p b) :
      MachineStep crypto s action .ignored s

/- RFC 9000 sections 5.2 and 10.3.2: an endpoint starts with no connection.
`prior` is the ghost history of IDs issued under the same static reset key
by earlier runs that lost their state (10.3.2); it is empty for a new key.
`selection` is the client's version selection policy (RFC 9368 section
2.1); `jointTokens` is what the client knows about servers sharing tokens
(8.1.3). -/
def initialState (capacity : Nat) (listening : Bool) (selection : Selection)
    (jointTokens : Bytes → Bytes → Prop) (prior : List (Bytes × Nat)) : State :=
  { connections := [], controls := [], issued := prior, now := 0, capacity := capacity
    listening := listening, tokenUses := [], retryTokens := [], selection := selection
    jointTokens := jointTokens }

/- RFC 9000 section 5.2: every input has an effect or is consumed as disabled.
The negative premise prevents ignoring an enabled mandatory operation. -/
theorem machine_total (crypto : Crypto) (s : State) (action : Action) :
    ∃ observation after, MachineStep crypto s action observation after := by
  classical
  by_cases enabled : Enabled crypto s action
  · obtain ⟨observation, after, edge⟩ := enabled
    exact ⟨observation, after, .perform edge⟩
  · by_cases routed : ∃ p b, action = .datagram p ∧ Routes s p b
    · obtain ⟨p, b, rfl, route⟩ := routed
      exact ⟨_, _, .dropped enabled route⟩
    · refine ⟨.ignored, s, .ignored enabled ?_⟩
      intro p b same route
      exact routed ⟨p, b, same, route⟩

/- RFC 9000 sections 5.2.2 and 21.2: empty storage is within its bound. -/
theorem initially_bounded (capacity : Nat) (listening : Bool) (selection : Selection)
    (prior : List (Bytes × Nat)) :
    Bound (initialState capacity listening selection jointTokens prior) := by
  simp [Bound, initialState]

/- RFC 9000 sections 5.1 and 10.3.2: a start inherits unique owners from
the history of its reset key. -/
theorem initially_unique (capacity : Nat) (listening : Bool) (selection : Selection)
    (prior : List (Bytes × Nat))
    (owners : UniqueOwner prior) :
    UniqueOwner (initialState capacity listening selection jointTokens prior).issued := owners

/- RFC 9000 sections 5.2.2 and 21.2: every operation preserves capacity,
including control packets sharing storage with admissions. -/
theorem operation_bounded (edge : Operation crypto s action observation after)
    (bound : Bound s) : Bound after := by
  cases edge <;>
    simp only [Bound, replace, remove, expire, drainReset, List.length_map, List.length_append,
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
  | dropped _ _ => simpa only [Bound, replace, List.length_map] using bound
  | ignored _ _ => exact bound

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
  | dropped _ _ => exact owners
  | ignored _ _ => exact owners

/- RFC 9000 section 10.3.2: expiry and close never forget issued IDs. -/
theorem history_retained (edge : MachineStep crypto s action observation after) :
    ∀ item ∈ s.issued, item ∈ after.issued := by
  cases edge with
  | ignored _ _ => exact fun _ member => member
  | dropped _ _ => exact fun _ member => member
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

/- RFC 9000 sections 6.2 and 10.3.1: no row for a draining connection or an
abandoned attempt can emit data or Retry. The premise says all rows for the
key are draining or abandoned. -/
theorem draining_silent
    (draining : ∀ b ∈ s.connections, b.conn = conn →
      b.phase = .draining ∨ b.phase = .abandoned)
    (edge : MachineStep crypto s (.networkPull conn) observation after) :
    observation = .ignored := by
  cases edge with
  | ignored _ _ => rfl
  | perform edge =>
    cases edge with
    | challenge b _ present waiting _ _ _ _ _ =>
      rcases draining b present rfl with phase | phase <;> simp [phase] at waiting
    | sent b _ present active _ =>
      rcases draining b present rfl with phase | phase <;> simp [phase] at active
/- RFC 9000 sections 5.2.2, 10.3 and 17.2.1: pulling one retained control
removes one reservation, so it cannot generate multiple replies without
another input. -/
theorem control_consumed (edge : Operation crypto s .controlPull observation after) :
    after.controls.length + 1 = s.controls.length := by
  cases edge <;>
    simp only [List.length_erase_of_mem ‹_ ∈ s.controls›] <;>
    have positive := List.length_pos_of_mem ‹_ ∈ s.controls› <;> omega

/- RFC 9000 sections 5.2.2 and 10.3: a retained control can always be
serviced: the endpoint either answers it or releases it. -/
theorem control_enabled (nonempty : s.controls ≠ []) : Enabled crypto s .controlPull := by
  obtain ⟨entry, rest, split⟩ := List.exists_cons_of_ne_nil nonempty
  have held : (entry.1, entry.2) ∈ s.controls := by simp [split]
  exact ⟨_, _, .dropControl s entry.1 entry.2 held⟩

/- RFC 9000 sections 5.1 and 10.3.2: every live local ID is in the durable
issuance history, so history uniqueness implies local routing uniqueness. -/
def Registered (s : State) : Prop :=
  ∀ b ∈ s.connections, (b.id, b.conn) ∈ s.issued

/- RFC 9000 section 5.1: empty endpoints have no unregistered local IDs. -/
theorem initially_registered (capacity : Nat) (listening : Bool) (selection : Selection)
    (prior : List (Bytes × Nat)) :
    Registered (initialState capacity listening selection jointTokens prior) := by
  simp [Registered, initialState]

/- RFC 9000 sections 5.1 and 10.3.2: allocation registers its new ID. -/
theorem registration_append (registered : Registered s) :
    Registered { s with
      connections := s.connections ++ [b]
      issued := s.issued ++ [(b.id, b.conn)] } := by
  intro row member
  rcases List.mem_append.mp member with old | new
  · exact List.mem_append_left _ (registered row old)
  · have same : row = b := List.mem_singleton.mp new
    subst row
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/- RFC 9000 section 5.1: a metadata update preserves registration when the
local ID and connection key are unchanged. -/
theorem registration_replace (registered : Registered s) (present : b ∈ s.connections)
    (same : after.id = b.id ∧ after.conn = b.conn) : Registered (replace b after s) := by
  intro row member
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  by_cases key : old.conn = b.conn
  · simp only [ite_eq_left key]
    rw [same.1, same.2]
    exact registered b present
  · simpa only [replace, ite_eq_right key] using registered old oldMember

/- RFC 9000 sections 5.1 and 10.3.1: draining keeps every local ID. -/
theorem registration_drain (registered : Registered s) :
    Registered (drainReset crypto p deadline s) := by
  intro row member
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  show (_, _) ∈ s.issued
  cases hit : resetHit crypto old p <;> simpa [hit] using registered old oldMember

/- RFC 9000 sections 5.1 and 10.3.2: every enabled operation retains
registration, including control restarts that change peer IDs only. -/
theorem operation_registered (edge : Operation crypto s action observation after)
    (registered : Registered s) : Registered after := by
  cases edge <;> first
    | exact registration_append registered
    | exact registration_replace registered ‹_ ∈ s.connections› ⟨rfl, rfl⟩
    | exact registration_replace registered (‹Routes _ _ _›.1) ⟨rfl, rfl⟩
    | exact registration_drain registered
    | exact registered
    | intro row member
      exact registered row (List.mem_filter.mp member).1

/- RFC 9000 section 5.1: ignored inputs preserve registration. -/
theorem machine_registered (edge : MachineStep crypto s action observation after)
    (registered : Registered s) : Registered after := by
  cases edge with
  | perform edge => exact operation_registered edge registered
  | dropped _ route => exact registration_replace registered route.1 ⟨rfl, rfl⟩
  | ignored _ _ => exact registered

/- RFC 9000 section 5.2: a local destination ID never selects two owners. -/
theorem local_route_unique (registered : Registered s) (owners : UniqueOwner s.issued)
    (ha : a ∈ s.connections) (hb : b ∈ s.connections) (same : a.id = b.id) :
    a.conn = b.conn := by
  apply owners a.id a.conn b.conn (registered a ha)
  rw [same]
  exact registered b hb

/- RFC 9000 sections 5.2.2 and 10.2.2: time does not move backward. -/
theorem clock_monotone (edge : MachineStep crypto s action observation after) :
    s.now ≤ after.now := by
  cases edge with
  | ignored _ _ => exact Nat.le_refl _
  | dropped _ _ => exact Nat.le_refl _
  | perform edge =>
    cases edge <;> first | exact Nat.le_refl _ | exact Nat.le_max_left _ _

/- RFC 9000 sections 17.2.5.1 and 8.1.2: every emitted Retry changes the
original destination ID and echoes the client's source ID. -/
theorem retry_identifiers
    (edge : Operation crypto s (.networkPull conn) (.retry conn p) after) :
    ∃ b ∈ s.connections, p.source = b.id ∧ p.destination = b.remoteId ∧
      p.source ≠ b.original := by
  cases edge with
  | challenge b _ present _ retry ids _ _ _ =>
    exact ⟨b, present, ids.2, ids.1, retry.2.2.2.2.1⟩

/- RFC 9000 sections 8.1 and 8.1.2: a Retry stays within three times the
bytes received from the client's unvalidated address. -/
theorem retry_within_budget
    (edge : Operation crypto s (.networkPull conn) (.retry conn p) after) :
    ∃ b ∈ s.connections, b.conn = conn ∧ p.peer = b.peer ∧
      p.bytes.length ≤ 3 * b.attributed p.peer := by
  cases edge with
  | challenge b _ present _ _ _ _ peer budget => exact ⟨b, present, rfl, peer, peer ▸ budget⟩

/- RFC 9000 section 17.2.5.2: clearing the pending restart notification
cannot enable a second Retry once one has already been accepted. -/
theorem second_retry_forbidden (b : Binding) :
    ¬ CanRestart { b with retried := true, restart := none } := by
  simp [CanRestart]

/- RFC 9000 sections 6.2 and 17.2.5.2: authentication permanently blocks
both Retry and unauthenticated version negotiation. -/
theorem authenticated_restart_forbidden (b : Binding) :
    ¬ CanRestart { b with authenticated := true } := by
  simp [CanRestart]

/- RFC 9000 sections 5.2 and 7.2: a successful-processing report changes
the destination ID only for a client's first one, and then to the Source
Connection ID of a server Initial it was delivered; for a server, or after
the first report, the destination ID stays as it was. -/
theorem destination_changes_once
    (edge : Operation crypto s (.authenticated conn p) observation after) :
    ∃ b ∈ s.connections, b.conn = conn ∧ ∀ c ∈ after.connections, c.conn = conn →
      c.authenticated = true ∧
      ((b.client = false ∨ b.authenticated = true) → c.remoteId = b.remoteId) ∧
      ((b.client = true ∧ b.authenticated = false) →
        c.remoteId = p.source ∧ p ∈ b.delivered ∧ Long p ∧ InitialKind p) := by
  cases edge with
  | authenticated b _ present seen first =>
    refine ⟨b, present, rfl, ?_⟩
    intro c member key
    have same := replacement_lookup member key
    subst same
    refine ⟨rfl, ?_, ?_⟩
    · intro old
      rcases old with server | done
      · simp [server]
      · simp [done]
    · intro ⟨client, fresh⟩
      exact ⟨by simp [client, fresh], seen, first client fresh⟩

/- RFC 9000 section 10.3.3: every stateless reset shortens its trigger;
this is stronger than the threefold amplification bound in section 10.3. -/
theorem reset_decreases
    (edge : Operation crypto s .controlPull (.statelessReset peer bytes) after) :
    ∃ p, (p, Phase.reset) ∈ s.controls ∧ 21 ≤ bytes.length ∧
      bytes.length < p.bytes.length ∧ bytes.length < 3 * p.bytes.length := by
  cases edge with
  | statelessReset p _ held _ size shrinks _ _ =>
    exact ⟨p, held, size, shrinks, by omega⟩

/- RFC 9000 sections 10.3, 10.3.2 and 18.2: the token a server advertises
for its ID is the token that ends every stateless reset it later sends for
a packet addressed to that ID. -/
theorem reset_token_advertised
    (edge : Operation crypto s (.offer conn) (.request b token) after) :
    token = crypto.resetToken b.id := by
  cases edge with
  | offer _ _ _ _ => rfl

/- RFC 9000 sections 10.3 and 10.3.2: see `reset_token_advertised`. -/
theorem reset_ends_in_token
    (edge : Operation crypto s .controlPull (.statelessReset peer bytes) after) :
    ∃ p, (p, Phase.reset) ∈ s.controls ∧ crypto.resetToken p.destination <:+ bytes := by
  cases edge with
  | statelessReset p _ held _ _ _ suffix _ => exact ⟨p, held, suffix⟩

/- RFC 9000 section 10.3.3: no infinite chain of reset responses can keep
strictly decreasing the datagram length. No network fairness is needed. -/
theorem no_infinite_reset_loop (size : Nat → Nat)
    (shrinks : ∀ n, size (n + 1) < size n) : False := by
  have bound : ∀ n, n + size n ≤ size 0 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have decrease := shrinks n; omega
  have impossible := bound (size 0 + 1)
  omega

/- RFC 9000 sections 5.2, 6 and 10.3: a run is an infinite sequence of
actual endpoint transitions, with the input and observation at each edge. -/
structure Run (crypto : Crypto) where
  state : Nat → State
  action : Nat → Action
  observation : Nat → Observation
  step : ∀ n, MachineStep crypto (state n) (action n) (observation n) (state (n + 1))

/- RFC 9000 sections 5.2.2 and 21.2: capacity holds throughout any run. -/
theorem run_bounded (run : Run crypto) (initial : Bound (run.state 0)) :
    ∀ n, Bound (run.state n) := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih => exact machine_bounded (run.step n) ih

/- RFC 9000 sections 5.1 and 10.3.2: unique ownership holds throughout a run. -/
theorem run_owners (run : Run crypto) (initial : UniqueOwner (run.state 0).issued) :
    ∀ n, UniqueOwner (run.state n).issued := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih => exact machine_owners (run.step n) ih

/- RFC 9000 sections 5.1 and 10.3.2: earlier ID assignments remain recorded
at every later point, even after their live connection is closed. -/
theorem run_history (run : Run crypto) (order : n ≤ m)
    (member : item ∈ (run.state n).issued) : item ∈ (run.state m).issued := by
  have forward : ∀ k, item ∈ (run.state (n + k)).issued := by
    intro k
    induction k with
    | zero => simpa using member
    | succ k ih => exact history_retained (run.step (n + k)) item ih
  have equal : n + (m - n) = m := by omega
  simpa only [equal] using forward (m - n)

/- RFC 9000 sections 5.1 and 10.3.2: an ID has the same owner at any two
times, not only within a single snapshot of the live table. -/
theorem never_rebinds (run : Run crypto) (initial : UniqueOwner (run.state 0).issued)
    (identifier : Bytes)
    (ha : (identifier, a) ∈ (run.state n).issued) (hb : (identifier, b) ∈ (run.state m).issued) :
    a = b := by
  by_cases order : n ≤ m
  · exact run_owners run initial m identifier a b (run_history run order ha) hb
  · have reverse : m ≤ n := by omega
    exact run_owners run initial n identifier a b ha (run_history run reverse hb)

/- RFC 9000 section 5.2: enabled operations cannot be silently ignored. -/
theorem enabled_performed (enabled : Enabled crypto s action)
    (edge : MachineStep crypto s action observation after) :
    Operation crypto s action observation after := by
  cases edge with
  | perform operation => exact operation
  | dropped disabled _ => exact False.elim (disabled enabled)
  | ignored disabled _ => exact False.elim (disabled enabled)

/- RFC 9000 sections 5.3, 6.1, 8.1, 8.1.2 and 10.3: observable results of a
successful pull. These are endpoint responses, not remote acknowledgments.
A control pull may release its row without a response (5.2.2, 10.3). -/
def ServiceOutput : Action → Observation → Prop
  | .offer conn, .request b _ | .offer conn, .opened b => b.conn = conn
  | .networkPull conn, .network key _ | .networkPull conn, .retry key _ => key = conn
  | .deliver conn, .data key _ | .deliver conn, .restart key _ _ _ _
  | .deliver conn, .peerReset key | .deliver conn, .bytes key _ _
  | .deliver conn, .abandoned key => key = conn
  | .controlPull, .versions _ | .controlPull, .statelessReset _ _
  | .controlPull, .consumed => True
  | .offer _, _ | .networkPull _, _ | .deliver _, _ | .controlPull, _ => False
  | _, _ => True

/- RFC 9000 sections 5.3, 6.1, 8.1.2 and 10.3: every enabled pull has the
output appropriate to its port; it cannot consume an item without a response. -/
theorem operation_service (edge : Operation crypto s action observation after) :
    ServiceOutput action observation := by
  cases edge <;> simp [ServiceOutput]

/- RFC 9000 sections 5.3 and 6.1: weak service fairness is a world/scheduler
assumption. If a particular pull remains continuously enabled from any point,
the world eventually invokes it. It assumes neither reliable UDP nor a peer
response, and does not assume that a disabled pull becomes enabled. -/
def FairService (run : Run crypto) (action : Action) : Prop :=
  ∀ n, (∀ m, n ≤ m → Enabled crypto (run.state m) action) →
    ∃ m, n ≤ m ∧ run.action m = action

/- RFC 9000 sections 5.3, 6.1 and 10.3: fair polling eventually performs a
continuously available pull, or it ceases to be available (decision, timeout,
reset, close, or an intervening service). -/
theorem fair_service_progress (run : Run crypto) (fair : FairService run action) (n : Nat) :
    ∃ m, n ≤ m ∧ ((run.action m = action ∧
        Operation crypto (run.state m) action (run.observation m) (run.state (m + 1)) ∧
        ServiceOutput action (run.observation m)) ∨
      ¬ Enabled crypto (run.state m) action) := by
  classical
  by_cases done : ∃ m, n ≤ m ∧ ¬ Enabled crypto (run.state m) action
  · obtain ⟨m, order, disabled⟩ := done
    exact ⟨m, order, Or.inr disabled⟩
  · have enabled : ∀ m, n ≤ m → Enabled crypto (run.state m) action := by
      intro m order
      by_cases available : Enabled crypto (run.state m) action
      · exact available
      · exact False.elim (done ⟨m, order, available⟩)
    obtain ⟨m, order, actionAt⟩ := fair n enabled
    have edge := run.step m
    rw [actionAt] at edge
    have operation := enabled_performed (enabled m order) edge
    exact ⟨m, order, Or.inl ⟨actionAt, operation, operation_service operation⟩⟩

/- RFC 9000 section 5.3: a pending, unreported request really is serviceable;
the fairness assumption in request_progress therefore has a concrete premise. -/
theorem request_enabled (present : b ∈ s.connections) (pending : b.phase = .pending)
    (unreported : b.offered = false) : Enabled crypto s (.offer b.conn) :=
  ⟨_, _, .offer s b present pending unreported⟩

/- RFC 9000 section 5.3: fair application polling yields a request/opened
notification or cancellation of that outstanding notification. -/
theorem request_progress (run : Run crypto) (fair : FairService run (.offer conn)) (n : Nat) :
    ∃ m, n ≤ m ∧ ((∃ b, b.conn = conn ∧
      ((∃ token, run.observation m = .request b token) ∨ run.observation m = .opened b)) ∨
      ¬ Enabled crypto (run.state m) (.offer conn)) := by
  obtain ⟨m, order, ⟨_, _, output⟩ | cancelled⟩ := fair_service_progress run fair n
  · refine ⟨m, order, Or.inl ?_⟩
    cases observationAt : run.observation m <;>
      simp [observationAt, ServiceOutput] at output
    · exact ⟨_, output, Or.inr rfl⟩
    · exact ⟨_, output, Or.inl ⟨_, rfl⟩⟩
  · exact ⟨m, order, Or.inr cancelled⟩

/- RFC 9000 section 5.3: a queued active datagram is serviceable immediately;
remote delivery or acknowledgment is not needed for this endpoint pull. -/
theorem transmission_enabled (present : b ∈ s.connections) (active : b.phase = .active)
    (held : b.sending = some p) : Enabled crypto s (.networkPull b.conn) :=
  ⟨_, _, .sent s b p present active held⟩

/- RFC 9000 sections 5.3 and 8.1.2: fair network pulls send a datagram/Retry
or the outstanding send is no longer enabled (including reset and close). -/
theorem transmission_progress (run : Run crypto)
    (fair : FairService run (.networkPull conn)) (n : Nat) :
    ∃ m, n ≤ m ∧ ((∃ p, run.observation m = .network conn p ∨
      run.observation m = .retry conn p) ∨
      ¬ Enabled crypto (run.state m) (.networkPull conn)) := by
  obtain ⟨m, order, ⟨_, _, output⟩ | cancelled⟩ := fair_service_progress run fair n
  · refine ⟨m, order, Or.inl ?_⟩
    cases observationAt : run.observation m <;>
      simp [observationAt, ServiceOutput] at output
    · subst conn
      exact ⟨_, Or.inl rfl⟩
    · subst conn
      exact ⟨_, Or.inr rfl⟩
  · exact ⟨m, order, Or.inr cancelled⟩

/- RFC 9000 sections 5.2.2, 6.1 and 10.3: under fair control polling, the
retained controls eventually shrink by one or are all gone. The endpoint
retains nothing it never answers or releases (6.1: Version Negotiation lets
a server "process packets with unsupported versions without retaining
state"). -/
theorem control_progress (run : Run crypto) (fair : FairService run .controlPull) (n : Nat) :
    ∃ m, n ≤ m ∧ ((run.state (m + 1)).controls.length + 1 = (run.state m).controls.length ∨
      (run.state m).controls = []) := by
  classical
  obtain ⟨m, order, ⟨_, operation, _⟩ | cancelled⟩ := fair_service_progress run fair n
  · exact ⟨m, order, Or.inl (control_consumed operation)⟩
  · refine ⟨m, order, Or.inr ?_⟩
    by_cases empty : (run.state m).controls = []
    · exact empty
    · exact False.elim (cancelled (control_enabled empty))

/- RFC 9000 sections 5.2.2 and 5.3: accepting and rejecting have the same
admission precondition; the application is free to choose either. -/
theorem rejection_enabled (enabled : Enabled crypto s (.accept conn)) :
    Enabled crypto s (.reject conn) := by
  obtain ⟨_, _, operation⟩ := enabled
  cases operation with
  | accept b present pending offered =>
    exact ⟨_, _, .reject s b present pending offered⟩

/- RFC 9000 sections 5.2.2 and 5.3: either decision removes the pending
state for that key. This holds even without a distinct-key premise. -/
theorem decision_clears_pending (edge : Operation crypto s action observation after)
    (decision : action = .accept conn ∨ action = .reject conn) :
    ∀ b ∈ after.connections, b.conn = conn → b.phase ≠ .pending := by
  rcases decision with rfl | rfl
  · cases edge with
    | accept before _ _ _ =>
      intro row member key
      have same := replacement_lookup member key
      rw [same]
      simp
  · cases edge with
    | reject before _ _ _ =>
      intro row member key
      have retained := (List.mem_filter.mp member).2
      simp [key] at retained

/- RFC 9000 section 5.3: a completed application decision cannot be accepted
again, and cannot silently remain pending. -/
theorem decision_disables (edge : Operation crypto s action observation after)
    (decision : action = .accept conn ∨ action = .reject conn) :
    ¬ Enabled crypto after (.accept conn) := by
  intro enabled
  obtain ⟨_, _, operation⟩ := enabled
  have cleared := decision_clears_pending edge decision
  cases operation with
  | accept row member pending _ => exact cleared row member rfl pending

/- RFC 9000 sections 5.2.2 and 5.3: application decision fairness does not
force acceptance. If an offered decision remains enabled, the application
eventually chooses accept or reject. A timer or peer can cancel it earlier. -/
def FairDecision (run : Run crypto) (conn : Nat) : Prop :=
  ∀ n, (∀ m, n ≤ m → Enabled crypto (run.state m) (.accept conn)) →
    ∃ m, n ≤ m ∧ (run.action m = .accept conn ∨ run.action m = .reject conn)

/- RFC 9000 sections 5.2.2 and 5.3: an offered decision eventually ceases to
be outstanding under fair application decisions, whether by accept, reject,
timeout, or another cancellation. No reliable-network assumption is needed. -/
theorem decision_progress (run : Run crypto) (fair : FairDecision run conn) (n : Nat) :
    ∃ m, n ≤ m ∧ ¬ Enabled crypto (run.state m) (.accept conn) := by
  classical
  by_cases done : ∃ m, n ≤ m ∧ ¬ Enabled crypto (run.state m) (.accept conn)
  · exact done
  · exfalso
    have enabled : ∀ m, n ≤ m → Enabled crypto (run.state m) (.accept conn) := by
      intro m order
      by_cases available : Enabled crypto (run.state m) (.accept conn)
      · exact available
      · exact False.elim (done ⟨m, order, available⟩)
    obtain ⟨m, order, decision⟩ := fair n enabled
    have step := run.step m
    have available : Enabled crypto (run.state m) (run.action m) := by
      rcases decision with accept | reject
      · rw [accept]; exact enabled m order
      · rw [reject]; exact rejection_enabled (enabled m order)
    have disabled := decision_disables (enabled_performed available step) decision
    exact done ⟨m + 1, by omega, disabled⟩

/- RFC 9000 sections 5.2.2 and 10.2.2: timer fairness is a world assumption.
Clock inputs eventually exceed every fixed deadline, after every prefix. -/
def FairClock (run : Run crypto) : Prop :=
  ∀ deadline n, ∃ m now, n ≤ m ∧ deadline ≤ now ∧ run.action m = .tick now

/- RFC 9000 sections 5.2.2 and 10.2.2: a tick processes all due admission
and draining rows; active connections have no endpoint admission timer. -/
theorem tick_cleans (edge : MachineStep crypto s (.tick now) observation after)
    (member : b ∈ after.connections)
    (timed : b.phase ∈ [Phase.retry, .retrying, .pending, .draining]) :
    now < b.deadline := by
  have enabled : Enabled crypto s (.tick now) := ⟨_, _, .tick s now⟩
  have operation := enabled_performed enabled edge
  cases operation
  have retained := (List.mem_filter.mp member).2
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at retained
  rcases retained with notTimed | notDue
  · exact False.elim (notTimed timed)
  · omega

/- RFC 9000 sections 5.2.2 and 10.2.2: under an unbounded serviced clock,
every fixed deadline is eventually swept; no admission or draining row with
that deadline or an earlier one survives that sweep. No peer fairness needed. -/
theorem deadline_progress (run : Run crypto) (fair : FairClock run) (deadline n : Nat) :
    ∃ m, n ≤ m ∧ ∀ b ∈ (run.state (m + 1)).connections,
      b.phase ∈ [Phase.retry, .retrying, .pending, .draining] → deadline < b.deadline := by
  obtain ⟨m, now, order, due, actionAt⟩ := fair deadline n
  refine ⟨m, order, ?_⟩
  intro b member timed
  have edge := run.step m
  rw [actionAt] at edge
  have later := tick_cleans edge member timed
  omega

/- RFC 9000 section 5.3: the non-ignored part of the relation is inhabited.
Every supported version and valid pair of IDs can open at a nonempty endpoint,
independently of cryptographic assumptions. -/
theorem open_from_empty (crypto : Crypto) (listening : Bool) (selection : Selection)
    (peer : Peer) (version : Version) (initialId localId : Bytes) (initial : 8 ≤ initialId.length ∧
      initialId.length ≤ 20 ∧ Wire initialId)
    (localValid : localId.length = 8 ∧ Wire localId) (room : 0 < capacity) :
    Enabled crypto (initialState capacity listening selection jointTokens [])
      (.open peer version initialId [] version server tokenServer) := by
  let b : Binding := {
    conn := 1, id := localId, original := initialId, initial := initialId
    remoteId := initialId, sendId := initialId, processing := false, peer := peer
    version := version, phase := .active
    client := true, authenticated := false, negotiated := false, retried := false
    offered := false, validated := false, deadline := 0, token := []
    received := none, sending := none, restart := none, delivered := []
    attributed := fun _ => 0, reported := fun _ => 0, resetTokens := []
    resetOffered := false, paramsChecked := false }
  refine ⟨_, _, .open (initialState capacity listening selection jointTokens []) b version
    server tokenServer ?_ ?_ rfl rfl
    initial ⟨rfl, rfl, rfl⟩ (Or.inl rfl) (by simp [Wire, b]) (by simp [initialState])
    (Or.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩⟩
  · exact ⟨by simp [initialState], localValid.1, localValid.2⟩
  · simpa [initialState] using room

/- RFC 9000 section 8.1.3: a client never opens a connection with a token
it accepted in a Retry. -/
theorem open_not_retry_token
    (edge : Operation crypto s
      (.open peer version initialId token tokenVersion server tokenServer) observation after) :
    token ∉ s.retryTokens := by
  cases edge with
  | «open» _ _ _ _ _ _ _ _ _ _ _ _ notRetry => exact notRetry

/- RFC 9000 section 8.1.3: a client opens with a token only for the server
that issued it or one it knows shares tokens with that server. -/
theorem open_token_applicable
    (edge : Operation crypto s
      (.open peer version initialId token tokenVersion server tokenServer) observation after) :
    token = [] ∨ tokenServer = server ∨ s.jointTokens tokenServer server := by
  cases edge with
  | «open» _ _ _ _ _ _ _ _ _ _ _ _ _ applicable => exact applicable

/- RFC 9000 sections 8.1.1 and 8.1.4: a token validates the client address
only if it is a NEW_TOKEN token issued to the same client IP address. -/
theorem validated_token (initial : ServerBinding crypto s b p) (validated : b.validated = true) :
    crypto.tokenKind p.token = some .newToken ∧
      crypto.tokenAddress p.token = some p.peer.address := by
  have flag := initial.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [validated] at flag
  have parts := flag.symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at parts
  exact ⟨crypto.addressTokenKind _ _ _ _ parts.1.1.2, parts.1.2⟩

/- RFC 9000 section 7.3; RFC 9368 section 4: parameters are accepted only
when every check passes, and then only for the row they were reported on. -/
theorem parameters_accepted_valid
    (edge : Operation crypto s (.peerParameters conn ids info) .consumed after) :
    ∃ b ∈ s.connections, b.conn = conn ∧ IdsValid b ids ∧
      VersionInfoValid s.selection b info := by
  cases edge with
  | parametersAccepted b _ _ present _ _ _ idsValid infoValid =>
    exact ⟨b, present, rfl, idsValid, infoValid⟩

/- RFC 9000 sections 5.1.2 and 7.3: the destination ID moves to a
NEW_CONNECTION_ID value only after the peer's parameters passed. -/
theorem peer_id_after_check
    (edge : Operation crypto s (.peerId conn newId) observation after) :
    ∃ b ∈ s.connections, b.conn = conn ∧ b.paramsChecked = true := by
  cases edge with
  | peerId b _ present _ _ checked _ _ _ => exact ⟨b, present, rfl, checked⟩

/- RFC 9000 sections 5, 6, 7, 8, 9, 10.3, 17 and 21: audit every theorem
about this specification when the standalone library is built. -/
#print axioms machine_total
#print axioms initially_bounded
#print axioms initially_unique
#print axioms operation_bounded
#print axioms machine_bounded
#print axioms fresh_preserves_owner
#print axioms operation_owners
#print axioms machine_owners
#print axioms history_retained
#print axioms replacement_lookup
#print axioms draining_silent
#print axioms control_consumed
#print axioms control_enabled
#print axioms initially_registered
#print axioms registration_append
#print axioms registration_replace
#print axioms registration_drain
#print axioms operation_registered
#print axioms machine_registered
#print axioms local_route_unique
#print axioms clock_monotone
#print axioms retry_identifiers
#print axioms retry_within_budget
#print axioms second_retry_forbidden
#print axioms authenticated_restart_forbidden
#print axioms destination_changes_once
#print axioms reset_decreases
#print axioms reset_token_advertised
#print axioms reset_ends_in_token
#print axioms no_infinite_reset_loop
#print axioms run_bounded
#print axioms run_owners
#print axioms run_history
#print axioms never_rebinds
#print axioms enabled_performed
#print axioms operation_service
#print axioms fair_service_progress
#print axioms request_enabled
#print axioms request_progress
#print axioms transmission_enabled
#print axioms transmission_progress
#print axioms control_progress
#print axioms rejection_enabled
#print axioms decision_clears_pending
#print axioms decision_disables
#print axioms decision_progress
#print axioms tick_cleans
#print axioms deadline_progress
#print axioms open_from_empty
#print axioms open_not_retry_token
#print axioms open_token_applicable
#print axioms validated_token
#print axioms parameters_accepted_valid
#print axioms peer_id_after_check

end QuicEndpointSpec
