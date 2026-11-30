import Quic.Spec.Migration
import Quic.Spec.PacketRules

section

/-!
# QUIC endpoint rules (RFC 9000 5.1, 5.1.1, 5.1.2, 5.2.2, 5.2.3 and 8.1)

The rules on an endpoint across its connections and on connection IDs as a
supply: zero-length connection IDs on a shared address (5.1), the supply of
connection IDs (5.1.1, 5.1.2), a server's refusal of a connection (5.2.2),
load balancing (5.2.3), and address validation tokens (8.1.1 to 8.1.4).

Properties of a source of values (unlinkable connection IDs and tokens,
tokens that are hard to guess, integrity protection) are stated as the
predicates the RFC names, over the values the source produced.
-/

namespace QuicSpec.Endpoint

open QuicSpec
open QuicSpec.Migration (Address)

/-! ## Connection IDs (RFC 9000 5.1, 5.1.1, 5.1.2) -/

/- RFC 9000 §5.1, verbatim:

   A zero-length connection ID can be used when a connection ID is not
   needed to route to the correct endpoint.  However, multiplexing
   connections on the same local IP address and port while using zero-
   length connection IDs will cause failures in the presence of peer
   connection migration, NAT rebinding, and client port reuse.  An
   endpoint MUST NOT use the same IP address and port for multiple
   concurrent connections with zero-length connection IDs, unless it is
   certain that those protocol features are not in use.
-/
/-- RFC 9000 5.1: "An endpoint MUST NOT use the same IP address and port for
multiple concurrent connections with zero-length connection IDs, unless it is
certain that those protocol features are not in use." `localAddr c`: the
address and port connection `c` uses; `zeroLength c`: it uses a zero-length
connection ID; `concurrent c d`: the two connections are open at the same
time; `featuresUnused`: the endpoint is certain that "peer connection
migration, NAT rebinding, and client port reuse" are not in use. -/
def ZeroLengthAddressOk (localAddr : Nat → Address) (zeroLength : Nat → Bool)
    (concurrent : Nat → Nat → Prop) (featuresUnused : Bool) : Prop :=
  featuresUnused = false →
    ∀ c d, c ≠ d → concurrent c d → zeroLength c = true → zeroLength d = true →
      localAddr c ≠ localAddr d

/- RFC 9000 §5.1, verbatim:

   Connection IDs MUST NOT contain any information that can be used by
   an external observer (that is, one that does not cooperate with the
   issuer) to correlate them with other connection IDs for the same
   connection.  As a trivial example, this means the same connection ID
   MUST NOT be issued more than once on the same connection.
-/
/-- RFC 9000 5.1: "Connection IDs MUST NOT contain any information that can
be used by an external observer (that is, one that does not cooperate with
the issuer) to correlate them with other connection IDs for the same
connection. As a trivial example, this means the same connection ID MUST NOT
be issued more than once on the same connection." `issued`: the connection
IDs issued on one connection, in order; `uncorrelated`: the external
observer property of the issuer's source. -/
def ConnectionIdsOk (uncorrelated : Prop) (issued : List Bytes) : Prop :=
  uncorrelated ∧ issued.Nodup

/- RFC 9000 §5.1.1, verbatim:

   An endpoint SHOULD ensure that its peer has a sufficient number of
   available and unused connection IDs.  Endpoints advertise the number
   of active connection IDs they are willing to maintain using the
   active_connection_id_limit transport parameter.  An endpoint MUST NOT
   provide more connection IDs than the peer's limit.  An endpoint MAY
   send connection IDs that temporarily exceed a peer's limit if the
   NEW_CONNECTION_ID frame also requires the retirement of any excess,
   by including a sufficiently large value in the Retire Prior To field.

   An endpoint SHOULD supply a new connection ID when the peer retires a
   connection ID.  If an endpoint provided fewer connection IDs than the
   peer's active_connection_id_limit, it MAY supply a new connection ID
   when it receives a packet with a previously unused connection ID.  An
   endpoint MAY limit the total number of connection IDs issued for each
   connection to avoid the risk of running out of connection IDs; see
   Section 10.3.2.  An endpoint MAY also limit the issuance of
   connection IDs to reduce the amount of per-path state it maintains,
   such as path validation status, as its peer might interact with it
   over as many paths as there are issued connection IDs.

   An endpoint that initiates migration and requires non-zero-length
   connection IDs SHOULD ensure that the pool of connection IDs
   available to its peer allows the peer to use a new connection ID on
   migration, as the peer will be unable to respond if the pool is
   exhausted.
-/
/-- RFC 9000 5.1.1: "An endpoint SHOULD ensure that its peer has a sufficient
number of available and unused connection IDs." "An endpoint SHOULD supply a
new connection ID when the peer retires a connection ID." "An endpoint that
initiates migration and requires non-zero-length connection IDs SHOULD ensure
that the pool of connection IDs available to its peer allows the peer to use
a new connection ID on migration". `retiredByPeer`: the peer retired a
connection ID; `issuedAfter`: the endpoint issued one after that;
`unusedAtPeer`: connection IDs issued and not yet used by the peer. -/
def SupplyRecommended (ownCidEmpty retiredByPeer issuedAfter : Bool) (unusedAtPeer : Nat) :
    Prop :=
  ownCidEmpty = false → (retiredByPeer = true → issuedAfter = true) ∧ 0 < unusedAtPeer

/- RFC 9000 §5.1.2, verbatim:

   As discussed in Section 9.5, endpoints limit the use of a connection
   ID to packets sent from a single local address to a single
   destination address.  Endpoints SHOULD retire connection IDs when
   they are no longer actively using either the local or destination
   address for which the connection ID was used.

   An endpoint might need to stop accepting previously issued connection
   IDs in certain circumstances.  Such an endpoint can cause its peer to
   retire connection IDs by sending a NEW_CONNECTION_ID frame with an
   increased Retire Prior To field.  The endpoint SHOULD continue to
   accept the previously issued connection IDs until they are retired by
   the peer.  If the endpoint can no longer process the indicated
   connection IDs, it MAY close the connection.
-/
/-- RFC 9000 5.1.2: "Endpoints SHOULD retire connection IDs when they are no
longer actively using either the local or destination address for which the
connection ID was used." "The endpoint SHOULD continue to accept the
previously issued connection IDs until they are retired by the peer." -/
def RetireRecommended (addressInUse retired : Bool) : Prop :=
  addressInUse = false → retired = true

/- RFC 9000 §5.1.2, verbatim:

   An endpoint might need to stop accepting previously issued connection
   IDs in certain circumstances.  Such an endpoint can cause its peer to
   retire connection IDs by sending a NEW_CONNECTION_ID frame with an
   increased Retire Prior To field.  The endpoint SHOULD continue to
   accept the previously issued connection IDs until they are retired by
   the peer.  If the endpoint can no longer process the indicated
   connection IDs, it MAY close the connection.
-/
def AcceptUntilRetiredRecommended (retiredByPeer accepted : Bool) : Prop :=
  retiredByPeer = false → accepted = true

/- RFC 9000 §5.1.2, verbatim:

   An endpoint SHOULD limit the number of connection IDs it has retired
   locally for which RETIRE_CONNECTION_ID frames have not yet been
   acknowledged.  An endpoint SHOULD allow for sending and tracking a
   number of RETIRE_CONNECTION_ID frames of at least twice the value of
   the active_connection_id_limit transport parameter.  An endpoint MUST
   NOT forget a connection ID without retiring it, though it MAY choose
   to treat having connection IDs in need of retirement that exceed this
   limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
-/
/-- RFC 9000 5.1.2: "An endpoint SHOULD limit the number of connection IDs it
has retired locally for which RETIRE_CONNECTION_ID frames have not yet been
acknowledged. An endpoint SHOULD allow for sending and tracking a number of
RETIRE_CONNECTION_ID frames of at least twice the value of the
active_connection_id_limit transport parameter. An endpoint MUST NOT forget a
connection ID without retiring it". `tracked`: the retirements it can
track; `forgotten`: connection IDs it dropped; `retired`: those it sent a
RETIRE_CONNECTION_ID for. -/
def RetirementTrackingOk (forgotten retired : List Nat) : Prop :=
  ∀ s ∈ forgotten, s ∈ retired

/- RFC 9000 §5.1.2, verbatim:

   An endpoint SHOULD limit the number of connection IDs it has retired
   locally for which RETIRE_CONNECTION_ID frames have not yet been
   acknowledged.  An endpoint SHOULD allow for sending and tracking a
   number of RETIRE_CONNECTION_ID frames of at least twice the value of
   the active_connection_id_limit transport parameter.  An endpoint MUST
   NOT forget a connection ID without retiring it, though it MAY choose
   to treat having connection IDs in need of retirement that exceed this
   limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
-/
def RetirementTrackingRecommended (activeConnectionIdLimit tracked : Nat) : Prop :=
  2 * activeConnectionIdLimit ≤ tracked

/-! ## Server packet handling and load balancing (RFC 9000 5.2.2, 5.2.3) -/

/- RFC 9000 §5.2.2, verbatim:

   If a server refuses to accept a new connection, it SHOULD send an
   Initial packet containing a CONNECTION_CLOSE frame with error code
   CONNECTION_REFUSED.
-/
/-- RFC 9000 5.2.2: "If a server refuses to accept a new connection, it SHOULD
send an Initial packet containing a CONNECTION_CLOSE frame with error code
CONNECTION_REFUSED." -/
def RefusalRecommended (refused : Bool) (response : Option (PacketType × TransportError)) : Prop :=
  refused = true → response = some (.initial, .connectionRefused)

/- RFC 9000 §5.2.2, verbatim:

   If a server receives a packet that indicates an unsupported version
   and if the packet is large enough to initiate a new connection for
   any supported version, the server SHOULD send a Version Negotiation
   packet as described in Section 6.1.  A server MAY limit the number of
   packets to which it responds with a Version Negotiation packet.
   Servers MUST drop smaller packets that specify unsupported versions.

   The first packet for an unsupported version can use different
   semantics and encodings for any version-specific field.  In
   particular, different packet protection keys might be used for
   different versions.  Servers that do not support a particular version
   are unlikely to be able to decrypt the payload of the packet or
   properly interpret the result.  Servers SHOULD respond with a Version
   Negotiation packet, provided that the datagram is sufficiently long.
-/
/-- RFC 9000 5.2.2: "If a server receives a packet that indicates an
unsupported version and if the packet is large enough to initiate a new
connection for any supported version, the server SHOULD send a Version
Negotiation packet as described in Section 6.1." "Servers SHOULD respond
with a Version Negotiation packet, provided that the datagram is
sufficiently long." `datagramLen`: the size of the UDP datagram (RFC 9000
14.1: a new connection needs 1200 bytes). -/
def VersionNegotiationRecommended (unsupported : Bool) (datagramLen : Nat) (sentVn : Bool) : Prop :=
  unsupported = true → 1200 ≤ datagramLen → sentVn = true

/- RFC 9000 §5.2.2, verbatim:

   If the packet is a 0-RTT packet, the server MAY buffer a limited
   number of these packets in anticipation of a late-arriving Initial
   packet.  Clients are not able to send Handshake packets prior to
   receiving a server response, so servers SHOULD ignore any such
   packets.
-/
/-- RFC 9000 5.2.2: "Clients are not able to send Handshake packets prior to
receiving a server response, so servers SHOULD ignore any such packets." A
Handshake packet that matches no connection is ignored. -/
def UnmatchedHandshakeRecommended (pt : PacketType) (matched ignored : Bool) : Prop :=
  pt = .handshake → matched = false → ignored = true

/- RFC 9000 §5.2.3, verbatim:

   A server in a deployment that does not implement a solution to
   maintain connection continuity when the client address changes SHOULD
   indicate that migration is not supported by using the
   disable_active_migration transport parameter.  The
   disable_active_migration transport parameter does not prohibit
   connection migration after a client has acted on a preferred_address
   transport parameter.

   Server deployments that use this simple form of load balancing MUST
   avoid the creation of a stateless reset oracle; see Section 21.11.
-/
/-- RFC 9000 5.2.3: "A server in a deployment that does not implement a
solution to maintain connection continuity when the client address changes
SHOULD indicate that migration is not supported by using the
disable_active_migration transport parameter." RFC 9000 5.2.3: "Server
deployments that use this simple form of load balancing MUST avoid the creation of a stateless
reset oracle". `noOracle`: the deployment's property of RFC 9000 21.11. -/
def LoadBalancingOk (continuity sentDisableMigration : Bool) (simpleLoadBalancing : Bool)
    (noOracle : Prop) : Prop :=
  (simpleLoadBalancing = true → noOracle) ∧ (continuity = false → sentDisableMigration = true)

/-! ## Address validation tokens (RFC 9000 8.1.1 to 8.1.4) -/

/- RFC 9000 §8.1.1, verbatim:

   A token sent in a NEW_TOKEN frame or a Retry packet MUST be
   constructed in a way that allows the server to identify how it was
   provided to a client.  These tokens are carried in the same field but
   require different handling from servers.
-/
/-- RFC 9000 8.1.1: how a token was provided to a client. -/
inductive TokenKind
  | retry
  | newToken
  deriving DecidableEq

/- RFC 9000 §8.1.1, verbatim:

   A token sent in a NEW_TOKEN frame or a Retry packet MUST be
   constructed in a way that allows the server to identify how it was
   provided to a client.  These tokens are carried in the same field but
   require different handling from servers.
-/
/-- A token a server issued. -/
structure IssuedToken where
  value : Bytes
  kind : TokenKind
  /-- The client address it was issued to. -/
  client : Address
  issuedAt : Rat

/- RFC 9000 §8.1.1, verbatim:

   A token sent in a NEW_TOKEN frame or a Retry packet MUST be
   constructed in a way that allows the server to identify how it was
   provided to a client.  These tokens are carried in the same field but
   require different handling from servers.
-/
/-- RFC 9000 8.1.1: "A token sent in a NEW_TOKEN frame or a Retry packet MUST
be constructed in a way that allows the server to identify how it was
provided to a client." `classify`: the server's reading of a token. -/
def TokenKindIdentifiable (classify : Bytes → Option TokenKind) (issued : List IssuedToken) : Prop :=
  ∀ t ∈ issued, classify t.value = some t.kind

/- RFC 9000 §8.1.2, verbatim:

   Upon receiving the client's Initial packet, the server can request
   address validation by sending a Retry packet (Section 17.2.5)
   containing a token.  This token MUST be repeated by the client in all
   Initial packets it sends for that connection after it receives the
   Retry packet.
-/
/- RFC 9000 §8.1.3, verbatim:

   The server uses the NEW_TOKEN frame (Section 19.7) to provide the
   client with an address validation token that can be used to validate
   future connections.  In a future connection, the client includes this
   token in Initial packets to provide address validation.  The client
   MUST include the token in all Initial packets it sends, unless a
   Retry replaces the token with a newer one.  The client MUST NOT use
   the token provided in a Retry for future connections.  Servers MAY
   discard any Initial packet that does not carry the expected token.

   A token allows a server to correlate activity between the connection
   where the token was issued and any connection where it is used.
   Clients that want to break continuity of identity with a server can
   discard tokens provided using the NEW_TOKEN frame.  In comparison, a
   token obtained in a Retry packet MUST be used immediately during the
   connection attempt and cannot be used in subsequent connection
   attempts.
-/
/-- RFC 9000 8.1.2: "This token MUST be repeated by the client in all Initial
packets it sends for that connection after it receives the Retry packet."

RFC 9000 8.1.3: "The client MUST include the token in all Initial packets it sends,
unless a Retry replaces the token with a newer one. The client MUST NOT use
the token provided in a Retry for future connections." RFC 9000 8.1.3: "a token
obtained in a Retry packet MUST be used immediately during the connection
attempt and cannot be used in subsequent connection attempts."
`initialTokens`: the Token field of each Initial packet the client sent on
this connection, oldest first, with whether a Retry token was received
before it; `newToken`: the NEW_TOKEN token the first Initial carried. -/
def ClientTokensOk (newToken : Option Bytes) (retryToken : Option Bytes)
    (initialTokens : List (Bytes × Bool)) : Prop :=
  (∀ tok after, (tok, after) ∈ initialTokens → after = true → some tok = retryToken) ∧
  (∀ tok after, (tok, after) ∈ initialTokens → after = false → tok = newToken.getD [])

/- RFC 9000 §8.1.3, verbatim:

   The server uses the NEW_TOKEN frame (Section 19.7) to provide the
   client with an address validation token that can be used to validate
   future connections.  In a future connection, the client includes this
   token in Initial packets to provide address validation.  The client
   MUST include the token in all Initial packets it sends, unless a
   Retry replaces the token with a newer one.  The client MUST NOT use
   the token provided in a Retry for future connections.  Servers MAY
   discard any Initial packet that does not carry the expected token.

   A token received in a NEW_TOKEN frame is applicable to any server
   that the connection is considered authoritative for (e.g., server
   names included in the certificate).  When connecting to a server for
   which the client retains an applicable and unused token, it SHOULD
   include that token in the Token field of its Initial packet.
   Including a token might allow the server to validate the client
   address without an additional round trip.  A client MUST NOT include
   a token that is not applicable to the server that it is connecting
   to, unless the client has the knowledge that the server that issued
   the token and the server the client is connecting to are jointly
   managing the tokens.  A client MAY use a token from any previous
   connection to that server.
-/
/-- RFC 9000 8.1.3: "The client MUST NOT use the token provided in a Retry for
future connections." "A client MUST NOT include a token that is not
applicable to the server that it is connecting to, unless the client has the
knowledge that the server that issued the token and the server the client is
connecting to are jointly managing the tokens." The token of the first
Initial of a new connection: `fromRetry` it came in a Retry; `applicable` the
server is one the token's connection was authoritative for; `jointly` the
servers manage tokens jointly. -/
def FutureTokenOk (fromRetry applicable jointly : Bool) : Prop :=
  fromRetry = false ∧ (applicable = true ∨ jointly = true)

/- RFC 9000 §8.1.3, verbatim:

   A token received in a NEW_TOKEN frame is applicable to any server
   that the connection is considered authoritative for (e.g., server
   names included in the certificate).  When connecting to a server for
   which the client retains an applicable and unused token, it SHOULD
   include that token in the Token field of its Initial packet.
   Including a token might allow the server to validate the client
   address without an additional round trip.  A client MUST NOT include
   a token that is not applicable to the server that it is connecting
   to, unless the client has the knowledge that the server that issued
   the token and the server the client is connecting to are jointly
   managing the tokens.  A client MAY use a token from any previous
   connection to that server.

   A client SHOULD NOT reuse a token from a NEW_TOKEN frame for
   different connection attempts.  Reusing a token allows connections to
   be linked by entities on the network path; see Section 9.5.
-/
/-- RFC 9000 8.1.3: "When connecting to a server for which the client retains
an applicable and unused token, it SHOULD include that token in the Token
field of its Initial packet." "A client SHOULD NOT reuse a token from a
NEW_TOKEN frame for different connection attempts." -/
def FutureTokenRecommended (retainedUnused included reused : Bool) : Prop :=
  (retainedUnused = true → included = true) ∧ reused = false

/- RFC 9000 §8.1.3, verbatim:

   A token issued with NEW_TOKEN MUST NOT include information that would
   allow values to be linked by an observer to the connection on which
   it was issued.  For example, it cannot include the previous
   connection ID or addressing information, unless the values are
   encrypted.  A server MUST ensure that every NEW_TOKEN frame it sends
   is unique across all clients, with the exception of those sent to
   repair losses of previously sent NEW_TOKEN frames.  Information that
   allows the server to distinguish between tokens from Retry and
   NEW_TOKEN MAY be accessible to entities other than the server.
-/
/-- RFC 9000 8.1.3: "A server MUST ensure that every NEW_TOKEN frame it sends
is unique across all clients, with the exception of those sent to repair
losses of previously sent NEW_TOKEN frames." "A token issued with NEW_TOKEN
MUST NOT include information that would allow values to be linked by an
observer to the connection on which it was issued." `sent`: the NEW_TOKEN
tokens the server sent, each with whether it repairs a loss;
`unlinkable`: the observer property of the server's tokens. -/
def NewTokensOk (unlinkable : Prop) (sent : List (Bytes × Bool)) : Prop :=
  unlinkable ∧ ((sent.filter (fun t => !t.2)).map (·.1)).Nodup ∧
  ∀ t ∈ sent, t.2 = true → ∃ u ∈ sent, u.2 = false ∧ u.1 = t.1

/- RFC 9000 §8.1.3, verbatim:

   Unlike the token that is created for a Retry packet, which is used
   immediately, the token sent in the NEW_TOKEN frame can be used after
   some period of time has passed.  Thus, a token SHOULD have an
   expiration time, which could be either an explicit expiration time or
   an issued timestamp that can be used to dynamically calculate the
   expiration time.  A server can store the expiration time or include
   it in an encrypted form in the token.
-/
/-- RFC 9000 8.1.3: "a token SHOULD have an expiration time, which could be
either an explicit expiration time or an issued timestamp that can be used to
dynamically calculate the expiration time." -/
def TokenExpiryRecommended (expiry : IssuedToken → Option Rat) (issued : List IssuedToken) : Prop :=
  ∀ t ∈ issued, t.kind = .newToken → (expiry t).isSome

/- RFC 9000 §8.1.3, verbatim:

   When a server receives an Initial packet with an address validation
   token, it MUST attempt to validate the token, unless it has already
   completed address validation.  If the token is invalid, then the
   server SHOULD proceed as if the client did not have a validated
   address, including potentially sending a Retry packet.  Tokens
   provided with NEW_TOKEN frames and Retry packets can be distinguished
   by servers (see Section 8.1.1), and the latter can be validated more
   strictly.  If the validation succeeds, the server SHOULD then allow
   the handshake to proceed.
-/
/- RFC 9000 §8.1.2, verbatim:

   If a server receives a client Initial that contains an invalid Retry
   token but is otherwise valid, it knows the client will not accept
   another Retry token.  The server can discard such a packet and allow
   the client to time out to detect handshake failure, but that could
   impose a significant latency penalty on the client.  Instead, the
   server SHOULD immediately close (Section 10.2) the connection with an
   INVALID_TOKEN error.  Note that a server has not established any
   state for the connection at this point and so does not enter the
   closing period.
-/
/-- RFC 9000 8.1.3: "When a server receives an Initial packet with an address
validation token, it MUST attempt to validate the token, unless it has
already completed address validation. If the token is invalid, then the
server SHOULD proceed as if the client did not have a validated address,
including potentially sending a Retry packet."

RFC 9000 8.1.2: "If a server receives a
client Initial that contains an invalid Retry token but is otherwise valid,
... the server SHOULD immediately close (Section 10.2) the connection with an
INVALID_TOKEN error." -/
def TokenCheckOk (tokenPresent alreadyValidated attempted : Bool) : Prop :=
  tokenPresent = true → alreadyValidated = false → attempted = true

/- RFC 9000 §8.1.2, verbatim:

   If a server receives a client Initial that contains an invalid Retry
   token but is otherwise valid, it knows the client will not accept
   another Retry token.  The server can discard such a packet and allow
   the client to time out to detect handshake failure, but that could
   impose a significant latency penalty on the client.  Instead, the
   server SHOULD immediately close (Section 10.2) the connection with an
   INVALID_TOKEN error.  Note that a server has not established any
   state for the connection at this point and so does not enter the
   closing period.
-/
/- RFC 9000 §8.1.3, verbatim:

   When a server receives an Initial packet with an address validation
   token, it MUST attempt to validate the token, unless it has already
   completed address validation.  If the token is invalid, then the
   server SHOULD proceed as if the client did not have a validated
   address, including potentially sending a Retry packet.  Tokens
   provided with NEW_TOKEN frames and Retry packets can be distinguished
   by servers (see Section 8.1.1), and the latter can be validated more
   strictly.  If the validation succeeds, the server SHOULD then allow
   the handshake to proceed.
-/
def InvalidTokenRecommended (kind : Option TokenKind) (valid : Bool) (addressValidated : Bool)
    (closeWith : Option TransportError) : Prop :=
  valid = false →
    (kind = some .retry → closeWith = some .invalidToken) ∧
    (kind ≠ some .retry → addressValidated = false)

/- RFC 9000 §8.1.4, verbatim:

   An address validation token MUST be difficult to guess.  Including a
   random value with at least 128 bits of entropy in the token would be
   sufficient, but this depends on the server remembering the value it
   sends to clients.

   A token-based scheme allows the server to offload any state
   associated with validation to the client.  For this design to work,
   the token MUST be covered by integrity protection against
   modification or falsification by clients.  Without integrity
   protection, malicious clients could generate or guess values for
   tokens that would be accepted by the server.  Only the server
   requires access to the integrity protection key for tokens.

   Tokens sent in NEW_TOKEN frames MUST include information that allows
   the server to verify that the client IP address has not changed from
   when the token was issued.  Servers can use tokens from NEW_TOKEN
   frames in deciding not to send a Retry packet, even if the client
   address has changed.  If the client IP address has changed, the
   server MUST adhere to the anti-amplification limit; see Section 8.
   Note that in the presence of NAT, this requirement might be
   insufficient to protect other hosts that share the NAT from
   amplification attacks.

   Attackers could replay tokens to use servers as amplifiers in DDoS
   attacks.  To protect against such attacks, servers MUST ensure that
   replay of tokens is prevented or limited.  Servers SHOULD ensure that
   tokens sent in Retry packets are only accepted for a short time, as
   they are returned immediately by clients.  Tokens that are provided
   in NEW_TOKEN frames (Section 19.7) need to be valid for longer but
   SHOULD NOT be accepted multiple times.  Servers are encouraged to
   allow tokens to be used only once, if possible; tokens MAY include
   additional information about clients to further narrow applicability
   or reuse.
-/
/-- RFC 9000 8.1.4: "An address validation token MUST be difficult to guess."
"the token MUST be covered by integrity protection against modification or
falsification by clients." "Tokens sent in NEW_TOKEN frames MUST include
information that allows the server to verify that the client IP address has
not changed from when the token was issued." "If the client IP address has
changed, the server MUST adhere to the anti-amplification limit". "servers
MUST ensure that replay of tokens is prevented or limited." `hardToGuess`,
`integrityProtected` and `replayLimited` are those properties of the
server's token scheme; `addressOf tok`: the client IP address the server
reads from a NEW_TOKEN token. -/
def TokenSchemeOk (hardToGuess integrityProtected replayLimited : Prop)
    (addressOf : Bytes → Option Bytes) (issued : List IssuedToken) : Prop :=
  hardToGuess ∧ integrityProtected ∧ replayLimited ∧
  ∀ t ∈ issued, t.kind = .newToken → addressOf t.value = some t.client.host

/- RFC 9000 §8.1.4, verbatim:

   There is no need for a single well-defined format for the token
   because the server that generates the token also consumes it.  Tokens
   sent in Retry packets SHOULD include information that allows the
   server to verify that the source IP address and port in client
   packets remain constant.

   Attackers could replay tokens to use servers as amplifiers in DDoS
   attacks.  To protect against such attacks, servers MUST ensure that
   replay of tokens is prevented or limited.  Servers SHOULD ensure that
   tokens sent in Retry packets are only accepted for a short time, as
   they are returned immediately by clients.  Tokens that are provided
   in NEW_TOKEN frames (Section 19.7) need to be valid for longer but
   SHOULD NOT be accepted multiple times.  Servers are encouraged to
   allow tokens to be used only once, if possible; tokens MAY include
   additional information about clients to further narrow applicability
   or reuse.
-/
/-- RFC 9000 8.1.4: "Tokens sent in Retry packets SHOULD include information
that allows the server to verify that the source IP address and port in
client packets remain constant." "Servers SHOULD ensure that tokens sent in
Retry packets are only accepted for a short time, as they are returned
immediately by clients. Tokens that are provided in NEW_TOKEN frames ...
need to be valid for longer but SHOULD NOT be accepted multiple times."
`addrPortOf tok`: the client address the server reads from a Retry token;
`acceptedTimes tok`: how often the server accepted the token;
`retryWindow`: the short time a Retry token is accepted for. -/
def TokenSchemeRecommended (addrPortOf : Bytes → Option Address) (acceptedTimes : Bytes → Nat)
    (acceptedAt : Bytes → List Rat) (retryWindow : Rat) (issued : List IssuedToken) : Prop :=
  ∀ t ∈ issued,
    (t.kind = .retry → addrPortOf t.value = some t.client ∧
      ∀ a ∈ acceptedAt t.value, a ≤ t.issuedAt + retryWindow) ∧
    (t.kind = .newToken → acceptedTimes t.value ≤ 1)

/- RFC 9000 §9.3, verbatim:

   After verifying a new client address, the server SHOULD send new
   address validation tokens (Section 8) to the client.
-/
/-- RFC 9000 9.3: "After verifying a new client address, the server SHOULD
send new address validation tokens (Section 8) to the client." -/
def TokensAfterMigrationRecommended (newAddressValidated sentNewToken : Bool) : Prop :=
  newAddressValidated = true → sentNewToken = true

end QuicSpec.Endpoint

end
