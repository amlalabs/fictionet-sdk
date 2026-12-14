import Quic.Spec.Recovery

import Quic.Spec.Recovery.Rules
section

/-!
# QUIC connection migration (RFC 9000 section 9)

The rules of RFC 9000 section 9 on the addresses an endpoint sends from and
to: when it may migrate (9), probing (9.1), responding to a peer's migration
(9.3, 9.3.1 to 9.3.3), congestion and RTT state on a new path (9.4),
connection ID use across paths (9.5), the server's preferred address (9.6.1
to 9.6.3) and the IPv6 flow label (9.7).

The rules read one endpoint's trace of path events, oldest first. Path
validation itself is `QuicPathValidation`.
-/

namespace QuicSpec.Migration

open QuicSpec

/- RFC 9000 §8.2, verbatim:

   Path validation is used by both peers during connection migration
   (see Section 9) to verify reachability after a change of address.  In
   path validation, endpoints test reachability between a specific local
   address and a specific peer address, where an address is the 2-tuple
   of IP address and port.
-/
/-- An IP address and UDP port (RFC 9000 8.2: "an address is the 2-tuple of IP
address and port"). -/
structure Address where
  host : Bytes
  port : Nat
  deriving DecidableEq

/- RFC 9000 §8.2, verbatim:

   Path validation is used by both peers during connection migration
   (see Section 9) to verify reachability after a change of address.  In
   path validation, endpoints test reachability between a specific local
   address and a specific peer address, where an address is the 2-tuple
   of IP address and port.
-/
/-- One endpoint's view of a network path: its local address and the peer's. -/
structure Path where
  localAddr : Address
  remote : Address
  deriving DecidableEq

/- RFC 9000 §9.1, verbatim:

   PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID, and PADDING frames
   are "probing frames", and all other frames are "non-probing frames".
   A packet containing only probing frames is a "probing packet", and a
   packet containing any other frame is a "non-probing packet".
-/
/-- 9.1: "PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID, and PADDING frames
are "probing frames", and all other frames are "non-probing frames". A packet
containing only probing frames is a "probing packet", and a packet containing
any other frame is a "non-probing packet"." -/
def ProbingFrame : Frame → Prop
  | .pathChallenge _ | .pathResponse _ | .newConnectionId .. | .padding => True
  | _ => False

/- RFC 9000 §9.1, verbatim:

   PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID, and PADDING frames
   are "probing frames", and all other frames are "non-probing frames".
   A packet containing only probing frames is a "probing packet", and a
   packet containing any other frame is a "non-probing packet".
-/
def ProbingPacket (frames : List Frame) : Prop := ∀ f ∈ frames, ProbingFrame f

/- RFC 9000 §9, verbatim:

   The use of a connection ID allows connections to survive changes to
   endpoint addresses (IP address and port), such as those caused by an
   endpoint migrating to a new network.  This section describes the
   process by which an endpoint migrates to a new address.
-/
/- RFC 9000 §8.2.3, verbatim:

   Path validation succeeds when a PATH_RESPONSE frame is received that
   contains the data that was sent in a previous PATH_CHALLENGE frame.
   A PATH_RESPONSE frame received on any network path validates the path
   on which the PATH_CHALLENGE was sent.
-/
/-- What one endpoint does and sees on its paths. -/
inductive PathEvent
  /-- A packet sent on `path` with Destination Connection ID `dcid`. -/
  | sent (path : Path) (dcid : Bytes) (frames : List Frame)
  /-- A packet received and successfully processed on `path`, with packet
  number `pn`. -/
  | received (path : Path) (pn : Nat) (frames : List Frame)
  /-- Path validation of `path` started (a PATH_CHALLENGE was sent on it,
  RFC 9000 8.2.1). -/
  | validationStarted (path : Path)
  | validationSucceeded (path : Path)
  | validationFailed (path : Path)
  /-- 9.4: the congestion controller and RTT estimator of `path` were reset
  to their initial values. -/
  | recoveryReset (path : Path)

abbrev Trace := List PathEvent

/-- The path a packet sent at position `i` used. -/
def sentPath : PathEvent → Option Path
  | .sent p _ _ => some p
  | _ => none

/- RFC 9000 §8.2.3, verbatim:

   Path validation succeeds when a PATH_RESPONSE frame is received that
   contains the data that was sent in a previous PATH_CHALLENGE frame.
   A PATH_RESPONSE frame received on any network path validates the path
   on which the PATH_CHALLENGE was sent.
-/
/-- Path validation of `p` succeeded at some position before `i`. -/
def ValidatedBefore (tr : Trace) (i : Nat) (p : Path) : Prop :=
  ∃ j : Nat, j < i ∧ tr[j]? = some (PathEvent.validationSucceeded p)

/- RFC 9000 §9, verbatim:

   The design of QUIC relies on endpoints retaining a stable address for
   the duration of the handshake.  An endpoint MUST NOT initiate
   connection migration before the handshake is confirmed, as defined in
   Section 4.1.2 of [QUIC-TLS].
-/
/- RFC 9000 §9.2, verbatim:

   An endpoint can migrate a connection to a new local address by
   sending packets containing non-probing frames from that address.
-/
/-- 9: "An endpoint MUST NOT initiate connection migration before the
handshake is confirmed". Initiating migration is sending a non-probing
packet from a local address other than the one the handshake used (9.2: "An
endpoint can migrate a connection to a new local address by sending packets
containing non-probing frames from that address"). `confirmedAt i`: the
handshake was confirmed before position `i`. -/
def NoEarlyMigration (handshakePath : Path) (confirmedAt : Nat → Prop) (tr : Trace) : Prop :=
  ∀ (i : Nat) p dcid frames, tr[i]? = some (PathEvent.sent p dcid frames) → ¬ ProbingPacket frames →
    p.localAddr ≠ handshakePath.localAddr → confirmedAt i

/- RFC 9000 §9, verbatim:

   If the peer sent the disable_active_migration transport parameter, an
   endpoint also MUST NOT send packets (including probing packets; see
   Section 9.1) from a different local address to the address the peer
   used during the handshake, unless the endpoint has acted on a
   preferred_address transport parameter from the peer.  If the peer
   violates this requirement, the endpoint MUST either drop the incoming
   packets on that path without generating a Stateless Reset or proceed
   with path validation and allow the peer to migrate.  Generating a
   Stateless Reset or closing the connection would allow third parties
   in the network to cause connections to close by spoofing or otherwise
   manipulating observed traffic.
-/
/- RFC 9000 §18.2, verbatim:

   disable_active_migration (0x0c):  The disable active migration
      transport parameter is included if the endpoint does not support
      active connection migration (Section 9) on the address being used
      during the handshake.  An endpoint that receives this transport
      parameter MUST NOT use a new local address when sending to the
      address that the peer used during the handshake.  This transport
      parameter does not prohibit connection migration after a client
      has acted on a preferred_address transport parameter.  This
      parameter is a zero-length value.
-/
/-- 9: "If the peer sent the disable_active_migration transport parameter, an
endpoint also MUST NOT send packets (including probing packets; see Section
9.1) from a different local address to the address the peer used during the
handshake, unless the endpoint has acted on a preferred_address transport
parameter from the peer." 18.2: "An endpoint that receives this transport
parameter MUST NOT use a new local address when sending to the address that
the peer used during the handshake." -/
def DisableMigrationOk (peerDisabled actedOnPreferred : Bool) (handshakePath : Path)
    (tr : Trace) : Prop :=
  peerDisabled = true → actedOnPreferred = false →
    ∀ e ∈ tr, ∀ p, sentPath e = some p → p.remote = handshakePath.remote →
      p.localAddr = handshakePath.localAddr

/- RFC 9000 §9, verbatim:

   If the peer sent the disable_active_migration transport parameter, an
   endpoint also MUST NOT send packets (including probing packets; see
   Section 9.1) from a different local address to the address the peer
   used during the handshake, unless the endpoint has acted on a
   preferred_address transport parameter from the peer.  If the peer
   violates this requirement, the endpoint MUST either drop the incoming
   packets on that path without generating a Stateless Reset or proceed
   with path validation and allow the peer to migrate.  Generating a
   Stateless Reset or closing the connection would allow third parties
   in the network to cause connections to close by spoofing or otherwise
   manipulating observed traffic.
-/
/-- 9: "If the peer violates this requirement, the endpoint MUST either drop
the incoming packets on that path without generating a Stateless Reset or
proceed with path validation and allow the peer to migrate." -/
inductive DisabledMigrationResponse
  | dropWithoutReset
  | validateAndAllow

/- RFC 9000 §9, verbatim:

   Not all changes of peer address are intentional, or active,
   migrations.  The peer could experience NAT rebinding: a change of
   address due to a middlebox, usually a NAT, allocating a new outgoing
   port or even a new outgoing IP address for a flow.  An endpoint MUST
   perform path validation (Section 8.2) if it detects any change to a
   peer's address, unless it has previously validated that address.
-/
/- RFC 9000 §9.3, verbatim:

   If the recipient permits the migration, it MUST send subsequent
   packets to the new peer address and MUST initiate path validation
   (Section 8.2) to verify the peer's ownership of the address if
   validation is not already underway.  If the recipient has no unused
   connection IDs from the peer, it will not be able to send anything on
   the new path until the peer provides one; see Section 9.5.
-/
/-- 9.3: "if validation is not already underway": path validation of `p`
started before position `i` and had neither succeeded nor failed by then. -/
def ValidationUnderway (tr : Trace) (i : Nat) (p : Path) : Prop :=
  ∃ j : Nat, j < i ∧ tr[j]? = some (PathEvent.validationStarted p) ∧
    ∀ k : Nat, j < k → k < i →
      tr[k]? ≠ some (PathEvent.validationSucceeded p) ∧ tr[k]? ≠ some (PathEvent.validationFailed p)

/-- 9: "An endpoint MUST perform path validation (Section 8.2) if it detects
any change to a peer's address, unless it has previously validated that
address." 9.3: "If the recipient permits the migration, it MUST send
subsequent packets to the new peer address and MUST initiate path validation
(Section 8.2) to verify the peer's ownership of the address if validation is
not already underway." `current i`: the peer address in use before `i`.

The RFC lets an endpoint refuse a migration only by not processing the
packets that make it: 9, "If the peer violates this requirement [the
disable_active_migration transport parameter], the endpoint MUST either drop
the incoming packets on that path without generating a Stateless Reset or
proceed with path validation and allow the peer to migrate", and "If a client
receives packets from an unknown server address, the client MUST discard
these packets" (`ClientDiscardsUnknownServer`). A packet in the trace
(`PathEvent.received`) was received and successfully processed, so the
endpoint permitted the migration it makes. -/
def MigrationResponseOk (current : Nat → Address) (tr : Trace) : Prop :=
  ∀ (i : Nat) p pn frames, tr[i]? = some (PathEvent.received p pn frames) → p.remote ≠ current i →
    ¬ ProbingPacket frames →
      (ValidatedBefore tr i p ∨ ValidationUnderway tr i p ∨
        ∃ j : Nat, i ≤ j ∧ tr[j]? = some (PathEvent.validationStarted p)) ∧
      (∀ (k : Nat) q dcid fs, i < k → tr[k]? = some (PathEvent.sent q dcid fs) → ¬ ProbingPacket fs →
        q.localAddr = p.localAddr →
        (∀ (m : Nat) q' pn' fs', i < m → m < k → tr[m]? = some (PathEvent.received q' pn' fs') →
          ¬ ProbingPacket fs' → q'.remote = p.remote) →
        q.remote = p.remote)

/- RFC 9000 §9.3, verbatim:

   An endpoint only changes the address to which it sends packets in
   response to the highest-numbered non-probing packet.  This ensures
   that an endpoint does not send packets to an old peer address in the
   case that it receives reordered packets.
-/
/-- 9.3: "An endpoint only changes the address to which it sends packets in
response to the highest-numbered non-probing packet." The peer address in
use after the received non-probing packets `received` (packet number and
peer address, in arrival order) is the address of the highest-numbered one. -/
def PeerAddressFollowsHighest (received : List (Nat × Address)) (current : Address) : Prop :=
  received = [] ∨ ∃ pn, (pn, current) ∈ received ∧ ∀ q ∈ received, q.1 ≤ pn

/- RFC 9000 §9, verbatim:

   This document limits migration of connections to new client
   addresses, except as described in Section 9.6.  Clients are
   responsible for initiating all migrations.  Servers do not send non-
   probing packets (see Section 9.1) toward a client address until they
   see a non-probing packet from that address.  If a client receives
   packets from an unknown server address, the client MUST discard these
   packets.
-/
/-- 9: "Servers do not send non-probing packets (see Section 9.1) toward a
client address until they see a non-probing packet from that address." "If
a client receives packets from an unknown server address, the client MUST
discard these packets." `known a`: the client knows `a` as an address of the
server (the one it connected to, or a preferred address, 9.6). -/
def ClientDiscardsUnknownServer (known : Address → Prop) (fromAddr : Address) (discarded : Bool) :
    Prop :=
  ¬ known fromAddr → discarded = true

/- RFC 9000 §9.3.2, verbatim:

   To protect the connection from failing due to such a spurious
   migration, an endpoint MUST revert to using the last validated peer
   address when validation of a new peer address fails.  Additionally,
   receipt of packets with higher packet numbers from the legitimate
   peer address will trigger another connection migration.  This will
   cause the validation of the address of the spurious migration to be
   abandoned, thus containing migrations initiated by the attacker
   injecting a single packet.

   If an endpoint has no state about the last validated peer address, it
   MUST close the connection silently by discarding all connection
   state.  This results in new packets on the connection being handled
   generically.  For instance, an endpoint MAY send a Stateless Reset in
   response to any further incoming packets.
-/
/-- 9.3.2: "To protect the connection from failing due to such a spurious
migration, an endpoint MUST revert to using the last validated peer address
when validation of a new peer address fails." "If an endpoint has no state
about the last validated peer address, it MUST close the connection silently
by discarding all connection state." `lastValidated`: the last validated
peer address, if the endpoint kept it; `after`: the peer address it sends to
after the failure, or none when it discarded the connection. -/
def ValidationFailureOk (lastValidated after : Option Address) : Prop :=
  after = lastValidated

/- RFC 9000 §9.3.3, verbatim:

   In response to an apparent migration, endpoints MUST validate the
   previously active path using a PATH_CHALLENGE frame.  This induces
   the sending of new packets on that path.  If the path is no longer
   viable, the validation attempt will time out and fail; if the path is
   viable but no longer desired, the validation will succeed but only
   results in probing packets being sent on the path.
-/
/-- 9.3.3: "In response to an apparent migration, endpoints MUST validate the
previously active path using a PATH_CHALLENGE frame." When the peer address
changes from `previous` to `p.remote` at position `i`, validation of the
previously active path starts at or after `i`. -/
def PreviousPathRevalidated (tr : Trace) (i : Nat) (previous : Path) : Prop :=
  ∃ j : Nat, i ≤ j ∧ tr[j]? = some (PathEvent.validationStarted previous)

/- RFC 9000 §9.3.3, verbatim:

   An endpoint that receives a PATH_CHALLENGE on an active path SHOULD
   send a non-probing packet in response.  If the non-probing packet
   arrives before any copy made by an attacker, this results in the
   connection being migrated back to the original path.  Any subsequent
   migration to another path restarts this entire process.
-/
/-- 9.3.3: "An endpoint that receives a PATH_CHALLENGE on an active path
SHOULD send a non-probing packet in response." -/
def ChallengeAnsweredNonProbing (tr : Trace) (i : Nat) (p : Path) : Prop :=
  ∃ j dcid frames, i < j ∧ tr[j]? = some (PathEvent.sent p dcid frames) ∧ ¬ ProbingPacket frames

/- RFC 9000 §9.4, verbatim:

   On confirming a peer's ownership of its new address, an endpoint MUST
   immediately reset the congestion controller and round-trip time
   estimator for the new path to initial values (see Appendices A.3 and
   B.3 of [QUIC-RECOVERY]) unless the only change in the peer's address
   is its port number.  Because port-only changes are commonly the
   result of NAT rebinding or other middlebox activity, the endpoint MAY
   instead retain its congestion control state and round-trip estimate
   in those cases instead of reverting to initial values.  In cases
   where congestion control state retained from an old path is used on a
   new path with substantially different characteristics, a sender could
   transmit too aggressively until the congestion controller and the RTT
   estimator have adapted.  Generally, implementations are advised to be
   cautious when using previous values on a new path.
-/
/-- 9.4: "On confirming a peer's ownership of its new address, an endpoint
MUST immediately reset the congestion controller and round-trip time
estimator for the new path to initial values (see Appendices A.3 and B.3 of
[QUIC-RECOVERY]) unless the only change in the peer's address is its port
number." `old` is the path in use before the migration. -/
def RecoveryResetOnMigration (tr : Trace) (old new : Path) (i : Nat) : Prop :=
  tr[i]? = some (PathEvent.validationSucceeded new) → new.remote.host ≠ old.remote.host →
    tr[i + 1]? = some (PathEvent.recoveryReset new)

/- RFC 9000 §9.4, verbatim:

   The capacity available on the new path might not be the same as the
   old path.  Packets sent on the old path MUST NOT contribute to
   congestion control or RTT estimation for the new path.
-/
/-- 9.4: "Packets sent on the old path MUST NOT contribute to congestion
control or RTT estimation for the new path." `pathOf n`: the path a packet
number was sent on; a sample or congestion signal for `path` reads only
packets sent on it. -/
def OldPathExcluded (pathOf : Nat → Path) (path : Path) (contributing : List Nat) : Prop :=
  ∀ n ∈ contributing, pathOf n = path

/- RFC 9000 §9.4, verbatim:

   A sender can make exceptions for probe packets so that their loss
   detection is independent and does not unduly cause the congestion
   controller to reduce its sending rate.  An endpoint might set a
   separate timer when a PATH_CHALLENGE is sent, which is canceled if
   the corresponding PATH_RESPONSE is received.  If the timer fires
   before the PATH_RESPONSE is received, the endpoint might send a new
   PATH_CHALLENGE and restart the timer for a longer period of time.
   This timer SHOULD be set as described in Section 6.2.1 of
   [QUIC-RECOVERY] and MUST NOT be more aggressive.
-/
/-- 9.4: "This timer SHOULD be set as described in Section 6.2.1 of
[QUIC-RECOVERY] and MUST NOT be more aggressive." The timer an endpoint sets
for a PATH_CHALLENGE is at least the PTO period. -/
def ChallengeTimerOk (ptoPeriod timer : Rat) : Prop := ptoPeriod ≤ timer

/- RFC 9000 §9.5, verbatim:

   An endpoint MUST NOT reuse a connection ID when sending from more
   than one local address -- for example, when initiating connection
   migration as described in Section 9.2 or when probing a new network
   path as described in Section 9.1.

   Similarly, an endpoint MUST NOT reuse a connection ID when sending to
   more than one destination address.  Due to network changes outside
   the control of its peer, an endpoint might receive packets from a new
   source address with the same Destination Connection ID field value,
   in which case it MAY continue to use the current connection ID with
   the new remote address while still sending from the same local
   address.
-/
/-- 9.5: "An endpoint MUST NOT reuse a connection ID when sending from more
than one local address"; "Similarly, an endpoint MUST NOT reuse a connection
ID when sending to more than one destination address. Due to network changes
outside the control of its peer, an endpoint might receive packets from a
new source address with the same Destination Connection ID field value, in
which case it MAY continue to use the current connection ID with the new
remote address while still sending from the same local address."
`rebound p dcid`: packets arrived from `p.remote` carrying the endpoint's
connection ID that is paired with `dcid`, without the peer changing it. -/
def ConnectionIdPerPath (rebound : Path → Bytes → Prop) (tr : Trace) : Prop :=
  ∀ e₁ ∈ tr, ∀ e₂ ∈ tr, ∀ p q dcid f₁ f₂,
    e₁ = .sent p dcid f₁ → e₂ = .sent q dcid f₂ → dcid ≠ [] →
      p.localAddr = q.localAddr ∧ (p.remote = q.remote ∨ rebound q dcid ∨ rebound p dcid)

/- RFC 9000 §9.5, verbatim:

   An endpoint SHOULD NOT initiate migration with a peer that has
   requested a zero-length connection ID, because traffic over the new
   path might be trivially linkable to traffic over the old one.  If the
   server is able to associate packets with a zero-length connection ID
   to the right connection, it means that the server is using other
   information to demultiplex packets.  For example, a server might
   provide a unique address to every client -- for instance, using HTTP
   alternative services [ALTSVC].  Information that might allow correct
   routing of packets across multiple network paths will also allow
   activity on those paths to be linked by entities other than the peer.
-/
/-- 9.5: "An endpoint SHOULD NOT initiate migration with a peer that has
requested a zero-length connection ID". -/
def ZeroLengthNoMigration (peerCidEmpty : Bool) (handshakePath : Path) (tr : Trace) : Prop :=
  peerCidEmpty = true →
    ∀ e ∈ tr, ∀ p, sentPath e = some p → p.localAddr = handshakePath.localAddr

/- RFC 9000 §9.5, verbatim:

   An endpoint that exhausts available connection IDs cannot probe new
   paths or initiate migration, nor can it respond to probes or attempts
   by its peer to migrate.  To ensure that migration is possible and
   packets sent on different paths cannot be correlated, endpoints
   SHOULD provide new connection IDs before peers migrate; see
   Section 5.1.1.  If a peer might have exhausted available connection
   IDs, a migrating endpoint could include a NEW_CONNECTION_ID frame in
   all packets sent on a new network path.
-/
/-- 9.5: "endpoints SHOULD provide new connection IDs before peers migrate;
see Section 5.1.1." `unusedAtPeer`: the connection IDs issued to the peer
that it has not used. -/
def CidsBeforeMigration (unusedAtPeer : Nat) : Prop := 0 < unusedAtPeer

/- RFC 9000 §9.6.1, verbatim:

   As soon as path validation succeeds, the client SHOULD begin sending
   all future packets to the new server address using the new connection
   ID and discontinue use of the old server address.  If path validation
   fails, the client MUST continue sending all future packets to the
   server's original IP address.
-/
/- RFC 9000 §9.6.2, verbatim:

   A client that migrates to a preferred address MUST validate the
   address it chooses before migrating; see Section 21.5.3.
-/
/- RFC 9000 §9.6.3, verbatim:

   If path validation of the server's preferred address succeeds, the
   client MUST abandon validation of the original address and migrate to
   using the server's preferred address.  If path validation of the
   server's preferred address fails but validation of the server's
   original address succeeds, the client MAY migrate to its new address
   and continue sending to the server's original address.
-/
/-- 9.6.1: "If path validation fails, the client MUST continue sending all
future packets to the server's original IP address." 9.6.2: "A client that
migrates to a preferred address MUST validate the address it chooses before
migrating". 9.6.3: "If path validation of the server's preferred address
succeeds, the client MUST abandon validation of the original address and
migrate to using the server's preferred address." -/
def PreferredAddressClientOk (original preferred : Address) (tr : Trace) : Prop :=
  (∀ (i : Nat) p dcid frames, tr[i]? = some (PathEvent.sent p dcid frames) → p.remote = preferred →
    ¬ ProbingPacket frames → ValidatedBefore tr i p) ∧
  (∀ i p, tr[i]? = some (PathEvent.validationFailed p) → p.remote = preferred →
    ∀ (j : Nat) q dcid frames, i < j → tr[j]? = some (PathEvent.sent q dcid frames) → ¬ ProbingPacket frames →
      q.remote = original)

/- RFC 9000 §9.6.1, verbatim:

   Once the handshake is confirmed, the client SHOULD select one of the
   two addresses provided by the server and initiate path validation
   (see Section 8.2).  A client constructs packets using any previously
   unused active connection ID, taken from either the preferred_address
   transport parameter or a NEW_CONNECTION_ID frame.

   As soon as path validation succeeds, the client SHOULD begin sending
   all future packets to the new server address using the new connection
   ID and discontinue use of the old server address.  If path validation
   fails, the client MUST continue sending all future packets to the
   server's original IP address.
-/
/-- 9.6.1: "Once the handshake is confirmed, the client SHOULD select one of
the two addresses provided by the server and initiate path validation".
"As soon as path validation succeeds, the client SHOULD begin sending all
future packets to the new server address using the new connection ID and
discontinue use of the old server address." -/
def PreferredAddressClientRecommended (preferred : Address) (confirmedAt : Nat → Prop)
    (tr : Trace) : Prop :=
  (∃ (i : Nat) (p : Path), confirmedAt i ∧ tr[i]? = some (PathEvent.validationStarted p) ∧ p.remote = preferred) ∧
  ∀ i p, tr[i]? = some (PathEvent.validationSucceeded p) → p.remote = preferred →
    ∀ (j : Nat) q dcid frames, i < j → tr[j]? = some (PathEvent.sent q dcid frames) → q.remote = preferred

/- RFC 9000 §9.6.2, verbatim:

   A server might receive a packet addressed to its preferred IP address
   at any time after it accepts a connection.  If this packet contains a
   PATH_CHALLENGE frame, the server sends a packet containing a
   PATH_RESPONSE frame as per Section 8.2.  The server MUST send non-
   probing packets from its original address until it receives a non-
   probing packet from the client at its preferred address and until the
   server has validated the new path.

   The server MUST probe on the path toward the client from its
   preferred address.  This helps to guard against spurious migration
   initiated by an attacker.
-/
/-- 9.6.2: "The server MUST send non-probing packets from its original address
until it receives a non-probing packet from the client at its preferred
address and until the server has validated the new path." "The server MUST
probe on the path toward the client from its preferred address."
`preferred`: the server's preferred address. -/
def PreferredAddressServerOk (original preferred : Address) (tr : Trace) : Prop :=
  (∀ (i : Nat) p dcid frames, tr[i]? = some (PathEvent.sent p dcid frames) → ¬ ProbingPacket frames →
    p.localAddr = preferred →
      (∃ (j : Nat) (q : Path) (pn : Nat) (fs : List Frame), j < i ∧ tr[j]? = some (PathEvent.received q pn fs) ∧ q.localAddr = preferred ∧
        ¬ ProbingPacket fs) ∧ ValidatedBefore tr i p) ∧
  (∀ (i : Nat) q pn fs, tr[i]? = some (PathEvent.received q pn fs) → q.localAddr = preferred →
    ∃ j : Nat, i ≤ j ∧ ∃ p, tr[j]? = some (PathEvent.validationStarted p) ∧ p.localAddr = preferred) ∧
  original ≠ preferred

/- RFC 9000 §9.6.2, verbatim:

   The addresses that a server provides in the preferred_address
   transport parameter are only valid for the connection in which they
   are provided.  A client MUST NOT use these for other connections,
   including connections that are resumed from the current connection.
-/
/-- 9.6.2: "A client MUST NOT use these for other connections, including
connections that are resumed from the current connection." `fromConnection
a c`: address `a` was provided as a preferred address on connection `c`. -/
def PreferredAddressScoped (fromConnection : Address → Nat → Prop) (connection : Nat)
    (a : Address) (used : Bool) : Prop :=
  used = true → (∃ c, fromConnection a c) → fromConnection a connection

/- RFC 9000 §9.7, verbatim:

   Endpoints that send data using IPv6 SHOULD apply an IPv6 flow label
   in compliance with [RFC6437], unless the local API does not allow
   setting IPv6 flow labels.

   The flow label generation MUST be designed to minimize the chances of
   linkability with a previously used flow label, as a stable flow label
   would enable correlating activity on multiple paths; see Section 9.5.
-/
/-- RFC 9000 9.7: "Endpoints that send data using IPv6 SHOULD apply an IPv6 flow label
in compliance with [RFC6437], unless the local API does not allow setting
IPv6 flow labels." The flow label of a datagram sent over IPv6; RFC 6437 2:
a zero label marks an unlabeled packet. RFC 9000 9.7: "The flow label
generation MUST be designed to minimize the chances of linkability with a
previously used flow label": a property of the generator, not stated over one datagram. -/
def FlowLabelRecommended (apiAllows : Bool) (label : Nat) : Prop :=
  apiAllows = true → 0 < label ∧ label < 2 ^ 20

/- RFC 9000 §9.7, verbatim:

   The flow label generation MUST be designed to minimize the chances of
   linkability with a previously used flow label, as a stable flow label
   would enable correlating activity on multiple paths; see Section 9.5.
-/
/-- RFC 9000 9.7: "The flow label generation MUST be designed to minimize the
chances of linkability with a previously used flow label, as a stable flow
label would enable correlating activity on multiple paths". `minimizesLinkability`
is that property of the endpoint's flow label generator. -/
def FlowLabelGeneratorOk (minimizesLinkability : Prop) : Prop := minimizesLinkability

end QuicSpec.Migration

end
