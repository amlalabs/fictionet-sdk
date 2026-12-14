import Quic.Spec.PacketRules.Part6

section

namespace QuicSpec

/- RFC 9000 §5.2.1, verbatim:

   Valid packets sent to clients always include a Destination Connection
   ID that matches a value the client selects.  Clients that choose to
   receive zero-length connection IDs can use the local address and port
   to identify a connection.  Packets that do not match an existing
   connection -- based on Destination Connection ID or, if this value is
   zero length, local IP address and port -- are discarded.
-/
/- RFC 9000 §5.2.2, verbatim:

   If the packet is an Initial packet fully conforming with the
   specification, the server proceeds with the handshake (Section 7).
   This commits the server to the version that the client selected.
-/
/- RFC 9000 §14.1, verbatim:

   A server MUST discard an Initial packet that is carried in a UDP
   datagram with a payload that is smaller than the smallest allowed
   maximum datagram size of 1200 bytes.  A server MAY also immediately
   close the connection by sending a CONNECTION_CLOSE frame with an
   error code of PROTOCOL_VIOLATION; see Section 10.2.3.
-/
/- RFC 9000 §5.2.2, verbatim:

   If the packet is a 0-RTT packet, the server MAY buffer a limited
   number of these packets in anticipation of a late-arriving Initial
   packet.  Clients are not able to send Handshake packets prior to
   receiving a server response, so servers SHOULD ignore any such
   packets.

   Servers MUST drop incoming packets under all other circumstances.
-/
/-- 5.2.1 and 5.2.2: the outcomes allowed for a packet `wire`, in a datagram
of `dgLen` bytes, that matches no existing connection and is not a long
header of an unsupported version (those are `UnsupportedRecvAllowed`).
Dropping is always allowed: at a client, packets that "do not match an
existing connection ... are discarded" (5.2.1); at a server, a refused
connection, a 0-RTT packet not buffered, and every other packet are dropped.
Sending a Stateless Reset for such a packet is also allowed (5.2, 10.3:
`StatelessResetSendOk`).
* 5.2.2: "If the packet is an Initial packet fully conforming with the
  specification, the server proceeds with the handshake". It must be in a
  datagram of at least 1200 bytes (14.1: "A server MUST discard an Initial
  packet that is carried in a UDP datagram with a payload that is smaller
  than the smallest allowed maximum datagram size of 1200 bytes").
* 5.2.2: "If the packet is a 0-RTT packet, the server MAY buffer a limited
  number of these packets in anticipation of a late-arriving Initial packet."
* 5.2.2: Handshake packets for no connection: "servers SHOULD ignore any
  such packets"; "Servers MUST drop incoming packets under all other
  circumstances." -/
def UnmatchedRecvAllowed (role : Role) (supported : Version → Prop) (dgLen : Nat) (wire : Bytes) :
    UnmatchedOutcome → Prop
  | .drop => True
  | .newConnection =>
      role = .server ∧ 1200 ≤ dgLen ∧ ∃ v, longTypeOf? wire = some (v, .initial) ∧ supported v
  | .buffer =>
      role = .server ∧ ∃ v, longTypeOf? wire = some (v, .zeroRtt) ∧ supported v
/- RFC 9000 §6.2, verbatim:

   A client that supports only this version of QUIC MUST abandon the
   current connection attempt if it receives a Version Negotiation
   packet, with the following two exceptions.  A client MUST discard any
   Version Negotiation packet if it has received and successfully
   processed any other packet, including an earlier Version Negotiation
   packet.  A client MUST discard a Version Negotiation packet that
   lists the QUIC version selected by the client.
-/
/-- What a client may do with a Version Negotiation packet. -/
inductive VnOutcome
  | discard
  /-- 6.2: "abandon the current connection attempt". -/
  | abandon
  /-- Handle it by a version negotiation procedure of another document (RFC
  9368), which only a client supporting more than one version has. -/
  | negotiate

/- RFC 9000 §6.2, verbatim:

   A client that supports only this version of QUIC MUST abandon the
   current connection attempt if it receives a Version Negotiation
   packet, with the following two exceptions.  A client MUST discard any
   Version Negotiation packet if it has received and successfully
   processed any other packet, including an earlier Version Negotiation
   packet.  A client MUST discard a Version Negotiation packet that
   lists the QUIC version selected by the client.
-/
/- RFC 9000 §5.2.1, verbatim:

   Valid packets sent to clients always include a Destination Connection
   ID that matches a value the client selects.  Clients that choose to
   receive zero-length connection IDs can use the local address and port
   to identify a connection.  Packets that do not match an existing
   connection -- based on Destination Connection ID or, if this value is
   zero length, local IP address and port -- are discarded.
-/
/- RFC 9368 §2.1, verbatim:

   Clients will ignore a Version Negotiation packet if it contains the
   Original Version attempted by the client, as required by Section 4.
   The client also ignores a Version Negotiation packet that contains
   incorrect connection ID fields, as required by Section 6 of
   [QUIC-INVARIANTS].
-/
/- RFC 8999 §6, verbatim:

   After the Source Connection ID field, the Version Negotiation packet
   contains a list of Supported Version fields, each identifying a
   version that the endpoint sending the packet supports.  A Version
   Negotiation packet contains no other fields.  An endpoint MUST ignore
   a packet that contains no Supported Version fields or contains a
   truncated Supported Version value.
-/
/-- 6.2: "A client MUST discard any Version Negotiation packet if it has
received and successfully processed any other packet, including an earlier
Version Negotiation packet. A client MUST discard a Version Negotiation
packet that lists the QUIC version selected by the client." 5.2.1: "Valid
packets sent to clients always include a Destination Connection ID that
matches a value the client selects"; packets that "do not match an existing
connection -- based on Destination Connection ID or, if this value is zero
length, local IP address and port -- are discarded". `dcidMatches d`: the
Destination Connection ID `d` matches the connection attempt in that sense
(17.2.1: the server copies the client's Source Connection ID into it).
RFC 8999 section 6 and RFC 9368 section 2.1 also require the echoed Source
Connection ID to equal the client's first Destination Connection ID (RFC
9368 2.1: "The client also ignores a Version Negotiation packet that
contains incorrect connection ID fields, as required by Section 6 of
[QUIC-INVARIANTS]"). RFC 8999 section 6: "An endpoint MUST ignore a packet
that contains no Supported Version fields or contains a truncated Supported
Version value": a packet with an empty list is discarded here; one with a
truncated value has no `VnDecode` reading, and `VnRecvAllowed` allows only
discarding it. -/
def VnMustDiscard (processedAny : Prop) (selected : Version) (dcidMatches : Bytes → Prop)
    (firstDcid : Bytes) :
    Packet → Prop
  | .versionNegotiation _ dcid scid versions =>
      versions = [] ∨
      processedAny ∨ selected.wire ∈ versions ∨ ¬ dcidMatches dcid ∨ scid ≠ firstDcid
  | _ => True

/- RFC 9368 §2.1, verbatim:

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.
-/
/-- RFC 9368 2.1: the Version Negotiation packet lists a version the client
supports. -/
def VnListsSupported (supported : Version → Prop) : Packet → Prop
  | .versionNegotiation _ _ _ versions => ∃ v, supported v ∧ v.wire ∈ versions
  | _ => False

/- RFC 9000 §6.2, verbatim:

   A client that supports only this version of QUIC MUST abandon the
   current connection attempt if it receives a Version Negotiation
   packet, with the following two exceptions.  A client MUST discard any
   Version Negotiation packet if it has received and successfully
   processed any other packet, including an earlier Version Negotiation
   packet.  A client MUST discard a Version Negotiation packet that
   lists the QUIC version selected by the client.
-/
/- RFC 9368 §2.1, verbatim:

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.
-/
/- RFC 9369 §4, verbatim:

   Any QUIC endpoint that supports QUIC version 2 MUST send, process,
   and validate the version_information transport parameter specified in
   [QUIC-VN] to prevent version downgrade attacks.
-/
/-- 6.2: the outcomes allowed for `wire` at a client. `processedAny`: the
client has received and successfully processed any other packet, or this
attempt was restarted after Version Negotiation (RFC 9368 section 4).
Version Negotiation is sent only by servers (17.2.1), so only a client acts
on one. "A client that supports only this version of QUIC MUST abandon the
current connection attempt if it receives a Version Negotiation packet",
outside the discard cases of `VnMustDiscard`: such a client supports no
version the packet lists (the packet would list the selected version, which
`VnMustDiscard` discards), so the rule below leaves it only `.abandon`
(`vn_single_version_abandons`). A client supporting more versions follows
RFC 9368 2.1, which RFC 9369 4 makes every version 2 endpoint support ("Any
QUIC endpoint that supports QUIC version 2 MUST send, process, and validate
the version_information transport parameter specified in [QUIC-VN]"). RFC
9368 2.1: "the client SHALL search for a version it supports in the list
provided by the server. If it doesn't find one, it SHALL abort the connection
attempt. Otherwise, it SHALL select a mutually supported version and send a
new first flight with that version". `supported`: the versions the client
supports. -/
def VnRecvAllowed (role : Role) (processedAny : Prop) (selected : Version)
    (supported : Version → Prop) (dcidMatches : Bytes → Prop) (firstDcid : Bytes)
    (wire : Bytes) : VnOutcome → Prop
  | .discard =>
      role = .server ∨ (¬ ∃ p, VnDecode wire p) ∨
      ∃ p, VnDecode wire p ∧ VnMustDiscard processedAny selected dcidMatches firstDcid p
  | .abandon =>
      role = .client ∧ ∃ p, VnDecode wire p ∧ ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p ∧
        ¬ VnListsSupported supported p
  | .negotiate =>
      role = .client ∧
      ∃ p, VnDecode wire p ∧ ¬ VnMustDiscard processedAny selected dcidMatches firstDcid p ∧
        VnListsSupported supported p
/- RFC 9000 §10.3, verbatim:

   A stateless reset is provided as an option of last resort for an
   endpoint that does not have access to the state of a connection.  A
   crash or outage might result in peers continuing to send data to an
   endpoint that is unable to properly continue the connection.  An
   endpoint MAY send a Stateless Reset in response to receiving a packet
   that it cannot associate with an active connection.

   A stateless reset is not appropriate for indicating errors in active
   connections.  An endpoint that wishes to communicate a fatal
   connection error MUST use a CONNECTION_CLOSE frame if it is able.

   A stateless reset token is specific to a connection ID.  An endpoint
   issues a stateless reset token by including the value in the
   Stateless Reset Token field of a NEW_CONNECTION_ID frame.  Servers
   can also issue a stateless_reset_token transport parameter during the
   handshake that applies to the connection ID that it selected during
   the handshake.  These exchanges are protected by encryption, so only
   client and server know their value.  Note that clients cannot use the
   stateless_reset_token transport parameter because their transport
   parameters do not have confidentiality protection.

   An endpoint MUST NOT send a Stateless Reset that is three times or
   more larger than the packet it receives to avoid being used for
   amplification.  Section 10.3.3 describes additional limits on
   Stateless Reset size.
-/
/- RFC 9000 §10.3.3, verbatim:

   An endpoint MUST ensure that every Stateless Reset that it sends is
   smaller than the packet that triggered it, unless it maintains state
   sufficient to prevent looping.  In the event of a loop, this results
   in packets eventually being too small to trigger a response.
-/
/-- 10.3, 10.3.3: a Stateless Reset `dg` sent in response to the datagram
`trigger`.
* 10.3: "An endpoint MAY send a Stateless Reset in response to receiving a
  packet that it cannot associate with an active connection" (`unassociated`);
  "An endpoint that wishes to communicate a fatal connection error MUST use
  a CONNECTION_CLOSE frame if it is able."
* `token` is the stateless reset token of the connection ID the trigger
  carries (10.3: "A stateless reset token is specific to a connection ID").
* 10.3: "An endpoint MUST NOT send a Stateless Reset that is three times or
  more larger than the packet it receives".
* 10.3.3: "An endpoint MUST ensure that every Stateless Reset that it sends
  is smaller than the packet that triggered it, unless it maintains state
  sufficient to prevent looping" (`loopState`). -/
def StatelessResetSendOk (unassociated loopState : Prop) (trigger token dg : Bytes) : Prop :=
  unassociated ∧ StatelessResetEnc token dg ∧
  dg.length < 3 * trigger.length ∧
  (¬ loopState → dg.length < trigger.length)
/- RFC 9368 §3, verbatim:

   During the handshake, endpoints will exchange Version Information,
   which consists of a Chosen Version and a list of Available Versions.
   Any version of QUIC that supports this mechanism MUST provide a
   mechanism to exchange Version Information in both directions during
   the handshake, such that this data is authenticated.

   In QUIC version 1, the Version Information is transmitted using a new
   version_information transport parameter (see Section 7.4 of [QUIC]).
   The contents of Version Information are shown below (using the
   notation from Section 1.3 of [QUIC]):

   Version Information {
     Chosen Version (32),
     Available Versions (32) ...,
   }

                    Figure 2: Version Information Format

   The content of each field is described below:

   Chosen Version:  The version that the sender has chosen to use for
      this connection.  In most cases, this field will be equal to the
      value of the Version field in the long header that carries this
      data; however, future versions or extensions can choose to set
      different values in the long header Version field.

   The contents of the Available Versions field depend on whether it is
   sent by the client or by the server.

   Client-Sent Available Versions:  When sent by a client, the Available
      Versions field lists all the versions that this first flight is
      compatible with, ordered by descending preference.  Note that the
      version in the Chosen Version field MUST be included in this list
      to allow the client to communicate the Chosen Version's
      preference.  Note that this preference is only advisory; servers
      MAY choose to use their own preference instead.
   Server-Sent Available Versions:  When sent by a server, the Available
      Versions field lists all the Fully Deployed Versions of this
      server deployment (see Section 5).  The ordering of the versions
      in this field does not carry any semantics.  Note that the version
      in the Chosen Version field is not necessarily included in this
      list, because the server operator could be in the process of
      removing support for this version.  For the same reason, the
      Available Versions field MAY be empty.

   Clients and servers MAY both include versions following the pattern
   0x?a?a?a?a in their Available Versions list.  Those versions are
   reserved to exercise version negotiation (see Section 15 of [QUIC])
   and will never be selected when choosing a version to use.
-/
/- RFC 9369 §4, verbatim:

   Any QUIC endpoint that supports QUIC version 2 MUST send, process,
   and validate the version_information transport parameter specified in
   [QUIC-VN] to prevent version downgrade attacks.

   Note that version 2 meets the definition in [QUIC-VN] of a compatible
   version with version 1, and version 1 is compatible with version 2.
   Therefore, servers can use compatible negotiation to switch a
   connection between the two versions.  Endpoints that support both
   versions SHOULD support compatible version negotiation to avoid a
   round trip.
-/
/-- RFC 9368 section 3 and RFC 9369 section 4: the sender's boundary
obligation. Server availability names exactly its fully deployed versions,
with optional reserved values. Client availability is its chosen ordered
offer of compatible versions; versions 1 and 2 are mutually compatible
(RFC 9369 section 4), and reserving an entry does not offer that version. -/
def VersionInformationSendOk (role : Role) (supportsV2 : Bool)
    (firstFlight negotiated : Version) (fullyDeployed : List Version)
    (parameter : Option Bytes) : Prop :=
  (supportsV2 = true → parameter.isSome = true) ∧
  ∀ payload, parameter = some payload → ∃ info,
    VersionInformationParsed role info payload ∧
    info.chosen = (if role = .client then firstFlight.wire else negotiated.wire) ∧
    (role = .client → ∀ v ∈ info.available,
      Version.ofWire? v ≠ none ∨ ReservedVersion v) ∧
    (role = .server →
      (∀ v, v ∈ fullyDeployed ↔ v.wire ∈ info.available) ∧
      (∀ v ∈ info.available, (∃ version ∈ fullyDeployed, v = version.wire) ∨ ReservedVersion v))

/- RFC 9368 §4, verbatim:

   A version downgrade is an attack where a malicious entity manages to
   make the QUIC endpoints negotiate a QUIC version different from the
   one they would have negotiated in the absence of the attack.  The
   mechanism described in this document is designed to prevent downgrade
   attacks.

   Clients MUST ignore any received Version Negotiation packets that
   contain the Original Version.  A client that makes a connection
   attempt based on information received from a Version Negotiation
   packet MUST ignore any Version Negotiation packets it receives in
   response to that connection attempt.

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).

   When a server receives a client's first flight, the server will first
   establish which QUIC version is in use for this connection in order
   to properly parse the first flight.  This may involve examining data
   that is not part of the handshake transcript, such as parts of the
   packet header.  When the server then processes the client's Version
   Information, the server MUST validate that the client's Chosen
   Version matches the version in use for the connection.  If the two
   differ, the server MUST close the connection with a version
   negotiation error.

   In the specific case of QUIC version 1, the server determines that
   version 1 is in use by observing that the Version field of the first
   Long Header packet it receives is set to 0x00000001.  Subsequently,
   if the server receives the client's Version Information over QUIC
   version 1 (as indicated by the Version field of the Long Header
   packets that carried the transport parameters) and the client's
   Chosen Version is not set to 0x00000001, the server MUST close the
   connection with a version negotiation error.

   Servers MAY complete the handshake even if the Version Information is
   missing.  Clients MUST NOT complete the handshake if they are
   reacting to a Version Negotiation packet and the Version Information
   is missing, but MAY do so otherwise.

   If a client receives Version Information where the server's Chosen
   Version was not sent by the client as part of its Available Versions,
   the client MUST close the connection with a version negotiation
   error.  If a client has reacted to a Version Negotiation packet and
   the server's Version Information was missing, the client MUST close
   the connection with a version negotiation error.

   If the client received and acted on a Version Negotiation packet, the
   client MUST validate the server's Available Versions field.  The
   Available Versions field is validated by confirming that the client
   would have attempted the same version with knowledge of the versions
   the server supports.  That is, the client would have selected the
   same version if it received a Version Negotiation packet that listed
   the versions in the server's Available Versions field, plus the
   Negotiated Version.  If the client would have selected a different
   version, the client MUST close the connection with a version
   negotiation error.  In particular, if the client reacted to a Version
   Negotiation packet and the server's Available Versions field is
   empty, the client MUST close the connection with a version
   negotiation error.  These connection closures prevent an attacker
   from being able to use forged Version Negotiation packets to force a
   version downgrade.

   As an example, let's assume a client supports hypothetical QUIC
   versions 10, 12, and 14 with a preference for higher versions.  The
   client initiates a connection attempt with version 12.  Let's explore
   two independent example scenarios:

   *  In the first scenario, the server supports versions 10, 13, and
      14, but only 13 and 14 are Fully Deployed (see Section 5).  The
      server sends a Version Negotiation packet with versions 10, 13,
      and 14.  This triggers an incompatible version negotiation, and
      the client initiates a new connection with version 14.  Then, the
      server's Available Versions field contains 13 and 14.  In that
      scenario, the client would have also picked 14 if it had received
      a Version Negotiation packet with versions 13 and 14; therefore,
      the handshake succeeds using Negotiated Version 14.

   *  In the second scenario, the server supports versions 10, 13, and
      14, and they are all Fully Deployed.  However, the attacker forges
      a Version Negotiation packet with versions 10 and 13.  This
      triggers an incompatible version negotiation, and the client
      initiates a new connection with version 10.  Then, the server's
      Available Versions field contains 10, 13, and 14.  In that
      scenario, the client would have picked 14 instead of 10 if it had
      received a Version Negotiation packet with versions 10, 13, and
      14; therefore, the client aborts the handshake with a version
      negotiation error.

   This validation of Available Versions is not sufficient to prevent
   downgrade.  Downgrade prevention also depends on the client ignoring
   Version Negotiation packets that contain the Original Version (see
   Section 2.1).

   After the process of version negotiation described in this document
   completes, the version in use for the connection is the version that
   the server sent in the Chosen Version field of its Version
   Information.  That remains true even if other versions were used in
   the Version field of long headers at any point in the lifetime of the
   connection.  In particular, since the client can be made aware of the
   Negotiated Version by the QUIC long header version during compatible
   version negotiation (see Section 2.3), clients MUST validate that the
   server's Chosen Version is equal to the Negotiated Version; if they
   do not match, the client MUST close the connection with a version
   negotiation error.  This prevents an attacker's ability to influence
   version negotiation by forging the long header Version field.
-/
/-- RFC 9368 section 4: observations used for downgrade validation. The
selection policy is the same actual client policy used when acting on the
Version Negotiation packet, not a separate validation decision. Original
means the first attempt before incompatible negotiation; firstFlight is
the selected version of this attempt (RFC 9368 2.1). -/
structure VersionInformationCtx where
  role : Role
  original : Version
  firstFlight : Version
  negotiated : Version
  clientAvailable : List Nat
  actedOnVn : Option (List Nat)
  supported : Version → Prop
  selectVersion : List Nat → Option Version

/- RFC 9368 §2.1, verbatim:

   The server starts incompatible version negotiation by sending a
   Version Negotiation packet.  This packet SHALL include each entry
   from the server's set of Offered Versions (see Section 5) in a
   Supported Version field.  The server MAY add reserved versions (as
   defined in Section 6.3 of [QUIC]) in Supported Version fields.

   Clients will ignore a Version Negotiation packet if it contains the
   Original Version attempted by the client, as required by Section 4.
   The client also ignores a Version Negotiation packet that contains
   incorrect connection ID fields, as required by Section 6 of
   [QUIC-INVARIANTS].

   Upon receiving the Version Negotiation packet, the client SHALL
   search for a version it supports in the list provided by the server.
   If it doesn't find one, it SHALL abort the connection attempt.
   Otherwise, it SHALL select a mutually supported version and send a
   new first flight with that version -- this version is now the
   Negotiated Version.

   The new first flight will allow the endpoints to establish a
   connection using the Negotiated Version.  The handshake of the
   Negotiated Version will exchange Version Information (see Section 3)
   that is required to ensure that version negotiation was genuine,
   i.e., that no attacker injected packets in order to influence the
   version negotiation process (see Section 4).

   Only servers can start incompatible version negotiation.  Clients
   MUST NOT send Version Negotiation packets and servers MUST ignore all
   received Version Negotiation packets.
-/
/-- RFC 9368 sections 2.1 and 4: selection only chooses a supported listed
version. A list containing Original cannot cause a switch. The policy is
also checked against the actual Version Negotiation packet and actual
subsequent first flight, so validation cannot substitute another policy. -/
def VersionSelectionOk (c : VersionInformationCtx) : Prop :=
  (∀ offered selected, c.selectVersion offered = some selected →
    c.supported selected ∧ selected.wire ∈ offered) ∧
  -- RFC 9368 2.1: select a mutually supported version when one exists;
  -- otherwise abort. Returning none cannot fabricate a downgrade error.
  (∀ offered, (∃ v, c.supported v ∧ v.wire ∈ offered) ↔
    ∃ v, c.selectVersion offered = some v) ∧
  -- RFC 9368 3: server Available Versions ordering has no semantics;
  -- reserved and unsupported entries cannot affect the selected version.
  (∀ left right, (∀ v : Version, c.supported v →
      (v.wire ∈ left ↔ v.wire ∈ right)) →
    c.selectVersion left = c.selectVersion right) ∧
  (∀ offered, c.original.wire ∈ offered → c.selectVersion offered = some c.original) ∧
  match c.actedOnVn with
  | none => c.firstFlight = c.original
  | some versions => c.original.wire ∉ versions ∧
      c.selectVersion versions = some c.firstFlight

/- RFC 9368 §8, verbatim:

   Because QUIC version 1 was the only QUIC version that was published
   on the IETF Standards Track before this document, it is handled
   specially as follows: if a client is starting a QUIC version 1
   connection in response to a received Version Negotiation packet and
   the version_information transport parameter is missing from the
   server's transport parameters, then the client SHALL proceed as if
   the server's transport parameters contained a version_information
   transport parameter with a Chosen Version set to 0x00000001 and an
   Available Version list containing exactly one version set to
   0x00000001.  This allows version negotiation to work with servers
   that only support QUIC version 1.  Note that implementations that
   wish to use version negotiation to negotiate versions other than QUIC
   version 1 MUST implement the version negotiation mechanism defined in
   this document.
-/
/-- RFC 9368 section 8: a client that acted on Version Negotiation and
started this attempt in version 1 substitutes the legacy singleton when
the server omits the parameter. A present but malformed payload is never
replaced by this exception. -/
def EffectiveVersionInformation (c : VersionInformationCtx) (parameter : Option Bytes)
    (info : VersionInformation) : Prop :=
  (∃ payload, parameter = some payload ∧
    VersionInformationParsed (if c.role = .client then .server else .client) info payload) ∨
  (parameter = none ∧ c.role = .client ∧ c.actedOnVn.isSome = true ∧ c.firstFlight = .v1 ∧
    info = ⟨Version.v1.wire, [Version.v1.wire]⟩)

/- RFC 9368 §4, verbatim:

   A version downgrade is an attack where a malicious entity manages to
   make the QUIC endpoints negotiate a QUIC version different from the
   one they would have negotiated in the absence of the attack.  The
   mechanism described in this document is designed to prevent downgrade
   attacks.

   Clients MUST ignore any received Version Negotiation packets that
   contain the Original Version.  A client that makes a connection
   attempt based on information received from a Version Negotiation
   packet MUST ignore any Version Negotiation packets it receives in
   response to that connection attempt.

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).

   When a server receives a client's first flight, the server will first
   establish which QUIC version is in use for this connection in order
   to properly parse the first flight.  This may involve examining data
   that is not part of the handshake transcript, such as parts of the
   packet header.  When the server then processes the client's Version
   Information, the server MUST validate that the client's Chosen
   Version matches the version in use for the connection.  If the two
   differ, the server MUST close the connection with a version
   negotiation error.

   In the specific case of QUIC version 1, the server determines that
   version 1 is in use by observing that the Version field of the first
   Long Header packet it receives is set to 0x00000001.  Subsequently,
   if the server receives the client's Version Information over QUIC
   version 1 (as indicated by the Version field of the Long Header
   packets that carried the transport parameters) and the client's
   Chosen Version is not set to 0x00000001, the server MUST close the
   connection with a version negotiation error.

   Servers MAY complete the handshake even if the Version Information is
   missing.  Clients MUST NOT complete the handshake if they are
   reacting to a Version Negotiation packet and the Version Information
   is missing, but MAY do so otherwise.

   If a client receives Version Information where the server's Chosen
   Version was not sent by the client as part of its Available Versions,
   the client MUST close the connection with a version negotiation
   error.  If a client has reacted to a Version Negotiation packet and
   the server's Version Information was missing, the client MUST close
   the connection with a version negotiation error.

   If the client received and acted on a Version Negotiation packet, the
   client MUST validate the server's Available Versions field.  The
   Available Versions field is validated by confirming that the client
   would have attempted the same version with knowledge of the versions
   the server supports.  That is, the client would have selected the
   same version if it received a Version Negotiation packet that listed
   the versions in the server's Available Versions field, plus the
   Negotiated Version.  If the client would have selected a different
   version, the client MUST close the connection with a version
   negotiation error.  In particular, if the client reacted to a Version
   Negotiation packet and the server's Available Versions field is
   empty, the client MUST close the connection with a version
   negotiation error.  These connection closures prevent an attacker
   from being able to use forged Version Negotiation packets to force a
   version downgrade.

   As an example, let's assume a client supports hypothetical QUIC
   versions 10, 12, and 14 with a preference for higher versions.  The
   client initiates a connection attempt with version 12.  Let's explore
   two independent example scenarios:

   *  In the first scenario, the server supports versions 10, 13, and
      14, but only 13 and 14 are Fully Deployed (see Section 5).  The
      server sends a Version Negotiation packet with versions 10, 13,
      and 14.  This triggers an incompatible version negotiation, and
      the client initiates a new connection with version 14.  Then, the
      server's Available Versions field contains 13 and 14.  In that
      scenario, the client would have also picked 14 if it had received
      a Version Negotiation packet with versions 13 and 14; therefore,
      the handshake succeeds using Negotiated Version 14.

   *  In the second scenario, the server supports versions 10, 13, and
      14, and they are all Fully Deployed.  However, the attacker forges
      a Version Negotiation packet with versions 10 and 13.  This
      triggers an incompatible version negotiation, and the client
      initiates a new connection with version 10.  Then, the server's
      Available Versions field contains 10, 13, and 14.  In that
      scenario, the client would have picked 14 instead of 10 if it had
      received a Version Negotiation packet with versions 10, 13, and
      14; therefore, the client aborts the handshake with a version
      negotiation error.

   This validation of Available Versions is not sufficient to prevent
   downgrade.  Downgrade prevention also depends on the client ignoring
   Version Negotiation packets that contain the Original Version (see
   Section 2.1).

   After the process of version negotiation described in this document
   completes, the version in use for the connection is the version that
   the server sent in the Chosen Version field of its Version
   Information.  That remains true even if other versions were used in
   the Version field of long headers at any point in the lifetime of the
   connection.  In particular, since the client can be made aware of the
   Negotiated Version by the QUIC long header version during compatible
   version negotiation (see Section 2.3), clients MUST validate that the
   server's Chosen Version is equal to the Negotiated Version; if they
   do not match, the client MUST close the connection with a version
   negotiation error.  This prevents an attacker's ability to influence
   version negotiation by forging the long header Version field.
-/
/-- RFC 9368 sections 4 and 8, required by RFC 9369 section 4: concrete
parsing and downgrade errors. Version 2 inherits the version 1 error codes
(RFC 9369 section 3). -/
inductive VersionInformationViolation (c : VersionInformationCtx) (parameter : Option Bytes) :
    TransportError → Prop
  | malformed {payload} : parameter = some payload →
      (¬ ∃ info, VersionInformationParsed
        (if c.role = .client then .server else .client) info payload) →
      VersionInformationViolation c parameter .transportParameterError
  | serverChosen {info} : c.role = .server → EffectiveVersionInformation c parameter info →
      info.chosen ≠ c.firstFlight.wire →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientChosen {info} : c.role = .client → EffectiveVersionInformation c parameter info →
      info.chosen ≠ c.negotiated.wire →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientNotOffered {info} : c.role = .client → EffectiveVersionInformation c parameter info →
      info.chosen ∉ c.clientAvailable →
      VersionInformationViolation c parameter .versionNegotiationError
  | clientDowngrade {info} : c.role = .client → c.actedOnVn.isSome = true →
      EffectiveVersionInformation c parameter info →
      (info.available = [] ∨
        c.selectVersion (info.available ++ [c.negotiated.wire]) ≠ some c.firstFlight) →
      VersionInformationViolation c parameter .versionNegotiationError
  | missingAfterVn : c.role = .client → c.actedOnVn.isSome = true →
      parameter = none → c.firstFlight ≠ .v1 →
      VersionInformationViolation c parameter .versionNegotiationError

/- RFC 9368 §4, verbatim:

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).
-/
/- RFC 9000 §11, verbatim:

   The most appropriate error code (Section 20) SHOULD be included in
   the frame that signals the error.  Where this specification
   identifies error conditions, it also identifies the error code that
   is used; though these are worded as requirements, different
   implementation strategies might lead to different errors being
   reported.  In particular, an endpoint MAY use any applicable error
   code when it detects an error condition; a generic error code (such
   as PROTOCOL_VIOLATION or INTERNAL_ERROR) can always be used in place
   of specific error codes.
-/
/-- RFC 9368 section 4 with RFC 9000 section 11: allowed reported errors
for the authenticated transport parameter. -/
def VersionInformationErrorAllowed (c : VersionInformationCtx) (parameter : Option Bytes)
    (reported : TransportError) : Prop :=
  ∃ specified, VersionInformationViolation c parameter specified ∧ ErrorCodeAllowed specified reported

/- RFC 9368 §4, verbatim:

   A version downgrade is an attack where a malicious entity manages to
   make the QUIC endpoints negotiate a QUIC version different from the
   one they would have negotiated in the absence of the attack.  The
   mechanism described in this document is designed to prevent downgrade
   attacks.

   Clients MUST ignore any received Version Negotiation packets that
   contain the Original Version.  A client that makes a connection
   attempt based on information received from a Version Negotiation
   packet MUST ignore any Version Negotiation packets it receives in
   response to that connection attempt.

   Both endpoints MUST parse their peer's Version Information during the
   handshake.  If that leads to a parsing failure (for example, if it is
   too short or if its length is not divisible by four), then the
   endpoint MUST close the connection; if the connection was using QUIC
   version 1, that connection closure MUST use a transport error of type
   TRANSPORT_PARAMETER_ERROR.  If an endpoint receives a Chosen Version
   equal to zero, or any Available Version equal to zero, it MUST treat
   it as a parsing failure.  If a server receives Version Information
   where the Chosen Version is not included in Available Versions, it
   MUST treat it as a parsing failure.

   Every QUIC version that supports version negotiation MUST define a
   method for closing the connection with a version negotiation error.
   For QUIC version 1, version negotiation errors are signaled using a
   transport error of type VERSION_NEGOTIATION_ERROR (see Section 10.2).

   When a server receives a client's first flight, the server will first
   establish which QUIC version is in use for this connection in order
   to properly parse the first flight.  This may involve examining data
   that is not part of the handshake transcript, such as parts of the
   packet header.  When the server then processes the client's Version
   Information, the server MUST validate that the client's Chosen
   Version matches the version in use for the connection.  If the two
   differ, the server MUST close the connection with a version
   negotiation error.

   In the specific case of QUIC version 1, the server determines that
   version 1 is in use by observing that the Version field of the first
   Long Header packet it receives is set to 0x00000001.  Subsequently,
   if the server receives the client's Version Information over QUIC
   version 1 (as indicated by the Version field of the Long Header
   packets that carried the transport parameters) and the client's
   Chosen Version is not set to 0x00000001, the server MUST close the
   connection with a version negotiation error.

   Servers MAY complete the handshake even if the Version Information is
   missing.  Clients MUST NOT complete the handshake if they are
   reacting to a Version Negotiation packet and the Version Information
   is missing, but MAY do so otherwise.

   If a client receives Version Information where the server's Chosen
   Version was not sent by the client as part of its Available Versions,
   the client MUST close the connection with a version negotiation
   error.  If a client has reacted to a Version Negotiation packet and
   the server's Version Information was missing, the client MUST close
   the connection with a version negotiation error.

   If the client received and acted on a Version Negotiation packet, the
   client MUST validate the server's Available Versions field.  The
   Available Versions field is validated by confirming that the client
   would have attempted the same version with knowledge of the versions
   the server supports.  That is, the client would have selected the
   same version if it received a Version Negotiation packet that listed
   the versions in the server's Available Versions field, plus the
   Negotiated Version.  If the client would have selected a different
   version, the client MUST close the connection with a version
   negotiation error.  In particular, if the client reacted to a Version
   Negotiation packet and the server's Available Versions field is
   empty, the client MUST close the connection with a version
   negotiation error.  These connection closures prevent an attacker
   from being able to use forged Version Negotiation packets to force a
   version downgrade.

   As an example, let's assume a client supports hypothetical QUIC
   versions 10, 12, and 14 with a preference for higher versions.  The
   client initiates a connection attempt with version 12.  Let's explore
   two independent example scenarios:

   *  In the first scenario, the server supports versions 10, 13, and
      14, but only 13 and 14 are Fully Deployed (see Section 5).  The
      server sends a Version Negotiation packet with versions 10, 13,
      and 14.  This triggers an incompatible version negotiation, and
      the client initiates a new connection with version 14.  Then, the
      server's Available Versions field contains 13 and 14.  In that
      scenario, the client would have also picked 14 if it had received
      a Version Negotiation packet with versions 13 and 14; therefore,
      the handshake succeeds using Negotiated Version 14.

   *  In the second scenario, the server supports versions 10, 13, and
      14, and they are all Fully Deployed.  However, the attacker forges
      a Version Negotiation packet with versions 10 and 13.  This
      triggers an incompatible version negotiation, and the client
      initiates a new connection with version 10.  Then, the server's
      Available Versions field contains 10, 13, and 14.  In that
      scenario, the client would have picked 14 instead of 10 if it had
      received a Version Negotiation packet with versions 10, 13, and
      14; therefore, the client aborts the handshake with a version
      negotiation error.

   This validation of Available Versions is not sufficient to prevent
   downgrade.  Downgrade prevention also depends on the client ignoring
   Version Negotiation packets that contain the Original Version (see
   Section 2.1).

   After the process of version negotiation described in this document
   completes, the version in use for the connection is the version that
   the server sent in the Chosen Version field of its Version
   Information.  That remains true even if other versions were used in
   the Version field of long headers at any point in the lifetime of the
   connection.  In particular, since the client can be made aware of the
   Negotiated Version by the QUIC long header version during compatible
   version negotiation (see Section 2.3), clients MUST validate that the
   server's Chosen Version is equal to the Negotiated Version; if they
   do not match, the client MUST close the connection with a version
   negotiation error.  This prevents an attacker's ability to influence
   version negotiation by forging the long header Version field.
-/
/-- RFC 9368 sections 4 and 8: the endpoint may finish version validation
only if none of the concrete required errors applies. Missing information
without incompatible negotiation is permitted by section 4. -/
def VersionInformationAcceptAllowed (c : VersionInformationCtx) (parameter : Option Bytes) : Prop :=
  ∀ e, ¬ VersionInformationViolation c parameter e

end QuicSpec

end
