import Tls.Spec.CertFacts
import Tls.Spec.ReplayRecord

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 9.3:
   -  A server receiving a ClientHello MUST correctly ignore all
      unrecognized cipher suites, extensions, and other parameters.
      Otherwise, it may fail to interoperate with newer clients.  In
      TLS 1.3, a client receiving a CertificateRequest or
      NewSessionTicket MUST also ignore all unrecognized extensions.

RFC 8446 4.2.11:
   Each PSK is associated with a single Hash algorithm.  For PSKs
   established via the ticket mechanism (Section 4.6.1), this is the KDF
   Hash algorithm on the connection where the ticket was established.
   For externally established PSKs, the Hash algorithm MUST be set when

   the PSK is established or default to SHA-256 if no such algorithm is
   defined.  The server MUST ensure that it selects a compatible PSK
   (if any) and cipher suite.

RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.

RFC 8446 4.2.10:
   In order to accept early data, the server MUST have accepted a PSK
   cipher suite and selected the first key offered in the client's
   "pre_shared_key" extension.  In addition, it MUST verify that the
   following values are the same as those associated with the
   selected PSK:

   -  The TLS version number

   -  The selected cipher suite

   -  The selected ALPN [RFC7301] protocol, if any

   These requirements are a superset of those needed to perform a 1-RTT
   handshake using the PSK in question.  For externally established
   PSKs, the associated values are those provisioned along with the key.
   For PSKs established via a NewSessionTicket message, the associated
   values are those negotiated in the connection during which the ticket
   was established.

RFC 8446 4.2.10:
   For PSKs provisioned via NewSessionTicket, a server MUST validate
   that the ticket age for the selected PSK identity (computed by
   subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
   modulo 2^32) is within a small tolerance of the time since the ticket
   was issued (see Section 8).  If it is not, the server SHOULD proceed
   with the handshake but reject 0-RTT, and SHOULD NOT take any other
   action that assumes that this ClientHello is fresh.

RFC 6066 3:
   A server that receives a client hello containing the "server_name"
   extension MAY use the information contained in the extension to guide
   its selection of an appropriate certificate to return to the client,
   and/or other aspects of security policy.  In this event, the server
   SHALL include an extension of type "server_name" in the (extended)
   server hello.  The "extension_data" field of this extension SHALL be
   empty.

RFC 8446 8:
   In addition to the direct effects of replays, there is a class of
   attacks where even operations normally considered idempotent could be
   exploited by a large number of replays (timing attacks, resource
   limit exhaustion and others, as described in Appendix E.5).  Those
   can be mitigated by ensuring that every 0-RTT payload can be replayed
   only a limited number of times.  The server MUST ensure that any
   instance of it (be it a machine, a thread, or any other entity within
   the relevant serving infrastructure) would accept 0-RTT for the same
   0-RTT handshake at most once; this limits the number of replays to
   the number of server instances in the deployment.  Such a guarantee
   can be accomplished by locally recording data from recently received
   ClientHellos and rejecting repeats, or by any other method that

   provides the same or a stronger guarantee.  The "at most once per
   server instance" guarantee is a minimum requirement; servers SHOULD
   limit 0-RTT replays further when feasible.
-/
/-- What a server knows when it answers a ClientHello. -/
structure ServerPolicy where
  /- No RFC rule: the implementation the server runs on; its rules are on `Implementation` -/
  impl : Implementation
  /- No RFC rule: the suites this server is prepared to negotiate, an input bounded by `suitesSupported` -/
  suites : List UInt16
  /- No RFC rule: the groups this server is prepared to negotiate, an input bounded by `groupsSupported` -/
  groups : List UInt16
  /- No RFC rule: the schemes this server can sign with, an input bounded by `sigSchemesSupported` -/
  /-- Schemes it can sign a CertificateVerify with. -/
  sigSchemes : List UInt16
  /- No RFC rule: a server's configured suites are ones its implementation has -/
  suitesSupported : ∀ s ∈ suites, s ∈ impl.suites
  /- No RFC rule: a server's configured groups are ones its implementation has -/
  groupsSupported : ∀ g ∈ groups, g ∈ impl.groups
  /- No RFC rule: a server's configured signing schemes are ones its implementation has -/
  sigSchemesSupported : ∀ s ∈ sigSchemes, s ∈ impl.cvSchemes
  /- RFC text (verbatim):
  RFC 7301 3.2:
     It is expected that a server will have a list of protocols that it
     supports, in preference order, and will only select a protocol if the
     client supports it.  In that case, the server SHOULD select the most
     highly preferred protocol that it supports and that is also
     advertised by the client.  In the event that the server supports no
     protocols that the client advertises, then the server SHALL respond
     with a fatal "no_application_protocol" alert.
  -/
  /-- Application protocols it supports; empty when it does not use ALPN. -/
  alpn : List Bytes
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Each PSK is associated with a single Hash algorithm.  For PSKs
     established via the ticket mechanism (Section 4.6.1), this is the KDF
     Hash algorithm on the connection where the ticket was established.
     For externally established PSKs, the Hash algorithm MUST be set when

     the PSK is established or default to SHA-256 if no such algorithm is
     defined.  The server MUST ensure that it selects a compatible PSK
     (if any) and cipher suite.
  -/
  /-- For each offered PSK index: the PSK's hash if the server knows the
  identity. -/
  pskHash : Nat → Option HashAlg
  /- RFC text (verbatim):
  RFC 8446 4.2.11.2:
     The PskBinderEntry is computed in the same way as the Finished
     message (Section 4.4.4) but with the BaseKey being the binder_key
     derived via the key schedule from the corresponding PSK which is
     being offered (see Section 7.1).
  -/
  /-- The binder_key of the PSK at each offered index the server knows
  (§7.1, an input). -/
  binderKey : Nat → Bytes
  /- No RFC rule: the hash functions, inputs from the crypto specification -/
  /-- The functions of each hash algorithm. -/
  fns : HashAlg → HashFns
  /- RFC text (verbatim):
  RFC 8446 4.2.11.2:
     The PSK binder value forms a binding between a PSK and the current
     handshake, as well as a binding between the handshake in which the
     PSK was generated (if via a NewSessionTicket message) and the current
     handshake.  Each entry in the binders list is computed as an HMAC
     over a transcript hash (see Section 4.4.1) containing a partial
     ClientHello up to and including the PreSharedKeyExtension.identities
     field.  That is, it includes all of the ClientHello but not the
     binders list itself.  The length fields for the message (including
     the overall length, the length of the extensions block, and the
     length of the "pre_shared_key" extension) are all set as if binders
     of the correct lengths were present.

     The PskBinderEntry is computed in the same way as the Finished
     message (Section 4.4.4) but with the BaseKey being the binder_key
     derived via the key schedule from the corresponding PSK which is
     being offered (see Section 7.1).

  RFC 8446 4.2.11.2:
     The PskBinderEntry is computed in the same way as the Finished
     message (Section 4.4.4) but with the BaseKey being the binder_key
     derived via the key schedule from the corresponding PSK which is
     being offered (see Section 7.1).
  -/
  /-- §4.2.11.2: binder verification uses the hash's stated length. -/
  fnsValid : ∀ h, (fns h).Valid h
  /- RFC text (verbatim):
  RFC 8446 4.2.11.2:
     If the handshake includes a HelloRetryRequest, the initial
     ClientHello and HelloRetryRequest are included in the transcript
     along with the new ClientHello.  For instance, if the client sends
     ClientHello1, its binder will be computed over:

        Transcript-Hash(Truncate(ClientHello1))

     Where Truncate() removes the binders list from the ClientHello.

     If the server responds with a HelloRetryRequest and the client then
     sends ClientHello2, its binder will be computed over:

        Transcript-Hash(ClientHello1,
                        HelloRetryRequest,
                        Truncate(ClientHello2))

     The full ClientHello1/ClientHello2 is included in all other handshake
     hash computations.  Note that in the first flight,
     Truncate(ClientHello1) is hashed directly, but in the second flight,
     ClientHello1 is hashed and then reinjected as a "message_hash"
     message, as described in Section 4.4.1.

  RFC 8446 4.2.2:
     -  Allowing the server to offload state to the client, thus allowing
        it to send a HelloRetryRequest without storing any state.  The
        server can do this by storing the hash of the ClientHello in the
        HelloRetryRequest cookie (protected with some suitable integrity
        protection algorithm).
  -/
  /-- When this ClientHello is ClientHello2: ClientHello1 and the
  HelloRetryRequest, as the binder transcript uses them (§4.2.11.2). A
  stateless server (§4.2.2) recovers Hash(ClientHello1) from its cookie,
  which is all of ClientHello1 the transcript uses (`expectedBinder`). -/
  prior : Option (Handshake × Handshake)
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Implementor's note: When session resumption is the primary use case
     of PSKs, the most straightforward way to implement the PSK/cipher
     suite matching requirements is to negotiate the cipher suite first
     and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
     not in the PSK database or encrypted with an unknown key) SHOULD
     simply be ignored.  If no acceptable PSKs are found, the server
     SHOULD perform a non-PSK handshake if possible.  If backward
     compatibility is important, client-provided, externally established
     PSKs SHOULD influence cipher suite selection.

  RFC 8446 4.2.11:
     Prior to accepting PSK key establishment, the server MUST validate
     the corresponding binder value (see Section 4.2.11.2 below).  If this
     value is not present or does not validate, the server MUST abort the
     handshake.  Servers SHOULD NOT attempt to validate multiple binders;
     rather, they SHOULD select a single PSK and validate solely the
     binder that corresponds to that PSK.  See Section 8.2 and
     Appendix E.6 for the security rationale for this requirement.  In
     order to accept PSK key establishment, the server sends a
     "pre_shared_key" extension indicating the selected identity.
  -/
  /-- The offered PSK the server selected for PSK key establishment, if any
  (§4.2.11: "If no acceptable PSKs are found, the server SHOULD perform a
  non-PSK handshake if possible"). Its binder is one the server validates
  (`checkedBinders`, `selectedChecked`). -/
  selectedPsk : Option Nat
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Implementor's note: When session resumption is the primary use case
     of PSKs, the most straightforward way to implement the PSK/cipher
     suite matching requirements is to negotiate the cipher suite first
     and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
     not in the PSK database or encrypted with an unknown key) SHOULD
     simply be ignored.  If no acceptable PSKs are found, the server
     SHOULD perform a non-PSK handshake if possible.  If backward
     compatibility is important, client-provided, externally established
     PSKs SHOULD influence cipher suite selection.
  -/
  /-- The server selects only an identity it knows. -/
  selectedKnown : ∀ i, selectedPsk = some i → pskHash i ≠ none
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Prior to accepting PSK key establishment, the server MUST validate
     the corresponding binder value (see Section 4.2.11.2 below).  If this
     value is not present or does not validate, the server MUST abort the
     handshake.  Servers SHOULD NOT attempt to validate multiple binders;
     rather, they SHOULD select a single PSK and validate solely the
     binder that corresponds to that PSK.  See Section 8.2 and
     Appendix E.6 for the security rationale for this requirement.  In
     order to accept PSK key establishment, the server sends a
     "pre_shared_key" extension indicating the selected identity.

  RFC 8446 E.6:
     Because implementations respond to an invalid PSK binder by aborting
     the handshake, it may be possible for an attacker to verify whether a
     given PSK identity is valid.  Specifically, if a server accepts both
     external-PSK handshakes and certificate-based handshakes, a valid PSK
     identity will result in a failed handshake, whereas an invalid
     identity will just be skipped and result in a successful certificate
     handshake.  Servers which solely support PSK handshakes may be able
     to resist this form of attack by treating the cases where there is no
     valid PSK identity and where there is an identity but it has an
     invalid binder identically.
  -/
  /-- The offered PSK indices whose binders the server validates for this
  ClientHello. The MUST rules allow any number ("Servers SHOULD NOT attempt
  to validate multiple binders" is a SHOULD NOT, `SingleBinderShould` in
  `TlsShould`); each that is absent or does not validate aborts the
  handshake (`ServerAbort.badBinder`). -/
  checkedBinders : List Nat
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Prior to accepting PSK key establishment, the server MUST validate
     the corresponding binder value (see Section 4.2.11.2 below).  If this
     value is not present or does not validate, the server MUST abort the
     handshake.  Servers SHOULD NOT attempt to validate multiple binders;
     rather, they SHOULD select a single PSK and validate solely the
     binder that corresponds to that PSK.  See Section 8.2 and
     Appendix E.6 for the security rationale for this requirement.  In
     order to accept PSK key establishment, the server sends a
     "pre_shared_key" extension indicating the selected identity.
  -/
  /-- "Prior to accepting PSK key establishment, the server MUST validate
  the corresponding binder value": the selected PSK's binder is one the
  server validates. -/
  selectedChecked : ∀ i, selectedPsk = some i → i ∈ checkedBinders
  /- RFC text (verbatim):
  RFC 6066 3:
     A server that receives a client hello containing the "server_name"
     extension MAY use the information contained in the extension to guide
     its selection of an appropriate certificate to return to the client,
     and/or other aspects of security policy.  In this event, the server
     SHALL include an extension of type "server_name" in the (extended)
     server hello.  The "extension_data" field of this extension SHALL be
     empty.
  -/
  /-- The server used the ClientHello's "server_name" to select its
  certificate or other aspects of its security policy (RFC 6066 §3: a
  server "MAY use the information contained in the extension to guide its
  selection of an appropriate certificate to return to the client, and/or
  other aspects of security policy"). -/
  usesSni : ClientHello → Bool
  /- RFC text (verbatim):
  RFC 6066 3:
     A server that receives a client hello containing the "server_name"
     extension MAY use the information contained in the extension to guide
     its selection of an appropriate certificate to return to the client,
     and/or other aspects of security policy.  In this event, the server
     SHALL include an extension of type "server_name" in the (extended)
     server hello.  The "extension_data" field of this extension SHALL be
     empty.
  -/
  /-- Only a name the client sent can be used. -/
  usesSniSent : ∀ ch, usesSni ch = true → HasExt ch.exts ExtType.serverName
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     In order to accept early data, the server MUST have accepted a PSK
     cipher suite and selected the first key offered in the client's
     "pre_shared_key" extension.  In addition, it MUST verify that the
     following values are the same as those associated with the
     selected PSK:

     -  The TLS version number

     -  The selected cipher suite

     -  The selected ALPN [RFC7301] protocol, if any

     These requirements are a superset of those needed to perform a 1-RTT
     handshake using the PSK in question.  For externally established
     PSKs, the associated values are those provisioned along with the key.
     For PSKs established via a NewSessionTicket message, the associated
     values are those negotiated in the connection during which the ticket
     was established.
  -/
  /-- Early data parameters match those of the PSK at index 0: "The TLS
  version number", "The selected cipher suite", "The selected ALPN
  protocol, if any" (§4.2.10). -/
  earlyDataParamsMatch : UInt16 → Option Bytes → Prop
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     The parameters for the 0-RTT data (version, symmetric cipher suite,
     Application-Layer Protocol Negotiation (ALPN) [RFC7301] protocol,
     etc.) are those associated with the PSK in use.  For externally
     provisioned PSKs, the associated values are those provisioned along
     with the key.  For PSKs established via a NewSessionTicket message,
     the associated values are those which were negotiated in the
     connection which established the PSK.  The PSK used to encrypt the
     early data MUST be the first PSK listed in the client's
     "pre_shared_key" extension.

  RFC 8446 4.2.10:
     In order to accept early data, the server MUST have accepted a PSK
     cipher suite and selected the first key offered in the client's
     "pre_shared_key" extension.  In addition, it MUST verify that the
     following values are the same as those associated with the
     selected PSK:

     -  The TLS version number

     -  The selected cipher suite

     -  The selected ALPN [RFC7301] protocol, if any

     These requirements are a superset of those needed to perform a 1-RTT
     handshake using the PSK in question.  For externally established
     PSKs, the associated values are those provisioned along with the key.
     For PSKs established via a NewSessionTicket message, the associated
     values are those negotiated in the connection during which the ticket
     was established.
  -/
  /-- §4.2.10: provenance of the first offered PSK. -/
  earlyDataOrigin : Option PskOrigin
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     In order to accept early data, the server MUST have accepted a PSK
     cipher suite and selected the first key offered in the client's
     "pre_shared_key" extension.  In addition, it MUST verify that the
     following values are the same as those associated with the
     selected PSK:

     -  The TLS version number

     -  The selected cipher suite

     -  The selected ALPN [RFC7301] protocol, if any

     These requirements are a superset of those needed to perform a 1-RTT
     handshake using the PSK in question.  For externally established
     PSKs, the associated values are those provisioned along with the key.
     For PSKs established via a NewSessionTicket message, the associated
     values are those negotiated in the connection during which the ticket
     was established.

  RFC 8446 4.6.1:
     The sole extension currently defined for NewSessionTicket is
     "early_data", indicating that the ticket may be used to send 0-RTT
     data (Section 4.2.10).  It contains the following value:

     max_early_data_size:  The maximum amount of 0-RTT data that the
        client is allowed to send when using this ticket, in bytes.  Only
        Application Data payload (i.e., plaintext but not padding or the
        inner content type byte) is counted.  A server receiving more than
        max_early_data_size bytes of 0-RTT data SHOULD terminate the
        connection with an "unexpected_message" alert.  Note that servers
        that reject early data due to lack of cryptographic material will
        be unable to differentiate padding from content, so clients
        SHOULD NOT depend on being able to send large quantities of
        padding in early data records.
  -/
  earlyDataParameters : ∀ suite alpn,
    earlyDataParamsMatch suite alpn ↔
      ∃ (p : PskOrigin) (limit : Option UInt32),
        earlyDataOrigin = some p ∧ p.EarlyParameters suite alpn limit
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     For PSKs provisioned via NewSessionTicket, a server MUST validate
     that the ticket age for the selected PSK identity (computed by
     subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
     modulo 2^32) is within a small tolerance of the time since the ticket
     was issued (see Section 8).  If it is not, the server SHOULD proceed
     with the handshake but reject 0-RTT, and SHOULD NOT take any other
     action that assumes that this ClientHello is fresh.

  RFC 8446 8.3:
     This value can be encoded in the ticket, thus avoiding the need to
     keep state for each outstanding ticket.  The server can determine the
     client's view of the age of the ticket by subtracting the ticket's
     "ticket_age_add" value from the "obfuscated_ticket_age" parameter in
     the client's "pre_shared_key" extension.  The server can determine
     the expected_arrival_time of the ClientHello as:

       expected_arrival_time = adjusted_creation_time + clients_ticket_age

     When a new ClientHello is received, the expected_arrival_time is then
     compared against the current server wall clock time and if they
     differ by more than a certain amount, 0-RTT is rejected, though the
     1-RTT handshake can be allowed to complete.
  -/
  /-- §4.2.11.1, §8.3: the server's clock, in milliseconds, when it
  received this ClientHello. A server that sent a HelloRetryRequest reads
  it again for ClientHello2, whose ticket ages the client recomputed
  (§4.1.2). -/
  answeredAt : Nat
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     For PSKs provisioned via NewSessionTicket, a server MUST validate
     that the ticket age for the selected PSK identity (computed by
     subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
     modulo 2^32) is within a small tolerance of the time since the ticket
     was issued (see Section 8).  If it is not, the server SHOULD proceed
     with the handshake but reject 0-RTT, and SHOULD NOT take any other
     action that assumes that this ClientHello is fresh.
  -/
  /-- §4.2.10: ticket and elapsed time since issuance for an offered
  resumption PSK, at `answeredAt`; none denotes an external PSK. -/
  pskTicket : Nat → Option (NewSessionTicket × Nat)
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     For PSKs provisioned via NewSessionTicket, a server MUST validate
     that the ticket age for the selected PSK identity (computed by
     subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
     modulo 2^32) is within a small tolerance of the time since the ticket
     was issued (see Section 8).  If it is not, the server SHOULD proceed
     with the handshake but reject 0-RTT, and SHOULD NOT take any other
     action that assumes that this ClientHello is fresh.
  -/
  /-- §4.2.10: the small tolerance chosen by the server, in milliseconds.
  It is a configured parameter, not chosen separately for each ticket. -/
  ticketAgeToleranceMs : Nat
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     For PSKs provisioned via NewSessionTicket, a server MUST validate
     that the ticket age for the selected PSK identity (computed by
     subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
     modulo 2^32) is within a small tolerance of the time since the ticket
     was issued (see Section 8).  If it is not, the server SHOULD proceed
     with the handshake but reject 0-RTT, and SHOULD NOT take any other
     action that assumes that this ClientHello is fresh.
  -/
  /-- §4.2.10: observations of age validation: index, deobfuscated age,
  and whether it is within the configured tolerance. -/
  ticketAgeChecks : List (Nat × Nat × Bool)
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
     For PSKs provisioned via NewSessionTicket, a server MUST validate
     that the ticket age for the selected PSK identity (computed by
     subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
     modulo 2^32) is within a small tolerance of the time since the ticket
     was issued (see Section 8).  If it is not, the server SHOULD proceed
     with the handshake but reject 0-RTT, and SHOULD NOT take any other
     action that assumes that this ClientHello is fresh.

  RFC 8446 4.2.11:
     obfuscated_ticket_age:  An obfuscated version of the age of the key.
        Section 4.2.11.1 describes how to form this value for identities
        established via the NewSessionTicket message.  For identities
        established externally, an obfuscated_ticket_age of 0 SHOULD be
        used, and servers MUST ignore the value.
  -/
  /-- §4.2.10: a ticket used for early data cannot masquerade as an
  external PSK to omit the mandatory age validation. -/
  earlyTicketSource : ∀ t age suite alpn cert,
    earlyDataOrigin = some (.ticket t age suite alpn cert) →
      ∃ elapsed, pskTicket 0 = some (t, elapsed)
  /- RFC text (verbatim):
  RFC 6066 3:
     The ServerNameList MUST NOT contain more than one name of the same
     name_type.  If the server understood the ClientHello extension but
     does not recognize the server name, the server SHOULD take one of two
     actions: either abort the handshake by sending a fatal-level
     unrecognized_name(112) alert or continue the handshake.  It is NOT
     RECOMMENDED to send a warning-level unrecognized_name(112) alert,
     because the client's behavior in response to warning-level alerts is
     unpredictable.  If there is a mismatch between the server name used
     by the client application and the server name of the credential
     chosen by the server, this mismatch will become apparent when the
     client application performs the server endpoint identification, at
     which point the client application will have to decide whether to
     proceed with the communication.  TLS implementations are encouraged
     to make information available to application callers about warning-
     level alerts that were received or sent during a TLS handshake.  Such
     information can be useful for diagnostic purposes.
  -/
  /-- RFC 6066 §3: the configured names the server recognizes. -/
  recognizesName : Bytes → Prop
  /- RFC text (verbatim):
  RFC 9001 8.2:
     The quic_transport_parameters extension is carried in the ClientHello
     and the EncryptedExtensions messages during the handshake.  Endpoints
     MUST send the quic_transport_parameters extension; endpoints that
     receive ClientHello or EncryptedExtensions messages without the
     quic_transport_parameters extension MUST close the connection with an
     error of type 0x016d (equivalent to a fatal TLS missing_extension
     alert, see Section 4.8).

  RFC 9001 8.2:
     Endpoints MUST NOT send this extension in a TLS connection that does
     not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
     fatal unsupported_extension alert MUST be sent by an implementation
     that supports this extension if the extension is received when the
     transport is not QUIC.
  -/
  /-- RFC 9001 §8.2: what carries the handshake. -/
  transport : Transport
  /- RFC text (verbatim):
  RFC 8446 8:
     In addition to the direct effects of replays, there is a class of
     attacks where even operations normally considered idempotent could be
     exploited by a large number of replays (timing attacks, resource
     limit exhaustion and others, as described in Appendix E.5).  Those
     can be mitigated by ensuring that every 0-RTT payload can be replayed
     only a limited number of times.  The server MUST ensure that any
     instance of it (be it a machine, a thread, or any other entity within
     the relevant serving infrastructure) would accept 0-RTT for the same
     0-RTT handshake at most once; this limits the number of replays to
     the number of server instances in the deployment.  Such a guarantee
     can be accomplished by locally recording data from recently received
     ClientHellos and rejecting repeats, or by any other method that

     provides the same or a stronger guarantee.  The "at most once per
     server instance" guarantee is a minimum requirement; servers SHOULD
     limit 0-RTT replays further when feasible.

  RFC 8446 8.2:
     If the expected_arrival_time is in the window, then the server checks
     to see if it has recorded a matching ClientHello.  If one is found,
     it either aborts the handshake with an "illegal_parameter" alert or
     accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
     found, then it accepts 0-RTT and then stores the ClientHello for as
     long as the expected_arrival_time is inside the window.  Servers MAY
     also implement data stores with false positives, such as Bloom
     filters, in which case they MUST respond to apparent replay by
     rejecting 0-RTT but MUST NOT abort the handshake.
  -/
  /-- §8: the server instance's record of the 0-RTT handshakes it accepted
  before it answers this one (`ReplayRecord`). -/
  replay : ReplayRecord
  /- RFC text (verbatim):
  RFC 7250 4.2:
     If the server receives a client hello that contains the
     client_certificate_type extension and/or the server_certificate_type
     extension, then three outcomes are possible:

     1.  The server does not support the extension defined in this
         document.  In this case, the server returns the server hello
         without the extensions defined in this document.

     2.  The server supports the extension defined in this document, but
         it does not have any certificate type in common with the client.
         Then, the server terminates the session with a fatal alert of
         type "unsupported_certificate".

     3.  The server supports the extensions defined in this document and
         has at least one certificate type in common with the client.  In
         this case, the processing rules described below are followed.
  -/
  /-- RFC 7250 §4.2: the client certificate types the server supports, or
  `none` when it does not support the client_certificate_type extension. -/
  clientCertificateTypes : Option (List UInt8)
  /- RFC text (verbatim):
  RFC 7250 4.2:
     If the server receives a client hello that contains the
     client_certificate_type extension and/or the server_certificate_type
     extension, then three outcomes are possible:

     1.  The server does not support the extension defined in this
         document.  In this case, the server returns the server hello
         without the extensions defined in this document.

     2.  The server supports the extension defined in this document, but
         it does not have any certificate type in common with the client.
         Then, the server terminates the session with a fatal alert of
         type "unsupported_certificate".

     3.  The server supports the extensions defined in this document and
         has at least one certificate type in common with the client.  In
         this case, the processing rules described below are followed.
  -/
  /-- RFC 7250 §4.2: the server certificate types the server supports, or
  `none` when it does not support the server_certificate_type extension. -/
  serverCertificateTypes : Option (List UInt8)
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
     A server which is authenticating with a certificate MAY optionally
     request a certificate from the client.  This message, if sent, MUST
     follow EncryptedExtensions.

  RFC 7250 4.2:
     If the TLS
     server wants to request a certificate from the client (via the
     certificate_request message), it MUST include the
     client_certificate_type extension in the server hello.
  -/
  /-- §4.3.2: whether the server requests a certificate from the client in
  the main handshake (sends a CertificateRequest after EncryptedExtensions);
  bound to the CertificateRequest it actually sends by
  `SentHandshakeEventOk`. -/
  requestsClientCertificate : Bool
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     All certificates provided by the server MUST be signed by a signature
     algorithm advertised by the client if it is able to provide such a
     chain (see Section 4.2.3).  Certificates that are self-signed or
     certificates that are expected to be trust anchors are not validated
     as part of the chain and therefore MAY be signed with any algorithm.

  RFC 8446 4.4.2.2:
     If the server cannot produce a certificate chain that is signed only
     via the indicated supported algorithms, then it SHOULD continue the
     handshake by sending the client a certificate chain of its choice
     that may include algorithms that are not known to be supported by the
     client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
     algorithm in general, but MAY do so if the client's advertisement
     permits it, and MUST NOT do so otherwise.
  -/
  /-- The server's certificates and the chains it has available
  (§4.4.2.2), the same facts its Certificate message is checked against
  (`ServerPolicy.Bound` fixes them to `HandshakeEnvironment.facts`). -/
  certFacts : CertFacts

/- RFC text (verbatim):
RFC 8446 4.2.10:
   For PSKs provisioned via NewSessionTicket, a server MUST validate
   that the ticket age for the selected PSK identity (computed by
   subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
   modulo 2^32) is within a small tolerance of the time since the ticket
   was issued (see Section 8).  If it is not, the server SHOULD proceed
   with the handshake but reject 0-RTT, and SHOULD NOT take any other
   action that assumes that this ClientHello is fresh.

RFC 8446 8.3:
   This value can be encoded in the ticket, thus avoiding the need to
   keep state for each outstanding ticket.  The server can determine the
   client's view of the age of the ticket by subtracting the ticket's
   "ticket_age_add" value from the "obfuscated_ticket_age" parameter in
   the client's "pre_shared_key" extension.  The server can determine
   the expected_arrival_time of the ClientHello as:

     expected_arrival_time = adjusted_creation_time + clients_ticket_age

   When a new ClientHello is received, the expected_arrival_time is then
   compared against the current server wall clock time and if they
   differ by more than a certain amount, 0-RTT is rejected, though the
   1-RTT handshake can be allowed to complete.

RFC 8446 4.2.11:
   obfuscated_ticket_age:  An obfuscated version of the age of the key.
      Section 4.2.11.1 describes how to form this value for identities
      established via the NewSessionTicket message.  For identities
      established externally, an obfuscated_ticket_age of 0 SHOULD be
      used, and servers MUST ignore the value.
-/
/-- §4.2.10: ticket-age validation is mandatory when early data is
offered for a selected resumption PSK. Rejection of stale 0-RTT is a
SHOULD, so the check's result is recorded without turning it into a MUST.
External PSKs have no age check (§4.2.11). -/
def ServerTicketAgeOk (pol : ServerPolicy) (ch : ClientHello) : Prop :=
  HasExt ch.exts ExtType.earlyData → ∀ i t elapsed,
    pol.selectedPsk = some i → pol.pskTicket i = some (t, elapsed) →
    ∃ (o : OfferedPsks) (identity : PskIdentity), OfferedPsksOf ch o ∧ o.identities[i]? = some identity ∧
      identity.identity = t.ticket ∧
      let age := (identity.obfuscatedTicketAge.toNat + 2 ^ 32 - t.ticketAgeAdd.toNat) % 2 ^ 32
      (i, age, decide (age ≤ elapsed + pol.ticketAgeToleranceMs ∧
        elapsed ≤ age + pol.ticketAgeToleranceMs)) ∈ pol.ticketAgeChecks

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.

RFC 8446 4.2.11.2:
   The PSK binder value forms a binding between a PSK and the current
   handshake, as well as a binding between the handshake in which the
   PSK was generated (if via a NewSessionTicket message) and the current
   handshake.  Each entry in the binders list is computed as an HMAC
   over a transcript hash (see Section 4.4.1) containing a partial
   ClientHello up to and including the PreSharedKeyExtension.identities
   field.  That is, it includes all of the ClientHello but not the
   binders list itself.  The length fields for the message (including
   the overall length, the length of the extensions block, and the
   length of the "pre_shared_key" extension) are all set as if binders
   of the correct lengths were present.

   The PskBinderEntry is computed in the same way as the Finished
   message (Section 4.4.4) but with the BaseKey being the binder_key
   derived via the key schedule from the corresponding PSK which is
   being offered (see Section 7.1).

RFC 8446 4.2.11.2:
   If the handshake includes a HelloRetryRequest, the initial
   ClientHello and HelloRetryRequest are included in the transcript
   along with the new ClientHello.  For instance, if the client sends
   ClientHello1, its binder will be computed over:

      Transcript-Hash(Truncate(ClientHello1))

   Where Truncate() removes the binders list from the ClientHello.

   If the server responds with a HelloRetryRequest and the client then
   sends ClientHello2, its binder will be computed over:

      Transcript-Hash(ClientHello1,
                      HelloRetryRequest,
                      Truncate(ClientHello2))

   The full ClientHello1/ClientHello2 is included in all other handshake
   hash computations.  Note that in the first flight,
   Truncate(ClientHello1) is hashed directly, but in the second flight,
   ClientHello1 is hashed and then reinjected as a "message_hash"
   message, as described in Section 4.4.1.
-/
/-- §4.2.11: the binder at index `i` of ClientHello `ch` is present and
validates: "If this value is not present or does not validate, the server
MUST abort the handshake." It validates when it equals the value
§4.2.11.2 fixes for the PSK's hash and binder_key (`expectedBinder`). -/
def ServerPolicy.binderValid (pol : ServerPolicy) (ch : ClientHello) (i : Nat) : Prop :=
  ∃ o h, OfferedPsksOf ch o ∧ pol.pskHash i = some h ∧
    o.binders[i]? = some (expectedBinder h (pol.fns h) (pol.binderKey i) pol.prior ch o.binders)

end Tls
end
