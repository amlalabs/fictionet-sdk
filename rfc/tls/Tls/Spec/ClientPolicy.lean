import Tls.Spec.ClientHelloViews
import Tls.Spec.SenderImplementation
import Tls.Spec.Transcript

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 9.3:
   For this to work, implementations MUST correctly handle extensible
   fields:

   -  A client sending a ClientHello MUST support all parameters
      advertised in it.  Otherwise, the server may fail to interoperate
      by selecting one of those parameters.

RFC 8446 4.1.2:
   legacy_session_id:  Versions of TLS before TLS 1.3 supported a
      "session resumption" feature which has been merged with pre-shared
      keys in this version (see Section 2.2).  A client which has a
      cached session ID set by a pre-TLS 1.3 server SHOULD set this
      field to that value.  In compatibility mode (see Appendix D.4),
      this field MUST be non-empty, so a client not offering a
      pre-TLS 1.3 session MUST generate a new 32-byte value.  This value
      need not be random but SHOULD be unpredictable to avoid
      implementations fixating on a specific value (also known as
      ossification).  Otherwise, it MUST be set as a zero-length vector
      (i.e., a zero-valued single byte length field).

RFC 8446 4.2.3:
   TLS 1.3 provides two extensions for indicating which signature
   algorithms may be used in digital signatures.  The
   "signature_algorithms_cert" extension applies to signatures in
   certificates, and the "signature_algorithms" extension, which
   originally appeared in TLS 1.2, applies to signatures in
   CertificateVerify messages.  The keys found in certificates MUST also
   be of appropriate type for the signature algorithms they are used
   with.  This is a particular issue for RSA keys and PSS signatures, as
   described below.  If no "signature_algorithms_cert" extension is
   present, then the "signature_algorithms" extension also applies to
   signatures appearing in certificates.  Clients which desire the
   server to authenticate itself via a certificate MUST send the
   "signature_algorithms" extension.  If a server is authenticating via
   a certificate and the client has not sent a "signature_algorithms"
   extension, then the server MUST abort the handshake with a
   "missing_extension" alert (see Section 9.2).

RFC 8446 4.2.11:
   Each PSK is associated with a single Hash algorithm.  For PSKs
   established via the ticket mechanism (Section 4.6.1), this is the KDF
   Hash algorithm on the connection where the ticket was established.
   For externally established PSKs, the Hash algorithm MUST be set when

   the PSK is established or default to SHA-256 if no such algorithm is
   defined.  The server MUST ensure that it selects a compatible PSK
   (if any) and cipher suite.

RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
-/
/-- What a client knows when it builds a ClientHello. -/
structure ClientPolicy where
  /- No RFC rule: the implementation the client runs on; its rules are on `Implementation` -/
  impl : Implementation
  /- No RFC rule: the suites this client is prepared to negotiate, an input bounded by `suitesSupported` -/
  /-- Everything the client is prepared to negotiate (§9.3: "A client
  sending a ClientHello MUST support all parameters advertised in it"). -/
  suites : List UInt16
  /- No RFC rule: the groups this client is prepared to negotiate, an input bounded by `groupsSupported` -/
  groups : List UInt16
  /- No RFC rule: the signature schemes this client is prepared to negotiate, an input bounded by `sigSchemesSupported` -/
  sigSchemes : List UInt16
  /- RFC text (verbatim):
  RFC 8446 9.3:
     For this to work, implementations MUST correctly handle extensible
     fields:

     -  A client sending a ClientHello MUST support all parameters
        advertised in it.  Otherwise, the server may fail to interoperate
        by selecting one of those parameters.
  -/
  suitesSupported : ∀ s ∈ suites, s ∈ impl.suites
  /- RFC text (verbatim):
  RFC 8446 9.3:
     For this to work, implementations MUST correctly handle extensible
     fields:

     -  A client sending a ClientHello MUST support all parameters
        advertised in it.  Otherwise, the server may fail to interoperate
        by selecting one of those parameters.
  -/
  groupsSupported : ∀ g ∈ groups, g ∈ impl.groups
  /- RFC text (verbatim):
  RFC 8446 9.3:
     For this to work, implementations MUST correctly handle extensible
     fields:

     -  A client sending a ClientHello MUST support all parameters
        advertised in it.  Otherwise, the server may fail to interoperate
        by selecting one of those parameters.

  RFC 8446 4.2.3:
     TLS 1.3 provides two extensions for indicating which signature
     algorithms may be used in digital signatures.  The
     "signature_algorithms_cert" extension applies to signatures in
     certificates, and the "signature_algorithms" extension, which
     originally appeared in TLS 1.2, applies to signatures in
     CertificateVerify messages.  The keys found in certificates MUST also
     be of appropriate type for the signature algorithms they are used
     with.  This is a particular issue for RSA keys and PSS signatures, as
     described below.  If no "signature_algorithms_cert" extension is
     present, then the "signature_algorithms" extension also applies to
     signatures appearing in certificates.  Clients which desire the
  -/
  /-- "signature_algorithms" covers CertificateVerify and, without
  "signature_algorithms_cert", certificates too (§4.2.3). -/
  sigSchemesSupported : ∀ s ∈ sigSchemes, s ∈ impl.cvSchemes ∨ s ∈ impl.certSchemes
  /- RFC text (verbatim):
  RFC 8446 4.1.2:
     legacy_session_id:  Versions of TLS before TLS 1.3 supported a
        "session resumption" feature which has been merged with pre-shared
        keys in this version (see Section 2.2).  A client which has a
        cached session ID set by a pre-TLS 1.3 server SHOULD set this
        field to that value.  In compatibility mode (see Appendix D.4),
        this field MUST be non-empty, so a client not offering a
        pre-TLS 1.3 session MUST generate a new 32-byte value.  This value
        need not be random but SHOULD be unpredictable to avoid
        implementations fixating on a specific value (also known as
        ossification).  Otherwise, it MUST be set as a zero-length vector
        (i.e., a zero-valued single byte length field).
  -/
  /-- A session ID cached from a pre-TLS 1.3 server, if any (§4.1.2). -/
  cachedSessionId : Option Bytes
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
     TLS 1.3 provides two extensions for indicating which signature
     algorithms may be used in digital signatures.  The
     "signature_algorithms_cert" extension applies to signatures in
     certificates, and the "signature_algorithms" extension, which
     originally appeared in TLS 1.2, applies to signatures in
     CertificateVerify messages.  The keys found in certificates MUST also
     be of appropriate type for the signature algorithms they are used
     with.  This is a particular issue for RSA keys and PSS signatures, as
     described below.  If no "signature_algorithms_cert" extension is
     present, then the "signature_algorithms" extension also applies to
     signatures appearing in certificates.  Clients which desire the
     server to authenticate itself via a certificate MUST send the
     "signature_algorithms" extension.  If a server is authenticating via
     a certificate and the client has not sent a "signature_algorithms"
     extension, then the server MUST abort the handshake with a
     "missing_extension" alert (see Section 9.2).
  -/
  /-- The client wants the server to authenticate with a certificate. -/
  wantsCertAuth : Bool
  /- RFC text (verbatim):
  RFC 8446 4.2.11:
     Each PSK is associated with a single Hash algorithm.  For PSKs
     established via the ticket mechanism (Section 4.6.1), this is the KDF
     Hash algorithm on the connection where the ticket was established.
     For externally established PSKs, the Hash algorithm MUST be set when

     the PSK is established or default to SHA-256 if no such algorithm is
     defined.  The server MUST ensure that it selects a compatible PSK
     (if any) and cipher suite.

  RFC 8446 4.2.11.1:
     The client's view of the age of a ticket is the time since the
     receipt of the NewSessionTicket message.  Clients MUST NOT attempt to
     use tickets which have ages greater than the "ticket_lifetime" value
     which was provided with the ticket.  The "obfuscated_ticket_age"
     field of each PskIdentity contains an obfuscated version of the
     ticket age formed by taking the age in milliseconds and adding the
     "ticket_age_add" value that was included with the ticket (see
     Section 4.6.1), modulo 2^32.  This addition prevents passive
     observers from correlating connections unless tickets are reused.
     Note that the "ticket_lifetime" field in the NewSessionTicket message
     is in seconds but the "obfuscated_ticket_age" is in milliseconds.
     Because ticket lifetimes are restricted to a week, 32 bits is enough
     to represent any plausible age, even in milliseconds.
  -/
  /-- For each offered PSK, in identity order: its hash and, for a ticket,
  the ticket's age in milliseconds, ticket_age_add and ticket_lifetime. -/
  psks : List (HashAlg × Option (Nat × UInt32 × UInt32))
  /- No RFC rule: the provenance of each offered PSK, an input; its rules are on `PskOrigin` and `ClientPskOriginsOk` -/
  /-- §4.2.11: provenance, in the same order as the offered identities. -/
  pskOrigins : List PskOrigin
  /- No RFC rule: ties the two descriptions of the same offered PSKs together -/
  pskOriginsMatch : pskOrigins.length = psks.length ∧
    ∀ (i : Nat) (p : PskOrigin), pskOrigins[i]? = some p → p.info = psks[i]?
  /- RFC text (verbatim):
  RFC 8446 4.6.1:
     Clients MUST only resume if the new SNI value is valid for the server
     certificate presented in the original session and SHOULD only resume
     if the SNI value matches the one used in the original session.  The
     latter is a performance optimization: normally, there is no reason to
     expect that different servers covered by a single certificate would
     be able to accept each other's tickets; hence, attempting resumption
     in that case would waste a single-use ticket.  If such an indication
     is provided (externally or by any other means), clients MAY resume
     with a different SNI value.
  -/
  /-- §4.6.1: certificate-library name validation, not equality with the
  old SNI. This allows resumption under another name covered by the cert. -/
  certificateValidForName : Bytes → Option Bytes → Prop
  /- RFC text (verbatim):
  RFC 8446 4.2.11.2:
     The PskBinderEntry is computed in the same way as the Finished
     message (Section 4.4.4) but with the BaseKey being the binder_key
     derived via the key schedule from the corresponding PSK which is
     being offered (see Section 7.1).
  -/
  /-- The binder_key of each offered PSK, in identity order (§7.1, an
  input). -/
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
  /-- §4.2.11.2: binders use the PSK's hash and its output length. -/
  fnsValid : ∀ h, (fns h).Valid h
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
     The first class of attack can be prevented by sharing state to
     guarantee that the 0-RTT data is accepted at most once.  Servers
     SHOULD provide that level of replay safety by implementing one of the
     methods described in this section or by equivalent means.  It is
     understood, however, that due to operational concerns not all
     deployments will maintain state at that level.  Therefore, in normal
     operation, clients will not know which, if any, of these mechanisms
     servers actually implement and hence MUST only send early data which
     they deem safe to be replayed.
  -/
  /-- §8: the application data the client deems safe to be replayed, the
  client application's judgment (an input). Only such data is sent as
  0-RTT (`RuntimeTraceOk`). -/
  replaySafe : Bytes → Prop

/- RFC text (verbatim):
RFC 8446 4.2.11:
   binders:  A series of HMAC values, one for each value in the
      identities list and in the same order, computed as described
      below.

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
/-- §4.2.11.2: every binder of the offered PSKs `psks` (in identity order,
with binder keys `binderKey`) in ClientHello `ch` is the value
`expectedBinder` fixes. `prior` is ClientHello1 and the HelloRetryRequest
when `ch` is ClientHello2. -/
def BindersOk (fns : HashAlg → HashFns) (binderKey : Nat → Bytes)
    (psks : List (HashAlg × Option (Nat × UInt32 × UInt32)))
    (prior : Option (Handshake × Handshake)) (ch : ClientHello) (o : OfferedPsks) : Prop :=
  ∀ k p, psks[k]? = some p →
    o.binders[k]? = some (expectedBinder p.1 (fns p.1) (binderKey k) prior ch o.binders)

/- RFC text (verbatim):
RFC 8446 4.1.2:
   When a client first connects to a server, it is REQUIRED to send the
   ClientHello as its first TLS message.  The client will also send a
   ClientHello when the server has responded to its ClientHello with a
   HelloRetryRequest.  In that case, the client MUST send the same
   ClientHello without modification, except as follows:

   -  If a "key_share" extension was supplied in the HelloRetryRequest,
      replacing the list of shares with a list containing a single
      KeyShareEntry from the indicated group.

   -  Removing the "early_data" extension (Section 4.2.10) if one was
      present.  Early data is not permitted after a HelloRetryRequest.

   -  Including a "cookie" extension if one was provided in the
      HelloRetryRequest.

   -  Updating the "pre_shared_key" extension if present by recomputing
      the "obfuscated_ticket_age" and binder values and (optionally)
      removing any PSKs which are incompatible with the server's
      indicated cipher suite.

   -  Optionally adding, removing, or changing the length of the
      "padding" extension [RFC7685].

   -  Other modifications that may be allowed by an extension defined in
      the future and present in the HelloRetryRequest.
-/
/-- The PSKs of the second ClientHello: those of the first whose `keep`
entry is true, in order, each ticket's age taken anew at the time the
second hello is sent (`ages k` for PSK `k`): §4.1.2 "recomputing the
"obfuscated_ticket_age" and binder values". -/
def keptPsks (psks : List (HashAlg × Option (Nat × UInt32 × UInt32))) (ages : Nat → Nat)
    (keep : List Bool) : List (HashAlg × Option (Nat × UInt32 × UInt32)) :=
  ((List.range psks.length).zip keep).filterMap fun kb =>
    if kb.2 then
      (psks[kb.1]?).map fun p => (p.1, p.2.map fun t => (ages kb.1, t.2.1, t.2.2))
    else none

/- RFC text (verbatim):
RFC 8446 4.1.2:
   When a client first connects to a server, it is REQUIRED to send the
   ClientHello as its first TLS message.  The client will also send a
   ClientHello when the server has responded to its ClientHello with a
   HelloRetryRequest.  In that case, the client MUST send the same
   ClientHello without modification, except as follows:

   -  If a "key_share" extension was supplied in the HelloRetryRequest,
      replacing the list of shares with a list containing a single
      KeyShareEntry from the indicated group.

   -  Removing the "early_data" extension (Section 4.2.10) if one was
      present.  Early data is not permitted after a HelloRetryRequest.

   -  Including a "cookie" extension if one was provided in the
      HelloRetryRequest.

   -  Updating the "pre_shared_key" extension if present by recomputing
      the "obfuscated_ticket_age" and binder values and (optionally)
      removing any PSKs which are incompatible with the server's
      indicated cipher suite.

   -  Optionally adding, removing, or changing the length of the
      "padding" extension [RFC7685].

   -  Other modifications that may be allowed by an extension defined in
      the future and present in the HelloRetryRequest.
-/
/-- The indices into the first ClientHello's PSKs of those kept in the
second, in order. -/
def keptIndices (n : Nat) (keep : List Bool) : List Nat :=
  ((List.range n).zip keep).filterMap fun kb => if kb.2 then some kb.1 else none

/- No RFC rule: a name for the type of what a client knows of each offered PSK -/
/-- What a client knows of each PSK it offers: its hash and, for a ticket,
the ticket's age in milliseconds when the ClientHello is sent, its
ticket_age_add and its ticket_lifetime. -/
abbrev PskInfo := HashAlg × Option (Nat × UInt32 × UInt32)

/- RFC text (verbatim):
RFC 8446 4.2.11:
   identities:  A list of the identities that the client is willing to
      negotiate with the server.  If sent alongside the "early_data"
      extension (see Section 4.2.10), the first identity is the one used
      for 0-RTT data.

RFC 8446 4.2.11:
   binders:  A series of HMAC values, one for each value in the
      identities list and in the same order, computed as described
      below.

RFC 8446 4.2.11:
   obfuscated_ticket_age:  An obfuscated version of the age of the key.
      Section 4.2.11.1 describes how to form this value for identities
      established via the NewSessionTicket message.  For identities
      established externally, an obfuscated_ticket_age of 0 SHOULD be
      used, and servers MUST ignore the value.

RFC 8446 4.2.11.1:
   The client's view of the age of a ticket is the time since the
   receipt of the NewSessionTicket message.  Clients MUST NOT attempt to
   use tickets which have ages greater than the "ticket_lifetime" value
   which was provided with the ticket.  The "obfuscated_ticket_age"
   field of each PskIdentity contains an obfuscated version of the
   ticket age formed by taking the age in milliseconds and adding the
   "ticket_age_add" value that was included with the ticket (see
   Section 4.6.1), modulo 2^32.  This addition prevents passive
   observers from correlating connections unless tickets are reused.
   Note that the "ticket_lifetime" field in the NewSessionTicket message
   is in seconds but the "obfuscated_ticket_age" is in milliseconds.
   Because ticket lifetimes are restricted to a week, 32 bits is enough
   to represent any plausible age, even in milliseconds.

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

RFC 8446 4.6.1:
   ticket_lifetime:  Indicates the lifetime in seconds as a 32-bit
      unsigned integer in network byte order from the time of ticket
      issuance.  Servers MUST NOT use any value greater than
      604800 seconds (7 days).  The value of zero indicates that the
      ticket should be discarded immediately.  Clients MUST NOT cache
      tickets for longer than 7 days, regardless of the ticket_lifetime,
      and MAY delete tickets earlier based on local policy.  A server
      MAY treat a ticket as valid for a shorter period of time than what
      is stated in the ticket_lifetime.
-/
/-- §4.2.11: the "pre_shared_key" extension a client sends for the PSKs
`psks`, in identity order. Binders are "one for each value in the
identities list"; each binder is an HMAC output of the PSK's hash
(§4.2.11.2: computed "in the same way as the Finished message"); ticket
ages per §4.2.11.1 ("obfuscated_ticket_age" is the age "added to the
ticket_age_add value ... modulo 2^32"), and "Clients MUST NOT attempt to
use tickets which have ages greater than the "ticket_lifetime" value";
§4.6.1 "Clients MUST NOT cache tickets for longer than 7 days". -/
def PskOfferOk (psks : List PskInfo) (o : OfferedPsks) : Prop :=
  o.identities.length = psks.length ∧ o.binders.length = psks.length ∧
  ∀ k : Nat, k < psks.length → ∀ p, psks[k]? = some p →
    (∀ b, o.binders[k]? = some b → b.length = p.1.length) ∧
    ∀ (ageMs : Nat) (add life : UInt32), p.2 = some (ageMs, add, life) →
      (∀ i, o.identities[k]? = some i → i.obfuscatedTicketAge = obfuscatedAge ageMs add) ∧
      ageMs ≤ life.toNat * 1000 ∧ ageMs ≤ 604800 * 1000

/- RFC text (verbatim):
RFC 6066 3:
   In order to provide any of the server names, clients MAY include an
   extension of type "server_name" in the (extended) client hello.  The
   "extension_data" field of this extension SHALL contain
   "ServerNameList" where:

      struct {
          NameType name_type;
          select (name_type) {
              case host_name: HostName;
          } name;
      } ServerName;

      enum {
          host_name(0), (255)
      } NameType;

      opaque HostName<1..2^16-1>;

      struct {
          ServerName server_name_list<1..2^16-1>
      } ServerNameList;

RFC 6066 3:
   Currently, the only server names supported are DNS hostnames;
   however, this does not imply any dependency of TLS on DNS, and other
   name types may be added in the future (by an RFC that updates this
   document).  The data structure associated with the host_name NameType
   is a variable-length vector that begins with a 16-bit length.  For
   backward compatibility, all future data structures associated with
   new NameTypes MUST begin with a 16-bit length field.  TLS MAY treat
   provided server names as opaque data and pass the names and types to
   the application.

RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
-/
/-- §4.2.11 and §4.6.1: the host name in the current ClientHello. RFC 6066
§3 lets a ServerNameList carry entries of other name types, delimited by
their 16-bit length (`serverNameG`); a list with no host_name entry names no
host, the same as an absent extension. -/
def ClientHello.ServerName (ch : ClientHello) («name» : Option Bytes) : Prop :=
  («name» = none ∧ (¬ HasExt ch.exts ExtType.serverName ∨
    ∃ ns, ExtIs ch.exts ExtType.serverName serverNameListG ns ∧
      ∀ n ∈ ns, n.nameType ≠ hostNameType)) ∨
  ∃ ns n, ExtIs ch.exts ExtType.serverName serverNameListG ns ∧
    n ∈ ns ∧ n.nameType = hostNameType ∧ «name» = some n.name

/- RFC text (verbatim):
RFC 8446 4.2.11:
   identities:  A list of the identities that the client is willing to
      negotiate with the server.  If sent alongside the "early_data"
      extension (see Section 4.2.10), the first identity is the one used
      for 0-RTT data.

RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
-/
/-- §4.6.1: a resumption identity is bound to its ticket and the new SNI
must be valid for the original server certificate. -/
def ClientPskOriginsOk (pol : ClientPolicy) (ch : ClientHello) (o : OfferedPsks) : Prop :=
  ∀ (i : Nat) (p : PskOrigin), pol.pskOrigins[i]? = some p →
    (∃ identity : PskIdentity, o.identities[i]? = some identity ∧ identity.identity = p.identity) ∧
    (∀ t age suite alpn cert, p = .ticket t age suite alpn cert →
      ∃ «name», ch.ServerName «name» ∧ pol.certificateValidForName cert «name»)

/- RFC text (verbatim):
RFC 8446 4.2.10:
   When a PSK is used and early data is allowed for that PSK, the client
   can send Application Data in its first flight of messages.  If the
   client opts to do so, it MUST supply both the "pre_shared_key" and
   "early_data" extensions.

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

RFC 8446 4.2.11:
   identities:  A list of the identities that the client is willing to
      negotiate with the server.  If sent alongside the "early_data"
      extension (see Section 4.2.10), the first identity is the one used
      for 0-RTT data.
-/
/-- §4.2.10: a client's early records use exactly the first offered PSK
and its stored parameters. The key schedule supplies the key for this
identity; choosing a different identity does not satisfy this predicate. -/
def ClientEarlyDataOk (pol : ClientPolicy) (ch : ClientHello) (identity : Bytes)
    (suite : UInt16) (alpn : Option Bytes) (limit : Option UInt32) : Prop :=
  HasExt ch.exts ExtType.earlyData ∧
  ∃ p o first, pol.pskOrigins.head? = some p ∧ OfferedPsksOf ch o ∧
    o.identities.head? = some first ∧ first.identity = p.identity ∧
    identity = p.identity ∧ p.EarlyParameters suite alpn limit ∧
    ∃ info, p.info = some info ∧ suiteHash suite = some info.1

end Tls
end
