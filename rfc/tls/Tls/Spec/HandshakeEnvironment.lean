import Tls.Spec.CertFacts
import Tls.Spec.HandshakeHistory

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.4:
  The computations for the Authentication messages all uniformly take
  the following inputs:

  -  The certificate and signing key to be used.

  -  A Handshake Context consisting of the set of messages to be
     included in the transcript hash.

  -  A Base Key to be used to compute a MAC key.

  Based on these inputs, the messages then contain:

  Certificate:  The certificate to be used for authentication, and any
     supporting certificates in the chain.  Note that certificate-based
     client authentication is not available in PSK handshake flows
     (including 0-RTT).

  CertificateVerify:  A signature over the value
     Transcript-Hash(Handshake Context, Certificate).

  Finished:  A MAC over the value Transcript-Hash(Handshake Context,
     Certificate, CertificateVerify) using a MAC key derived from the
     Base Key.

  The following table defines the Handshake Context and MAC Base Key
  for each scenario:

  +-----------+-------------------------+-----------------------------+
  | Mode      | Handshake Context       | Base Key                    |
  +-----------+-------------------------+-----------------------------+
  | Server    | ClientHello ... later   | server_handshake_traffic_   |
  |           | of EncryptedExtensions/ | secret                      |
  |           | CertificateRequest      |                             |
  |           |                         |                             |
  | Client    | ClientHello ... later   | client_handshake_traffic_   |
  |           | of server               | secret                      |
  |           | Finished/EndOfEarlyData |                             |
  |           |                         |                             |
  | Post-     | ClientHello ... client  | client_application_traffic_ |
  | Handshake | Finished +              | secret_N                    |
  |           | CertificateRequest      |                             |
  +-----------+-------------------------+-----------------------------+

RFC 8446 7.1:
  The Hash function used by Transcript-Hash and HKDF is the cipher
  suite hash algorithm.  Hash.length is its output length in bytes.
  Messages is the concatenation of the indicated handshake messages,
  including the handshake message type and length fields, but not
  including record layer headers.  Note that in some cases a zero-
  length Context (indicated by "") is passed to HKDF-Expand-Label.  The
  labels specified in this document are all ASCII strings and do not
  include a trailing NUL byte.
-/
/-- Inputs that do not come from the TLS message stream. The signature
primitive explicitly takes the certificate, so a context cannot silently
substitute the key of another certificate (§4.4.3). -/
structure HandshakeEnvironment where
  /- RFC text (verbatim):
  RFC 8446 4.2:
    The table below indicates the messages where a given extension may
    appear, using the following notation: CH (ClientHello),
    SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
    CR (CertificateRequest), NST (NewSessionTicket), and
    HRR (HelloRetryRequest).  If an implementation receives an extension
    which it recognizes and which is not specified for the message in
    which it appears, it MUST abort the handshake with an
    "illegal_parameter" alert.

  RFC 8446 4.1.2:
    extensions:  Clients request extended functionality from servers by
       sending data in the extensions field.  The actual "Extension"
       format is defined in Section 4.2.  In TLS 1.3, the use of certain
       extensions is mandatory, as functionality has moved into
       extensions to preserve ClientHello compatibility with previous
       versions of TLS.  Servers MUST ignore unrecognized extensions.
  -/
  recognition : Bool → Recognition
  /- RFC text (verbatim):
  RFC 8446 4.2.2:
    When a server is operating statelessly, it may receive an unprotected
    record of type change_cipher_spec between the first and second
    ClientHello (see Section 5).  Since the server is not storing any
    state, this will appear as if it were the first message to be
    received.  Servers operating statelessly MUST ignore these records.
  -/
  /-- §4.2.2: fixed server configuration for stateless retry processing. -/
  statelessServer : Bool
  /- RFC text (verbatim):
  RFC 8446 7.1:
    The Hash function used by Transcript-Hash and HKDF is the cipher
    suite hash algorithm.  Hash.length is its output length in bytes.
    Messages is the concatenation of the indicated handshake messages,
    including the handshake message type and length fields, but not
    including record layer headers.  Note that in some cases a zero-
    length Context (indicated by "") is passed to HKDF-Expand-Label.  The
    labels specified in this document are all ASCII strings and do not
    include a trailing NUL byte.
  -/
  hashFns : HashAlg → HashFns
  /- RFC text (verbatim):
  RFC 8446 7.1:
    The Hash function used by Transcript-Hash and HKDF is the cipher
    suite hash algorithm.  Hash.length is its output length in bytes.
    Messages is the concatenation of the indicated handshake messages,
    including the handshake message type and length fields, but not
    including record layer headers.  Note that in some cases a zero-
    length Context (indicated by "") is passed to HKDF-Expand-Label.  The
    labels specified in this document are all ASCII strings and do not
    include a trailing NUL byte.

  RFC 8446 4.4.4:
    The key used to compute the Finished message is computed from the
    Base Key defined in Section 4.4 using HKDF (see Section 7.1).
    Specifically:

    finished_key =
        HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)

  RFC 8446 4.4.4:
    The verify_data value is computed as follows:

       verify_data =
           HMAC(finished_key,
                Transcript-Hash(Handshake Context,
                                Certificate*, CertificateVerify*))
  -/
  /-- §4.4.1, §4.4.4: transcript and HMAC outputs have Hash.length. -/
  hashFnsValid : ∀ h, (hashFns h).Valid h
  /- RFC text (verbatim):
  RFC 8446 4.4:
    The computations for the Authentication messages all uniformly take
    the following inputs:

    -  The certificate and signing key to be used.

    -  A Handshake Context consisting of the set of messages to be
       included in the transcript hash.

    -  A Base Key to be used to compute a MAC key.

    Based on these inputs, the messages then contain:

    Certificate:  The certificate to be used for authentication, and any
       supporting certificates in the chain.  Note that certificate-based
       client authentication is not available in PSK handshake flows
       (including 0-RTT).

    CertificateVerify:  A signature over the value
       Transcript-Hash(Handshake Context, Certificate).

    Finished:  A MAC over the value Transcript-Hash(Handshake Context,
       Certificate, CertificateVerify) using a MAC key derived from the
       Base Key.

    The following table defines the Handshake Context and MAC Base Key
    for each scenario:

    +-----------+-------------------------+-----------------------------+
    | Mode      | Handshake Context       | Base Key                    |
    +-----------+-------------------------+-----------------------------+
    | Server    | ClientHello ... later   | server_handshake_traffic_   |
    |           | of EncryptedExtensions/ | secret                      |
    |           | CertificateRequest      |                             |
    |           |                         |                             |
    | Client    | ClientHello ... later   | client_handshake_traffic_   |
    |           | of server               | secret                      |
    |           | Finished/EndOfEarlyData |                             |
    |           |                         |                             |
    | Post-     | ClientHello ... client  | client_application_traffic_ |
    | Handshake | Finished +              | secret_N                    |
    |           | CertificateRequest      |                             |
    +-----------+-------------------------+-----------------------------+
  -/
  keys : BaseKeys
  /- No RFC rule: certificate contents are an input; the rules over them are on `CertFacts` -/
  facts : CertFacts
  /- RFC text (verbatim):
  RFC 8446 4.4.3:
    This message is used to provide explicit proof that an endpoint
    possesses the private key corresponding to its certificate.  The
    CertificateVerify message also provides integrity for the handshake
    up to this point.  Servers MUST send this message when authenticating
    via a certificate.  Clients MUST send this message whenever
    authenticating via a certificate (i.e., when the Certificate message
    is non-empty).  When sent, this message MUST appear immediately after
    the Certificate message and immediately prior to the Finished
    message.
  -/
  signaturePrimitives : SignaturePrimitives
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
  knownPskHash : Bytes → Option HashAlg
  /- RFC text (verbatim):
  RFC 8446 4.2.10:
    For PSKs provisioned via NewSessionTicket, a server MUST validate
    that the ticket age for the selected PSK identity (computed by
    subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
    modulo 2^32) is within a small tolerance of the time since the ticket
    was issued (see Section 8).  If it is not, the server SHOULD proceed
    with the handshake but reject 0-RTT, and SHOULD NOT take any other
    action that assumes that this ClientHello is fresh.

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

  RFC 8446 8.3:
    Because the ClientHello indicates the time at which the client sent
    it, it is possible to efficiently determine whether a ClientHello was
    likely sent reasonably recently and only accept 0-RTT for such a
    ClientHello, otherwise falling back to a 1-RTT handshake.  This is
    necessary for the ClientHello storage mechanism described in
    Section 8.2 because otherwise the server needs to store an unlimited
    number of ClientHellos, and is a useful optimization for self-
    contained single-use tickets because it allows efficient rejection of
    ClientHellos which cannot be used for 0-RTT.

  RFC 8446 8.3:
    In order to implement this mechanism, a server needs to store the
    time that the server generated the session ticket, offset by an
    estimate of the round-trip time between client and server.  I.e.,

        adjusted_creation_time = creation_time + estimated_RTT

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
  /-- §4.2.10, §8.3: the stored ticket and the server time it was issued
  at, in milliseconds, indexed by identity. The age since issuance depends
  on when each ClientHello is answered (`ServerPolicy.answeredAt`), so it is
  not a connection constant. -/
  knownPskTicket : Bytes → Option (NewSessionTicket × Nat)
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
  clientPskHash : Bytes → HashAlg
  /- RFC text (verbatim):
  RFC 8446 4.2.11.2:
    The PskBinderEntry is computed in the same way as the Finished
    message (Section 4.4.4) but with the BaseKey being the binder_key
    derived via the key schedule from the corresponding PSK which is
    being offered (see Section 7.1).
  -/
  /-- §4.2.11.2: binder keys of the identified PSKs, supplied by §7.1. -/
  binderKey : Bytes → Bytes
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
    If the corresponding certificate type extension
    ("server_certificate_type" or "client_certificate_type") was not
    negotiated in EncryptedExtensions, or the X.509 certificate type was
    negotiated, then each CertificateEntry contains a DER-encoded X.509
    certificate.  The sender's certificate MUST come in the first
    CertificateEntry in the list.  Each following certificate SHOULD
    directly certify the one immediately preceding it.  Because
    certificate validation requires that trust anchors be distributed
    independently, a certificate that specifies a trust anchor MAY be
    omitted from the chain, provided that supported peers are known to
    possess any omitted certificates.

  RFC 8446 4.4.3:
    This message is used to provide explicit proof that an endpoint
    possesses the private key corresponding to its certificate.  The
    CertificateVerify message also provides integrity for the handshake
    up to this point.  Servers MUST send this message when authenticating
    via a certificate.  Clients MUST send this message whenever
    authenticating via a certificate (i.e., when the Certificate message
    is non-empty).  When sent, this message MUST appear immediately after
    the Certificate message and immediately prior to the Finished
    message.
  -/
  /-- §4.4.2: certificates whose private keys the sender owns. -/
  ownCertificates : Bool → List Bytes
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
  /-- §4.2.10: stored parameters and §7 traffic material of each PSK.
  Explicit identity and suite arguments bind early records to the first
  offered PSK and its original cipher suite. -/
  earlyParameters : Bytes → Option (UInt16 × Option Bytes)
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

  RFC 8446 7.3:
    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+
  -/
  earlyEncrypt : Bytes → UInt16 → Bytes → Bytes → Bytes → Bytes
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

  RFC 8446 7.3:
    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+
  -/
  earlyDecrypt : Bytes → UInt16 → Bytes → Bytes → Bytes → Option Bytes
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

  RFC 8446 7.3:
    [sender] denotes the sending side.  The value of Secret for each
    record type is shown in the table below.

        +-------------------+---------------------------------------+
        | Record Type       | Secret                                |
        +-------------------+---------------------------------------+
        | 0-RTT Application | client_early_traffic_secret           |
        |                   |                                       |
        | Handshake         | [sender]_handshake_traffic_secret     |
        |                   |                                       |
        | Application Data  | [sender]_application_traffic_secret_N |
        +-------------------+---------------------------------------+
  -/
  earlyIv : Bytes → UInt16 → Bytes
  /- RFC text (verbatim):
  RFC 8446 4.4.2.4:
    In general, detailed certificate validation procedures are out of
    scope for TLS (see [RFC5280]).  This section provides TLS-specific
    requirements.
  -/
  chainResult : UInt8 → Certificate → ChainResult
  /- RFC text (verbatim):
  RFC 6066 8:
    Clients requesting an OCSP response and receiving an OCSP response in
    a "CertificateStatus" message MUST check the OCSP response and abort
    the handshake if the response is not satisfactory with
    bad_certificate_status_response(113) alert.  This alert is always
    fatal.
  -/
  ocspSatisfactory : CertificateEntry → Bytes → Prop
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
  /-- RFC 9001 §8.2: what carries this connection's handshake, and whether
  the endpoints implement quic_transport_parameters. -/
  transport : Transport
  /- RFC text (verbatim):
  RFC 9001 8.2:
    Endpoints MUST NOT send this extension in a TLS connection that does
    not use QUIC (such as the use of TLS with TCP defined in [TLS13]).  A
    fatal unsupported_extension alert MUST be sent by an implementation
    that supports this extension if the extension is received when the
    transport is not QUIC.
  -/
  quicCapable : Bool

/- RFC text (verbatim):
RFC 8446 7.1:
  The Hash function used by Transcript-Hash and HKDF is the cipher
  suite hash algorithm.  Hash.length is its output length in bytes.
  Messages is the concatenation of the indicated handshake messages,
  including the handshake message type and length fields, but not
  including record layer headers.  Note that in some cases a zero-
  length Context (indicated by "") is passed to HKDF-Expand-Label.  The
  labels specified in this document are all ASCII strings and do not
  include a trailing NUL byte.
-/
/-- §4.4.4: the final ServerHello's cipher suite determines the hash. -/
def HistoryHash (history : List HandshakeEvent) (h : HashAlg) : Prop :=
  ∃ sh ∈ historyServerHellos history, ¬ sh.IsRetry ∧ suiteHash sh.cipherSuite = some h

/- RFC text (verbatim):
RFC 8446 4.4.3:
  If the CertificateVerify message is sent by a server, the signature
  algorithm MUST be one offered in the client's "signature_algorithms"
  extension unless no valid certificate chain can be produced without
  unsupported algorithms (see Section 4.2.3).

RFC 8446 4.4.3:
  If sent by a client, the signature algorithm used in the signature
  MUST be one of those present in the supported_signature_algorithms
  field of the "signature_algorithms" extension in the
  CertificateRequest message.
-/
/-- §4.4.3: signature offers come from the actual hello or matching request. -/
def HistorySignatureSource (fromServer : Bool) (history : List HandshakeEvent)
    (extensions : List Extension) : Prop :=
  if fromServer then
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧
      extensions = ch.exts
  else
    ∃ c cr, (historyCertificates false history).getLast? = some c ∧
      cr ∈ historyRequests history ∧ cr.context = c.context ∧
      extensions = cr.extensions

/- RFC text (verbatim):
RFC 8446 4.4.3:
  If the CertificateVerify message is sent by a server, the signature
  algorithm MUST be one offered in the client's "signature_algorithms"
  extension unless no valid certificate chain can be produced without
  unsupported algorithms (see Section 4.2.3).

RFC 8446 4.4.3:
  If sent by a client, the signature algorithm used in the signature
  MUST be one of those present in the supported_signature_algorithms
  field of the "signature_algorithms" extension in the
  CertificateRequest message.
-/
/-- §4.2.3, §4.4.3: decode the list in the matching signature offer. -/
def HistorySignatureOffers (fromServer : Bool) (history : List HandshakeEvent)
    (offered : List UInt16) : Prop :=
  ∃ extensions, HistorySignatureSource fromServer history extensions ∧
    ExtIs extensions ExtType.signatureAlgorithms signatureSchemeListG offered

end Tls
end
