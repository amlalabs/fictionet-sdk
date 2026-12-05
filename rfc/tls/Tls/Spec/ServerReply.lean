import Tls.Spec.EncryptedExtensionsOk
import Tls.Spec.MessageOrder
import Tls.Spec.ZeroRtt

section
namespace Tls

/- No RFC rule: the three kinds of answer a server gives a ClientHello; the rules are in `ServerReplyOk` -/
/-- A server's answer to a ClientHello it accepted. -/
inductive ServerReply where
  /- No RFC rule: an answer kind; `ServerReplyOk` states its rules -/
  | retry (hrr : ServerHello)
  /- No RFC rule: an answer kind; `ServerReplyOk` states its rules -/
  | hello (sh : ServerHello) (ee : List Extension)
  /- No RFC rule: an answer kind; `ServerReplyOk` states its rules -/
  | abort (alert : UInt8)

/- RFC text (verbatim):
RFC 8446 4.1.1:
   If the server successfully selects parameters and does not require a
   HelloRetryRequest, it indicates the selected parameters in the
   ServerHello as follows:

   -  If PSK is being used, then the server will send a "pre_shared_key"
      extension indicating the selected key.

   -  When (EC)DHE is in use, the server will also provide a "key_share"
      extension.  If PSK is not being used, then (EC)DHE and
      certificate-based authentication are always used.

   -  When authenticating via a certificate, the server will send the
      Certificate (Section 4.4.2) and CertificateVerify (Section 4.4.3)
      messages.  In TLS 1.3 as defined by this document, either a PSK or
      a certificate is always used, but not both.  Future documents may
      define how to use them together.

RFC 8446 4.1.1:
   If the server is unable to negotiate a supported set of parameters
   (i.e., there is no overlap between the client and server parameters),
   it MUST abort the handshake with either a "handshake_failure" or
   "insufficient_security" fatal alert (see Section 6).

RFC 8446 4.1.4:
   Upon receipt of a HelloRetryRequest, the client MUST check the
   legacy_version, legacy_session_id_echo, cipher_suite, and
   legacy_compression_method as specified in Section 4.1.3 and then
   process the extensions, starting with determining the version using
   "supported_versions".  Clients MUST abort the handshake with an
   "illegal_parameter" alert if the HelloRetryRequest would not result
   in any change in the ClientHello.  If a client receives a second
   HelloRetryRequest in the same connection (i.e., where the ClientHello
   was itself in response to a HelloRetryRequest), it MUST abort the
   handshake with an "unexpected_message" alert.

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

RFC 8446 4.2.10:
   For PSKs provisioned via NewSessionTicket, a server MUST validate
   that the ticket age for the selected PSK identity (computed by
   subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
   modulo 2^32) is within a small tolerance of the time since the ticket
   was issued (see Section 8).  If it is not, the server SHOULD proceed
   with the handshake but reject 0-RTT, and SHOULD NOT take any other
   action that assumes that this ClientHello is fresh.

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

RFC 8446 4.3.1:
   In all handshakes, the server MUST send the EncryptedExtensions
   message immediately after the ServerHello message.  This is the first
   message that is encrypted under keys derived from the
   server_handshake_traffic_secret.

   The EncryptedExtensions message contains extensions that can be
   protected, i.e., any which are not needed to establish the
   cryptographic context but which are not associated with individual
   certificates.  The client MUST check EncryptedExtensions for the
   presence of any forbidden extensions and if any are found MUST abort
   the handshake with an "illegal_parameter" alert.

RFC 7301 3.1:
   Servers that receive a ClientHello containing the
   "application_layer_protocol_negotiation" extension MAY return a
   suitable protocol selection response to the client.  The server will
   ignore any protocol name that it does not recognize.  A new
   ServerHello extension type
   ("application_layer_protocol_negotiation(16)") MAY be returned to the
   client within the extended ServerHello message.  The "extension_data"
   field of the ("application_layer_protocol_negotiation(16)") extension
   is structured the same as described above for the client
   "extension_data", except that the "ProtocolNameList" MUST contain
   exactly one "ProtocolName".

RFC 7301 3.2:
   It is expected that a server will have a list of protocols that it
   supports, in preference order, and will only select a protocol if the
   client supports it.  In that case, the server SHOULD select the most
   highly preferred protocol that it supports and that is also
   advertised by the client.  In the event that the server supports no
   protocols that the client advertises, then the server SHALL respond
   with a fatal "no_application_protocol" alert.

RFC 7250 4.2:
   2.  The server supports the extension defined in this document, but
       it does not have any certificate type in common with the client.
       Then, the server terminates the session with a fatal alert of
       type "unsupported_certificate".
-/
/-- The answers a server may give to an accepted ClientHello `ch`
(`retried` holds the HelloRetryRequest it already sent). This is the
relation of §4.1.1, §4.1.3, §4.1.4, §4.2.x and §4.3.1, with RFC 7250 §4.2's
certificate type outcomes. -/
def ServerReplyOk (pol : ServerPolicy) (retried : Option ServerHello) (ch : ClientHello) :
    ServerReply → Prop
  | .retry hrr =>
    -- §4.1.4 only once
    retried = none ∧ HelloRetryRequestOk pol ch hrr ∧
      ∀ a, ¬ ServerAbort pol ch .must a
  | .hello sh ee =>
    ServerTicketAgeOk pol ch ∧ ∃ suite k alpn early,
      suite ∈ pol.suites ∧ KeyChoiceOk pol ch suite k ∧ ¬ MustRetryFor ch k ∧
      -- §4.2.11: the PSK accepted, if any, is the one selected, whose
      -- binder `KeyChoiceOk` requires to validate; any validated binder
      -- that fails leaves no ServerHello (`ServerAbort.badBinder`).
      k.psk? = pol.selectedPsk ∧ (∀ i ∈ pol.checkedBinders, pol.binderValid ch i) ∧
      -- §4.2.3 certificate authentication needs "signature_algorithms"
      -- (in TLS 1.3 "either a PSK or a certificate is always used, but not
      -- both", §4.1.1, so certificate authentication is the non-PSK case)
      (k.psk? = none → HasExt ch.exts ExtType.signatureAlgorithms) ∧
      ServerHelloOk ch retried suite k sh ∧
      EncryptedExtensionsOk pol ch suite k alpn early ee ∧
      -- RFC 7301 §3.2: a server supporting none of the client's protocols
      -- "SHALL respond with a fatal" no_application_protocol alert, so it
      -- may not continue; with an overlap, by RFC 7301 §3.1, it "MAY return
      -- a suitable protocol selection", so selecting none is allowed.
      ¬ ServerAbort pol ch .must Alert.noApplicationProtocol ∧
      -- RFC 7250 §4.2 outcome 2: with no server certificate type in common
      -- "the server terminates the session with a fatal alert of type
      -- "unsupported_certificate"", so it may not continue.
      ¬ ServerAbort pol ch .must Alert.unsupportedCertificate
  | .abort a => Alert.IsError a ∧ ∃ s, ServerAbort pol ch s a

/- RFC text (verbatim):
RFC 8446 4.3.2:
   A server which is authenticating with a certificate MAY optionally
   request a certificate from the client.  This message, if sent, MUST
   follow EncryptedExtensions.

RFC 8446 4.3.2:
   certificate_request_context:  An opaque string which identifies the
      certificate request and which will be echoed in the client's
      Certificate message.  The certificate_request_context MUST be
      unique within the scope of this connection (thus preventing replay
      of client CertificateVerify messages).  This field SHALL be zero
      length unless used for the post-handshake authentication exchanges
      described in Section 4.6.2.  When requesting post-handshake
      authentication, the server SHOULD make the context unpredictable
      to the client (e.g., by randomly generating it) in order to
      prevent an attacker who has temporary access to the client's
      private key from pre-computing valid CertificateVerify messages.

RFC 8446 4.3.2:
   extensions:  A set of extensions describing the parameters of the
      certificate being requested.  The "signature_algorithms" extension
      MUST be specified, and other extensions may optionally be included
      if defined for this message.  Clients MUST ignore unrecognized
      extensions.

RFC 8446 4.3.2:
   Servers which are authenticating with a PSK MUST NOT send the
   CertificateRequest message in the main handshake, though they MAY
   send it in post-handshake authentication (see Section 4.6.2) provided
   that the client has sent the "post_handshake_auth" extension (see
   Section 4.2.6).

RFC 8446 4.2.6:
   The "post_handshake_auth" extension is used to indicate that a client
   is willing to perform post-handshake authentication (Section 4.6.2).
   Servers MUST NOT send a post-handshake CertificateRequest to clients
   which do not offer this extension.  Servers MUST NOT send this
   extension.

RFC 8446 4.2:
   The table below indicates the messages where a given extension may
   appear, using the following notation: CH (ClientHello),
   SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
   CR (CertificateRequest), NST (NewSessionTicket), and
   HRR (HelloRetryRequest).  If an implementation receives an extension
   which it recognizes and which is not specified for the message in
   which it appears, it MUST abort the handshake with an
   "illegal_parameter" alert.

RFC 8446 4.2.3:
   -  In TLS 1.2, the extension contained hash/signature pairs.  The
      pairs are encoded in two octets, so SignatureScheme values have
      been allocated to align with TLS 1.2's encoding.  Some legacy
      pairs are left unallocated.  These algorithms are deprecated as of
      TLS 1.3.  They MUST NOT be offered or negotiated by any
      implementation.  In particular, MD5 [SLOTH], SHA-224, and DSA
      MUST NOT be used.

RFC 8446 4.2.5:
   The "oid_filters" extension allows servers to provide a set of
   OID/value pairs which it would like the client's certificate to
   match.  This extension, if provided by the server, MUST only be sent
   in the CertificateRequest message.

RFC 8446 4.2.5:
   filters:  A list of certificate extension OIDs [RFC5280] with their
      allowed value(s) and represented in DER-encoded [X690] format.
      Some certificate extension OIDs allow multiple values (e.g.,
      Extended Key Usage).  If the server has included a non-empty
      filters list, the client certificate included in the response MUST
      contain all of the specified extension OIDs that the client
      recognizes.  For each extension OID recognized by the client, all
      of the specified values MUST be present in the client certificate
      (but the certificate MAY have other values as well).  However, the
      client MUST ignore and skip any unrecognized certificate extension
      OIDs.  If the client ignored some of the required certificate
      extension OIDs and supplied a certificate that does not satisfy
      the request, the server MAY at its discretion either continue the
      connection without client authentication or abort the handshake
      with an "unsupported_certificate" alert.  Any given OID MUST NOT
      appear more than once in the filters list.

RFC 8446 4.2.5:
   -  The Extended Key Usage extension in a certificate matches the
      request when all key purpose OIDs present in the request are also
      found in the Extended Key Usage certificate extension.  The
      special anyExtendedKeyUsage OID MUST NOT be used in the request.

RFC 8446 4.4.2.1:
   Note: The status_request_v2 extension [RFC6961] is deprecated.
   TLS 1.3 servers MUST NOT act upon its presence or information in it
   when processing ClientHello messages; in particular, they MUST NOT
   send the status_request_v2 extension in the EncryptedExtensions,
   CertificateRequest, or Certificate messages.  TLS 1.3 servers MUST be
   able to process ClientHello messages that include it, as it MAY be
   sent by clients that wish to use it in earlier protocol versions.

RFC 8701 4.1:
   When sending a CertificateRequest in TLS 1.3, a server MAY behave as
   follows:

   *  A server MAY select one or more GREASE extension values and
      advertise them as extensions with varying length and contents.

   *  A server MAY select one or more GREASE signature algorithm values
      and advertise them in the "signature_algorithms" or
      "signature_algorithms_cert" extensions, if present.
-/
/-- §4.3.2, §4.6.2: a CertificateRequest a server sends. -/
def CertificateRequestOk (ch : ClientHello) (phase : Phase) (pskAuth : Bool)
    (earlierContexts : List Bytes) (cr : CertificateRequest) : Prop :=
  certificateRequestG.syn cr ∧ NoDupExts cr.extensions ∧
  -- §4.3.2 context "SHALL be zero length unless used for the
  -- post-handshake authentication exchanges"; "MUST be unique within the
  -- scope of this connection".
  (phase = .main → cr.context = []) ∧
  cr.context ∉ earlierContexts ∧
  -- §4.3.2 "Servers which are authenticating with a PSK MUST NOT send the
  -- CertificateRequest message in the main handshake"; §4.2.6 "Servers
  -- MUST NOT send a post-handshake CertificateRequest to clients which do
  -- not offer this extension."
  (phase = .main → pskAuth = false) ∧
  (phase = .post → HasExt ch.exts ExtType.postHandshakeAuth) ∧
  -- §4.3.2 "The "signature_algorithms" extension MUST be specified"
  HasExt cr.extensions ExtType.signatureAlgorithms ∧
  -- §4.2 table; RFC 8701 §4.1 "When sending a CertificateRequest in TLS
  -- 1.3, a server MAY ... select one or more GREASE extension values and
  -- advertise them as extensions with varying length and contents."
  (∀ e ∈ cr.extensions, (AllowedIn .cr e.etype ∧
    (InScope e.etype → ExtBodyValid .cr e.etype e.data)) ∨ IsGrease e.etype) ∧
  -- §4.2.3 the unallocated TLS 1.2 pairs "MUST NOT be offered or
  -- negotiated by any implementation". The other values are free, GREASE
  -- ones included: RFC 8701 §4.1 "A server MAY select one or more GREASE
  -- signature algorithm values and advertise them in the
  -- "signature_algorithms" or "signature_algorithms_cert" extensions".
  (∀ ss, (ExtIs cr.extensions ExtType.signatureAlgorithms signatureSchemeListG ss ∨
      ExtIs cr.extensions ExtType.signatureAlgorithmsCert signatureSchemeListG ss) →
    ∀ s ∈ ss, ¬ Sig.IsUnallocatedLegacyPair s) ∧
  -- §4.2.5 "Any given OID MUST NOT appear more than once in the filters
  -- list"; "The special anyExtendedKeyUsage OID MUST NOT be used in the
  -- request."
  (∀ fs, ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs →
    (fs.map (·.oid)).Nodup ∧
    (∀ f ∈ fs, DerOid f.oid ∧
      (OidIs f.oid oidKeyUsage → f.values = [] ∨ ∃ bits, KeyUsageValues f.values bits) ∧
      (OidIs f.oid oidExtKeyUsage → f.values = [] ∨ ∃ oids, EkuValues f.values oids)) ∧
    ∀ f ∈ fs, OidIs f.oid oidExtKeyUsage → ∀ oids, EkuValues f.values oids →
      derAnyExtendedKeyUsage ∉ oids)

/- RFC text (verbatim):
RFC 8446 4.6.2:
   When the client has sent the "post_handshake_auth" extension (see
   Section 4.2.6), a server MAY request client authentication at any
   time after the handshake has completed by sending a
   CertificateRequest message.  The client MUST respond with the
   appropriate Authentication messages (see Section 4.4).  If the client
   chooses to authenticate, it MUST send Certificate, CertificateVerify,

   and Finished.  If it declines, it MUST send a Certificate message
   containing no certificates followed by Finished.  All of the client's
   messages for a given response MUST appear consecutively on the wire
   with no intervening messages of other types.

RFC 8446 4.2.6:
   The "post_handshake_auth" extension is used to indicate that a client
   is willing to perform post-handshake authentication (Section 4.6.2).
   Servers MUST NOT send a post-handshake CertificateRequest to clients
   which do not offer this extension.  Servers MUST NOT send this
   extension.

RFC 8446 4.3.2:
   certificate_request_context:  An opaque string which identifies the
      certificate request and which will be echoed in the client's
      Certificate message.  The certificate_request_context MUST be
      unique within the scope of this connection (thus preventing replay
      of client CertificateVerify messages).  This field SHALL be zero
      length unless used for the post-handshake authentication exchanges
      described in Section 4.6.2.  When requesting post-handshake
      authentication, the server SHOULD make the context unpredictable
      to the client (e.g., by randomly generating it) in order to
      prevent an attacker who has temporary access to the client's
      private key from pre-computing valid CertificateVerify messages.
-/
/-- §4.6.2: the server's receive state after it sends a post-handshake
CertificateRequest `cr`: "When the client has sent the
"post_handshake_auth" extension (see Section 4.2.6), a server MAY request client
authentication at any time after the handshake has completed by sending a
CertificateRequest message. The client MUST respond with the appropriate
Authentication messages". The server is past the client's Finished
(`connected`), the request follows `CertificateRequestOk` for the
post-handshake phase (`earlierContexts` are the contexts of the server's
earlier CertificateRequests on this connection), and the client's answer
to `cr.context` is then expected (`ServerExpects`, `HandshakeProgress.Next.postCertificate`). -/
inductive ServerSendNext (ch : ClientHello) (earlierContexts : List Bytes) :
    ServerState → CertificateRequest → ServerState → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.6.2:
     When the client has sent the "post_handshake_auth" extension (see
     Section 4.2.6), a server MAY request client authentication at any
     time after the handshake has completed by sending a
     CertificateRequest message.  The client MUST respond with the
     appropriate Authentication messages (see Section 4.4).  If the client
     chooses to authenticate, it MUST send Certificate, CertificateVerify,

     and Finished.  If it declines, it MUST send a Certificate message
     containing no certificates followed by Finished.  All of the client's
     messages for a given response MUST appear consecutively on the wire
     with no intervening messages of other types.

  RFC 8446 4.3.2:
     certificate_request_context:  An opaque string which identifies the
        certificate request and which will be echoed in the client's
        Certificate message.  The certificate_request_context MUST be
        unique within the scope of this connection (thus preventing replay
        of client CertificateVerify messages).  This field SHALL be zero
        length unless used for the post-handshake authentication exchanges
        described in Section 4.6.2.  When requesting post-handshake
        authentication, the server SHOULD make the context unpredictable
        to the client (e.g., by randomly generating it) in order to
        prevent an attacker who has temporary access to the client's
        private key from pre-computing valid CertificateVerify messages.
  -/
  | postRequest (p : PostAuth) (cr : CertificateRequest) :
      CertificateRequestOk ch .post false earlierContexts cr →
      ServerSendNext ch earlierContexts (.connected p) cr (.connected (p.request cr.context))

end Tls
end
