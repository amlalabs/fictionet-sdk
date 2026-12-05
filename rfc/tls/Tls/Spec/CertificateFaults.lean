import Tls.Spec.CertFacts
import Tls.Spec.ExtensionBlockRules

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4.4.2:
   certificate_request_context:  If this message is in response to a
      CertificateRequest, the value of certificate_request_context in
      that message.  Otherwise (in the case of server authentication),
      this field SHALL be zero length.

RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.

RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.

RFC 8446 4.6.2:
   Note: Because client authentication could involve prompting the user,
   servers MUST be prepared for some delay, including receiving an
   arbitrary number of other messages between sending the
   CertificateRequest and receiving a response.  In addition, clients
   which receive multiple CertificateRequests in close succession MAY
   respond to them in a different order than they were received (the
   certificate_request_context value allows the server to disambiguate
   the responses).
-/
structure CertificateCtx where
  recog : Recognition
  facts : CertFacts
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

  RFC 8446 4.4.2:
     If the RawPublicKey certificate type was negotiated, then the
     certificate_list MUST contain no more than one CertificateEntry,
     which contains an ASN1_subjectPublicKeyInfo value as defined in
     [RFC7250], Section 3.

  RFC 8446 4.4.2:
     The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.
  -/
  /-- §4.4.2: the corresponding EE selection, default X.509. -/
  certificateType : UInt8
  /- RFC text (verbatim):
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
  -/
  /-- For a client's Certificate: the "oid_filters" of the
  CertificateRequest with this certificate_request_context (empty when it
  sent none). -/
  requestFilters : Bytes → List OidFilter
  /-- `server`: a client receiving the server's Certificate. `client`: a
  server receiving the client's Certificate. -/
  fromServer : Bool
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     certificate_request_context:  If this message is in response to a
        CertificateRequest, the value of certificate_request_context in
        that message.  Otherwise (in the case of server authentication),
        this field SHALL be zero length.

  RFC 8446 4.4.2:
     extensions:  A set of extension values for the CertificateEntry.  The
        "Extension" format is defined in Section 4.2.  Valid extensions
        for server certificates at present include the OCSP Status
        extension [RFC6066] and the SignedCertificateTimestamp extension
        [RFC6962]; future extensions may be defined for this message as
        well.  Extensions in the Certificate message from the server MUST
        correspond to ones from the ClientHello message.  Extensions in
        the Certificate message from the client MUST correspond to
        extensions in the CertificateRequest message from the server.  If
        an extension applies to the entire chain, it SHOULD be included in
        the first CertificateEntry.

  RFC 8446 4.6.2:
     Note: Because client authentication could involve prompting the user,
     servers MUST be prepared for some delay, including receiving an
     arbitrary number of other messages between sending the
     CertificateRequest and receiving a response.  In addition, clients
     which receive multiple CertificateRequests in close succession MAY
     respond to them in a different order than they were received (the
     certificate_request_context value allows the server to disambiguate
     the responses).
  -/
  /-- The requests this Certificate may answer, each as its
  certificate_request_context and the extension types it carried: for a
  server's Certificate, the ClientHello (context empty); for a client's,
  each CertificateRequest not yet answered (§4.6.2: clients "MAY respond to
  them in a different order than they were received (the
  certificate_request_context value allows the server to disambiguate the
  responses)"). -/
  requests : List (Bytes × List UInt16)
  /- RFC text (verbatim):
  RFC 8446 4.4.2.4:
     In general, detailed certificate validation procedures are out of
     scope for TLS (see [RFC5280]).  This section provides TLS-specific
     requirements.
  -/
  chain : ChainResult
  /- RFC text (verbatim):
  RFC 6066 8:
     Clients requesting an OCSP response and receiving an OCSP response in
     a "CertificateStatus" message MUST check the OCSP response and abort
     the handshake if the response is not satisfactory with
     bad_certificate_status_response(113) alert.  This alert is always
     fatal.

  RFC 8446 4.4.2.1:
     [RFC6066] and [RFC6961] provide extensions to negotiate the server
     sending OCSP responses to the client.  In TLS 1.2 and below, the
     server replies with an empty extension to indicate negotiation of
     this extension and the OCSP information is carried in a
     CertificateStatus message.  In TLS 1.3, the server's OCSP information
     is carried in an extension in the CertificateEntry containing the
     associated certificate.  Specifically, the body of the
     "status_request" extension from the server MUST be a
     CertificateStatus structure as defined in [RFC6066], which is
     interpreted as defined in [RFC6960].
  -/
  /-- The result of checking an OCSP response stapled to an entry (RFC 6066
  §8 "MUST check the OCSP response"), an input: OCSP response contents are
  outside TLS, as certificate contents are. -/
  ocspSatisfactory : CertificateEntry → Bytes → Prop

/- RFC text (verbatim):
RFC 8446 4.4.2:
      enum {
          X509(0),
          RawPublicKey(2),
          (255)
      } CertificateType;

      struct {
          select (certificate_type) {
              case RawPublicKey:
                /* From RFC 7250 ASN.1_subjectPublicKeyInfo */
                opaque ASN1_subjectPublicKeyInfo<1..2^24-1>;

              case X509:
                opaque cert_data<1..2^24-1>;
          };
          Extension extensions<0..2^16-1>;
      } CertificateEntry;

      struct {
          opaque certificate_request_context<0..2^8-1>;
          CertificateEntry certificate_list<0..2^24-1>;
      } Certificate;

RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.

RFC 8446 6:
   Note: TLS defines two generic alerts (see Section 6) to use upon
   failure to parse a message.  Peers which receive a message which
   cannot be parsed according to the syntax (e.g., have a length
   extending beyond the message boundary or contain an out-of-range
   length) MUST terminate the connection with a "decode_error" alert.
   Peers which receive a message which is syntactically correct but
   semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
   MUST terminate the connection with an "illegal_parameter" alert.
-/
inductive CertificateFault (ctx : CertificateCtx) (c : Certificate) :
    Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     If the RawPublicKey certificate type was negotiated, then the
     certificate_list MUST contain no more than one CertificateEntry,
     which contains an ASN1_subjectPublicKeyInfo value as defined in
     [RFC7250], Section 3.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.2: at most one SubjectPublicKeyInfo for RawPublicKey. -/
  | rawPublicKeyCount :
      ctx.certificateType = CertificateType.rawPublicKey → 1 < c.certificateList.length →
      CertificateFault ctx c .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     If the RawPublicKey certificate type was negotiated, then the
     certificate_list MUST contain no more than one CertificateEntry,
     which contains an ASN1_subjectPublicKeyInfo value as defined in
     [RFC7250], Section 3.

  RFC 7250 3:
     The SubjectPublicKeyInfo structure is defined in Section 4.1 of RFC
     5280 [PKIX] and not only contains the raw keys, such as the public
     exponent and the modulus of an RSA public key, but also an algorithm
     identifier.  The algorithm identifier can also include parameters.
     The SubjectPublicKeyInfo value in the Certificate payload MUST
     contain the DER encoding [X.690] of the SubjectPublicKeyInfo.  The
     structure, as shown in Figure 2, therefore also contains length
     information.  An example is provided in Appendix A.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.

  RFC 8446 6.2:
     decode_error:  A message could not be decoded because some field was
        out of the specified range or the length of the message was
        incorrect.  This alert is used for errors where the message does
        not conform to the formal protocol syntax.  This alert should
        never be observed in communication between proper implementations,
        except when messages were corrupted in the network.
  -/
  /-- §4.4.2, RFC 7250 §3: with RawPublicKey negotiated, an entry whose
  cert_data is not exactly a DER SubjectPublicKeyInfo cannot be parsed
  according to the syntax, so the receiver terminates with
  "decode_error" (§6). -/
  | rawPublicKeyMalformed (e : CertificateEntry) :
      ctx.certificateType = CertificateType.rawPublicKey → e ∈ c.certificateList →
      ¬ DerSubjectPublicKeyInfo e.certData →
      CertificateFault ctx c .must Alert.decodeError
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.2: OpenPGP MUST NOT be used with TLS 1.3. -/
  | openPgp : ctx.certificateType = CertificateType.openPgp →
      CertificateFault ctx c .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     certificate_request_context:  If this message is in response to a
        CertificateRequest, the value of certificate_request_context in
        that message.  Otherwise (in the case of server authentication),
        this field SHALL be zero length.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.2: "Otherwise (in the case of server authentication), this
  field SHALL be zero length." -/
  | serverContext :
      ctx.fromServer = true → c.context ≠ [] →
      CertificateFault ctx c .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     certificate_request_context:  If this message is in response to a
        CertificateRequest, the value of certificate_request_context in
        that message.  Otherwise (in the case of server authentication),
        this field SHALL be zero length.

  RFC 8446 6:
     Note: TLS defines two generic alerts (see Section 6) to use upon
     failure to parse a message.  Peers which receive a message which
     cannot be parsed according to the syntax (e.g., have a length
     extending beyond the message boundary or contain an out-of-range
     length) MUST terminate the connection with a "decode_error" alert.
     Peers which receive a message which is syntactically correct but
     semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
     MUST terminate the connection with an "illegal_parameter" alert.
  -/
  /-- §4.4.2: "If this message is in response to a CertificateRequest, the
  value of certificate_request_context in that message." -/
  | clientContext :
      ctx.fromServer = false → c.context ∉ ctx.requests.map (·.1) →
      CertificateFault ctx c .must Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     The server's certificate_list MUST always be non-empty.  A client
     will send an empty certificate_list if it does not have an
     appropriate certificate to send in response to the server's
     authentication request.

  RFC 8446 4.4.2.4:
     If the server supplies an empty Certificate message, the client MUST
     abort the handshake with a "decode_error" alert.
  -/
  /-- §4.4.2.4: "If the server supplies an empty Certificate message, the
  client MUST abort the handshake with a "decode_error" alert." -/
  | serverEmpty :
      ctx.fromServer = true → c.certificateList = [] →
      CertificateFault ctx c .must Alert.decodeError
  /- RFC text (verbatim):
  RFC 8446 4.4.2.4:
     If the client does not send any certificates (i.e., it sends an empty
     Certificate message), the server MAY at its discretion either
     continue the handshake without client authentication or abort the
     handshake with a "certificate_required" alert.  Also, if some aspect
     of the certificate chain was unacceptable (e.g., it was not signed by
     a known, trusted CA), the server MAY at its discretion either
     continue the handshake (considering the client unauthenticated) or
     abort the handshake.

  RFC 8446 6.2:
     certificate_required:  Sent by servers when a client certificate is
        desired but none was provided by the client.
  -/
  /-- §4.4.2.4: "If the client does not send any certificates ... the
  server MAY at its discretion either continue the handshake without client
  authentication or abort the handshake with a "certificate_required"
  alert." -/
  | clientEmpty :
      ctx.fromServer = false → c.certificateList = [] →
      CertificateFault ctx c .may Alert.certificateRequired
  /- RFC text (verbatim):
  RFC 8446 4.4.2:
     extensions:  A set of extension values for the CertificateEntry.  The
        "Extension" format is defined in Section 4.2.  Valid extensions
        for server certificates at present include the OCSP Status
        extension [RFC6066] and the SignedCertificateTimestamp extension
        [RFC6962]; future extensions may be defined for this message as
        well.  Extensions in the Certificate message from the server MUST
        correspond to ones from the ClientHello message.  Extensions in
        the Certificate message from the client MUST correspond to
        extensions in the CertificateRequest message from the server.  If
        an extension applies to the entire chain, it SHOULD be included in
        the first CertificateEntry.

  RFC 8446 6.2:
     unsupported_extension:  Sent by endpoints receiving any handshake
        message containing an extension known to be prohibited for
        inclusion in the given handshake message, or including any
        extensions in a ServerHello or Certificate not first offered in
        the corresponding ClientHello or CertificateRequest.

  RFC 8701 3.1:
     Clients MUST reject GREASE values when negotiated by the server.  In
     particular, the client MUST fail the connection if a GREASE value
     appears in any of the following:

     *  The "version" value in a ServerHello or HelloRetryRequest

     *  The "cipher_suite" value in a ServerHello

     *  Any ServerHello extension

     *  Any HelloRetryRequest, EncryptedExtensions, or Certificate
        extension in TLS 1.3

     *  The "namedcurve" value in a ServerKeyExchange for an Ephemeral
        Elliptic Curve Diffie-Hellman (ECDHE) cipher in TLS 1.2 [RFC5246]
        or earlier

     *  The signature algorithm in a ServerKeyExchange signature in TLS
        1.2 or earlier

     *  The signature algorithm in a server CertificateVerify signature in
        TLS 1.3

  RFC 8701 4.1:
     Servers MUST reject GREASE values when negotiated by the client.  In
     particular, the server MUST fail the connection if a GREASE value
     appears in any of the following:

     *  Any Certificate extension in TLS 1.3

     *  The signature algorithm in a client CertificateVerify signature
  -/
  /-- §4.4.2: "Extensions in the Certificate message from the server MUST
  correspond to ones from the ClientHello message. Extensions in the
  Certificate message from the client MUST correspond to extensions in the
  CertificateRequest message from the server." with §4.2 (unsolicited
  responses: "unsupported_extension"). -/
  | entry {s a} (e : CertificateEntry) (ts : List UInt16) :
      e ∈ c.certificateList → (c.context, ts) ∈ ctx.requests →
      ExtBlockFault ctx.recog .ct (some ts) e.extensions s a →
      CertificateFault ctx c s a
  /- RFC text (verbatim):
  RFC 8446 4.4.2.4:
     Any endpoint receiving any certificate which it would need to
     validate using any signature algorithm using an MD5 hash MUST abort
     the handshake with a "bad_certificate" alert.  SHA-1 is deprecated,
     and it is RECOMMENDED that any endpoint receiving any certificate
     which it would need to validate using any signature algorithm using a
     SHA-1 hash abort the handshake with a "bad_certificate" alert.  For
     clarity, this means that endpoints can accept these algorithms for
     certificates that are self-signed or are trust anchors.
  -/
  /-- §4.4.2.4: "Any endpoint receiving any certificate which it would need
  to validate using any signature algorithm using an MD5 hash MUST abort
  the handshake with a "bad_certificate" alert." -/
  | md5 :
      ctx.chain = .needsMd5 →
      CertificateFault ctx c .must Alert.badCertificate
  /- RFC text (verbatim):
  RFC 8446 4.4.2.4:
     Any endpoint receiving any certificate which it would need to
     validate using any signature algorithm using an MD5 hash MUST abort
     the handshake with a "bad_certificate" alert.  SHA-1 is deprecated,
     and it is RECOMMENDED that any endpoint receiving any certificate
     which it would need to validate using any signature algorithm using a
     SHA-1 hash abort the handshake with a "bad_certificate" alert.  For
     clarity, this means that endpoints can accept these algorithms for
     certificates that are self-signed or are trust anchors.
  -/
  /-- §4.4.2.4: SHA-1 "it is RECOMMENDED that any endpoint ... abort the
  handshake with a "bad_certificate" alert": a SHOULD. -/
  | sha1 :
      ctx.chain = .needsSha1 →
      CertificateFault ctx c .should Alert.badCertificate
  /- RFC text (verbatim):
RFC 8446 Appendix C.2:
   Implementations are responsible for verifying the integrity of
   certificates and should generally support certificate revocation
   messages.  Absent a specific indication from an application profile,
   certificates should always be verified to ensure proper signing by a
   trusted certificate authority (CA).  The selection and addition of
   trust anchors should be done very carefully.  Users should be able to
   view information about the certificate and trust anchor.
   Applications SHOULD also enforce minimum and maximum key sizes.  For
   example, certification paths containing keys or signatures weaker
   than 2048-bit RSA or 224-bit ECDSA are not appropriate for secure
   applications.
  -/
  /-- Appendix C.2: "Applications SHOULD also enforce minimum and maximum
  key sizes." Enforcing means not accepting the chain; no alert is named. -/
  | keySize (a : UInt8) :
      ctx.chain = .keySizeOutOfRange →
      CertificateFault ctx c .should a
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     If the client cannot construct an acceptable chain using the provided
     certificates and decides to abort the handshake, then it MUST abort
     the handshake with an appropriate certificate-related alert (by
     default, "unsupported_certificate"; see Section 6.2 for more
     information).

  RFC 8446 4.4.2.4:
     If the client does not send any certificates (i.e., it sends an empty
     Certificate message), the server MAY at its discretion either
     continue the handshake without client authentication or abort the
     handshake with a "certificate_required" alert.  Also, if some aspect
     of the certificate chain was unacceptable (e.g., it was not signed by
     a known, trusted CA), the server MAY at its discretion either
     continue the handshake (considering the client unauthenticated) or
     abort the handshake.

  RFC 8446 6.2:
     Whenever an implementation encounters a fatal error condition, it
     SHOULD send an appropriate fatal alert and MUST close the connection
     without sending or receiving any additional data.  In the rest of
     this specification, when the phrases "terminate the connection" and
     "abort the handshake" are used without a specific alert it means that
     the implementation SHOULD send the alert indicated by the
     descriptions below.  The phrases "terminate the connection with an X
     alert" and "abort the handshake with an X alert" mean that the
     implementation MUST send alert X if it sends any alert.  All alerts
     defined below in this section, as well as all unknown alerts, are
     universally considered fatal as of TLS 1.3 (see Section 6).  The
     implementation SHOULD provide a way to facilitate logging the sending
     and receiving of alerts.
  -/
  /-- §4.4.2.2: "If the client cannot construct an acceptable chain using
  the provided certificates and decides to abort the handshake, then it
  MUST abort the handshake with an appropriate certificate-related alert"
  (aborting is the client's decision, the alert is not); §4.4.2.4 for the
  server: "the server MAY at its discretion either continue the handshake
  (considering the client unauthenticated) or abort the handshake." -/
  | unacceptable (a : UInt8) :
      ctx.chain = .unacceptable → CertificateAlert a →
      CertificateFault ctx c .may a
  /- RFC text (verbatim):
  RFC 6066 8:
     Clients requesting an OCSP response and receiving an OCSP response in
     a "CertificateStatus" message MUST check the OCSP response and abort
     the handshake if the response is not satisfactory with
     bad_certificate_status_response(113) alert.  This alert is always
     fatal.

  RFC 8446 4.4.2.1:
     [RFC6066] and [RFC6961] provide extensions to negotiate the server
     sending OCSP responses to the client.  In TLS 1.2 and below, the
     server replies with an empty extension to indicate negotiation of
     this extension and the OCSP information is carried in a
     CertificateStatus message.  In TLS 1.3, the server's OCSP information
     is carried in an extension in the CertificateEntry containing the
     associated certificate.  Specifically, the body of the
     "status_request" extension from the server MUST be a
     CertificateStatus structure as defined in [RFC6066], which is
     interpreted as defined in [RFC6960].

  RFC 8446 6.2:
     bad_certificate_status_response:  Sent by clients when an invalid or
        unacceptable OCSP response is provided by the server via the
        "status_request" extension (see [RFC6066]).
  -/
  /-- RFC 6066 §8: "Clients requesting an OCSP response and receiving an
  OCSP response in a "CertificateStatus" message MUST check the OCSP
  response and abort the handshake if the response is not satisfactory
  with bad_certificate_status_response(113) alert. This alert is always
  fatal." In TLS 1.3 the response is the body of the "status_request"
  extension of a CertificateEntry (RFC 8446 §4.4.2.1), and the client
  requested it with "status_request" in its ClientHello. -/
  | ocspUnsatisfactory (e : CertificateEntry) (ts : List UInt16) (resp : Bytes) :
      ctx.fromServer = true → (c.context, ts) ∈ ctx.requests →
      ExtType.statusRequest ∈ ts → e ∈ c.certificateList →
      ExtIs e.extensions ExtType.statusRequest certificateStatusG resp →
      ¬ ctx.ocspSatisfactory e resp →
      CertificateFault ctx c .must Alert.badCertificateStatusResponse
  /- RFC text (verbatim):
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
  -/
  /-- §4.2.5: "If the client ignored some of the required certificate
  extension OIDs and supplied a certificate that does not satisfy the
  request, the server MAY at its discretion either continue the connection
  without client authentication or abort the handshake with an
  "unsupported_certificate" alert." The client's certificate is the first
  entry (§4.4.2 "The sender's certificate MUST come in the first
  CertificateEntry in the list"). -/
  | oidFilterUnmet (e : CertificateEntry) (rest : List CertificateEntry) (f : OidFilter) :
      ctx.fromServer = false → c.certificateList = e :: rest →
      f ∈ ctx.requestFilters c.context → ¬ ctx.facts.matchesFilter e.certData f →
      CertificateFault ctx c .may Alert.unsupportedCertificate

/- RFC text (verbatim):
RFC 8446 4.4.2:
      enum {
          X509(0),
          RawPublicKey(2),
          (255)
      } CertificateType;

      struct {
          select (certificate_type) {
              case RawPublicKey:
                /* From RFC 7250 ASN.1_subjectPublicKeyInfo */
                opaque ASN1_subjectPublicKeyInfo<1..2^24-1>;

              case X509:
                opaque cert_data<1..2^24-1>;
          };
          Extension extensions<0..2^16-1>;
      } CertificateEntry;

      struct {
          opaque certificate_request_context<0..2^8-1>;
          CertificateEntry certificate_list<0..2^24-1>;
      } Certificate;

RFC 8446 6:
   Note: TLS defines two generic alerts (see Section 6) to use upon
   failure to parse a message.  Peers which receive a message which
   cannot be parsed according to the syntax (e.g., have a length
   extending beyond the message boundary or contain an out-of-range
   length) MUST terminate the connection with a "decode_error" alert.
   Peers which receive a message which is syntactically correct but
   semantically invalid (e.g., a DHE share of p - 1, or an invalid enum)
   MUST terminate the connection with an "illegal_parameter" alert.
-/
def ReceivesCertificate (ctx : CertificateCtx) (b : Bytes) :
    Outcome Certificate → Prop :=
  Receive certificateG.Parses (CertificateFault ctx) b

end Tls
end
