import Tls.Spec.HandshakeMessages

section
namespace Tls

/-! ## §4.3.2, §4.6.2 Receiving a CertificateRequest (client) -/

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
  Servers which are authenticating with a PSK MUST NOT send the
  CertificateRequest message in the main handshake, though they MAY
  send it in post-handshake authentication (see Section 4.6.2) provided
  that the client has sent the "post_handshake_auth" extension (see
  Section 4.2.6).
-/
/-- Main handshake or post-handshake (§4.6.2). -/
inductive Phase where
  /- No RFC rule: names the main handshake; the rules that depend on it are on CertificateRequestFault -/
  | main
  /- No RFC rule: names post-handshake authentication; the rules that depend on it are on CertificateRequestFault -/
  | post

/- RFC text (verbatim):
RFC 8446 4.3.2:
  struct {
      opaque certificate_request_context<0..2^8-1>;
      Extension extensions<2..2^16-1>;
  } CertificateRequest;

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
structure ClientCrCtx where
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    extensions:  A set of extensions describing the parameters of the
       certificate being requested.  The "signature_algorithms" extension
       MUST be specified, and other extensions may optionally be included
       if defined for this message.  Clients MUST ignore unrecognized
       extensions.

  RFC 8446 9.3:
    -  A server receiving a ClientHello MUST correctly ignore all
       unrecognized cipher suites, extensions, and other parameters.
       Otherwise, it may fail to interoperate with newer clients.  In
       TLS 1.3, a client receiving a CertificateRequest or
       NewSessionTicket MUST also ignore all unrecognized extensions.
  -/
  recog : Recognition
  /- RFC text (verbatim):
  RFC 8446 4.6.2:
    A client that receives a CertificateRequest message without having
    sent the "post_handshake_auth" extension MUST send an
    "unexpected_message" fatal alert.

  RFC 8446 4.2.6:
    The "post_handshake_auth" extension is used to indicate that a client
    is willing to perform post-handshake authentication (Section 4.6.2).
    Servers MUST NOT send a post-handshake CertificateRequest to clients
    which do not offer this extension.  Servers MUST NOT send this
    extension.
  -/
  sent : ClientHello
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
  phase : Phase
  /- RFC text (verbatim):
  RFC 8446 4.3.2:
    Servers which are authenticating with a PSK MUST NOT send the
    CertificateRequest message in the main handshake, though they MAY
    send it in post-handshake authentication (see Section 4.6.2) provided
    that the client has sent the "post_handshake_auth" extension (see
    Section 4.2.6).
  -/
  /-- The server authenticated with a PSK in the main handshake. -/
  pskAuth : Bool
  /- RFC text (verbatim):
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
  /-- certificate_request_context values of earlier CertificateRequests on
  this connection. -/
  earlierContexts : List Bytes

/- RFC text (verbatim):
RFC 5280 4.2.1:
  This section identifies standard certificate extensions defined in
  [X.509] for use in the Internet PKI.  Each extension is associated
  with an OID defined in [X.509].  These OIDs are members of the id-ce
  arc, which is defined by the following:

RFC 5280 4.2.1:
  id-ce   OBJECT IDENTIFIER ::=  { joint-iso-ccitt(2) ds(5) 29 }

RFC 5280 4.2.1.12:
  id-ce-extKeyUsage OBJECT IDENTIFIER ::= { id-ce 37 }

X.690 8.19.2 to 8.19.5:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
  8.19.3 The number of subidentifiers (N) shall be one less than the number of object identifier components in the object
  identifier value being encoded.
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.

  8.19.5      The numerical value of the ith subidentifier, (2  i  N) is that of the (i + 1)th object identifier component.
-/
/-- id-ce-extKeyUsage 2.5.29.37 (RFC 5280), OID contents. -/
def oidExtKeyUsage : Bytes := [0x55, 0x1D, 0x25]
/- RFC text (verbatim):
RFC 5280 4.2.1.12:
  anyExtendedKeyUsage OBJECT IDENTIFIER ::= { id-ce-extKeyUsage 0 }

RFC 8446 4.2.5:
  -  The Extended Key Usage extension in a certificate matches the
     request when all key purpose OIDs present in the request are also
     found in the Extended Key Usage certificate extension.  The
     special anyExtendedKeyUsage OID MUST NOT be used in the request.

X.690 8.19.1:
  8.19        Encoding of an object identifier value
  8.19.1      The encoding of an object identifier value shall be primitive.

X.690 8.19.2 to 8.19.5:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
  8.19.3 The number of subidentifiers (N) shall be one less than the number of object identifier components in the object
  identifier value being encoded.
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.

  8.19.5      The numerical value of the ith subidentifier, (2  i  N) is that of the (i + 1)th object identifier component.
-/
/-- anyExtendedKeyUsage 2.5.29.37.0 (RFC 5280) as a DER OBJECT IDENTIFIER. -/
def derAnyExtendedKeyUsage : Bytes := [0x06, 0x04, 0x55, 0x1D, 0x25, 0x00]

/- RFC text (verbatim):
X.690 8.1.3.4:
  8.1.3.4 In the short form, the length octets shall consist of a single octet in which bit 8 is zero and bits 7 to 1 encode the
  number of octets in the contents octets (which may be zero), as an unsigned binary integer with bit 7 as the most significant
  bit.

X.690 8.1.3.5:
  8.1.3.5 In the long form, the length octets shall consist of an initial octet and one or more subsequent octets. The initial
  octet shall be encoded as follows:
             a)   bit 8 shall be one;
             b)   bits 7 to 1 shall encode the number of subsequent octets in the length octets, as an unsigned binary integer with
                  bit 7 as the most significant bit;
             c)   the value 111111112 shall not be used.
                      NOTE 1 – This restriction is introduced for possible future extension.

  Bits 8 to 1 of the first subsequent octet, followed by bits 8 to 1 of the second subsequent octet, followed in turn by bits 8 to 1
  of each further octet up to and including the last subsequent octet, shall be the encoding of an unsigned binary integer equal
  to the number of octets in the contents octets, with bit 8 of the first subsequent octet as the most significant bit.

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
/-- A DER TLV with a definite length in the minimal form (X.690 §8.1.3,
§10.1). -/
def derTlv (tag : UInt8) (contents : Bytes) : Bytes :=
  let n := contents.length
  if n < 128 then [tag, UInt8.ofNat n] ++ contents
  else
    let w := (Nat.log2 n) / 8 + 1
    [tag, UInt8.ofNat (0x80 + w)] ++ be w n ++ contents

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

X.690 8.19.2 to 8.19.5:
  8.19.2 The contents octets shall be an (ordered) list of encodings of subidentifiers (see 8.19.3 and 8.19.4) concatenated
  together.
  Each subidentifier is represented as a series of (one or more) octets. Bit 8 of each octet indicates whether it is the last in the
  series: bit 8 of the last octet is zero; bit 8 of each preceding octet is one. Bits 7 to 1 of the octets in the series collectively
  encode the subidentifier. Conceptually, these groups of bits are concatenated to form an unsigned binary number whose most
  significant bit is bit 7 of the first octet and whose least significant bit is bit 1 of the last octet. The subidentifier shall be
  encoded in the fewest possible octets, that is, the leading octet of the subidentifier shall not have the value 80 16.
  8.19.3 The number of subidentifiers (N) shall be one less than the number of object identifier components in the object
  identifier value being encoded.
  8.19.4 The numerical value of the first subidentifier is derived from the values of the first two object identifier components
  in the object identifier value being encoded, using the formula:

                                                                 (X*40) + Y
  where X is the value of the first object identifier component and Y is the value of the second object identifier component.
       NOTE – This packing of the first two object identifier components recognizes that only three values are allocated from the root node,
       and at most 39 subsequent values from nodes reached by X = 0 and X = 1.

  8.19.5      The numerical value of the ith subidentifier, (2  i  N) is that of the (i + 1)th object identifier component.
-/
/-- §4.2.5 and X.690 §8.19: DER OBJECT IDENTIFIER contents consist of
minimal, terminated base-128 subidentifiers. The first subidentifier
combines the first two arcs. -/
def OidContentsValid (contents : Bytes) : Prop :=
  ∃ parts : List Bytes, parts ≠ [] ∧ parts.flatten = contents ∧
    ∀ p ∈ parts, ∃ init last, p = init ++ [last] ∧ last.toNat < 128 ∧
      (∀ b ∈ init, 128 ≤ b.toNat) ∧ p.head? ≠ some 0x80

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

X.690 8.19.1:
  8.19        Encoding of an object identifier value
  8.19.1      The encoding of an object identifier value shall be primitive.

X.690 10.1:
  10.1      Length forms
  The definite form of length encoding shall be used, encoded in the minimum number of octets. [Contrast with 8.1.3.2 b).]
-/
/-- §4.2.5: the field is a DER OBJECT IDENTIFIER, including its tag and
length. Bare contents are not a DER encoding. -/
def OidIs (field : Bytes) (contents : Bytes) : Prop :=
  OidContentsValid contents ∧ field = derTlv 0x06 contents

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
/-- §4.2.5: a complete DER object identifier. -/
def DerOid (field : Bytes) : Prop := ∃ contents, OidIs field contents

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

RFC 5280 4.2.1.12:
  ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId

RFC 5280 4.2.1.12:
  KeyPurposeId ::= OBJECT IDENTIFIER

X.690 8.10:
  8.10         Encoding of a sequence-of value
  8.10.1       The encoding of a sequence-of value shall be constructed.
  8.10.2 The contents octets shall consist of zero, one or more complete encodings of data values from the type listed in the
  ASN.1 definition.
  8.10.3 The order of the encodings of the data values shall be the same as the order of the data values in the sequence-of
  value to be encoded.
-/
/-- §4.2.5: the Extended Key Usage filter values: a DER
`SEQUENCE OF KeyPurposeId` (RFC 5280 §4.2.1.12) listing `oids`, each a DER
OBJECT IDENTIFIER. -/
def EkuValues (values : Bytes) (oids : List Bytes) : Prop :=
  oids ≠ [] ∧ (∀ oid ∈ oids, DerOid oid) ∧
    values = derTlv 0x30 (oids.flatMap id)

end Tls
end
