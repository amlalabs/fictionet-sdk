import Tls.Spec.ExtensionBodies
import X509.Spec.OcspResponse

section
namespace Tls

/- RFC text (verbatim):
RFC 6066 3:
  In order to provide any of the server names, clients MAY include an
  extension of type "server_name" in the (extended) client hello.  The
  "extension_data" field of this extension SHALL contain
  "ServerNameList" where:

RFC 6066 3:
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
-/
/-- RFC 6066 §3 `ServerName`. -/
structure ServerName where
  nameType : UInt8
  «name» : Bytes

/- RFC text (verbatim):
RFC 6066 3:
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
-/
/-- RFC 6066 §3 `NameType`: `host_name(0)`. -/
def hostNameType : UInt8 := 0

/- RFC text (verbatim):
RFC 6066 3:
  In order to provide any of the server names, clients MAY include an
  extension of type "server_name" in the (extended) client hello.  The
  "extension_data" field of this extension SHALL contain
  "ServerNameList" where:

RFC 6066 3:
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
-/
/-- RFC 6066 §3: `opaque HostName<1..2^16-1>` for `host_name`. For other
name types RFC 6066 says only that "all future data structures associated
with new NameTypes MUST begin with a 16-bit length field"; since the list
has no other framing, that length is the only way to delimit the entry, so
an entry of another type is a 16-bit-length opaque value. -/
def serverNameG : Grammar ServerName where
  enc n := u8 n.nameType ++ vec ⟨0, 2 ^ 16 - 1⟩ n.name
  syn n := (Bound.mk 0 (2 ^ 16 - 1)).Holds n.name ∧
    (n.nameType = hostNameType → 1 ≤ n.name.length)

/- RFC text (verbatim):
RFC 6066 3:
  In order to provide any of the server names, clients MAY include an
  extension of type "server_name" in the (extended) client hello.  The
  "extension_data" field of this extension SHALL contain
  "ServerNameList" where:

RFC 6066 3:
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
-/
/-- RFC 6066 §3 `ServerName server_name_list<1..2^16-1>`. -/
def serverNameListG : Grammar (List ServerName) :=
  listVec ⟨1, 2 ^ 16 - 1⟩ serverNameG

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
/-- RFC 6066 §3: the server's "server_name" extension, whose extension_data
field the RFC requires to be empty (the text above). -/
def serverNameEE : Grammar Unit := emptyG

/- RFC text (verbatim):
RFC 7301 3.1:
  The "extension_data" field of the
  ("application_layer_protocol_negotiation(16)") extension SHALL
  contain a "ProtocolNameList" value.

RFC 7301 3.1:
  opaque ProtocolName<1..2^8-1>;

  struct {
      ProtocolName protocol_name_list<2..2^16-1>
  } ProtocolNameList;

RFC 7301 3.1:
  "ProtocolNameList" contains the list of protocols advertised by the
  client, in descending order of preference.  Protocols are named by
  IANA-registered, opaque, non-empty byte strings, as described further
  in Section 6 ("IANA Considerations") of this document.  Empty strings
  MUST NOT be included and byte strings MUST NOT be truncated.
-/
/-- RFC 7301 §3.1 `opaque ProtocolName<1..2^8-1>;
ProtocolName protocol_name_list<2..2^16-1>`. -/
def protocolNameListG : Grammar (List Bytes) :=
  listVec ⟨2, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 8 - 1⟩)

/- RFC text (verbatim):
RFC 6066 8:
  struct {
      CertificateStatusType status_type;
      select (status_type) {
          case ocsp: OCSPStatusRequest;
      } request;
  } CertificateStatusRequest;

  enum { ocsp(1), (255) } CertificateStatusType;

  struct {
      ResponderID responder_id_list<0..2^16-1>;
      Extensions  request_extensions;
  } OCSPStatusRequest;

  opaque ResponderID<1..2^16-1>;
  opaque Extensions<0..2^16-1>;
-/
/-- RFC 6066 §8 `CertificateStatusType`: `ocsp(1)`. -/
def statusTypeOcsp : UInt8 := 1

/- RFC text (verbatim):
RFC 6066 8:
  Both "ResponderID" and "Extensions" are DER-encoded ASN.1 types as
  defined in [RFC2560].  "Extensions" is imported from [RFC5280].  A
  zero-length "request_extensions" value means that there are no
  extensions (as opposed to a zero-length ASN.1 SEQUENCE, which is not
  valid for the "Extensions" type).

RFC 2560 4.2.1:
  ResponderID ::= CHOICE {
     byName               [1] Name,
     byKey                [2] KeyHash }

  KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key

RFC 2560 Appendix B:
  OCSP DEFINITIONS EXPLICIT TAGS::=

RFC 6960 4.2.1:
   ResponderID ::= CHOICE {
      byName               [1] Name,
      byKey                [2] KeyHash }

   KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
   (excluding the tag and length fields)

RFC 6960 B.1:
KeyHash ::= OCTET STRING -- SHA-1 hash of responder's public key
                         -- (i.e., the SHA-1 hash of the value of the
                         -- BIT STRING subjectPublicKey [excluding
                         -- the tag, length, and number of unused
                         -- bits] in the responder's certificate)
-/
/-- RFC 6066 section 8, importing RFC 2560's EXPLICIT ResponderID:
byName wraps a DER Name; byKey wraps a DER OCTET STRING KeyHash, which RFC
6960 (obsoleting RFC 2560) defines as the SHA-1 hash of the responder's
subjectPublicKey value, so 20 octets (`X509Spec.Ocsp.KeyHashSyntax`; the
value is `X509Spec.Ocsp.keyHashOf`). This is the wire syntax; which
responder a KeyHash names is part of OCSP processing. -/
def OcspResponderId (bytes : Bytes) : Prop :=
  (∃ «name» : X509Spec.DName, name.Syntax ∧ name.der.IsDer Charsets.Iso2022.held ∧
    (Asn1Spec.Node.cons (Asn1Spec.Tag.ctx 1) [name.der]).encode = bytes) ∨
  (∃ hash : Bytes, X509Spec.Ocsp.KeyHashSyntax hash ∧
    (Asn1Spec.Node.cons (Asn1Spec.Tag.ctx 2) [X509Spec.octetsDer hash]).encode = bytes)

/- RFC text (verbatim):
RFC 6066 8:
  In the OCSPStatusRequest, the "ResponderIDs" provides a list of OCSP
  responders that the client trusts.  A zero-length "responder_id_list"
  sequence has the special meaning that the responders are implicitly
  known to the server, e.g., by prior arrangement.  "Extensions" is a
  DER encoding of OCSP request extensions.

RFC 6066 8:
  Both "ResponderID" and "Extensions" are DER-encoded ASN.1 types as
  defined in [RFC2560].  "Extensions" is imported from [RFC5280].  A
  zero-length "request_extensions" value means that there are no
  extensions (as opposed to a zero-length ASN.1 SEQUENCE, which is not
  valid for the "Extensions" type).

RFC 6066 8:
  In the case of the "id-pkix-ocsp-nonce" OCSP extension, [RFC2560] is
  unclear about its encoding; for clarification, the nonce MUST be a
  DER-encoded OCTET STRING, which is encapsulated as another OCTET
  STRING (note that implementations based on an existing OCSP client
  will need to be checked for conformance to this requirement).

RFC 5280 4.1:
  Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension
-/
/-- RFC 6066 section 8: an empty field means no request extensions;
otherwise it is a nonempty DER Extensions sequence. The OCSP nonce MUST
be an inner DER OCTET STRING inside extnValue's OCTET STRING. -/
def OcspRequestExtensions (bytes : Bytes) : Prop :=
  bytes = [] ∨ ∃ extensions : List X509Spec.Extension,
    extensions ≠ [] ∧
    (X509Spec.seqDer (extensions.map X509Spec.Extension.der)).IsDer Charsets.Iso2022.held ∧
    (X509Spec.seqDer (extensions.map X509Spec.Extension.der)).encode = bytes ∧
    ∀ extension ∈ extensions,
      extension.extnID.valid ∧
      (extension.extnID = ⟨[1, 3, 6, 1, 5, 5, 7, 48, 1, 2]⟩ →
        ∃ nonce : Bytes, (X509Spec.octetsDer nonce).encode = extension.extnValue)

/- RFC text (verbatim):
RFC 6066 8:
  In order to indicate their desire to receive certificate status
  information, clients MAY include an extension of type
  "status_request" in the (extended) client hello.  The
  "extension_data" field of this extension SHALL contain
  "CertificateStatusRequest" where:

RFC 6066 8:
  struct {
      CertificateStatusType status_type;
      select (status_type) {
          case ocsp: OCSPStatusRequest;
      } request;
  } CertificateStatusRequest;

  enum { ocsp(1), (255) } CertificateStatusType;

  struct {
      ResponderID responder_id_list<0..2^16-1>;
      Extensions  request_extensions;
  } OCSPStatusRequest;

  opaque ResponderID<1..2^16-1>;
  opaque Extensions<0..2^16-1>;
-/
/-- RFC 6066 §8 `CertificateStatusRequest`. For `ocsp` the request is an
`OCSPStatusRequest`: `ResponderID responder_id_list<0..2^16-1>` with
`opaque ResponderID<1..2^16-1>`, then `opaque Extensions<0..2^16-1>`. For
other status types the select has no arm, so the request is uninterpreted
(§3.5: "parse and ignore unknown values"). -/
inductive StatusRequest where
  /- RFC text (verbatim):
  RFC 6066 8:
    struct {
        CertificateStatusType status_type;
        select (status_type) {
            case ocsp: OCSPStatusRequest;
        } request;
    } CertificateStatusRequest;

    enum { ocsp(1), (255) } CertificateStatusType;

    struct {
        ResponderID responder_id_list<0..2^16-1>;
        Extensions  request_extensions;
    } OCSPStatusRequest;

    opaque ResponderID<1..2^16-1>;
    opaque Extensions<0..2^16-1>;
  -/
  | ocsp (responderIds : List Bytes) (requestExtensions : Bytes)
  /- RFC text (verbatim):
  RFC 6066 8:
    struct {
        CertificateStatusType status_type;
        select (status_type) {
            case ocsp: OCSPStatusRequest;
        } request;
    } CertificateStatusRequest;

    enum { ocsp(1), (255) } CertificateStatusType;

    struct {
        ResponderID responder_id_list<0..2^16-1>;
        Extensions  request_extensions;
    } OCSPStatusRequest;

    opaque ResponderID<1..2^16-1>;
    opaque Extensions<0..2^16-1>;

  RFC 8446 3.5:
    Future extensions or additions to the protocol may define new values.
    Implementations need to be able to parse and ignore unknown values
    unless the definition of the field states otherwise.
  -/
  | other (statusType : UInt8) (request : Bytes)

/- RFC text (verbatim):
RFC 6066 8:
  struct {
      CertificateStatusType status_type;
      select (status_type) {
          case ocsp: OCSPStatusRequest;
      } request;
  } CertificateStatusRequest;

  enum { ocsp(1), (255) } CertificateStatusType;

  struct {
      ResponderID responder_id_list<0..2^16-1>;
      Extensions  request_extensions;
  } OCSPStatusRequest;

  opaque ResponderID<1..2^16-1>;
  opaque Extensions<0..2^16-1>;

RFC 6066 8:
  Both "ResponderID" and "Extensions" are DER-encoded ASN.1 types as
  defined in [RFC2560].  "Extensions" is imported from [RFC5280].  A
  zero-length "request_extensions" value means that there are no
  extensions (as opposed to a zero-length ASN.1 SEQUENCE, which is not
  valid for the "Extensions" type).
-/
def statusRequestCH : Grammar StatusRequest where
  enc
    | .ocsp ids exts =>
      u8 statusTypeOcsp ++
        (listVec ⟨0, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)).enc ids ++
        vec ⟨0, 2 ^ 16 - 1⟩ exts
    | .other t r => u8 t ++ r
  syn
    | .ocsp ids exts =>
      (listVec ⟨0, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)).syn ids ∧
        (Bound.mk 0 (2 ^ 16 - 1)).Holds exts ∧
        (∀ id ∈ ids, OcspResponderId id) ∧ OcspRequestExtensions exts
    | .other t _ => t ≠ statusTypeOcsp

/- RFC text (verbatim):
RFC 8446 4.4.2.1:
  A server MAY request that a client present an OCSP response with its
  certificate by sending an empty "status_request" extension in its
  CertificateRequest message.  If the client opts to send an OCSP
  response, the body of its "status_request" extension MUST be a
  CertificateStatus structure as defined in [RFC6066].
-/
/-- RFC 8446 §4.4.2.1: in a CertificateRequest the server asks for OCSP by
sending an empty status_request extension (the text above). -/
def statusRequestCR : Grammar Unit := emptyG

/- RFC text (verbatim):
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

RFC 6066 8:
  struct {
      CertificateStatusType status_type;
      select (status_type) {
          case ocsp: OCSPResponse;
      } response;
  } CertificateStatus;

  opaque OCSPResponse<1..2^24-1>;

RFC 6066 8:
  An "ocsp_response" contains a complete, DER-encoded OCSP response
  (using the ASN.1 type OCSPResponse defined in [RFC2560]).  Only one
  OCSP response may be sent.

RFC 6960 4.2.1:
   OCSPResponse ::= SEQUENCE {
      responseStatus         OCSPResponseStatus,
      responseBytes          [0] EXPLICIT ResponseBytes OPTIONAL }
-/
/-- RFC 8446 §4.4.2.1 and RFC 6066 §8: in a CertificateEntry the body is a
`CertificateStatus`: `CertificateStatusType status_type` (ocsp) then
`opaque OCSPResponse<1..2^24-1>`, whose contents are one complete DER
OCSPResponse (RFC 6960 §4.2.1, `X509Spec.Ocsp.OcspResponseDer`). -/
def certificateStatusG : Grammar Bytes where
  enc r := u8 statusTypeOcsp ++ vec ⟨1, 2 ^ 24 - 1⟩ r
  syn r := (Bound.mk 1 (2 ^ 24 - 1)).Holds r ∧ X509Spec.Ocsp.OcspResponseDer r

/- RFC text (verbatim):
RFC 6962 3.3:
  opaque SerializedSCT<1..2^16-1>;

  struct {
      SerializedSCT sct_list <1..2^16-1>;
  } SignedCertificateTimestampList;

RFC 6962 3.3.1:
  Servers MUST only send SCTs to clients who have indicated support for
  the extension in the ClientHello, in which case the SCTs are sent by
  setting the "extension_data" to a "SignedCertificateTimestampList".

RFC 8446 4.4.2.1:
  Similarly, [RFC6962] provides a mechanism for a server to send a
  Signed Certificate Timestamp (SCT) as an extension in the ServerHello
  in TLS 1.2 and below.  In TLS 1.3, the server's SCT information is
  carried in an extension in the CertificateEntry.
-/
/-- RFC 6962 §3.3: `opaque SerializedSCT<1..2^16-1>;
SerializedSCT sct_list <1..2^16-1>`, the body in a CertificateEntry
(RFC 8446 §4.4.2.1: "the server's SCT information is carried in an
extension in the CertificateEntry"). -/
def sctListG : Grammar (List Bytes) :=
  listVec ⟨1, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)

/- RFC text (verbatim):
RFC 7685 3:
  The "extension_data" for the extension consists of an arbitrary
  number of zero bytes.  For example, the smallest "padding" extension
  is four bytes long and is encoded as 0x00 0x15 0x00 0x00.  A ten-byte
  extension would include six bytes of "extension_data" and would be
  encoded as:

  00 15 00 06 00 00 00 00 00 00
  |---| |---| |---------------|
    |     |           |
    |     |           \- extension_data: 6 zero bytes
    |     |
    |     \------------- 16-bit, extension_data length
    |
    \------------------- extension_type for padding extension

RFC 7685 3:
  The client MUST fill the padding extension completely with zero
  bytes, although the padding extension_data field may be empty.
-/
/-- RFC 7685 §3: the extension_data of the padding extension consists of
an arbitrary number of zero bytes (the text above). -/
def PaddingBody (d : Bytes) : Prop := ∀ x ∈ d, x = 0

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

RFC 6962 3.3.1:
  Clients that support the extension SHOULD send a ClientHello
  extension with the appropriate type and empty "extension_data".
-/
/-- The body grammar of every in-scope extension in every message where the
§4.2 table allows it. `ExtBodyValid k t d` says `d` is a valid
`extension_data` for type `t` in message kind `k`. RFC 6962 §3.3.1 says the
ClientHello and (by RFC 8446 §4.2 for TLS 1.3) CertificateRequest
"signed_certificate_timestamp" body SHOULD be empty; that is a SHOULD, so
any body is accepted there and its contents carry no meaning. -/
def ExtBodyValid (k : MsgKind) (t : UInt16) (d : Bytes) : Prop :=
  ((t = ExtType.clientCertificateType ∨ t = ExtType.serverCertificateType) ∧
    ((k = .ch ∧ certificateTypesG.Valid d) ∨ (k = .ee ∧ certificateTypeG.Valid d))) ∨
  (t = ExtType.serverName ∧ k = .ch ∧ serverNameListG.Valid d) ∨
  (t = ExtType.serverName ∧ k = .ee ∧ serverNameEE.Valid d) ∨
  (t = ExtType.statusRequest ∧ k = .ch ∧ statusRequestCH.Valid d) ∨
  (t = ExtType.statusRequest ∧ k = .cr ∧ statusRequestCR.Valid d) ∨
  (t = ExtType.statusRequest ∧ k = .ct ∧ certificateStatusG.Valid d) ∨
  (t = ExtType.supportedGroups ∧ (k = .ch ∨ k = .ee) ∧ namedGroupListG.Valid d) ∨
  (t = ExtType.signatureAlgorithms ∧ (k = .ch ∨ k = .cr) ∧
    signatureSchemeListG.Valid d) ∨
  (t = ExtType.signatureAlgorithmsCert ∧ (k = .ch ∨ k = .cr) ∧
    signatureSchemeListG.Valid d) ∨
  (t = ExtType.alpn ∧ (k = .ch ∨ k = .ee) ∧ protocolNameListG.Valid d) ∨
  (t = ExtType.signedCertificateTimestamp ∧ (k = .ch ∨ k = .cr)) ∨
  (t = ExtType.signedCertificateTimestamp ∧ k = .ct ∧ sctListG.Valid d) ∨
  (t = ExtType.padding ∧ k = .ch) ∨
  (t = ExtType.keyShare ∧ k = .ch ∧ keyShareCH.Valid d) ∨
  (t = ExtType.keyShare ∧ k = .hrr ∧ keyShareHRR.Valid d) ∨
  (t = ExtType.keyShare ∧ k = .sh ∧ keyShareSH.Valid d) ∨
  (t = ExtType.preSharedKey ∧ k = .ch ∧ offeredPsksG.Valid d) ∨
  (t = ExtType.preSharedKey ∧ k = .sh ∧ preSharedKeySH.Valid d) ∨
  (t = ExtType.pskKeyExchangeModes ∧ k = .ch ∧ pskModesG.Valid d) ∨
  (t = ExtType.earlyData ∧ (k = .ch ∨ k = .ee) ∧ earlyDataEmpty.Valid d) ∨
  (t = ExtType.earlyData ∧ k = .nst ∧ earlyDataNST.Valid d) ∨
  (t = ExtType.cookie ∧ (k = .ch ∨ k = .hrr) ∧ cookieG.Valid d) ∨
  (t = ExtType.supportedVersions ∧ k = .ch ∧ supportedVersionsCH.Valid d) ∨
  (t = ExtType.supportedVersions ∧ (k = .sh ∨ k = .hrr) ∧
    supportedVersionsSH.Valid d) ∨
  (t = ExtType.certificateAuthorities ∧ (k = .ch ∨ k = .cr) ∧
    certificateAuthoritiesG.Valid d) ∨
  (t = ExtType.oidFilters ∧ k = .cr ∧ oidFiltersG.Valid d) ∨
  (t = ExtType.postHandshakeAuth ∧ k = .ch ∧ postHandshakeAuthG.Valid d)

/- RFC text (verbatim):
RFC 8446 4.2:
  Implementations MUST NOT send extension responses if the remote
  endpoint did not send the corresponding extension requests, with the
  exception of the "cookie" extension in the HelloRetryRequest.  Upon
  receiving such an extension, an endpoint MUST abort the handshake
  with an "unsupported_extension" alert.

RFC 8446 4.2:
  The table below indicates the messages where a given extension may
  appear, using the following notation: CH (ClientHello),
  SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
  CR (CertificateRequest), NST (NewSessionTicket), and
  HRR (HelloRetryRequest).  If an implementation receives an extension
  which it recognizes and which is not specified for the message in
  which it appears, it MUST abort the handshake with an
  "illegal_parameter" alert.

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
/-- §4.2 and RFC 9001 §8.2: an extension a sender over `mode` may put in a
message of kind `k`: quic_transport_parameters over QUIC, or one this spec
states that the §4.2 table allows there, with a valid body. -/
def ExtSendOk (mode : Transport) (k : MsgKind) (e : Extension) : Prop :=
  QuicExt mode k e.etype ∨ (InScope e.etype ∧ AllowedIn k e.etype ∧ ExtBodyValid k e.etype e.data)

end Tls
end
