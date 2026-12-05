import Tls.Spec.CipherSuites
import Tls.Spec.ExtensionContainer
import Tls.Spec.ModesGreaseSentinels
import Tls.Spec.VersionAndTypes

section
namespace Tls

/-! ## §4.1 – §4.6 Handshake message structures -/

/- RFC text (verbatim):
RFC 8446 4.1.2:
  uint16 ProtocolVersion;
  opaque Random[32];

  uint8 CipherSuite[2];    /* Cryptographic suite selector */

  struct {
      ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
      Random random;
      opaque legacy_session_id<0..32>;
      CipherSuite cipher_suites<2..2^16-2>;
      opaque legacy_compression_methods<1..2^8-1>;
      Extension extensions<8..2^16-1>;
  } ClientHello;

RFC 8446 4.1.2:
  extensions:  Clients request extended functionality from servers by
     sending data in the extensions field.  The actual "Extension"
     format is defined in Section 4.2.  In TLS 1.3, the use of certain
     extensions is mandatory, as functionality has moved into
     extensions to preserve ClientHello compatibility with previous
     versions of TLS.  Servers MUST ignore unrecognized extensions.
-/
/-- §4.1.2 `ClientHello`. `extensions = none` is a ClientHello with no bytes
after `legacy_compression_methods` (§4.1.2: "The presence of extensions can
be detected by determining whether there are bytes following the
compression_methods field"); such a hello is a TLS 1.2-or-older hello. -/
structure ClientHello where
  legacyVersion : UInt16
  random : Bytes
  legacySessionId : Bytes
  cipherSuites : List UInt16
  legacyCompressionMethods : Bytes
  extensions : Option (List Extension)

/- No RFC rule: accessor: the extension list, empty when the block is absent -/
/-- The extensions of a ClientHello, empty when the block is absent. -/
def ClientHello.exts (ch : ClientHello) : List Extension :=
  ch.extensions.getD []

/- RFC text (verbatim):
RFC 8446 4.1.2:
  uint16 ProtocolVersion;
  opaque Random[32];

  uint8 CipherSuite[2];    /* Cryptographic suite selector */

  struct {
      ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
      Random random;
      opaque legacy_session_id<0..32>;
      CipherSuite cipher_suites<2..2^16-2>;
      opaque legacy_compression_methods<1..2^8-1>;
      Extension extensions<8..2^16-1>;
  } ClientHello;

RFC 8446 4.1.2:
  extensions:  Clients request extended functionality from servers by
     sending data in the extensions field.  The actual "Extension"
     format is defined in Section 4.2.  In TLS 1.3, the use of certain
     extensions is mandatory, as functionality has moved into
     extensions to preserve ClientHello compatibility with previous
     versions of TLS.  Servers MUST ignore unrecognized extensions.

RFC 8446 4.1.2:
  All versions of TLS allow an extensions field to optionally follow
  the compression_methods field.  TLS 1.3 ClientHello messages always
  contain extensions (minimally "supported_versions", otherwise, they
  will be interpreted as TLS 1.2 ClientHello messages).  However,
  TLS 1.3 servers might receive ClientHello messages without an
  extensions field from prior versions of TLS.  The presence of
  extensions can be detected by determining whether there are bytes
  following the compression_methods field at the end of the
  ClientHello.  Note that this method of detecting optional data
  differs from the normal TLS method of having a variable-length field,
  but it is used for compatibility with TLS before extensions were
  defined.  TLS 1.3 servers will need to perform this check first and
  only attempt to negotiate TLS 1.3 if the "supported_versions"
  extension is present.  If negotiating a version of TLS prior to 1.3,
  a server MUST check that the message either contains no data after
  legacy_compression_methods or that it contains a valid extensions
  block with no data following.  If not, then it MUST abort the
  handshake with a "decode_error" alert.
-/
/-- §4.1.2. The extension block is parsed with the range every TLS version
shares (`<0..2^16-1>`), because a TLS 1.3 server must first decide whether
the hello is a TLS 1.3 hello (§4.1.2: "TLS 1.3 servers will need to
perform this check first"); the TLS 1.3 floor of 8 is a rule on TLS 1.3
hellos (`ClientHelloFault.extensionsTooShort`). -/
def clientHelloG : Grammar ClientHello where
  enc ch :=
    u16 ch.legacyVersion ++ ch.random ++ vec ⟨0, 32⟩ ch.legacySessionId ++
      vec ⟨2, 2 ^ 16 - 2⟩ (ch.cipherSuites.flatMap u16) ++
      vec ⟨1, 2 ^ 8 - 1⟩ ch.legacyCompressionMethods ++
      (match ch.extensions with
       | none => []
       | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).enc es)
  syn ch :=
    ch.random.length = 32 ∧
    (Bound.mk 0 32).Holds ch.legacySessionId ∧
    (Bound.mk 2 (2 ^ 16 - 2)).Holds (ch.cipherSuites.flatMap u16) ∧
    (Bound.mk 1 (2 ^ 8 - 1)).Holds ch.legacyCompressionMethods ∧
    (match ch.extensions with
     | none => True
     | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).syn es)

/- RFC text (verbatim):
RFC 8446 4.1.3:
  struct {
      ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
      Random random;
      opaque legacy_session_id_echo<0..32>;
      CipherSuite cipher_suite;
      uint8 legacy_compression_method = 0;
      Extension extensions<6..2^16-1>;
  } ServerHello;

RFC 8446 4.1.4:
  The server will send this message in response to a ClientHello
  message if it is able to find an acceptable set of parameters but the
  ClientHello does not contain sufficient information to proceed with
  the handshake.  As discussed in Section 4.1.3, the HelloRetryRequest
  has the same format as a ServerHello message, and the legacy_version,
  legacy_session_id_echo, cipher_suite, and legacy_compression_method
  fields have the same meaning.  However, for convenience we discuss
  "HelloRetryRequest" throughout this document as if it were a distinct
  message.
-/
/-- §4.1.3 `ServerHello`, also the HelloRetryRequest (same structure,
§4.1.3, §4.1.4). `extensions = none` is a pre-TLS 1.3 ServerHello with no
extension block. -/
structure ServerHello where
  legacyVersion : UInt16
  random : Bytes
  legacySessionIdEcho : Bytes
  cipherSuite : UInt16
  legacyCompressionMethod : UInt8
  extensions : Option (List Extension)

/- No RFC rule: accessor: the extension list, empty when the block is absent -/
def ServerHello.exts (sh : ServerHello) : List Extension :=
  sh.extensions.getD []

/- RFC text (verbatim):
RFC 8446 4.1.3:
  struct {
      ProtocolVersion legacy_version = 0x0303;    /* TLS v1.2 */
      Random random;
      opaque legacy_session_id_echo<0..32>;
      CipherSuite cipher_suite;
      uint8 legacy_compression_method = 0;
      Extension extensions<6..2^16-1>;
  } ServerHello;

RFC 8446 4.1.3:
  extensions:  A list of extensions.  The ServerHello MUST only include
     extensions which are required to establish the cryptographic
     context and negotiate the protocol version.  All TLS 1.3
     ServerHello messages MUST contain the "supported_versions"
     extension.  Current ServerHello messages additionally contain
     either the "pre_shared_key" extension or the "key_share"
     extension, or both (when using a PSK with (EC)DHE key
     establishment).  Other extensions (see Section 4.2) are sent
     separately in the EncryptedExtensions message.
-/
/-- §4.1.3. As for the ClientHello, the block is parsed with the range all
versions share; the TLS 1.3 floor (`<6..2^16-1>`) is a rule on TLS 1.3
ServerHellos. -/
def serverHelloG : Grammar ServerHello where
  enc sh :=
    u16 sh.legacyVersion ++ sh.random ++ vec ⟨0, 32⟩ sh.legacySessionIdEcho ++
      u16 sh.cipherSuite ++ u8 sh.legacyCompressionMethod ++
      (match sh.extensions with
       | none => []
       | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).enc es)
  syn sh :=
    sh.random.length = 32 ∧
    (Bound.mk 0 32).Holds sh.legacySessionIdEcho ∧
    (match sh.extensions with
     | none => True
     | some es => (extsG ⟨0, 2 ^ 16 - 1⟩).syn es)

/- RFC text (verbatim):
RFC 8446 4.1.3:
  For reasons of backward compatibility with middleboxes (see
  Appendix D.4), the HelloRetryRequest message uses the same structure
  as the ServerHello, but with Random set to the special value of the
  SHA-256 of "HelloRetryRequest":

    CF 21 AD 74 E5 9A 61 11 BE 1D 8C 02 1E 65 B8 91
    C2 A2 11 16 7A BB 8C 5E 07 9E 09 E2 C8 A8 33 9C

  Upon receiving a message with type server_hello, implementations MUST
  first examine the Random value and, if it matches this value, process
  it as described in Section 4.1.4).
-/
/-- §4.1.3: "Upon receiving a message with type server_hello,
implementations MUST first examine the Random value and, if it matches this
value, process it as described in Section 4.1.4". -/
def ServerHello.IsRetry (sh : ServerHello) : Prop :=
  sh.random = helloRetryRequestRandom

/- RFC text (verbatim):
RFC 8446 4.3.1:
  struct {
      Extension extensions<0..2^16-1>;
  } EncryptedExtensions;
-/
/-- §4.3.1 `EncryptedExtensions`: `Extension extensions<0..2^16-1>`. -/
def encryptedExtensionsG : Grammar (List Extension) := extsG ⟨0, 2 ^ 16 - 1⟩

/- RFC text (verbatim):
RFC 8446 4.3.2:
  struct {
      opaque certificate_request_context<0..2^8-1>;
      Extension extensions<2..2^16-1>;
  } CertificateRequest;
-/
/-- §4.3.2 `CertificateRequest`. -/
structure CertificateRequest where
  context : Bytes
  extensions : List Extension

/- RFC text (verbatim):
RFC 8446 4.3.2:
  struct {
      opaque certificate_request_context<0..2^8-1>;
      Extension extensions<2..2^16-1>;
  } CertificateRequest;
-/
/-- §4.3.2 `opaque certificate_request_context<0..2^8-1>;
Extension extensions<2..2^16-1>`. -/
def certificateRequestG : Grammar CertificateRequest where
  enc cr := vec ⟨0, 2 ^ 8 - 1⟩ cr.context ++ (extsG ⟨2, 2 ^ 16 - 1⟩).enc cr.extensions
  syn cr := (Bound.mk 0 (2 ^ 8 - 1)).Holds cr.context ∧
    (extsG ⟨2, 2 ^ 16 - 1⟩).syn cr.extensions

/- RFC text (verbatim):
RFC 8446 4.4.2:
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
-/
/-- §4.4.2 `CertificateEntry` with `certificate_type` X509 (the type when
no certificate type extension was negotiated). -/
structure CertificateEntry where
  certData : Bytes
  extensions : List Extension

/- RFC text (verbatim):
RFC 8446 4.4.2:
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
-/
/-- §4.4.2 `opaque cert_data<1..2^24-1>; Extension extensions<0..2^16-1>`. -/
def certificateEntryG : Grammar CertificateEntry where
  enc e := vec ⟨1, 2 ^ 24 - 1⟩ e.certData ++ (extsG ⟨0, 2 ^ 16 - 1⟩).enc e.extensions
  syn e := (Bound.mk 1 (2 ^ 24 - 1)).Holds e.certData ∧
    (extsG ⟨0, 2 ^ 16 - 1⟩).syn e.extensions

/- RFC text (verbatim):
RFC 8446 4.4.2:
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

RFC 8446 4.4.2:
  certificate_request_context:  If this message is in response to a
     CertificateRequest, the value of certificate_request_context in
     that message.  Otherwise (in the case of server authentication),
     this field SHALL be zero length.

RFC 8446 4.4.2:
  certificate_list:  A sequence (chain) of CertificateEntry structures,
     each containing a single certificate and set of extensions.
-/
/-- §4.4.2 `Certificate`. -/
structure Certificate where
  context : Bytes
  certificateList : List CertificateEntry

/- RFC text (verbatim):
RFC 8446 4.4.2:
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
-/
/-- §4.4.2 `opaque certificate_request_context<0..2^8-1>;
CertificateEntry certificate_list<0..2^24-1>`. -/
def certificateG : Grammar Certificate where
  enc c := vec ⟨0, 2 ^ 8 - 1⟩ c.context ++
    (listVec ⟨0, 2 ^ 24 - 1⟩ certificateEntryG).enc c.certificateList
  syn c := (Bound.mk 0 (2 ^ 8 - 1)).Holds c.context ∧
    (listVec ⟨0, 2 ^ 24 - 1⟩ certificateEntryG).syn c.certificateList

/- RFC text (verbatim):
RFC 8446 4.4.3:
  struct {
      SignatureScheme algorithm;
      opaque signature<0..2^16-1>;
  } CertificateVerify;

RFC 8446 4.4.3:
  The algorithm field specifies the signature algorithm used (see
  Section 4.2.3 for the definition of this type).  The signature is a
  digital signature using that algorithm.  The content that is covered
  under the signature is the hash output as described in Section 4.4.1,
  namely:

     Transcript-Hash(Handshake Context, Certificate)
-/
/-- §4.4.3 `CertificateVerify`. -/
structure CertificateVerify where
  algorithm : UInt16
  signature : Bytes

/- RFC text (verbatim):
RFC 8446 4.4.3:
  struct {
      SignatureScheme algorithm;
      opaque signature<0..2^16-1>;
  } CertificateVerify;
-/
/-- §4.4.3 `SignatureScheme algorithm; opaque signature<0..2^16-1>`. -/
def certificateVerifyG : Grammar CertificateVerify where
  enc cv := u16 cv.algorithm ++ vec ⟨0, 2 ^ 16 - 1⟩ cv.signature
  syn cv := (Bound.mk 0 (2 ^ 16 - 1)).Holds cv.signature

/- RFC text (verbatim):
RFC 8446 4.4.4:
  struct {
      opaque verify_data[Hash.length];
  } Finished;

RFC 8446 4.4.4:
  In previous versions of TLS, the verify_data was always 12 octets
  long.  In TLS 1.3, it is the size of the HMAC output for the Hash
  used for the handshake.
-/
/-- §4.4.4 `opaque verify_data[Hash.length]`: a fixed-length vector whose
length is the negotiated hash's output length. -/
def finishedG (h : HashAlg) : Grammar Bytes where
  enc v := v
  syn v := v.length = h.length

/- RFC text (verbatim):
RFC 8446 4.5:
  struct {} EndOfEarlyData;
-/
/-- §4.5 `struct {} EndOfEarlyData`. -/
def endOfEarlyDataG : Grammar Unit := emptyG

/- RFC text (verbatim):
RFC 8446 4.6.1:
  struct {
      uint32 ticket_lifetime;
      uint32 ticket_age_add;
      opaque ticket_nonce<0..255>;
      opaque ticket<1..2^16-1>;
      Extension extensions<0..2^16-2>;
  } NewSessionTicket;
-/
/-- §4.6.1 `NewSessionTicket`. -/
structure NewSessionTicket where
  ticketLifetime : UInt32
  ticketAgeAdd : UInt32
  ticketNonce : Bytes
  ticket : Bytes
  extensions : List Extension

/- RFC text (verbatim):
RFC 8446 4.6.1:
  struct {
      uint32 ticket_lifetime;
      uint32 ticket_age_add;
      opaque ticket_nonce<0..255>;
      opaque ticket<1..2^16-1>;
      Extension extensions<0..2^16-2>;
  } NewSessionTicket;
-/
/-- §4.6.1 `uint32 ticket_lifetime; uint32 ticket_age_add;
opaque ticket_nonce<0..255>; opaque ticket<1..2^16-1>;
Extension extensions<0..2^16-2>`. -/
def newSessionTicketG : Grammar NewSessionTicket where
  enc t := u32 t.ticketLifetime ++ u32 t.ticketAgeAdd ++ vec ⟨0, 255⟩ t.ticketNonce ++
    vec ⟨1, 2 ^ 16 - 1⟩ t.ticket ++ (extsG ⟨0, 2 ^ 16 - 2⟩).enc t.extensions
  syn t := (Bound.mk 0 255).Holds t.ticketNonce ∧
    (Bound.mk 1 (2 ^ 16 - 1)).Holds t.ticket ∧
    (extsG ⟨0, 2 ^ 16 - 2⟩).syn t.extensions

/- RFC text (verbatim):
RFC 8446 4.6.3:
  struct {
      KeyUpdateRequest request_update;
  } KeyUpdate;
-/
/-- §4.6.3 `KeyUpdateRequest request_update`. -/
def keyUpdateG : Grammar UInt8 where
  enc r := u8 r
  syn _ := True

/- RFC text (verbatim):
RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;
-/
/-- §4: the body selected by `Handshake.msg_type`. -/
inductive Body where
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | clientHello (m : ClientHello)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | serverHello (m : ServerHello)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | endOfEarlyData
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | encryptedExtensions (exts : List Extension)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | certificateRequest (m : CertificateRequest)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | certificate (m : Certificate)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | certificateVerify (m : CertificateVerify)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | finished (verifyData : Bytes)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | newSessionTicket (m : NewSessionTicket)
  /- RFC text (verbatim):
  RFC 8446 4:
    struct {
        HandshakeType msg_type;    /* handshake type */
        uint24 length;             /* remaining bytes in message */
        select (Handshake.msg_type) {
            case client_hello:          ClientHello;
            case server_hello:          ServerHello;
            case end_of_early_data:     EndOfEarlyData;
            case encrypted_extensions:  EncryptedExtensions;
            case certificate_request:   CertificateRequest;
            case certificate:           Certificate;
            case certificate_verify:    CertificateVerify;
            case finished:              Finished;
            case new_session_ticket:    NewSessionTicket;
            case key_update:            KeyUpdate;
        };
    } Handshake;
  -/
  | keyUpdate (requestUpdate : UInt8)

/- RFC text (verbatim):
RFC 8446 4:
  enum {
      client_hello(1),
      server_hello(2),
      new_session_ticket(4),
      end_of_early_data(5),
      encrypted_extensions(8),
      certificate(11),
      certificate_request(13),
      certificate_verify(15),
      finished(20),
      key_update(24),
      message_hash(254),
      (255)
  } HandshakeType;

RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;
-/
/-- §4: the `HandshakeType` of each body. -/
def Body.msgType : Body → UInt8
  | .clientHello _ => HsType.clientHello
  | .serverHello _ => HsType.serverHello
  | .endOfEarlyData => HsType.endOfEarlyData
  | .encryptedExtensions _ => HsType.encryptedExtensions
  | .certificateRequest _ => HsType.certificateRequest
  | .certificate _ => HsType.certificate
  | .certificateVerify _ => HsType.certificateVerify
  | .finished _ => HsType.finished
  | .newSessionTicket _ => HsType.newSessionTicket
  | .keyUpdate _ => HsType.keyUpdate

/- RFC text (verbatim):
RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;
-/
/-- The encoding of each body. -/
def Body.enc : Body → Bytes
  | .clientHello m => clientHelloG.enc m
  | .serverHello m => serverHelloG.enc m
  | .endOfEarlyData => endOfEarlyDataG.enc ()
  | .encryptedExtensions m => encryptedExtensionsG.enc m
  | .certificateRequest m => certificateRequestG.enc m
  | .certificate m => certificateG.enc m
  | .certificateVerify m => certificateVerifyG.enc m
  | .finished v => v
  | .newSessionTicket m => newSessionTicketG.enc m
  | .keyUpdate r => keyUpdateG.enc r

/- RFC text (verbatim):
RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;
-/
/-- The range conditions of each body. Finished depends on the negotiated
hash (`Hash.length`, §4.4.4). -/
def Body.syn (h : HashAlg) : Body → Prop
  | .clientHello m => clientHelloG.syn m
  | .serverHello m => serverHelloG.syn m
  | .endOfEarlyData => True
  | .encryptedExtensions m => encryptedExtensionsG.syn m
  | .certificateRequest m => certificateRequestG.syn m
  | .certificate m => certificateG.syn m
  | .certificateVerify m => certificateVerifyG.syn m
  | .finished v => (finishedG h).syn v
  | .newSessionTicket m => newSessionTicketG.syn m
  | .keyUpdate r => keyUpdateG.syn r

/- RFC text (verbatim):
RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;

RFC 8446 4.4.1:
   As an exception to this general rule, when the server responds to a
   ClientHello with a HelloRetryRequest, the value of ClientHello1 is
   replaced with a special synthetic handshake message of handshake type
   "message_hash" containing Hash(ClientHello1).  I.e.,

  Transcript-Hash(ClientHello1, HelloRetryRequest, ... Mn) =
      Hash(message_hash ||        /* Handshake type */
           00 00 Hash.length  ||  /* Handshake message length (bytes) */
           Hash(ClientHello1) ||  /* Hash of ClientHello1 */
           HelloRetryRequest  || ... || Mn)
-/
/-- The message types that §4 gives a body to (`message_hash` is only a
transcript construct, §4.4.1, never sent). -/
def KnownHsType (t : UInt8) : Prop :=
  t = HsType.clientHello ∨ t = HsType.serverHello ∨
  t = HsType.newSessionTicket ∨ t = HsType.endOfEarlyData ∨
  t = HsType.encryptedExtensions ∨ t = HsType.certificate ∨
  t = HsType.certificateRequest ∨ t = HsType.certificateVerify ∨
  t = HsType.finished ∨ t = HsType.keyUpdate

/- RFC text (verbatim):
RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;
-/
/-- §4 `Handshake`: `HandshakeType msg_type; uint24 length;` then the body.
`length` is "remaining bytes in message". -/
structure Handshake where
  msgType : UInt8
  body : Bytes

/- RFC text (verbatim):
RFC 8446 4:
  struct {
      HandshakeType msg_type;    /* handshake type */
      uint24 length;             /* remaining bytes in message */
      select (Handshake.msg_type) {
          case client_hello:          ClientHello;
          case server_hello:          ServerHello;
          case end_of_early_data:     EndOfEarlyData;
          case encrypted_extensions:  EncryptedExtensions;
          case certificate_request:   CertificateRequest;
          case certificate:           Certificate;
          case certificate_verify:    CertificateVerify;
          case finished:              Finished;
          case new_session_ticket:    NewSessionTicket;
          case key_update:            KeyUpdate;
      };
  } Handshake;
-/
def handshakeG : Grammar Handshake where
  enc m := u8 m.msgType ++ be 3 m.body.length ++ m.body
  syn m := m.body.length < 2 ^ 24

/- No RFC rule: helper: the body bytes of a message of a given type parse as a Body -/
/-- The body bytes of a handshake message of type `t` parse as `b`. -/
def BodyParses (h : HashAlg) (t : UInt8) (bytes : Bytes) (b : Body) : Prop :=
  b.msgType = t ∧ b.syn h ∧ b.enc = bytes

/- RFC text (verbatim):
RFC 8446 5.1:
  Handshake messages MAY be coalesced into a single TLSPlaintext record
  or fragmented across several records, provided that:

  -  Handshake messages MUST NOT be interleaved with other record
     types.  That is, if a handshake message is split over two or more
     records, there MUST NOT be any other records between them.

  -  Handshake messages MUST NOT span key changes.  Implementations
     MUST verify that all messages immediately preceding a key change
     align with a record boundary; if not, then they MUST terminate the
     connection with an "unexpected_message" alert.  Because the
     ClientHello, EndOfEarlyData, ServerHello, Finished, and KeyUpdate
     messages can immediately precede a key change, implementations
     MUST send these messages in alignment with a record boundary.
-/
/-- §5.1: the handshake byte stream is a concatenation of handshake
messages ("Handshake messages MAY be coalesced into a single TLSPlaintext
record or fragmented across several records"). The stream received so far
splits into complete messages followed by a strict prefix of one more
message (possibly empty). -/
def StreamSplits (stream : Bytes) (msgs : List Handshake) (pending : Bytes) : Prop :=
  (∀ m ∈ msgs, handshakeG.syn m) ∧
  stream = msgs.flatMap handshakeG.enc ++ pending ∧
  ¬ ∃ m rest, handshakeG.syn m ∧ pending = handshakeG.enc m ++ rest

end Tls
end
