import Tls.Spec.ExtensionContainer

section
namespace Tls

/-! ## §4.2.x Extension bodies -/

/- RFC text (verbatim):
RFC 8446 4.2.1:
  struct {
      select (Handshake.msg_type) {
          case client_hello:
               ProtocolVersion versions<2..254>;

          case server_hello: /* and HelloRetryRequest */
               ProtocolVersion selected_version;
      };
  } SupportedVersions;
-/
/-- §4.2.1 `SupportedVersions` in a ClientHello:
`ProtocolVersion versions<2..254>`. -/
def supportedVersionsCH : Grammar (List UInt16) := u16Vec ⟨2, 254⟩
/- RFC text (verbatim):
RFC 8446 4.2.1:
  struct {
      select (Handshake.msg_type) {
          case client_hello:
               ProtocolVersion versions<2..254>;

          case server_hello: /* and HelloRetryRequest */
               ProtocolVersion selected_version;
      };
  } SupportedVersions;
-/
/-- §4.2.1 `SupportedVersions` in a ServerHello or HelloRetryRequest:
`ProtocolVersion selected_version`. -/
def supportedVersionsSH : Grammar UInt16 := u16G

/- RFC text (verbatim):
RFC 8446 4.2.2:
  struct {
      opaque cookie<1..2^16-1>;
  } Cookie;
-/
/-- §4.2.2 `opaque cookie<1..2^16-1>`. -/
def cookieG : Grammar Bytes := opaqueVec ⟨1, 2 ^ 16 - 1⟩

/- RFC text (verbatim):
RFC 8446 4.2.3:
  struct {
      SignatureScheme supported_signature_algorithms<2..2^16-2>;
  } SignatureSchemeList;
-/
/-- §4.2.3 `SignatureScheme supported_signature_algorithms<2..2^16-2>`. -/
def signatureSchemeListG : Grammar (List UInt16) := u16Vec ⟨2, 2 ^ 16 - 2⟩

/- RFC text (verbatim):
RFC 8446 4.2.4:
  opaque DistinguishedName<1..2^16-1>;

  struct {
      DistinguishedName authorities<3..2^16-1>;
  } CertificateAuthoritiesExtension;

RFC 8446 4.2.4:
  authorities:  A list of the distinguished names [X501] of acceptable
     certificate authorities, represented in DER-encoded [X690] format.
     These distinguished names specify a desired distinguished name for
     a trust anchor or subordinate CA; thus, this message can be used
     to describe known trust anchors as well as a desired authorization
     space.
-/
/-- §4.2.4 `opaque DistinguishedName<1..2^16-1>;
DistinguishedName authorities<3..2^16-1>`. -/
def certificateAuthoritiesG : Grammar (List Bytes) :=
  listVec ⟨3, 2 ^ 16 - 1⟩ (opaqueVec ⟨1, 2 ^ 16 - 1⟩)

/- RFC text (verbatim):
RFC 8446 4.2.5:
  struct {
      opaque certificate_extension_oid<1..2^8-1>;
      opaque certificate_extension_values<0..2^16-1>;
  } OIDFilter;

  struct {
      OIDFilter filters<0..2^16-1>;
  } OIDFilterExtension;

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
/-- §4.2.5 `OIDFilter`. -/
structure OidFilter where
  oid : Bytes
  values : Bytes

/- RFC text (verbatim):
RFC 8446 4.2.5:
  struct {
      opaque certificate_extension_oid<1..2^8-1>;
      opaque certificate_extension_values<0..2^16-1>;
  } OIDFilter;

  struct {
      OIDFilter filters<0..2^16-1>;
  } OIDFilterExtension;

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
/-- §4.2.5 `opaque certificate_extension_oid<1..2^8-1>;
opaque certificate_extension_values<0..2^16-1>`. -/
def oidFilterG : Grammar OidFilter where
  enc f := vec ⟨1, 2 ^ 8 - 1⟩ f.oid ++ vec ⟨0, 2 ^ 16 - 1⟩ f.values
  syn f := (Bound.mk 1 (2 ^ 8 - 1)).Holds f.oid ∧
    (Bound.mk 0 (2 ^ 16 - 1)).Holds f.values

/- RFC text (verbatim):
RFC 8446 4.2.5:
  struct {
      opaque certificate_extension_oid<1..2^8-1>;
      opaque certificate_extension_values<0..2^16-1>;
  } OIDFilter;

  struct {
      OIDFilter filters<0..2^16-1>;
  } OIDFilterExtension;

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
/-- §4.2.5 `OIDFilter filters<0..2^16-1>`. -/
def oidFiltersG : Grammar (List OidFilter) := listVec ⟨0, 2 ^ 16 - 1⟩ oidFilterG

/- RFC text (verbatim):
RFC 8446 4.2.6:
  The "extension_data" field of the "post_handshake_auth" extension is
  zero length.

RFC 8446 4.2.6:
  struct {} PostHandshakeAuth;
-/
/-- §4.2.6 `struct {} PostHandshakeAuth`: "The extension_data field ... is
zero length." -/
def postHandshakeAuthG : Grammar Unit := emptyG

/- RFC text (verbatim):
RFC 8446 4.2.7:
  struct {
      NamedGroup named_group_list<2..2^16-1>;
  } NamedGroupList;
-/
/-- §4.2.7 `NamedGroup named_group_list<2..2^16-1>`. -/
def namedGroupListG : Grammar (List UInt16) := u16Vec ⟨2, 2 ^ 16 - 1⟩

/- RFC text (verbatim):
RFC 8446 4.2.8:
  struct {
      NamedGroup group;
      opaque key_exchange<1..2^16-1>;
  } KeyShareEntry;

RFC 8446 4.2.8:
  group:  The named group for the key being exchanged.

RFC 8446 4.2.8:
  key_exchange:  Key exchange information.  The contents of this field
     are determined by the specified group and its corresponding
     definition.  Finite Field Diffie-Hellman [DH76] parameters are
     described in Section 4.2.8.1; Elliptic Curve Diffie-Hellman
     parameters are described in Section 4.2.8.2.
-/
/-- §4.2.8 `KeyShareEntry`. -/
structure KeyShareEntry where
  group : UInt16
  keyExchange : Bytes

/- RFC text (verbatim):
RFC 8446 4.2.8:
  struct {
      NamedGroup group;
      opaque key_exchange<1..2^16-1>;
  } KeyShareEntry;
-/
/-- §4.2.8 `NamedGroup group; opaque key_exchange<1..2^16-1>`. -/
def keyShareEntryG : Grammar KeyShareEntry where
  enc e := u16 e.group ++ vec ⟨1, 2 ^ 16 - 1⟩ e.keyExchange
  syn e := (Bound.mk 1 (2 ^ 16 - 1)).Holds e.keyExchange

/- RFC text (verbatim):
RFC 8446 4.2.8:
  In the ClientHello message, the "extension_data" field of this
  extension contains a "KeyShareClientHello" value:

RFC 8446 4.2.8:
  struct {
      KeyShareEntry client_shares<0..2^16-1>;
  } KeyShareClientHello;
-/
/-- §4.2.8 `KeyShareClientHello`: `KeyShareEntry client_shares<0..2^16-1>`. -/
def keyShareCH : Grammar (List KeyShareEntry) :=
  listVec ⟨0, 2 ^ 16 - 1⟩ keyShareEntryG
/- RFC text (verbatim):
RFC 8446 4.2.8:
  In a HelloRetryRequest message, the "extension_data" field of this
  extension contains a KeyShareHelloRetryRequest value:

RFC 8446 4.2.8:
  struct {
      NamedGroup selected_group;
  } KeyShareHelloRetryRequest;
-/
/-- §4.2.8 `KeyShareHelloRetryRequest`: `NamedGroup selected_group`. -/
def keyShareHRR : Grammar UInt16 := u16G
/- RFC text (verbatim):
RFC 8446 4.2.8:
  In a ServerHello message, the "extension_data" field of this
  extension contains a KeyShareServerHello value:

RFC 8446 4.2.8:
  struct {
      KeyShareEntry server_share;
  } KeyShareServerHello;
-/
/-- §4.2.8 `KeyShareServerHello`: `KeyShareEntry server_share`. -/
def keyShareSH : Grammar KeyShareEntry := keyShareEntryG

/- RFC text (verbatim):
RFC 8446 4.2.9:
  struct {
      PskKeyExchangeMode ke_modes<1..255>;
  } PskKeyExchangeModes;
-/
/-- §4.2.9 `PskKeyExchangeMode ke_modes<1..255>`. -/
def pskModesG : Grammar (List UInt8) := u8Vec ⟨1, 255⟩

/- RFC text (verbatim):
RFC 8446 4.2.10:
  struct {} Empty;

  struct {
      select (Handshake.msg_type) {
          case new_session_ticket:   uint32 max_early_data_size;
          case client_hello:         Empty;
          case encrypted_extensions: Empty;
      };
  } EarlyDataIndication;
-/
/-- §4.2.10 `EarlyDataIndication` in ClientHello and EncryptedExtensions:
`Empty`. -/
def earlyDataEmpty : Grammar Unit := emptyG
/- RFC text (verbatim):
RFC 8446 4.2.10:
  struct {} Empty;

  struct {
      select (Handshake.msg_type) {
          case new_session_ticket:   uint32 max_early_data_size;
          case client_hello:         Empty;
          case encrypted_extensions: Empty;
      };
  } EarlyDataIndication;
-/
/-- §4.2.10 `EarlyDataIndication` in NewSessionTicket:
`uint32 max_early_data_size`. -/
def earlyDataNST : Grammar UInt32 := u32G

/- RFC text (verbatim):
RFC 7250 3:
  The extension format for extended client and server hellos, which
  uses the "extension_data" field, is used to carry the
  ClientCertTypeExtension and the ServerCertTypeExtension structures.
  These two structures are shown in Figure 4.  The CertificateType
  structure is an enum with values taken from the "TLS Certificate
  Types" subregistry of the "Transport Layer Security (TLS) Extensions"
  registry [TLS-Ext-Registry].

RFC 7250 3:
  struct {
          select(ClientOrServerExtension) {
              case client:
                CertificateType client_certificate_types<1..2^8-1>;
              case server:
                CertificateType client_certificate_type;
          }
  } ClientCertTypeExtension;

RFC 7250 3:
  struct {
          select(ClientOrServerExtension) {
              case client:
                CertificateType server_certificate_types<1..2^8-1>;
              case server:
                CertificateType server_certificate_type;
          }
  } ServerCertTypeExtension;
-/
/-- §4.4.2 and RFC 7250 §3: certificate type negotiation uses a vector
of uint8 offers and a single uint8 selection. -/
def certificateTypesG : Grammar (List UInt8) := u8Vec ⟨1, 255⟩
/- RFC text (verbatim):
RFC 7250 3:
  The extension format for extended client and server hellos, which
  uses the "extension_data" field, is used to carry the
  ClientCertTypeExtension and the ServerCertTypeExtension structures.
  These two structures are shown in Figure 4.  The CertificateType
  structure is an enum with values taken from the "TLS Certificate
  Types" subregistry of the "Transport Layer Security (TLS) Extensions"
  registry [TLS-Ext-Registry].

RFC 7250 3:
  struct {
          select(ClientOrServerExtension) {
              case client:
                CertificateType client_certificate_types<1..2^8-1>;
              case server:
                CertificateType client_certificate_type;
          }
  } ClientCertTypeExtension;

RFC 7250 3:
  struct {
          select(ClientOrServerExtension) {
              case client:
                CertificateType server_certificate_types<1..2^8-1>;
              case server:
                CertificateType server_certificate_type;
          }
  } ServerCertTypeExtension;
-/
def certificateTypeG : Grammar UInt8 where
  enc := u8
  syn _ := True

/-! §4.4.2: X.509 is the default; RawPublicKey is explicitly negotiated.
OpenPGP MUST NOT be used in TLS 1.3. -/
namespace CertificateType
/- RFC text (verbatim):
RFC 8446 4.4.2:
  enum {
      X509(0),
      RawPublicKey(2),
      (255)
  } CertificateType;

RFC 8446 Appendix B.3.3:
  enum {
      X509(0),
      OpenPGP_RESERVED(1),
      RawPublicKey(2),
      (255)
  } CertificateType;
-/
def x509 : UInt8 := 0
/- RFC text (verbatim):
RFC 8446 Appendix B.3.3:
  enum {
      X509(0),
      OpenPGP_RESERVED(1),
      RawPublicKey(2),
      (255)
  } CertificateType;

RFC 8446 4.4.2:
  The OpenPGP certificate type [RFC6091] MUST NOT be used with TLS 1.3.
-/
def openPgp : UInt8 := 1
/- RFC text (verbatim):
RFC 8446 4.4.2:
  enum {
      X509(0),
      RawPublicKey(2),
      (255)
  } CertificateType;

RFC 8446 Appendix B.3.3:
  enum {
      X509(0),
      OpenPGP_RESERVED(1),
      RawPublicKey(2),
      (255)
  } CertificateType;

RFC 8446 4.4.2:
  If the RawPublicKey certificate type was negotiated, then the
  certificate_list MUST contain no more than one CertificateEntry,
  which contains an ASN1_subjectPublicKeyInfo value as defined in
  [RFC7250], Section 3.
-/
def rawPublicKey : UInt8 := 2
end CertificateType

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
-/
/-- §4.4.2: the type in the matching EE extension, or X.509 when absent. -/
def NegotiatedCertificateType (ee : List Extension) (fromServer : Bool) (t : UInt8) : Prop :=
  let ext := if fromServer then ExtType.serverCertificateType else ExtType.clientCertificateType
  ExtIs ee ext certificateTypeG t ∨ (¬ HasExt ee ext ∧ t = CertificateType.x509)

/- RFC text (verbatim):
RFC 8446 4.2.11:
  struct {
      opaque identity<1..2^16-1>;
      uint32 obfuscated_ticket_age;
  } PskIdentity;

RFC 8446 4.2.11:
  identity:  A label for a key.  For instance, a ticket (as defined in
     Appendix B.3.4) or a label for a pre-shared key established
     externally.

RFC 8446 4.2.11:
  obfuscated_ticket_age:  An obfuscated version of the age of the key.
     Section 4.2.11.1 describes how to form this value for identities
     established via the NewSessionTicket message.  For identities
     established externally, an obfuscated_ticket_age of 0 SHOULD be
     used, and servers MUST ignore the value.
-/
/-- §4.2.11 `PskIdentity`. -/
structure PskIdentity where
  identity : Bytes
  obfuscatedTicketAge : UInt32

/- RFC text (verbatim):
RFC 8446 4.2.11:
  struct {
      opaque identity<1..2^16-1>;
      uint32 obfuscated_ticket_age;
  } PskIdentity;
-/
/-- §4.2.11 `opaque identity<1..2^16-1>; uint32 obfuscated_ticket_age`. -/
def pskIdentityG : Grammar PskIdentity where
  enc i := vec ⟨1, 2 ^ 16 - 1⟩ i.identity ++ u32 i.obfuscatedTicketAge
  syn i := (Bound.mk 1 (2 ^ 16 - 1)).Holds i.identity

/- RFC text (verbatim):
RFC 8446 4.2.11:
  opaque PskBinderEntry<32..255>;

  struct {
      PskIdentity identities<7..2^16-1>;
      PskBinderEntry binders<33..2^16-1>;
  } OfferedPsks;

RFC 8446 4.2.11:
  identities:  A list of the identities that the client is willing to
     negotiate with the server.  If sent alongside the "early_data"
     extension (see Section 4.2.10), the first identity is the one used
     for 0-RTT data.

RFC 8446 4.2.11:
  binders:  A series of HMAC values, one for each value in the
     identities list and in the same order, computed as described
     below.
-/
/-- §4.2.11 `OfferedPsks`. -/
structure OfferedPsks where
  identities : List PskIdentity
  binders : List Bytes

/- RFC text (verbatim):
RFC 8446 4.2.11:
  opaque PskBinderEntry<32..255>;

  struct {
      PskIdentity identities<7..2^16-1>;
      PskBinderEntry binders<33..2^16-1>;
  } OfferedPsks;
-/
/-- §4.2.11 `PskIdentity identities<7..2^16-1>;
PskBinderEntry binders<33..2^16-1>` with
`opaque PskBinderEntry<32..255>`. -/
def identitiesG : Grammar (List PskIdentity) := listVec ⟨7, 2 ^ 16 - 1⟩ pskIdentityG
/- RFC text (verbatim):
RFC 8446 4.2.11:
  opaque PskBinderEntry<32..255>;

  struct {
      PskIdentity identities<7..2^16-1>;
      PskBinderEntry binders<33..2^16-1>;
  } OfferedPsks;
-/
def bindersG : Grammar (List Bytes) := listVec ⟨33, 2 ^ 16 - 1⟩ (opaqueVec ⟨32, 255⟩)

/- RFC text (verbatim):
RFC 8446 4.2.11:
  opaque PskBinderEntry<32..255>;

  struct {
      PskIdentity identities<7..2^16-1>;
      PskBinderEntry binders<33..2^16-1>;
  } OfferedPsks;
-/
def offeredPsksG : Grammar OfferedPsks where
  enc o := identitiesG.enc o.identities ++ bindersG.enc o.binders
  syn o := identitiesG.syn o.identities ∧ bindersG.syn o.binders

/- RFC text (verbatim):
RFC 8446 4.2.11:
  struct {
      select (Handshake.msg_type) {
          case client_hello: OfferedPsks;
          case server_hello: uint16 selected_identity;
      };
  } PreSharedKeyExtension;

RFC 8446 4.2.11:
  selected_identity:  The server's chosen identity expressed as a
     (0-based) index into the identities in the client's list.
-/
/-- §4.2.11 `PreSharedKeyExtension` in ServerHello: `uint16 selected_identity`. -/
def preSharedKeySH : Grammar UInt16 := u16G

end Tls
end
