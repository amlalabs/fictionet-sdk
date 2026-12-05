import Tls.Spec.ExtensionTypes
import Tls.Spec.Presentation

section
namespace Tls

/-! ## §4.2 Extensions: the generic container -/

/- RFC text (verbatim):
RFC 8446 4.2:
  struct {
      ExtensionType extension_type;
      opaque extension_data<0..2^16-1>;
  } Extension;

RFC 8446 4.2:
  -  "extension_type" identifies the particular extension type.

RFC 8446 4.2:
  -  "extension_data" contains information specific to the particular
     extension type.
-/
/-- §4.2 `Extension`. -/
structure Extension where
  etype : UInt16
  data : Bytes

/- RFC text (verbatim):
RFC 8446 4.2:
  struct {
      ExtensionType extension_type;
      opaque extension_data<0..2^16-1>;
  } Extension;
-/
/-- §4.2 `opaque extension_data<0..2^16-1>`. -/
def extensionG : Grammar Extension where
  enc e := u16 e.etype ++ vec ⟨0, 2 ^ 16 - 1⟩ e.data
  syn e := (Bound.mk 0 (2 ^ 16 - 1)).Holds e.data

/- RFC text (verbatim):
RFC 8446 4.2:
  A number of TLS messages contain tag-length-value encoded extensions
  structures.

RFC 8446 4.2:
  struct {
      ExtensionType extension_type;
      opaque extension_data<0..2^16-1>;
  } Extension;
-/
/-- An extension block `Extension extensions<floor..ceiling>`. -/
def extsG (r : Bound) : Grammar (List Extension) := listVec r extensionG

/- No RFC rule: lookup helper; a duplicate extension type is its own fault (§4.2, NoDupExts) -/
/-- The data of the first extension of type `t`. Duplicates are a fault of
their own (§4.2), so "the first" is "the only" in an accepted message. -/
def findExt (es : List Extension) (t : UInt16) : Option Bytes :=
  (es.find? fun e => e.etype == t).map (·.data)

/- No RFC rule: presence helper over an extension block -/
/-- An extension of type `t` is present. -/
def HasExt (es : List Extension) (t : UInt16) : Prop :=
  ∃ e ∈ es, e.etype = t

/- No RFC rule: lookup-and-parse helper over an extension block -/
/-- The extension of type `t` is present and its data parses as `v`. -/
def ExtIs {α : Type} (es : List Extension) (t : UInt16) (g : Grammar α)
    (v : α) : Prop :=
  ∃ d, findExt es t = some d ∧ g.Parses d v

/- RFC text (verbatim):
RFC 8446 4.2:
  When multiple extensions of different types are present, the
  extensions MAY appear in any order, with the exception of
  "pre_shared_key" (Section 4.2.11) which MUST be the last extension in
  the ClientHello (but can appear anywhere in the ServerHello
  extensions block).  There MUST NOT be more than one extension of the
  same type in a given extension block.
-/
/-- §4.2: "There MUST NOT be more than one extension of the same type in a
given extension block." -/
def NoDupExts (es : List Extension) : Prop :=
  (es.map (·.etype)).Nodup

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
-/
/-- The messages that carry extensions (§4.2 table notation). -/
inductive MsgKind where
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
  -/
  | ch | sh | hrr | ee | ct | cr | nst
  deriving DecidableEq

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

RFC 8446 4.2:
  +--------------------------------------------------+-------------+
  | Extension                                        |     TLS 1.3 |
  +--------------------------------------------------+-------------+
  | server_name [RFC6066]                            |      CH, EE |
  |                                                  |             |
  | max_fragment_length [RFC6066]                    |      CH, EE |
  |                                                  |             |
  | status_request [RFC6066]                         |  CH, CR, CT |
  |                                                  |             |
  | supported_groups [RFC7919]                       |      CH, EE |
  |                                                  |             |
  | signature_algorithms (RFC 8446)                  |      CH, CR |
  |                                                  |             |
  | use_srtp [RFC5764]                               |      CH, EE |
  |                                                  |             |
  | heartbeat [RFC6520]                              |      CH, EE |
  |                                                  |             |
  | application_layer_protocol_negotiation [RFC7301] |      CH, EE |
  |                                                  |             |
  | signed_certificate_timestamp [RFC6962]           |  CH, CR, CT |
  |                                                  |             |
  | client_certificate_type [RFC7250]                |      CH, EE |
  |                                                  |             |
  | server_certificate_type [RFC7250]                |      CH, EE |
  |                                                  |             |
  | padding [RFC7685]                                |          CH |
  |                                                  |             |
  | key_share (RFC 8446)                             | CH, SH, HRR |
  |                                                  |             |
  | pre_shared_key (RFC 8446)                        |      CH, SH |
  |                                                  |             |
  | psk_key_exchange_modes (RFC 8446)                |          CH |
  |                                                  |             |
  | early_data (RFC 8446)                            | CH, EE, NST |
  |                                                  |             |
  | cookie (RFC 8446)                                |     CH, HRR |
  |                                                  |             |
  | supported_versions (RFC 8446)                    | CH, SH, HRR |
  |                                                  |             |
  | certificate_authorities (RFC 8446)               |      CH, CR |
  |                                                  |             |
  | oid_filters (RFC 8446)                           |          CR |
  |                                                  |             |
  | post_handshake_auth (RFC 8446)                   |          CH |
  |                                                  |             |
  | signature_algorithms_cert (RFC 8446)             |      CH, CR |
  +--------------------------------------------------+-------------+
-/
/-- §4.2: the table of where each extension may appear. -/
def extTable : List (UInt16 × List MsgKind) :=
  [ (ExtType.serverName, [.ch, .ee]),
    (ExtType.maxFragmentLength, [.ch, .ee]),
    (ExtType.statusRequest, [.ch, .cr, .ct]),
    (ExtType.supportedGroups, [.ch, .ee]),
    (ExtType.signatureAlgorithms, [.ch, .cr]),
    (ExtType.useSrtp, [.ch, .ee]),
    (ExtType.heartbeat, [.ch, .ee]),
    (ExtType.alpn, [.ch, .ee]),
    (ExtType.signedCertificateTimestamp, [.ch, .cr, .ct]),
    (ExtType.clientCertificateType, [.ch, .ee]),
    (ExtType.serverCertificateType, [.ch, .ee]),
    (ExtType.padding, [.ch]),
    (ExtType.keyShare, [.ch, .sh, .hrr]),
    (ExtType.preSharedKey, [.ch, .sh]),
    (ExtType.pskKeyExchangeModes, [.ch]),
    (ExtType.earlyData, [.ch, .ee, .nst]),
    (ExtType.cookie, [.ch, .hrr]),
    (ExtType.supportedVersions, [.ch, .sh, .hrr]),
    (ExtType.certificateAuthorities, [.ch, .cr]),
    (ExtType.oidFilters, [.cr]),
    (ExtType.postHandshakeAuth, [.ch]),
    (ExtType.signatureAlgorithmsCert, [.ch, .cr]) ]

/- No RFC rule: membership helper over extTable -/
/-- The extension type is in the §4.2 table. -/
def InTable (t : UInt16) : Prop := ∃ row ∈ extTable, row.1 = t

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

RFC 8446 4.2:
  +--------------------------------------------------+-------------+
  | Extension                                        |     TLS 1.3 |
  +--------------------------------------------------+-------------+
  | server_name [RFC6066]                            |      CH, EE |
  |                                                  |             |
  | max_fragment_length [RFC6066]                    |      CH, EE |
  |                                                  |             |
  | status_request [RFC6066]                         |  CH, CR, CT |
  |                                                  |             |
  | supported_groups [RFC7919]                       |      CH, EE |
  |                                                  |             |
  | signature_algorithms (RFC 8446)                  |      CH, CR |
  |                                                  |             |
  | use_srtp [RFC5764]                               |      CH, EE |
  |                                                  |             |
  | heartbeat [RFC6520]                              |      CH, EE |
  |                                                  |             |
  | application_layer_protocol_negotiation [RFC7301] |      CH, EE |
  |                                                  |             |
  | signed_certificate_timestamp [RFC6962]           |  CH, CR, CT |
  |                                                  |             |
  | client_certificate_type [RFC7250]                |      CH, EE |
  |                                                  |             |
  | server_certificate_type [RFC7250]                |      CH, EE |
  |                                                  |             |
  | padding [RFC7685]                                |          CH |
  |                                                  |             |
  | key_share (RFC 8446)                             | CH, SH, HRR |
  |                                                  |             |
  | pre_shared_key (RFC 8446)                        |      CH, SH |
  |                                                  |             |
  | psk_key_exchange_modes (RFC 8446)                |          CH |
  |                                                  |             |
  | early_data (RFC 8446)                            | CH, EE, NST |
  |                                                  |             |
  | cookie (RFC 8446)                                |     CH, HRR |
  |                                                  |             |
  | supported_versions (RFC 8446)                    | CH, SH, HRR |
  |                                                  |             |
  | certificate_authorities (RFC 8446)               |      CH, CR |
  |                                                  |             |
  | oid_filters (RFC 8446)                           |          CR |
  |                                                  |             |
  | post_handshake_auth (RFC 8446)                   |          CH |
  |                                                  |             |
  | signature_algorithms_cert (RFC 8446)             |      CH, CR |
  +--------------------------------------------------+-------------+
-/
/-- §4.2 table: extension type `t` may appear in message kind `k`. -/
def AllowedIn (k : MsgKind) (t : UInt16) : Prop :=
  ∃ row ∈ extTable, row.1 = t ∧ k ∈ row.2

/- No RFC rule: the extensions whose wire formats this spec states, a scope choice of this spec (module header, Scope) -/
/-- The extensions whose wire formats this spec states (see "Scope"). -/
def InScope (t : UInt16) : Prop :=
  t = ExtType.serverName ∨ t = ExtType.statusRequest ∨
  t = ExtType.supportedGroups ∨ t = ExtType.signatureAlgorithms ∨
  t = ExtType.alpn ∨ t = ExtType.signedCertificateTimestamp ∨
  t = ExtType.padding ∨ t = ExtType.keyShare ∨ t = ExtType.preSharedKey ∨
  t = ExtType.pskKeyExchangeModes ∨ t = ExtType.earlyData ∨
  t = ExtType.cookie ∨ t = ExtType.supportedVersions ∨
  t = ExtType.certificateAuthorities ∨ t = ExtType.oidFilters ∨
  t = ExtType.postHandshakeAuth ∨ t = ExtType.signatureAlgorithmsCert ∨
  t = ExtType.clientCertificateType ∨ t = ExtType.serverCertificateType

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
/-- RFC 9001 §8.2: what carries the handshake. Over QUIC the TLS records
are replaced by QUIC's CRYPTO frames, and the quic_transport_parameters
extension is exchanged; over a byte stream it is not. -/
inductive Transport where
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
  | stream | quic
  deriving DecidableEq, Repr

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

RFC 9001 8.2:
  The extension_data field of the quic_transport_parameters extension
  contains a value that is defined by the version of QUIC that is in
  use.
-/
/-- RFC 9001 §8.2: "Endpoints MUST send the quic_transport_parameters
extension" in the ClientHello and EncryptedExtensions when the handshake is
carried by QUIC, and "MUST NOT send this extension" otherwise. Its
extension_data is "defined by the version of QUIC", so this spec states no
grammar for it; QUIC validates it. It is outside the §4.2 table and
`InScope`. -/
def QuicExt (mode : Transport) (k : MsgKind) (t : UInt16) : Prop :=
  mode = .quic ∧ t = ExtType.quicTransportParameters ∧ (k = .ch ∨ k = .ee)

/- No RFC rule: decidability instance -/
instance (mode : Transport) (k : MsgKind) (t : UInt16) : Decidable (QuicExt mode k t) := by
  unfold QuicExt; infer_instance

/- RFC text (verbatim):
RFC 8446 9.2:
  In the absence of an application profile standard specifying
  otherwise, a TLS-compliant application MUST implement the following
  TLS extensions:

  -  Supported Versions ("supported_versions"; Section 4.2.1)

  -  Cookie ("cookie"; Section 4.2.2)

  -  Signature Algorithms ("signature_algorithms"; Section 4.2.3)

  -  Signature Algorithms Certificate ("signature_algorithms_cert";
     Section 4.2.3)

  -  Negotiated Groups ("supported_groups"; Section 4.2.7)

  -  Key Share ("key_share"; Section 4.2.8)

  -  Server Name Indication ("server_name"; Section 3 of [RFC6066])

RFC 8446 9.2:
  Additionally, all implementations MUST support the use of the
  "server_name" extension with applications capable of using it.
  Servers MAY require clients to send a valid "server_name" extension.
  Servers requiring this extension SHOULD respond to a ClientHello
  lacking a "server_name" extension by terminating the connection with
  a "missing_extension" alert.
-/
/-- §9.2: the extensions every TLS-compliant application MUST implement. -/
def MandatoryExt (t : UInt16) : Prop :=
  t = ExtType.supportedVersions ∨ t = ExtType.cookie ∨
  t = ExtType.signatureAlgorithms ∨ t = ExtType.signatureAlgorithmsCert ∨
  t = ExtType.supportedGroups ∨ t = ExtType.keyShare ∨
  t = ExtType.serverName

/- RFC text (verbatim):
RFC 8446 9.2:
  In the absence of an application profile standard specifying
  otherwise, a TLS-compliant application MUST implement the following
  TLS extensions:

  -  Supported Versions ("supported_versions"; Section 4.2.1)

  -  Cookie ("cookie"; Section 4.2.2)

  -  Signature Algorithms ("signature_algorithms"; Section 4.2.3)

  -  Signature Algorithms Certificate ("signature_algorithms_cert";
     Section 4.2.3)

  -  Negotiated Groups ("supported_groups"; Section 4.2.7)

  -  Key Share ("key_share"; Section 4.2.8)

  -  Server Name Indication ("server_name"; Section 3 of [RFC6066])

RFC 8446 4.1.2:
  extensions:  Clients request extended functionality from servers by
     sending data in the extensions field.  The actual "Extension"
     format is defined in Section 4.2.  In TLS 1.3, the use of certain
     extensions is mandatory, as functionality has moved into
     extensions to preserve ClientHello compatibility with previous
     versions of TLS.  Servers MUST ignore unrecognized extensions.

RFC 8446 4.2:
  The table below indicates the messages where a given extension may
  appear, using the following notation: CH (ClientHello),
  SH (ServerHello), EE (EncryptedExtensions), CT (Certificate),
  CR (CertificateRequest), NST (NewSessionTicket), and
  HRR (HelloRetryRequest).  If an implementation receives an extension
  which it recognizes and which is not specified for the message in
  which it appears, it MUST abort the handshake with an
  "illegal_parameter" alert.
-/
/-- The extension types an endpoint recognizes. This is a choice of the
implementation; §9.2 fixes a floor, and this spec's scope fixes a ceiling
(an extension recognized outside the scope would need its own RFC's
rules). The extensions an endpoint sent itself are recognized in any
response to them, whatever this set says (`ExtBlockFault`). -/
structure Recognition where
  recognized : UInt16 → Prop
  /- RFC text (verbatim):
  RFC 8446 9.2:
    In the absence of an application profile standard specifying
    otherwise, a TLS-compliant application MUST implement the following
    TLS extensions:

    -  Supported Versions ("supported_versions"; Section 4.2.1)

    -  Cookie ("cookie"; Section 4.2.2)

    -  Signature Algorithms ("signature_algorithms"; Section 4.2.3)

    -  Signature Algorithms Certificate ("signature_algorithms_cert";
       Section 4.2.3)

    -  Negotiated Groups ("supported_groups"; Section 4.2.7)

    -  Key Share ("key_share"; Section 4.2.8)

    -  Server Name Indication ("server_name"; Section 3 of [RFC6066])
  -/
  mandatory : ∀ t, MandatoryExt t → recognized t
  /- No RFC rule: a ceiling this spec sets: it states the rules only of the extensions in its scope (module header, Scope) -/
  withinScope : ∀ t, recognized t → InScope t

end Tls
end
