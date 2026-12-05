import Tls.Spec.ExtensionBodiesNameStatus
import Tls.Spec.HandshakeMessages

section
namespace Tls

/-! ## Views of a ClientHello -/

/- No RFC rule: lists the types of an extension block -/
def extTypes (es : List Extension) : List UInt16 := es.map (·.etype)

/- RFC text (verbatim):
RFC 8446 4.2.1:
  The "supported_versions" extension is used by the client to indicate
  which versions of TLS it supports and by the server to indicate which
  version it is using.  The extension contains a list of supported
  versions in preference order, with the most preferred version first.
  Implementations of this specification MUST send this extension in the
  ClientHello containing all versions of TLS which they are prepared to
  negotiate (for this specification, that means minimally 0x0304, but
  if previous versions of TLS are allowed to be negotiated, they MUST
  be present as well).

RFC 8446 4.2.1:
  If this extension is present in the ClientHello, servers MUST NOT use
  the ClientHello.legacy_version value for version negotiation and MUST
  use only the "supported_versions" extension to determine client
  preferences.  Servers MUST only select a version of TLS present in
  that extension and MUST ignore any unknown versions that are present
  in that extension.  Note that this mechanism makes it possible to
  negotiate a version prior to TLS 1.2 if one side supports a sparse
  range.  Implementations of TLS 1.3 which choose to support prior
  versions of TLS SHOULD support TLS 1.2.  Servers MUST be prepared to
  receive ClientHellos that include this extension but do not include
  0x0304 in the list of versions.
-/
/-- §4.2.1: the versions the client lists. -/
def OffersVersion (ch : ClientHello) (v : UInt16) : Prop :=
  ∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧ v ∈ vs

/- RFC text (verbatim):
RFC 8446 9.2:
  A client is considered to be attempting to negotiate using this
  specification if the ClientHello contains a "supported_versions"
  extension with 0x0304 contained in its body.  Such a ClientHello
  message MUST meet the following requirements:
-/
/-- §9.2: "A client is considered to be attempting to negotiate using this
specification if the ClientHello contains a "supported_versions" extension
with 0x0304 contained in its body." -/
def AttemptsTls13 (ch : ClientHello) : Prop := OffersVersion ch Version.tls13

/- RFC text (verbatim):
RFC 8446 4.2.7:
  When sent by the client, the "supported_groups" extension indicates
  the named groups which the client supports for key exchange, ordered
  from most preferred to least preferred.
-/
/-- §4.2.7: groups in "supported_groups". -/
def InClientGroups (ch : ClientHello) (g : UInt16) : Prop :=
  ∃ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs ∧ g ∈ gs

/- RFC text (verbatim):
RFC 8446 4.2.8:
  client_shares:  A list of offered KeyShareEntry values in descending
     order of client preference.
-/
/-- §4.2.8: groups for which the client sent a share. -/
def InClientShares (ch : ClientHello) (g : UInt16) : Prop :=
  ∃ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks ∧ ∃ e ∈ ks, e.group = g

/- RFC text (verbatim):
RFC 8446 4.2.9:
  In order to use PSKs, clients MUST also send a
  "psk_key_exchange_modes" extension.  The semantics of this extension
  are that the client only supports the use of PSKs with these modes,
  which restricts both the use of PSKs offered in this ClientHello and
  those which the server might supply via NewSessionTicket.
-/
/-- §4.2.9: modes in "psk_key_exchange_modes". -/
def OffersPskMode (ch : ClientHello) (m : UInt8) : Prop :=
  ∃ ms, ExtIs ch.exts ExtType.pskKeyExchangeModes pskModesG ms ∧ m ∈ ms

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

RFC 8446 4.2.3:
  Each SignatureScheme value lists a single signature algorithm that
  the client is willing to verify.  The values are indicated in
  descending order of preference.  Note that a signature algorithm
  takes as input an arbitrary-length message, rather than a digest.
  Algorithms which traditionally act on a digest should be defined in
  TLS to first hash the input with a specified hash algorithm and then
  proceed as usual.  The code point groups listed above have the
  following meanings:
-/
/-- §4.2.3: schemes in "signature_algorithms". -/
def InSigAlgs (es : List Extension) (s : UInt16) : Prop :=
  ∃ ss, ExtIs es ExtType.signatureAlgorithms signatureSchemeListG ss ∧ s ∈ ss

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
/-- §4.2.3: schemes in "signature_algorithms_cert". -/
def InSigAlgsCert (es : List Extension) (s : UInt16) : Prop :=
  ∃ ss, ExtIs es ExtType.signatureAlgorithmsCert signatureSchemeListG ss ∧ s ∈ ss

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
/-- §4.2.3: the schemes advertised for signatures in certificates: "The
"signature_algorithms_cert" extension applies to signatures in
certificates"; "If no "signature_algorithms_cert" extension is present, then
the "signature_algorithms" extension also applies to signatures appearing
in certificates." -/
def CertSigAdvertised (es : List Extension) (s : UInt16) : Prop :=
  (HasExt es ExtType.signatureAlgorithmsCert ∧ InSigAlgsCert es s) ∨
  (¬ HasExt es ExtType.signatureAlgorithmsCert ∧ InSigAlgs es s)

/- RFC text (verbatim):
RFC 7301 3.1:
  "ProtocolNameList" contains the list of protocols advertised by the
  client, in descending order of preference.  Protocols are named by
  IANA-registered, opaque, non-empty byte strings, as described further
  in Section 6 ("IANA Considerations") of this document.  Empty strings
  MUST NOT be included and byte strings MUST NOT be truncated.
-/
/-- RFC 7301 §3.1: protocols in the client's ALPN list. -/
def OffersAlpn (ch : ClientHello) (n : Bytes) : Prop :=
  ∃ ns, ExtIs ch.exts ExtType.alpn protocolNameListG ns ∧ n ∈ ns

/- RFC text (verbatim):
RFC 8446 4.2.11:
  struct {
      PskIdentity identities<7..2^16-1>;
      PskBinderEntry binders<33..2^16-1>;
  } OfferedPsks;

RFC 8446 4.2.11:
  identities:  A list of the identities that the client is willing to
     negotiate with the server.  If sent alongside the "early_data"
     extension (see Section 4.2.10), the first identity is the one used
     for 0-RTT data.
-/
/-- §4.2.11: the offered PSKs. -/
def OfferedPsksOf (ch : ClientHello) (o : OfferedPsks) : Prop :=
  ExtIs ch.exts ExtType.preSharedKey offeredPsksG o

/- RFC text (verbatim):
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
-/
/-- RFC 7301: the single protocol in a server ALPN response. -/
def AlpnSelected (es : List Extension) (n : Bytes) : Prop :=
  ExtIs es ExtType.alpn protocolNameListG [n]

end Tls
end
