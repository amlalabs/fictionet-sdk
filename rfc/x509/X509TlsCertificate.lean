import X509PathProofs
import DomainNames
import X509Internationalized

/-!
The X.509 contract for TLS 1.3 certificate authentication. The caller
supplies a trusted UTC time and trust store. The first CertificateEntry
is the target. Other entries can be unordered or unused. A selected
path is checked in issuer-to-target order. TLS CertificateVerify remains
a separate proof of possession of the returned key.
-/

namespace X509Spec.Path.TlsCertificate

/- RFC text (verbatim):
RFC 9525 6.1.1:
   The client MUST construct a list of acceptable reference identifiers
   and MUST do so independently of the identifiers presented by the
   server.

RFC 9525 6.2:
   *  A DNS-ID reference identifier MUST be used directly as the DNS
      domain name, and there is no application service type.

   *  An IP-ID reference identifier MUST exactly match the value of an
      iPAddress entry in subjectAltName, with no partial (e.g., network-
-/
inductive Peer where
  | serverDns (reference : Bytes)
  | serverIp (reference : Bytes)
  | client
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.2.1.12:
   id-kp OBJECT IDENTIFIER ::= { id-pkix 3 }

   id-kp-serverAuth             OBJECT IDENTIFIER ::= { id-kp 1 }
   -- TLS WWW server authentication
   -- Key usage bits that may be consistent: digitalSignature,
   -- keyEncipherment or keyAgreement

   id-kp-clientAuth             OBJECT IDENTIFIER ::= { id-kp 2 }
   -- TLS WWW client authentication
   -- Key usage bits that may be consistent: digitalSignature
   -- and/or keyAgreement
-/
def Peer.purpose : Peer → Oid
  | .serverDns .. | .serverIp .. => oidKpServerAuth
  | .client => oidKpClientAuth

/- No RFC rule: converts octets between the two byte types -/
def dnsBytes (bytes : Bytes) : Wire.Bytes :=
  bytes.map fun byte => Wire.byte byte.toNat

/- RFC text (verbatim):
RFC 9525 6.2:
   If the reference identifier produces a domain name, the client MUST
   match the DNS name; see Section 6.3.  If the reference identifier
   produces an IP address, the client MUST match the IP address; see
   Section 6.4.  If an application service type is present, it MUST also
   match the service type; see Section 6.5.

RFC 9525 6.3:
   If the DNS domain name portion of a reference identifier is not an
   internationalized domain name (i.e., an FQDN that conforms to
   "preferred name syntax" as described in Section 3.5 of
   [DNS-CONCEPTS]), then the matching of the reference identifier
   against the presented identifier MUST be performed by comparing the
   set of domain name labels using a case-insensitive ASCII comparison,
   as clarified by [DNS-CASE].  For example, WWW.BigCompany.Example
   would be lower-cased to www.bigcompany.example for comparison
   purposes.  Each label MUST match in order for the names to be
   considered a match, except as supplemented by the rule about checking
   wildcard labels in presented identifiers given below.

   If the DNS domain name portion of a reference identifier is an
   internationalized domain name, then the client MUST convert any
   U-labels [IDNA-DEFS] in the domain name to A-labels before checking
   the domain name or comparing it with others.  In accordance with
   [IDNA-PROTO], A-labels MUST be compared as case-insensitive ASCII.
   Each label MUST match in order for the domain names to be considered
   to match, except as supplemented by the rule about checking wildcard
   labels in presented identifiers given below.

   If the technology specification supports wildcards in presented
   identifiers, then the client MUST match the reference identifier
   against a presented identifier whose DNS domain name portion contains
   the wildcard character "*" in a label, provided these requirements
   are met:

   1.  There is only one wildcard character.

   2.  The wildcard character appears only as the complete content of
       the left-most label.

   If the requirements are not met, the presented identifier is invalid
   and MUST be ignored.

   A wildcard in a presented identifier can only match one label in a
   reference identifier.  This specification covers only wildcard
   characters in presented identifiers, not wildcard characters in

RFC 9525 6.4:
   Matching of an IP-ID is based on an octet-for-octet comparison of the
   bytes of the reference identity with the bytes contained in the
   iPAddress subjectAltName.

RFC 5890 2.3.2.1:
   o  A "U-label" is an IDNA-valid string of Unicode characters, in
      Normalization Form C (NFC) and including at least one non-ASCII
      character, expressed in a standard Unicode Encoding Form (such as
      UTF-8).  It is also subject to the constraints about permitted
      characters that are specified in Section 4.2 of the Protocol
      document and the rules in the Sections 2 and 3 of the Tables
      document, the Bidi constraints in that document if it contains any
      character from scripts that are written right to left, and the
      symmetry constraint described immediately below.  Conversions
      between U-labels and A-labels are performed according to the
      "Punycode" specification [RFC3492], adding or removing the ACE
      prefix as needed.
-/
/-- Use the configured reference identifier, with DNS names restricted
to subjectAltName and whole-leftmost-label wildcards. A DNS reference is
the domain name as UTF-8 octets; before it is compared, each of its
U-labels is converted to its A-label and its ASCII labels are kept
(RFC 9525 §6.3, `IdnStored`, over the Unicode Character Database `U`),
and the result is compared label by label as case-insensitive ASCII
(`DomainNames.dnsIdMatch`). A reference with a non-ASCII label that is not
a U-label has no A-label form and matches nothing. IP references are the
binary address and must match a SAN of the same address family. -/
def Peer.matches (U : Charsets.Idna.Ucd) (peer : Peer) (cert : Parsed) : Prop :=
  match peer with
  | .serverDns reference => ∃ domain aLabels presented,
      (∀ c ∈ domain, Charsets.IsScalar c) ∧ reference.codes = domain.flatMap utf8Encode ∧
      IdnStored U domain aLabels ∧
      cert.SubjectAltName (.dNSName presented) ∧
      DomainNames.dnsIdMatch DomainNames.wholeLeftmost (dnsBytes presented)
        (aLabels.map Wire.byte)
  | .serverIp reference => (reference.length = 4 ∨ reference.length = 16) ∧
      cert.SubjectAltName (.iPAddress reference)
  | .client => True

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The certificate MUST allow the key to be used for signing (i.e.,
      the digitalSignature bit MUST be set if the Key Usage extension is
      present) with a signature scheme indicated in the client's
      "signature_algorithms"/"signature_algorithms_cert" extensions (see
      Section 4.2.3).

RFC 5280 4.2.1.12:
   If a certificate contains both a key usage extension and an extended
   key usage extension, then both extensions MUST be processed
   independently and the certificate MUST only be used for a purpose
   consistent with both extensions.  If there is no purpose consistent
   with both extensions, then the certificate MUST NOT be used for any
   purpose.
-/
def signingAllowed (peer : Peer) (cert : Parsed) : Prop :=
  KeyUsageAllows cert .digitalSignature ∧
    ∀ purposes, cert.HasV (.extKeyUsage purposes) →
      peer.purpose ∈ purposes ∨ oidAnyExtendedKeyUsage ∈ purposes

/- RFC text (verbatim):
RFC 5280 6.1.1:
      (d)  trust anchor information, describing a CA that serves as a
           trust anchor for the certification path.  The trust anchor
           information includes:

         (1)  the trusted issuer name,

         (2)  the trusted public key algorithm,

         (3)  the trusted public key, and

         (4)  optionally, the trusted public key parameters associated
              with the public key.

      The trust anchor information may be provided to the path
      processing procedure in the form of a self-signed certificate.
      When the trust anchor information is provided in the form of a
      certificate, the name in the subject field is used as the trusted
      issuer name and the contents of the subjectPublicKeyInfo field is
      used as the source of the trusted public key algorithm and the
      trusted public key.  The trust anchor information is trusted
      because it was delivered to the path processing procedure by some
      trustworthy out-of-band procedure.  If the trusted public key
      algorithm requires parameters, then the parameters are provided
      along with the trusted public key.

RFC 8446 4.4.2:
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
structure TrustStore where
  anchors : List TrustAnchor
  /-- Optional locally available intermediate certificate bytes. -/
  intermediates : List Bytes := []

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
      negotiated otherwise (e.g., [RFC7250]).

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
   Note: Prior to TLS 1.3, "certificate_list" ordering required each
   certificate to certify the one immediately preceding it; however,
   some implementations allowed some flexibility.  Servers sometimes
   send both a current and deprecated intermediate for transitional
   purposes, and others are simply configured incorrectly, but these
   cases can nonetheless be validated properly.  For maximum
   compatibility, all implementations SHOULD be prepared to handle
   potentially extraneous certificates and arbitrary orderings from any
   TLS version, with the exception of the end-entity certificate which
   MUST be first.
-/
/-- The TLS boundary relates the exact DER received on the wire to its
decoded target. Intermediates can only come from the wire or local store.
Certificate bytes from a peer never become trust anchors. -/
def SelectedPath (store : TrustStore) (entries : List Bytes)
    (anchor : TrustAnchor) (path : Candidate) : Prop :=
  anchor ∈ store.anchors ∧
    ∃ rest, entries = path.target.encode :: rest ∧
      path.target.tbs.version = 2 ∧
      ∀ ca ∈ path.intermediates, ca.encode ∈ rest ∨ ca.encode ∈ store.intermediates

/- RFC text (verbatim):
RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

RFC 9525 6.6:
   If the client has found a presented identifier that matches a
   reference identifier, then the service identity check has succeeded.
   In this case, the client MUST use the matched reference identifier as
   the validated identity of the application service.
-/
def Authenticated (U : Charsets.Idna.Ucd) (cfg : Config) (store : TrustStore) (time : DateTime)
    (peer : Peer) (entries : List Bytes) (result : Result) : Prop :=
  ∃ anchor path, SelectedPath store entries anchor path ∧
    Validates cfg anchor time path result ∧
    peer.matches U path.target ∧ signingAllowed peer path.target

/- RFC text (verbatim):
RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.

RFC 5280 6.1:
   This text describes an algorithm for X.509 path processing.  A
   conforming implementation MUST include an X.509 path processing
   procedure that is functionally equivalent to the external behavior of
   this algorithm.  However, support for some of the certificate
   extensions processed in this algorithm are OPTIONAL for compliant
   implementations.  Clients that do not support these extensions MAY
   omit the corresponding steps in the path validation algorithm.

   For example, clients are not required to support the policy mappings
   extension.  Clients that do not support this extension MAY omit the
   path validation steps where policy mappings are processed.  Note that
   clients MUST reject the certificate if it contains an unsupported
-/
/-- A TLS certificate service may choose any valid path. Its successful
result must come from that path, and it must succeed when a valid path
exists among the configured and presented inputs. A failure it reports
falls in one of three categories, each with its evidence (section 6.1):
* no trusted chain: `pathInput`, only when no path can be selected from
  the trust store and the presented certificates;
* a failed path: the failure `validate` gives for a path the service could
  have selected, so it cannot report `revoked` (section 6.1.3(a)(3)) unless
  a selectable path fails with it;
* a valid path whose target fails the peer's identity or key usage:
  `identity`. -/
structure ServiceOk (U : Charsets.Idna.Ucd) (cfg : Config) (store : TrustStore)
    (check : DateTime → Peer → List Bytes → Except Failure Result) : Prop where
  sound : ∀ time peer entries result, check time peer entries = .ok result →
    Authenticated U cfg store time peer entries result
  complete : ∀ time peer entries, (∃ result, Authenticated U cfg store time peer entries result) →
    ∃ result, check time peer entries = .ok result
  failure : ∀ time peer entries f, check time peer entries = .error f →
    (f = .pathInput ∧ ¬ ∃ anchor path, SelectedPath store entries anchor path) ∨
      (∃ anchor path, SelectedPath store entries anchor path ∧
        validate cfg anchor time path = .error f) ∨
      (f = .identity ∧ ∃ anchor path result, SelectedPath store entries anchor path ∧
        Validates cfg anchor time path result ∧
        ¬ (peer.matches U path.target ∧ signingAllowed peer path.target))

/- RFC text (verbatim):
RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
-/
/-- The DNS-only identity check for the saved leaf of a previously
authenticated TLS session. The caller preserves that session binding. -/
def SavedDnsIdentity (U : Charsets.Idna.Ucd) (recognition : Recognition) (entries : List Bytes)
    (reference : Bytes) : Prop :=
  ∃ leaf rest, entries = leaf.encode :: rest ∧ leaf.Valid recognition ∧
    (Peer.serverDns reference).matches U leaf

theorem selectedPath_target_bytes {store entries anchor path}
    (selected : SelectedPath store entries anchor path) :
    entries.head? = some path.target.encode := by
  obtain ⟨_, rest, rfl, _, _⟩ := selected
  rfl

/-- TLS consumes the exact leaf and subject key established by path
validation. Parameter inheritance is carried by the effective key. -/
theorem authenticated_leaf_key {U cfg store time peer entries result}
    (accepted : Authenticated U cfg store time peer entries result) :
    ∃ leaf, entries.head? = some leaf.encode ∧ leaf.Valid cfg.recognition ∧
      result.publicKey.subjectPublicKey = leaf.tbs.subjectPublicKeyInfo.subjectPublicKey ∧
      result.publicKey.algorithm.algorithm = leaf.tbs.subjectPublicKeyInfo.algorithm.algorithm ∧
      peer.matches U leaf ∧ signingAllowed peer leaf := by
  obtain ⟨_, path, selected, ⟨_, processed⟩, identity, usage⟩ := accepted
  have key := processed_target_key processed
  exact ⟨path.target, selectedPath_target_bytes selected, processed_target_decoded processed,
    key.1, key.2, identity, usage⟩

end X509Spec.Path.TlsCertificate
