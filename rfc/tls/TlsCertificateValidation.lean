import TlsProtoSpec
import X509TlsCertificate

/-!
# Validating a received X.509 certificate chain (RFC 8446 4.4.2.4, 4.6.1)

`TlsProtoSpec` states the TLS outcomes of certificate validation over an
input, `HandshakeEnvironment.chainResult` (a `ChainResult`), because RFC
8446 §4.4.2.4 puts "detailed certificate validation procedures" out of
scope for TLS "(see [RFC5280])". This file states what that input is for
the X.509 certificate type, from the documents RFC 8446 points to:

* RFC 5280 §6.1: the chain is validated by X.509 path processing
  (`X509Spec.Path.Validates`) from the endpoint's trust anchors and the
  certificates the peer sent (`X509Spec.Path.TlsCertificate.SelectedPath`).
* RFC 8446 §4.4.2.2: the end-entity certificate allows its key to be used
  for signing (`X509Spec.Path.TlsCertificate.signingAllowed`).
* RFC 9525 §6 for a client validating the server: the reference identifier
  is an input the client constructs before it sees the server's
  certificate, so independently of the identifiers the server presents, and
  the end-entity certificate must match it
  (`X509Spec.Path.TlsCertificate.Peer.matches`). RFC 6066 §3 says the same
  check, "server endpoint identification", is how a client finds a server
  whose credential does not match the server name it asked for.
* RFC 8446 §4.4.2.4: a certificate the endpoint would need to validate
  with a signature algorithm using MD5 makes the result `needsMd5` (the
  handshake MUST abort with "bad_certificate", `CertificateFault.md5`), one
  using SHA-1 `needsSha1` (abort RECOMMENDED, `CertificateFault.sha1`).
  Self-signed certificates and trust anchors are exempt.

`ChainResultOk` fixes the `ChainResult` of a received `cert_data` list:
exactly one of its four values holds for each list. `ChainResultBound`
binds the environment's `chainResult` for the X.509 type to it.

RFC 8446 §4.4.2.2 leaves the abort after an unacceptable chain to the
client ("decides to abort"), and §4.4.2.4 lets a server continue with an
unauthenticated client; `CertificateFault.unacceptable` keeps that choice.
RFC 9525 §6.6 has a client that finds no match "SHOULD terminate"; that
recommendation is not stated here. Its MUST, that a client "MUST use the
matched reference identifier as the validated identity of the application
service", is `ValidatedIdentityOk`, over the validated identity the client
reports (`ConnectionRunOk`). The certificate type RawPublicKey (RFC
7250) has no path validation; its `chainResult` stays an input.

RFC 8446 §4.6.1 ("Clients MUST only resume if the new SNI value is valid
for the server certificate presented in the original session") is stated
over the same matching rules by `ResumptionNameBound`.

| RFC section | Rule | Definition |
| --- | --- | --- |
| 8446 4.4.2.4; 5280 6.1 | A received X.509 chain is acceptable only if X.509 path processing validates a path from a trust anchor to the first certificate sent. | `CertificateValidation`, `AuthenticatedPath`, `ChainResultOk`, `ChainResultBound`, `authenticated_of_acceptable` |
| 8446 4.4.2.2 | The end-entity certificate allows its key to be used for signing. | `AuthenticatedPath` (`signingAllowed`) |
| 9525 6.1.1, 6.2, 6.3; 6066 3 | A client constructs its reference identifier independently of the server's identifiers and the server's end-entity certificate matches it, after the U-labels of a DNS reference are converted to A-labels. | `ReferenceIdentifier`, `CertificateValidation.reference`, `CertificateValidation.ucd`, `AuthenticatedPath` (`Peer.matches`) |
| 8446 4.4.2.4 | A certificate the endpoint would need to validate using MD5 gives `needsMd5`; using SHA-1, `needsSha1`; self-signed certificates and trust anchors are exempt. | `md5WithRSAEncryption`, `UsesHash`, `SelfSigned`, `NeedsHash`, `ChainResultOk` |
| 8446 4.6.1 | A client resumes only if the new SNI value is valid for the server certificate of the original session. | `ResumptionNameBound` |
| 9525 6.6 | A client whose reference identifier matches an identifier the server presents uses that reference identifier as the validated identity of the application service, and uses no other identity as validated. | `ValidatedIdentityOk`, `ConnectionRunOk` |
-/

namespace Tls

open X509Spec X509Spec.Path X509Spec.Path.TlsCertificate

/- RFC text (verbatim):
RFC 9525 6.1.1:
   The client MUST construct a list of acceptable reference identifiers
   and MUST do so independently of the identifiers presented by the
   server.

RFC 9525 6.1.1:
   *  If the reference identifier is an IP address, the reference
      identifier is an IP-ID.

   *  In the absence of more specific identifiers, the reference
      identifier is a DNS-ID.  A reference identifier of type DNS-ID can
      be directly constructed from an FQDN that is (a) contained in or
      securely derived from the inputs or (b) explicitly associated with
      the source domain by means of user configuration.

RFC 9525 6.2:
   *  A DNS-ID reference identifier MUST be used directly as the DNS
      domain name, and there is no application service type.

   *  An IP-ID reference identifier MUST exactly match the value of an
      iPAddress entry in subjectAltName, with no partial (e.g., network-
      level) matching.  There is no application service type.

RFC 6066 3:
   "HostName" contains the fully qualified DNS hostname of the server,
   as understood by the client.  The hostname is represented as a byte
   string using ASCII encoding without a trailing dot.  This allows the
   support of internationalized domain names through the use of A-labels
   defined in [RFC5890].  DNS hostnames are case-insensitive.  The
   algorithm to compare hostnames is described in [RFC5890], Section
   2.3.2.4.

   Literal IPv4 and IPv6 addresses are not permitted in "HostName".
-/
/-- The reference identifier a client checks the server's certificate
against: a DNS-ID (a domain name) or an IP-ID (the binary IPv4 or IPv6
address). -/
inductive ReferenceIdentifier where
  | dns (host : Bytes)
  | ip (address : Bytes)

/- RFC text (verbatim):
RFC 9525 6.2:
   *  A DNS-ID reference identifier MUST be used directly as the DNS
      domain name, and there is no application service type.

   *  An IP-ID reference identifier MUST exactly match the value of an
      iPAddress entry in subjectAltName, with no partial (e.g., network-
      level) matching.  There is no application service type.

RFC 9525 6.2:
   If the reference identifier produces a domain name, the client MUST
   match the DNS name; see Section 6.3.  If the reference identifier
   produces an IP address, the client MUST match the IP address; see
   Section 6.4.  If an application service type is present, it MUST also
   match the service type; see Section 6.5.
-/
/-- The X.509 peer whose certificate is matched against the reference
identifier. -/
def ReferenceIdentifier.toPeer : ReferenceIdentifier → Peer
  | .dns host => .serverDns host
  | .ip address => .serverIp address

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

RFC 5280 6.1.1:
      (b)  the current date/time.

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

RFC 9525 6.1.1:
   The client MUST construct a list of acceptable reference identifiers
   and MUST do so independently of the identifiers presented by the
   server.
-/
/-- What an endpoint validates a received X.509 chain with, all fixed
before the peer's Certificate arrives: the path processing configuration
(RFC 5280 §6.1.1 inputs other than the path, the time and the trust
anchor), the trust anchors and locally held intermediates, the current
date and time, and, for a client, the reference identifier of the server.
-/
structure CertificateValidation where
  config : Path.Config
  store : TrustStore
  time : DateTime
  reference : ReferenceIdentifier
  /- RFC text (verbatim):
  RFC 9525 6.3:
     If the DNS domain name portion of a reference identifier is an
     internationalized domain name, then the client MUST convert any
     U-labels [IDNA-DEFS] in the domain name to A-labels before checking
     the domain name or comparing it with others.  In accordance with
     [IDNA-PROTO], A-labels MUST be compared as case-insensitive ASCII.
     Each label MUST match in order for the domain names to be considered
     to match, except as supplemented by the rule about checking wildcard
     labels in presented identifiers given below.
  -/
  /-- The Unicode Character Database of the version the client uses to
  convert the U-labels of a DNS reference identifier to A-labels
  (`Peer.matches`). -/
  ucd : Charsets.Idna.Ucd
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
  /-- The application's minimum and maximum key sizes: the subject public
  keys a certification path may contain. The RFC names no sizes; it gives
  2048-bit RSA and 224-bit ECDSA only as an example. -/
  keySizeAllowed : SubjectPublicKeyInfo → Prop

/- RFC text (verbatim):
RFC 3279 2.2.1:
   The signature algorithm with MD5 and the RSA encryption algorithm is
   defined in PKCS #1 [RFC 2313].  As defined in PKCS #1 [RFC 2313], the
   ASN.1 OID used to identify this signature algorithm is:

      md5WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 4  }
-/
/-- md5WithRSAEncryption, 1.2.840.113549.1.1.4. -/
def md5WithRSAEncryption : Oid := ⟨[1, 2, 840, 113549, 1, 1, 4]⟩

/- RFC text (verbatim):
RFC 3279 2.2.1:
   The ASN.1 object identifier used to identify this signature algorithm
   is:

      sha-1WithRSAEncryption OBJECT IDENTIFIER  ::=  {
          iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1)
          pkcs-1(1) 5  }
-/
/-- sha-1WithRSAEncryption, 1.2.840.113549.1.1.5. -/
def sha1WithRSAEncryption : Oid := ⟨[1, 2, 840, 113549, 1, 1, 5]⟩

/- RFC text (verbatim):
RFC 3279 2.2.2:
   The Digital Signature Algorithm (DSA) is defined in the Digital
   Signature Standard (DSS).  DSA was developed by the U.S. Government,
   and DSA is used in conjunction with the SHA-1 one-way hash function.
   DSA is fully described in [FIPS 186].  The ASN.1 OID used to identify
   this signature algorithm is:

      id-dsa-with-sha1 OBJECT IDENTIFIER ::=  {
           iso(1) member-body(2) us(840) x9-57 (10040)
           x9cm(4) 3 }
-/
/-- id-dsa-with-sha1, 1.2.840.10040.4.3. -/
def dsaWithSha1 : Oid := ⟨[1, 2, 840, 10040, 4, 3]⟩

/- RFC text (verbatim):
RFC 3279 2.2.3:
      ansi-X9-62  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) us(840) 10045 }

      id-ecSigType OBJECT IDENTIFIER  ::=  {
           ansi-X9-62 signatures(4) }

   ECDSA is used in conjunction with the SHA-1 one-way hash function.
   The ASN.1 object identifier used to identify ECDSA with SHA-1 is:

      ecdsa-with-SHA1  OBJECT IDENTIFIER ::= {
           id-ecSigType 1 }
-/
/-- ecdsa-with-SHA1, 1.2.840.10045.4.1. -/
def ecdsaWithSha1 : Oid := ⟨[1, 2, 840, 10045, 4, 1]⟩

/- RFC text (verbatim):
RFC 3279 2.2.1:
      md5  OBJECT IDENTIFIER ::= {
           iso(1) member-body(2) US(840) rsadsi(113549)
           digestAlgorithm(2) 5 }
-/
/-- md5, 1.2.840.113549.2.5. -/
def md5Oid : Oid := ⟨[1, 2, 840, 113549, 2, 5]⟩

/- RFC text (verbatim):
RFC 3279 2.2.1:
      id-sha1  OBJECT IDENTIFIER ::= {
           iso(1) identified-organization(3) oiw(14) secsig(3)
           algorithms(2) 26 }
-/
/-- id-sha1, 1.3.14.3.2.26. -/
def sha1Oid : Oid := ⟨[1, 3, 14, 3, 2, 26]⟩

/- RFC text (verbatim):
RFC 4055 2.2:
   MGF1 is identified by the following object identifier:

      id-mgf1  OBJECT IDENTIFIER  ::=  { pkcs-1 8 }

RFC 4055 6:
      pkcs-1  OBJECT IDENTIFIER  ::=  { iso(1) member-body(2)
                              us(840) rsadsi(113549) pkcs(1) 1 }
-/
/-- id-mgf1, 1.2.840.113549.1.1.8. -/
def mgf1Oid : Oid := ⟨[1, 2, 840, 113549, 1, 1, 8]⟩

/- RFC text (verbatim):
RFC 4055 3.1:
      id-RSASSA-PSS  OBJECT IDENTIFIER  ::=  { pkcs-1 10 }

RFC 4055 6:
      pkcs-1  OBJECT IDENTIFIER  ::=  { iso(1) member-body(2)
                              us(840) rsadsi(113549) pkcs(1) 1 }
-/
/-- id-RSASSA-PSS, 1.2.840.113549.1.1.10. -/
def rsassaPssOid : Oid := ⟨[1, 2, 840, 113549, 1, 1, 10]⟩

/- RFC text (verbatim):
RFC 4055 3.1:
   When RSASSA-PSS is used in an AlgorithmIdentifier, the parameters
   MUST employ the RSASSA-PSS-params syntax.  The parameters may be
   either absent or present when used as subject public key information.
   The parameters MUST be present when used in the algorithm identifier
   associated with a signature value.

RFC 4055 3.1:
      RSASSA-PSS-params  ::=  SEQUENCE  {
         hashAlgorithm      [0] HashAlgorithm DEFAULT
                                   sha1Identifier,
         maskGenAlgorithm   [1] MaskGenAlgorithm DEFAULT
                                   mgf1SHA1Identifier,
         saltLength         [2] INTEGER DEFAULT 20,
         trailerField       [3] INTEGER DEFAULT 1  }

RFC 4055 3.1:
      hashAlgorithm

         The hashAlgorithm field identifies the hash function.  It MUST
         be one of the algorithm identifiers listed in Section 2.1, and
         the default hash function is SHA-1.  Implementations MUST
         support SHA-1 and MAY support any of the other one-way hash
         functions listed in Section 2.1.  Implementations that perform
         signature generation MUST omit the hashAlgorithm field when
         SHA-1 is used, indicating that the default algorithm was used.
         Implementations that perform signature validation MUST
         recognize both the sha1Identifier algorithm identifier and an
         absent hashAlgorithm field as an indication that SHA-1 was
         used.

RFC 4055 3.1:
      maskGenAlgorithm

         The maskGenAlgorithm field identifies the mask generation
         function.  The default mask generation function is MGF1 with
         SHA-1.  For MGF1, it is strongly RECOMMENDED that the
         underlying hash function be the same as the one identified by
         hashAlgorithm.  Implementations MUST support MGF1.  MGF1
         requires a one-way hash function that is identified in the
         parameters field of the MGF1 algorithm identifier.
         Implementations MUST support SHA-1 and MAY support any of the
         other one-way hash functions listed in section Section 2.1.
         The MGF1 algorithm identifier is comprised of the id-mgf1
         object identifier and a parameter that contains the algorithm
         identifier of the one-way hash function employed with MGF1.
         The SHA-1 algorithm identifier is comprised of the id-sha1
         object identifier and an (optional) parameter of NULL.

RFC 4055 2.2:
   The parameters field associated with id-mgf1 MUST have a
   hashAlgorithm value which identifies the hash function being used
   with MGF1.  This value MUST be sha1Identifier, sha224Identifier,
   sha256Identifier, sha384Identifier, or sha512Identifier, as specified
   in Section 2.1.  Implementations MUST support the default value,
   sha1Identifier, and MAY support the other four values.
-/
/-- RSASSA-PSS parameters `params` that use the one-way hash `hash`, as
the hash function (`hashAlgorithm`, SHA-1 when absent) or as MGF1's hash
(`maskGenAlgorithm`, MGF1 with SHA-1 when absent). -/
def PssParametersUseHash (hash : Oid) (params : Option Node) : Prop :=
  ∃ fields, params = some (seqDer fields) ∧
    (((∀ f ∈ fields, f.tag ≠ Tag.ctx 0) ∧ hash = sha1Oid) ∨
      (∃ p, Node.cons (Tag.ctx 0) [(AlgorithmIdentifier.mk hash p).der] ∈ fields) ∨
      ((∀ f ∈ fields, f.tag ≠ Tag.ctx 1) ∧ hash = sha1Oid) ∨
      (∃ p, Node.cons (Tag.ctx 1)
        [(AlgorithmIdentifier.mk mgf1Oid (some (AlgorithmIdentifier.mk hash p).der)).der] ∈ fields))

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

RFC 3279 2.2.1:
   The RSA algorithm is named for its inventors: Rivest, Shamir, and
   Adleman.  This profile includes three signature algorithms based on
   the RSA asymmetric encryption algorithm.  The signature algorithms
   combine RSA with either the MD2, MD5, or the SHA-1 one-way hash
   functions.

RFC 3279 2.2.2:
   The Digital Signature Algorithm (DSA) is defined in the Digital
   Signature Standard (DSS).  DSA was developed by the U.S. Government,
   and DSA is used in conjunction with the SHA-1 one-way hash function.

RFC 3279 2.2.3:
   ECDSA is used in conjunction with the SHA-1 one-way hash function.
   The ASN.1 object identifier used to identify ECDSA with SHA-1 is:
-/
/-- §4.4.2.4: a certificate signature algorithm "using an MD5 hash"
(RFC 8446 §4.4.2.4) (`hash = md5Oid`) or "using a SHA-1 hash"
(RFC 8446 §4.4.2.4) (`hash = sha1Oid`): the RSA,
DSA and ECDSA signature algorithms of RFC 3279 built on that hash, and
RSASSA-PSS (RFC 4055) with that hash in its parameters. -/
def UsesHash (hash : Oid) (alg : AlgorithmIdentifier) : Prop :=
  (hash = md5Oid ∧ alg.algorithm = md5WithRSAEncryption) ∨
  (hash = sha1Oid ∧
    (alg.algorithm = sha1WithRSAEncryption ∨ alg.algorithm = dsaWithSha1 ∨
      alg.algorithm = ecdsaWithSha1)) ∨
  (alg.algorithm = rsassaPssOid ∧ PssParametersUseHash hash alg.parameters)

/- RFC text (verbatim):
RFC 5280 3.2:
   the two CAs.  Self-issued certificates are CA certificates in which
   the issuer and subject are the same entity.  Self-issued certificates
   are generated to support changes in policy or operations.  Self-
   signed certificates are self-issued certificates where the digital
   signature may be verified by the public key bound into the
   certificate.  Self-signed certificates are used to convey a public
   key for use to begin certification paths.  End entity certificates
-/
/-- A self-signed certificate: self-issued, with a signature verified by
the public key bound into the certificate. -/
def SelfSigned (cfg : Path.Config) (cert : Parsed) : Prop :=
  cert.SelfIssued cfg.nameMatching ∧
    cfg.signature cert.cert.signatureAlgorithm cert.tbs.subjectPublicKeyInfo
      cert.tbs.der.encode cert.cert.signatureValue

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
/-- Validating `path` needs a signature algorithm using `hash`: a
certificate of the path that is not self-signed is signed with one. The
trust anchor is not a certificate of the path (`Candidate.certificates`). -/
def NeedsHash (cfg : Path.Config) (hash : Oid) (path : Candidate) : Prop :=
  ∃ cert ∈ path.certificates, ¬ SelfSigned cfg cert ∧ UsesHash hash cert.cert.signatureAlgorithm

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

RFC 8446 4.4.2.2:
   -  The certificate MUST allow the key to be used for signing (i.e.,
      the digitalSignature bit MUST be set if the Key Usage extension is
      present) with a signature scheme indicated in the client's
      "signature_algorithms"/"signature_algorithms_cert" extensions (see
      Section 4.2.3).

RFC 9525 6.2:
   If the reference identifier produces a domain name, the client MUST
   match the DNS name; see Section 6.3.  If the reference identifier
   produces an IP address, the client MUST match the IP address; see
   Section 6.4.  If an application service type is present, it MUST also
   match the service type; see Section 6.5.

RFC 9525 6.6:
   If the client has found a presented identifier that matches a
   reference identifier, then the service identity check has succeeded.
   In this case, the client MUST use the matched reference identifier as
   the validated identity of the application service.
-/
/-- A path that authenticates the peer: selected from the trust store and
the received `cert_data` list `entries`, with the first entry its target,
validated by X.509 path processing at the validation time, and with a
target that matches `peer`'s reference identifier and allows signing. -/
def AuthenticatedPath (v : CertificateValidation) (peer : Peer) (entries : List Bytes)
    (path : Candidate) : Prop :=
  ∃ anchor result, SelectedPath v.store entries anchor path ∧
    Validates v.config anchor v.time path result ∧
    peer.matches v.ucd path.target ∧ signingAllowed peer path.target

/- RFC text (verbatim):
RFC 8446 Appendix C.2:
   Applications SHOULD also enforce minimum and maximum key sizes.  For
   example, certification paths containing keys or signatures weaker
   than 2048-bit RSA or 224-bit ECDSA are not appropriate for secure
   applications.
-/
/-- Every subject public key of the path's certificates has a size the
application allows. -/
def KeySizesOk (v : CertificateValidation) (path : Candidate) : Prop :=
  ∀ cert ∈ path.certificates, v.keySizeAllowed cert.tbs.subjectPublicKeyInfo

/- RFC text (verbatim):
RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.

RFC 8446 4.4.2.4:
   Any endpoint receiving any certificate which it would need to
   validate using any signature algorithm using an MD5 hash MUST abort
   the handshake with a "bad_certificate" alert.  SHA-1 is deprecated,
   and it is RECOMMENDED that any endpoint receiving any certificate
   which it would need to validate using any signature algorithm using a
   SHA-1 hash abort the handshake with a "bad_certificate" alert.  For
   clarity, this means that endpoints can accept these algorithms for
   certificates that are self-signed or are trust anchors.

RFC 8446 4.4.2.2:
   If the client cannot construct an acceptable chain using the provided
   certificates and decides to abort the handshake, then it MUST abort
   the handshake with an appropriate certificate-related alert (by
   default, "unsupported_certificate"; see Section 6.2 for more
   information).
-/
/-- The `ChainResult` of the received `cert_data` list `entries`:
`acceptable` when a path authenticates the peer without MD5 or SHA-1 and
with key sizes the application allows (Appendix C.2); otherwise
`keySizeOutOfRange` when one authenticates it without MD5 or SHA-1;
otherwise `needsSha1` when one authenticates it without MD5; otherwise
`needsMd5` when a path the endpoint could select needs MD5; otherwise
`unacceptable`. -/
def ChainResultOk (v : CertificateValidation) (peer : Peer) (entries : List Bytes) :
    ChainResult → Prop
  | .acceptable =>
    ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path ∧
      KeySizesOk v path
  | .keySizeOutOfRange =>
    (¬ ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path ∧
      KeySizesOk v path) ∧
    ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path
  | .needsSha1 =>
    (¬ ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path) ∧
    ∃ path, AuthenticatedPath v peer entries path ∧ ¬ NeedsHash v.config md5Oid path
  | .needsMd5 =>
    (¬ ∃ path, AuthenticatedPath v peer entries path ∧ ¬ NeedsHash v.config md5Oid path) ∧
    ∃ anchor path, SelectedPath v.store entries anchor path ∧ NeedsHash v.config md5Oid path
  | .unacceptable =>
    (¬ ∃ path, AuthenticatedPath v peer entries path ∧ ¬ NeedsHash v.config md5Oid path) ∧
    ¬ ∃ anchor path, SelectedPath v.store entries anchor path ∧ NeedsHash v.config md5Oid path

/- RFC text (verbatim):
RFC 8446 4.4.2.4:
   In general, detailed certificate validation procedures are out of
   scope for TLS (see [RFC5280]).  This section provides TLS-specific
   requirements.

RFC 9525 6.1.1:
   The client MUST construct a list of acceptable reference identifiers
   and MUST do so independently of the identifiers presented by the
   server.
-/
/-- The X.509 chain results of the endpoint's environment (`env`, local
side `localServer`) are those `ChainResultOk` fixes. A client checks the
server's certificates against its reference identifier; a server checks
a client's certificates for client authentication (`Peer.client`). -/
def ChainResultBound (v : CertificateValidation) (localServer : Bool)
    (env : HandshakeEnvironment) : Prop :=
  ∀ c : Certificate,
    ChainResultOk v (if localServer then .client else v.reference.toPeer)
      (c.certificateList.map (·.certData)) (env.chainResult CertificateType.x509 c)

/- RFC text (verbatim):
RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
-/
/-- §4.6.1: the client's test of whether a server name is valid for the
server certificate of the original session (`certificateValidForName`)
holds only when the certificate matches the name as a DNS-ID reference
identifier. -/
def ResumptionNameBound (v : CertificateValidation) (pol : ClientPolicy) : Prop :=
  ∀ (cert host : Bytes), pol.certificateValidForName cert (some host) →
    SavedDnsIdentity v.ucd v.config.recognition [cert] host

/- No RFC rule: every received list has a chain result -/
/- RFC text (verbatim):
RFC 9525 6.6:
   If the client has found a presented identifier that matches a
   reference identifier, then the service identity check has succeeded.
   In this case, the client MUST use the matched reference identifier as
   the validated identity of the application service.

RFC 9525 6.1.1:
   The client MUST construct a list of acceptable reference identifiers
   and MUST do so independently of the identifiers presented by the
   server.
-/
/-- RFC 9525 §6.6: the validated identity of the application service that
a client uses, given the server's `cert_data` list `entries`: when the
server's certificate (the first entry) presents an identifier matching the
reference identifier, the validated identity is that reference
identifier; an identity the client uses as validated is always a matched
reference identifier. `validated` is the client's output (`none` when it
uses no validated identity). -/
def ValidatedIdentityOk (v : CertificateValidation) (entries : List Bytes)
    (validated : Option ReferenceIdentifier) : Prop :=
  let matched := ∃ leaf rest, entries = leaf.encode :: rest ∧
    leaf.Valid v.config.recognition ∧ v.reference.toPeer.matches v.ucd leaf
  (matched → validated = some v.reference) ∧
  (∀ identity, validated = some identity → matched ∧ identity = v.reference)

theorem chainResultOk_exists (v : CertificateValidation) (peer : Peer) (entries : List Bytes) :
    ∃ r, ChainResultOk v peer entries r := by
  by_cases hK : ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path ∧
      KeySizesOk v path
  · exact ⟨.acceptable, hK⟩
  by_cases hA : ∃ path, AuthenticatedPath v peer entries path ∧
      ¬ NeedsHash v.config md5Oid path ∧ ¬ NeedsHash v.config sha1Oid path
  · exact ⟨.keySizeOutOfRange, hK, hA⟩
  by_cases hB : ∃ path, AuthenticatedPath v peer entries path ∧ ¬ NeedsHash v.config md5Oid path
  · exact ⟨.needsSha1, hA, hB⟩
  by_cases hM : ∃ anchor path, SelectedPath v.store entries anchor path ∧
      NeedsHash v.config md5Oid path
  · exact ⟨.needsMd5, hB, hM⟩
  · exact ⟨.unacceptable, hB, hM⟩

/- No RFC rule: a received list has only one chain result -/
theorem chainResultOk_unique {v : CertificateValidation} {peer : Peer} {entries : List Bytes}
    {r r' : ChainResult} (h : ChainResultOk v peer entries r)
    (h' : ChainResultOk v peer entries r') : r = r' := by
  cases r <;> cases r' <;> simp only [ChainResultOk] at h h'
  case keySizeOutOfRange.unacceptable | keySizeOutOfRange.needsMd5 =>
    obtain ⟨p, a, m, _⟩ := h.2
    exact absurd ⟨p, a, m⟩ h'.1
  case unacceptable.keySizeOutOfRange | needsMd5.keySizeOutOfRange =>
    obtain ⟨p, a, m, _⟩ := h'.2
    exact absurd ⟨p, a, m⟩ h.1
  all_goals first
    | rfl
    | (exfalso; aesop)

/- No RFC rule: an acceptable result means the X.509 contract for TLS holds -/
theorem authenticated_of_acceptable {v : CertificateValidation} {peer : Peer}
    {entries : List Bytes} (h : ChainResultOk v peer entries .acceptable) :
    ∃ result, Authenticated v.ucd v.config v.store v.time peer entries result := by
  obtain ⟨path, ⟨anchor, result, selected, validates, identity, signing⟩, _⟩ := h
  exact ⟨result, anchor, path, selected, validates, identity, signing⟩

end Tls
