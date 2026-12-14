import X509.Spec.ProtoSpec.CertCore

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 4.1:
  TBSCertificate  ::=  SEQUENCE  {
       version         [0]  EXPLICIT Version DEFAULT v1,
       serialNumber         CertificateSerialNumber,
       signature            AlgorithmIdentifier,
       issuer               Name,
       validity             Validity,
       subject              Name,
       subjectPublicKeyInfo SubjectPublicKeyInfo,
       issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       extensions      [3]  EXPLICIT Extensions OPTIONAL
                            -- If present, version MUST be v3
       }

RFC 5280 4.1:
  Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

RFC 5280 4.1:
  CertificateSerialNumber  ::=  INTEGER

RFC 5280 4.1:
  UniqueIdentifier  ::=  BIT STRING

RFC 5280 4.1:
  Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

RFC 5280 4.1.2:
  The sequence TBSCertificate contains information associated with the
  subject of the certificate and the CA that issued it.  Every
  TBSCertificate contains the names of the subject and issuer, a public
  key associated with the subject, a validity period, a version number,
  and a serial number; some MAY contain optional unique identifier
  fields.  The remainder of this section describes the syntax and
  semantics of these fields.  A TBSCertificate usually includes
  extensions.  Extensions for the Internet PKI are described in Section
  4.2.
-/
/-- TBSCertificate (4.1, 4.1.2). `version` is the INTEGER value (v1 = 0,
v2 = 1, v3 = 2); [0] EXPLICIT Version DEFAULT v1, so DER omits it when 0. -/
structure TBSCertificate where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    TBSCertificate  ::=  SEQUENCE  {
         version         [0]  EXPLICIT Version DEFAULT v1,
         serialNumber         CertificateSerialNumber,
         signature            AlgorithmIdentifier,
         issuer               Name,
         validity             Validity,
         subject              Name,
         subjectPublicKeyInfo SubjectPublicKeyInfo,
         issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         extensions      [3]  EXPLICIT Extensions OPTIONAL
                              -- If present, version MUST be v3
         }

  RFC 5280 4.1:
    Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

  RFC 5280 4.1.2.1:
    This field describes the version of the encoded certificate.  When
    extensions are used, as expected in this profile, version MUST be 3
    (value is 2).  If no extensions are present, but a UniqueIdentifier
    is present, the version SHOULD be 2 (value is 1); however, the
    version MAY be 3.  If only basic fields are present, the version
    SHOULD be 1 (the value is omitted from the certificate as the default
    value); however, the version MAY be 2 or 3.

  RFC 5280 4.1.2.1:
    Implementations SHOULD be prepared to accept any version certificate.
    At a minimum, conforming implementations MUST recognize version 3
    certificates.
  -/
  version : Int
  /- RFC text (verbatim):
  RFC 5280 4.1:
    CertificateSerialNumber  ::=  INTEGER

  RFC 5280 4.1.2.2:
    The serial number MUST be a positive integer assigned by the CA to
    each certificate.  It MUST be unique for each certificate issued by a
    given CA (i.e., the issuer name and serial number identify a unique
    certificate).  CAs MUST force the serialNumber to be a non-negative
    integer.

  RFC 5280 4.1.2.2:
    Given the uniqueness requirements above, serial numbers can be
    expected to contain long integers.  Certificate users MUST be able to
    handle serialNumber values up to 20 octets.  Conforming CAs MUST NOT
    use serialNumber values longer than 20 octets.
  -/
  serialNumber : Int
  /- RFC text (verbatim):
  RFC 5280 4.1.2.3:
    This field contains the algorithm identifier for the algorithm used
    by the CA to sign the certificate.

  RFC 5280 4.1.2.3:
    This field MUST contain the same algorithm identifier as the
    signatureAlgorithm field in the sequence Certificate (Section
    4.1.1.2).  The contents of the optional parameters field will vary
    according to the algorithm identified.  [RFC3279], [RFC4055], and
    [RFC4491] list supported signature algorithms, but other signature
    algorithms MAY also be supported.
  -/
  signature : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
    The issuer field identifies the entity that has signed and issued the
    certificate.  The issuer field MUST contain a non-empty distinguished
    name (DN).  The issuer field is defined as the X.501 type Name
    [X.501].  Name is defined by the following ASN.1 structures:
  -/
  issuer : DName
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
    The certificate validity period is the time interval during which the
    CA warrants that it will maintain information about the status of the
    certificate.  The field is represented as a SEQUENCE of two dates:
    the date on which the certificate validity period begins (notBefore)
    and the date on which the certificate validity period ends
    (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
    GeneralizedTime.
  -/
  validity : Validity
  /- RFC text (verbatim):
  RFC 5280 4.1.2.6:
    The subject field identifies the entity associated with the public
    key stored in the subject public key field.  The subject name MAY be
    carried in the subject field and/or the subjectAltName extension.  If
    the subject is a CA (e.g., the basic constraints extension, as
    discussed in Section 4.2.1.9, is present and the value of cA is
    TRUE), then the subject field MUST be populated with a non-empty
    distinguished name matching the contents of the issuer field (Section
    4.1.2.4) in all certificates issued by the subject CA.  If the
    subject is a CRL issuer (e.g., the key usage extension, as discussed
    in Section 4.2.1.3, is present and the value of cRLSign is TRUE),
    then the subject field MUST be populated with a non-empty
    distinguished name matching the contents of the issuer field (Section
    5.1.2.3) in all CRLs issued by the subject CRL issuer.  If subject
    naming information is present only in the subjectAltName extension
    (e.g., a key bound only to an email address or URI), then the subject
    name MUST be an empty sequence and the subjectAltName extension MUST
    be critical.

  RFC 5280 4.1.2.6:
    The subject field is defined as the X.501 type Name.  Implementation
    requirements for this field are those defined for the issuer field
    (Section 4.1.2.4).  Implementations of this specification MUST be
    prepared to receive subject names containing the attribute types
    required for the issuer field.  Implementations of this specification
    SHOULD be prepared to receive subject names containing the
    recommended attribute types for the issuer field.  The syntax and
    associated object identifiers (OIDs) for these attribute types are
    provided in the ASN.1 modules in Appendix A.  Implementations of this
    specification MAY use the comparison rules in Section 7.1 to process
    unfamiliar attribute types (i.e., for name chaining) whose attribute
    values use one of the encoding options from DirectoryString.  Binary
    comparison should be used when unfamiliar attribute types include
    attribute values with encoding options other than those found in
    DirectoryString.  This allows implementations to process certificates
    with unfamiliar attributes in the subject name.
  -/
  subject : DName
  /- RFC text (verbatim):
  RFC 5280 4.1.2.7:
    This field is used to carry the public key and identify the algorithm
    with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
    algorithm is identified using the AlgorithmIdentifier structure
    specified in Section 4.1.1.2.  The object identifiers for the
    supported algorithms and the methods for encoding the public key
    materials (public key and parameters) are specified in [RFC3279],
    [RFC4055], and [RFC4491].
  -/
  subjectPublicKeyInfo : SubjectPublicKeyInfo
  /- RFC text (verbatim):
  RFC 5280 4.1:
    TBSCertificate  ::=  SEQUENCE  {
         version         [0]  EXPLICIT Version DEFAULT v1,
         serialNumber         CertificateSerialNumber,
         signature            AlgorithmIdentifier,
         issuer               Name,
         validity             Validity,
         subject              Name,
         subjectPublicKeyInfo SubjectPublicKeyInfo,
         issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         extensions      [3]  EXPLICIT Extensions OPTIONAL
                              -- If present, version MUST be v3
         }

  RFC 5280 4.1:
    UniqueIdentifier  ::=  BIT STRING

  RFC 5280 4.1.2.8:
    These fields MUST only appear if the version is 2 or 3 (Section
    4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
    subject and issuer unique identifiers are present in the certificate
    to handle the possibility of reuse of subject and/or issuer names
    over time.  This profile RECOMMENDS that names not be reused for
    different entities and that Internet certificates not make use of
    unique identifiers.  CAs conforming to this profile MUST NOT generate
    certificates with unique identifiers.  Applications conforming to
    this profile SHOULD be capable of parsing certificates that include
    unique identifiers, but there are no processing requirements
    associated with the unique identifiers.
  -/
  issuerUniqueID : Option (List Bool)
  /- RFC text (verbatim):
  RFC 5280 4.1:
    TBSCertificate  ::=  SEQUENCE  {
         version         [0]  EXPLICIT Version DEFAULT v1,
         serialNumber         CertificateSerialNumber,
         signature            AlgorithmIdentifier,
         issuer               Name,
         validity             Validity,
         subject              Name,
         subjectPublicKeyInfo SubjectPublicKeyInfo,
         issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                              -- If present, version MUST be v2 or v3
         extensions      [3]  EXPLICIT Extensions OPTIONAL
                              -- If present, version MUST be v3
         }

  RFC 5280 4.1:
    UniqueIdentifier  ::=  BIT STRING

  RFC 5280 4.1.2.8:
    These fields MUST only appear if the version is 2 or 3 (Section
    4.1.2.1).  These fields MUST NOT appear if the version is 1.  The
    subject and issuer unique identifiers are present in the certificate
    to handle the possibility of reuse of subject and/or issuer names
    over time.  This profile RECOMMENDS that names not be reused for
    different entities and that Internet certificates not make use of
    unique identifiers.  CAs conforming to this profile MUST NOT generate
    certificates with unique identifiers.  Applications conforming to
    this profile SHOULD be capable of parsing certificates that include
    unique identifiers, but there are no processing requirements
    associated with the unique identifiers.
  -/
  subjectUniqueID : Option (List Bool)
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

  RFC 5280 4.1.2.9:
    This field MUST only appear if the version is 3 (Section 4.1.2.1).
    If present, this field is a SEQUENCE of one or more certificate
    extensions.  The format and content of certificate extensions in the
    Internet PKI are defined in Section 4.2.
  -/
  extensions : Option (List Extension)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  TBSCertificate  ::=  SEQUENCE  {
       version         [0]  EXPLICIT Version DEFAULT v1,
       serialNumber         CertificateSerialNumber,
       signature            AlgorithmIdentifier,
       issuer               Name,
       validity             Validity,
       subject              Name,
       subjectPublicKeyInfo SubjectPublicKeyInfo,
       issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       extensions      [3]  EXPLICIT Extensions OPTIONAL
                            -- If present, version MUST be v3
       }

RFC 5280 4.1:
  Version  ::=  INTEGER  {  v1(0), v2(1), v3(2)  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
def TBSCertificate.der (t : TBSCertificate) : Node :=
  seqDer (
    (if t.version = 0 then [] else [.cons (Tag.ctx 0) [intDer t.version]]) ++
    [intDer t.serialNumber, t.signature.der, t.issuer.der, t.validity.der, t.subject.der,
      t.subjectPublicKeyInfo.der] ++
    optDer t.issuerUniqueID (fun b => .prim (Tag.ctx 1) (bitContent b)) ++
    optDer t.subjectUniqueID (fun b => .prim (Tag.ctx 2) (bitContent b)) ++
    optDer t.extensions (fun es => .cons (Tag.ctx 3) [seqDer (es.map Extension.der)]))

/- RFC text (verbatim):
RFC 5280 4.1:
  Certificate  ::=  SEQUENCE  {
       tbsCertificate       TBSCertificate,
       signatureAlgorithm   AlgorithmIdentifier,
       signatureValue       BIT STRING  }

RFC 5280 4.1.1:
  The Certificate is a SEQUENCE of three required fields.  The fields
  are described in detail in the following subsections.
-/
/-- Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue } -/
structure Certificate where
  /- RFC text (verbatim):
  RFC 5280 4.1.1.1:
    The field contains the names of the subject and issuer, a public key
    associated with the subject, a validity period, and other associated
    information.  The fields are described in detail in Section 4.1.2;
    the tbsCertificate usually includes extensions, which are described
    in Section 4.2.
  -/
  tbsCertificate : TBSCertificate
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
    The signatureAlgorithm field contains the identifier for the
    cryptographic algorithm used by the CA to sign this certificate.
    [RFC3279], [RFC4055], and [RFC4491] list supported signature
    algorithms, but other signature algorithms MAY also be supported.

  RFC 5280 4.1.1.2:
    This field MUST contain the same algorithm identifier as the
    signature field in the sequence tbsCertificate (Section 4.1.2.3).
  -/
  signatureAlgorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.1.1.3:
    The signatureValue field contains a digital signature computed upon
    the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
    tbsCertificate is used as the input to the signature function.  This
    signature value is encoded as a BIT STRING and included in the
    signature field.  The details of this process are specified for each
    of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
  -/
  signatureValue : List Bool
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Certificate  ::=  SEQUENCE  {
       tbsCertificate       TBSCertificate,
       signatureAlgorithm   AlgorithmIdentifier,
       signatureValue       BIT STRING  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.1.1.3:
  The signatureValue field contains a digital signature computed upon
  the ASN.1 DER encoded tbsCertificate.  The ASN.1 DER encoded
  tbsCertificate is used as the input to the signature function.  This
  signature value is encoded as a BIT STRING and included in the
  signature field.  The details of this process are specified for each
  of the algorithms listed in [RFC3279], [RFC4055], and [RFC4491].
-/
-- Also ITU-T X.690 clause 10 and clause 11 (not an RFC; its text is not quoted here).
def Certificate.der (c : Certificate) : Node :=
  seqDer [c.tbsCertificate.der, c.signatureAlgorithm.der, bitsDer c.signatureValue]

/- RFC text (verbatim):
RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.

RFC 5280 4.1:
  Certificate  ::=  SEQUENCE  {
       tbsCertificate       TBSCertificate,
       signatureAlgorithm   AlgorithmIdentifier,
       signatureValue       BIT STRING  }

RFC 5280 4.1:
  TBSCertificate  ::=  SEQUENCE  {
       version         [0]  EXPLICIT Version DEFAULT v1,
       serialNumber         CertificateSerialNumber,
       signature            AlgorithmIdentifier,
       issuer               Name,
       validity             Validity,
       subject              Name,
       subjectPublicKeyInfo SubjectPublicKeyInfo,
       issuerUniqueID  [1]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       subjectUniqueID [2]  IMPLICIT UniqueIdentifier OPTIONAL,
                            -- If present, version MUST be v2 or v3
       extensions      [3]  EXPLICIT Extensions OPTIONAL
                            -- If present, version MUST be v3
       }

RFC 5280 4.1:
  Extensions  ::=  SEQUENCE SIZE (1..MAX) OF Extension

RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue

RFC 5280 4.1.2.5.1:
  For the purposes of this profile, UTCTime values MUST be expressed in
  Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
  YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
  systems MUST interpret the year field (YY) as follows:

     Where YY is greater than or equal to 50, the year SHALL be
     interpreted as 19YY; and

     Where YY is less than 50, the year SHALL be interpreted as 20YY.

RFC 5280 4.1.2.5.2:
  For the purposes of this profile, GeneralizedTime values MUST be
  expressed in Greenwich Mean Time (Zulu) and MUST include seconds
  (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
  is zero.  GeneralizedTime values MUST NOT include fractional seconds.
-/
-- Also ITU-T X.690 clause 10 and clause 11 (not an RFC; its text is not quoted here).
/-- The value constraints of the ASN.1 types that the encoding itself does
not carry: valid OIDs, SIZE (1..MAX) on Extensions, the SET OF order of each
RDN, the time ranges, and DER well-formedness of every TLV (which covers the
open-type contents and string repertoires). -/
def Certificate.Syntax (c : Certificate) : Prop :=
  let t := c.tbsCertificate
  t.signature.algorithm.valid ∧ c.signatureAlgorithm.algorithm.valid ∧
  t.subjectPublicKeyInfo.algorithm.algorithm.valid ∧
  t.issuer.Syntax ∧ t.subject.Syntax ∧
  t.validity.notBefore.Syntax ∧ t.validity.notAfter.Syntax ∧
  (∀ es, t.extensions = some es → es ≠ [] ∧ ∀ e ∈ es, e.extnID.valid) ∧
  c.der.IsDer held

end

end X509Spec
