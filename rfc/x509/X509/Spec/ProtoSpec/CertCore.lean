import X509.Spec.ProtoSpec.LdapFilter

namespace X509Spec

open Classical

noncomputable section

/-! ## Part 3. Certificate structure (RFC 5280 4.1, Appendix A.1) -/

/- RFC text (verbatim):
RFC 5280 4.1.1.2:
  An algorithm identifier is defined by the following ASN.1 structure:

  AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm               OBJECT IDENTIFIER,
       parameters              ANY DEFINED BY algorithm OPTIONAL  }

RFC 5280 4.1.1.2:
  The algorithm identifier is used to identify a cryptographic
  algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
  (such as DSA with SHA-1).  The contents of the optional parameters
  field will vary according to the algorithm identified.

RFC 5280 Appendix A.1:
  AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm               OBJECT IDENTIFIER,
       parameters              ANY DEFINED BY algorithm OPTIONAL  }
                                  -- contains a value of the type
                                  -- registered for use with the
                                  -- algorithm object identifier value
-/
/-- AlgorithmIdentifier (4.1.1.2): parameters are ANY DEFINED BY algorithm. -/
structure AlgorithmIdentifier where
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
    The algorithm identifier is used to identify a cryptographic
    algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
    (such as DSA with SHA-1).  The contents of the optional parameters
    field will vary according to the algorithm identified.
  -/
  algorithm : Oid
  /- RFC text (verbatim):
  RFC 5280 4.1.1.2:
    An algorithm identifier is defined by the following ASN.1 structure:

    AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm               OBJECT IDENTIFIER,
         parameters              ANY DEFINED BY algorithm OPTIONAL  }

  RFC 5280 4.1.1.2:
    The algorithm identifier is used to identify a cryptographic
    algorithm.  The OBJECT IDENTIFIER component identifies the algorithm
    (such as DSA with SHA-1).  The contents of the optional parameters
    field will vary according to the algorithm identified.

  RFC 5280 Appendix A.1:
    AlgorithmIdentifier  ::=  SEQUENCE  {
         algorithm               OBJECT IDENTIFIER,
         parameters              ANY DEFINED BY algorithm OPTIONAL  }
                                    -- contains a value of the type
                                    -- registered for use with the
                                    -- algorithm object identifier value
  -/
  parameters : Option Node
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1.1.2:
  An algorithm identifier is defined by the following ASN.1 structure:

  AlgorithmIdentifier  ::=  SEQUENCE  {
       algorithm               OBJECT IDENTIFIER,
       parameters              ANY DEFINED BY algorithm OPTIONAL  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def AlgorithmIdentifier.der (a : AlgorithmIdentifier) : Node :=
  seqDer ([oidDer a.algorithm] ++ optDer a.parameters id)

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  AttributeTypeAndValue ::= SEQUENCE {
    type     AttributeType,
    value    AttributeValue }

  AttributeType ::= OBJECT IDENTIFIER

  AttributeValue ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.1.2.4:
  The Name describes a hierarchical name composed of attributes, such
  as country name, and corresponding values, such as US.  The type of
  the component AttributeValue is determined by the AttributeType; in
  general it will be a DirectoryString.

RFC 5280 Appendix A.1:
  AttributeTypeAndValue   ::= SEQUENCE {
          type    AttributeType,
          value   AttributeValue }
-/
/-- AttributeTypeAndValue (4.1.2.4): the value is ANY DEFINED BY type. -/
structure ATV where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
    AttributeTypeAndValue ::= SEQUENCE {
      type     AttributeType,
      value    AttributeValue }

    AttributeType ::= OBJECT IDENTIFIER

    AttributeValue ::= ANY -- DEFINED BY AttributeType
  -/
  type : Oid
  /- RFC text (verbatim):
  RFC 5280 4.1.2.4:
    AttributeTypeAndValue ::= SEQUENCE {
      type     AttributeType,
      value    AttributeValue }

    AttributeType ::= OBJECT IDENTIFIER

    AttributeValue ::= ANY -- DEFINED BY AttributeType

  RFC 5280 4.1.2.4:
    The Name describes a hierarchical name composed of attributes, such
    as country name, and corresponding values, such as US.  The type of
    the component AttributeValue is determined by the AttributeType; in
    general it will be a DirectoryString.
  -/
  value : Node
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  AttributeTypeAndValue ::= SEQUENCE {
    type     AttributeType,
    value    AttributeValue }

  AttributeType ::= OBJECT IDENTIFIER

  AttributeValue ::= ANY -- DEFINED BY AttributeType

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def ATV.der (a : ATV) : Node := seqDer [oidDer a.type, a.value]

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
/-- RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue -/
abbrev RDN := List ATV

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  The issuer field identifies the entity that has signed and issued the
  certificate.  The issuer field MUST contain a non-empty distinguished
  name (DN).  The issuer field is defined as the X.501 type Name
  [X.501].  Name is defined by the following ASN.1 structures:

RFC 5280 4.1.2.4:
  Name ::= CHOICE { -- only one possibility for now --
    rdnSequence  RDNSequence }

RFC 5280 4.1.2.4:
  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

RFC 5280 Appendix A.1:
  Name ::= CHOICE { -- only one possibility for now --
        rdnSequence  RDNSequence }

  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

  DistinguishedName ::=   RDNSequence

  RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
/-- Name ::= CHOICE { rdnSequence RDNSequence } (4.1.2.4). -/
abbrev DName := List RDN

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
def rdnDer (r : RDN) : Node := setDer (r.map ATV.der)
/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  Name ::= CHOICE { -- only one possibility for now --
    rdnSequence  RDNSequence }

RFC 5280 4.1.2.4:
  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def DName.der (n : DName) : Node := seqDer (n.map rdnDer)

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue

RFC 5280 4.1.2.4:
  AttributeTypeAndValue ::= SEQUENCE {
    type     AttributeType,
    value    AttributeValue }

  AttributeType ::= OBJECT IDENTIFIER

  AttributeValue ::= ANY -- DEFINED BY AttributeType
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
def RDN.Syntax (r : RDN) : Prop :=
  r ≠ [] ∧ (∀ a ∈ r, a.type.valid) ∧ SetOfOrder .der (r.map ATV.der)

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  Name ::= CHOICE { -- only one possibility for now --
    rdnSequence  RDNSequence }

RFC 5280 4.1.2.4:
  RDNSequence ::= SEQUENCE OF RelativeDistinguishedName

RFC 5280 4.1.2.4:
  RelativeDistinguishedName ::=
    SET SIZE (1..MAX) OF AttributeTypeAndValue
-/
def DName.Syntax (n : DName) : Prop := ∀ r ∈ n, RDN.Syntax r

/- RFC text (verbatim):
RFC 5280 4.1:
  Time ::= CHOICE {
       utcTime        UTCTime,
       generalTime    GeneralizedTime }

RFC 5280 4.1.2.5:
  The certificate validity period is the time interval during which the
  CA warrants that it will maintain information about the status of the
  certificate.  The field is represented as a SEQUENCE of two dates:
  the date on which the certificate validity period begins (notBefore)
  and the date on which the certificate validity period ends
  (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
  GeneralizedTime.
-/
/-- Time ::= CHOICE { utcTime UTCTime, generalTime GeneralizedTime } -/
inductive Time where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Time ::= CHOICE {
         utcTime        UTCTime,
         generalTime    GeneralizedTime }

  RFC 5280 4.1.2.5.1:
    For the purposes of this profile, UTCTime values MUST be expressed in
    Greenwich Mean Time (Zulu) and MUST include seconds (i.e., times are
    YYMMDDHHMMSSZ), even where the number of seconds is zero.  Conforming
    systems MUST interpret the year field (YY) as follows:

       Where YY is greater than or equal to 50, the year SHALL be
       interpreted as 19YY; and

       Where YY is less than 50, the year SHALL be interpreted as 20YY.
  -/
  | utc (d : DateTime)
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Time ::= CHOICE {
         utcTime        UTCTime,
         generalTime    GeneralizedTime }

  RFC 5280 4.1.2.5.2:
    For the purposes of this profile, GeneralizedTime values MUST be
    expressed in Greenwich Mean Time (Zulu) and MUST include seconds
    (i.e., times are YYYYMMDDHHMMSSZ), even where the number of seconds
    is zero.  GeneralizedTime values MUST NOT include fractional seconds.
  -/
  | gen (d : DateTime)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Time ::= CHOICE {
       utcTime        UTCTime,
       generalTime    GeneralizedTime }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.7 and clause 11.8 (not an RFC; its text is not quoted here).
def Time.der : Time → Node
  | .utc d => .prim (Tag.univ 23) (utcContent d)
  | .gen d => .prim (Tag.univ 24) (genContent d)

/- RFC text (verbatim):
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
def Time.Syntax : Time → Prop
  | .utc d => UtcOk d
  | .gen d => DateTime.Valid d

/- No RFC rule: accessor for the date and time of either choice -/
def Time.dateTime : Time → DateTime
  | .utc d => d
  | .gen d => d

/- RFC text (verbatim):
RFC 5280 4.1:
  Validity ::= SEQUENCE {
       notBefore      Time,
       notAfter       Time }

RFC 5280 4.1.2.5:
  The certificate validity period is the time interval during which the
  CA warrants that it will maintain information about the status of the
  certificate.  The field is represented as a SEQUENCE of two dates:
  the date on which the certificate validity period begins (notBefore)
  and the date on which the certificate validity period ends
  (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
  GeneralizedTime.

RFC 5280 4.1.2.5:
  The validity period for a certificate is the period of time from
  notBefore through notAfter, inclusive.
-/
structure Validity where
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
    The certificate validity period is the time interval during which the
    CA warrants that it will maintain information about the status of the
    certificate.  The field is represented as a SEQUENCE of two dates:
    the date on which the certificate validity period begins (notBefore)
    and the date on which the certificate validity period ends
    (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
    GeneralizedTime.

  RFC 5280 4.1.2.5:
    The validity period for a certificate is the period of time from
    notBefore through notAfter, inclusive.
  -/
  notBefore : Time
  /- RFC text (verbatim):
  RFC 5280 4.1.2.5:
    The certificate validity period is the time interval during which the
    CA warrants that it will maintain information about the status of the
    certificate.  The field is represented as a SEQUENCE of two dates:
    the date on which the certificate validity period begins (notBefore)
    and the date on which the certificate validity period ends
    (notAfter).  Both notBefore and notAfter may be encoded as UTCTime or
    GeneralizedTime.

  RFC 5280 4.1.2.5:
    The validity period for a certificate is the period of time from
    notBefore through notAfter, inclusive.
  -/
  notAfter : Time
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Validity ::= SEQUENCE {
       notBefore      Time,
       notAfter       Time }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def Validity.der (v : Validity) : Node := seqDer [v.notBefore.der, v.notAfter.der]

/- RFC text (verbatim):
RFC 5280 4.1:
  SubjectPublicKeyInfo  ::=  SEQUENCE  {
       algorithm            AlgorithmIdentifier,
       subjectPublicKey     BIT STRING  }

RFC 5280 4.1.2.7:
  This field is used to carry the public key and identify the algorithm
  with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
  algorithm is identified using the AlgorithmIdentifier structure
  specified in Section 4.1.1.2.  The object identifiers for the
  supported algorithms and the methods for encoding the public key
  materials (public key and parameters) are specified in [RFC3279],
  [RFC4055], and [RFC4491].
-/
structure SubjectPublicKeyInfo where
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
  algorithm : AlgorithmIdentifier
  /- RFC text (verbatim):
  RFC 5280 4.1:
    SubjectPublicKeyInfo  ::=  SEQUENCE  {
         algorithm            AlgorithmIdentifier,
         subjectPublicKey     BIT STRING  }

  RFC 5280 4.1.2.7:
    This field is used to carry the public key and identify the algorithm
    with which the key is used (e.g., RSA, DSA, or Diffie-Hellman).  The
    algorithm is identified using the AlgorithmIdentifier structure
    specified in Section 4.1.1.2.  The object identifiers for the
    supported algorithms and the methods for encoding the public key
    materials (public key and parameters) are specified in [RFC3279],
    [RFC4055], and [RFC4491].
  -/
  subjectPublicKey : List Bool
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  SubjectPublicKeyInfo  ::=  SEQUENCE  {
       algorithm            AlgorithmIdentifier,
       subjectPublicKey     BIT STRING  }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def SubjectPublicKeyInfo.der (s : SubjectPublicKeyInfo) : Node :=
  seqDer [s.algorithm.der, bitsDer s.subjectPublicKey]

/- RFC text (verbatim):
RFC 5280 4.1:
  Extension  ::=  SEQUENCE  {
       extnID      OBJECT IDENTIFIER,
       critical    BOOLEAN DEFAULT FALSE,
       extnValue   OCTET STRING
                   -- contains the DER encoding of an ASN.1 value
                   -- corresponding to the extension type identified
                   -- by extnID
       }

RFC 5280 4.2:
  Each extension includes an OID and an ASN.1 structure.  When an
  extension appears in a certificate, the OID appears as the field
  extnID and the corresponding ASN.1 DER encoded structure is the value
  of the octet string extnValue.  A certificate MUST NOT include more
  than one instance of a particular extension.  For example, a
  certificate may contain only one authority key identifier extension
  (Section 4.2.1.1).  An extension includes the boolean critical, with
  a default value of FALSE.  The text for each extension specifies the
  acceptable values for the critical field for CAs conforming to this
  profile.
-/
/-- Extension (4.1, 4.2): critical is BOOLEAN DEFAULT FALSE, so DER omits it
when false (X.690 11.5). extnValue holds the DER encoding of the
extension's own type. -/
structure Extension where
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extension  ::=  SEQUENCE  {
         extnID      OBJECT IDENTIFIER,
         critical    BOOLEAN DEFAULT FALSE,
         extnValue   OCTET STRING
                     -- contains the DER encoding of an ASN.1 value
                     -- corresponding to the extension type identified
                     -- by extnID
         }

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  extnID : Oid
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extension  ::=  SEQUENCE  {
         extnID      OBJECT IDENTIFIER,
         critical    BOOLEAN DEFAULT FALSE,
         extnValue   OCTET STRING
                     -- contains the DER encoding of an ASN.1 value
                     -- corresponding to the extension type identified
                     -- by extnID
         }

  RFC 5280 4.2:
    The extensions defined for X.509 v3 certificates provide methods for
    associating additional attributes with users or public keys and for
    managing relationships between CAs.  The X.509 v3 certificate format
    also allows communities to define private extensions to carry
    information unique to those communities.  Each extension in a
    certificate is designated as either critical or non-critical.  A
    certificate-using system MUST reject the certificate if it encounters
    a critical extension it does not recognize or a critical extension
    that contains information that it cannot process.  A non-critical
    extension MAY be ignored if it is not recognized, but MUST be
    processed if it is recognized.  The following sections present
    recommended extensions used within Internet certificates and standard
    locations for information.  Communities may elect to use additional
    extensions; however, caution ought to be exercised in adopting any
    critical extensions in certificates that might prevent use in a
    general context.

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  critical : Bool
  /- RFC text (verbatim):
  RFC 5280 4.1:
    Extension  ::=  SEQUENCE  {
         extnID      OBJECT IDENTIFIER,
         critical    BOOLEAN DEFAULT FALSE,
         extnValue   OCTET STRING
                     -- contains the DER encoding of an ASN.1 value
                     -- corresponding to the extension type identified
                     -- by extnID
         }

  RFC 5280 4.2:
    Each extension includes an OID and an ASN.1 structure.  When an
    extension appears in a certificate, the OID appears as the field
    extnID and the corresponding ASN.1 DER encoded structure is the value
    of the octet string extnValue.  A certificate MUST NOT include more
    than one instance of a particular extension.  For example, a
    certificate may contain only one authority key identifier extension
    (Section 4.2.1.1).  An extension includes the boolean critical, with
    a default value of FALSE.  The text for each extension specifies the
    acceptable values for the critical field for CAs conforming to this
    profile.
  -/
  extnValue : Bytes
  deriving Repr

/- RFC text (verbatim):
RFC 5280 4.1:
  Extension  ::=  SEQUENCE  {
       extnID      OBJECT IDENTIFIER,
       critical    BOOLEAN DEFAULT FALSE,
       extnValue   OCTET STRING
                   -- contains the DER encoding of an ASN.1 value
                   -- corresponding to the extension type identified
                   -- by extnID
       }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
-- Also ITU-T X.690 clause 11.5 (not an RFC; its text is not quoted here).
def Extension.der (e : Extension) : Node :=
  seqDer ([oidDer e.extnID] ++ (if e.critical then [boolDer true] else []) ++ [octetsDer e.extnValue])

end

end X509Spec
