import X509.Spec.ProtoSpec.ExtNaming

namespace X509Spec

open Classical

noncomputable section

/-! ### GeneralName (4.2.1.6) -/

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  DirectoryString ::= CHOICE {
        teletexString           TeletexString (SIZE (1..MAX)),
        printableString         PrintableString (SIZE (1..MAX)),
        universalString         UniversalString (SIZE (1..MAX)),
        utf8String              UTF8String (SIZE (1..MAX)),
        bmpString               BMPString (SIZE (1..MAX)) }

RFC 5280 4.1.2.4:
  The DirectoryString type is defined as a choice of PrintableString,
  TeletexString, BMPString, UTF8String, and UniversalString.  CAs
  conforming to this profile MUST use either the PrintableString or
  UTF8String encoding of DirectoryString, with two exceptions.  When
  CAs have previously issued certificates with issuer fields with
  attributes encoded using TeletexString, BMPString, or
  UniversalString, then the CA MAY continue to use these encodings of
  the DirectoryString to preserve backward compatibility.  Also, new
  CAs that are added to a domain where existing CAs issue certificates
  with issuer fields with attributes encoded using TeletexString,
  BMPString, or UniversalString MAY encode attributes that they share
  with the existing CAs using the same encodings as the existing CAs
  use.
-/
/-- DirectoryString (4.1.2.4): one of five string types, SIZE (1..MAX). -/
def isDirectoryString : StringKind → Prop
  | .teletex | .printable | .universal | .utf8 | .bmp => True
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.2.1.4:
  DisplayText ::= CHOICE {
       ia5String        IA5String      (SIZE (1..200)),
       visibleString    VisibleString  (SIZE (1..200)),
       bmpString        BMPString      (SIZE (1..200)),
       utf8String       UTF8String     (SIZE (1..200)) }

RFC 5280 4.2.1.4:
  An explicitText field includes the textual statement directly in
  the certificate.  The explicitText field is a string with a
  maximum size of 200 characters.  Conforming CAs SHOULD use the
  UTF8String encoding for explicitText, but MAY use IA5String.
  Conforming CAs MUST NOT encode explicitText as VisibleString or
  BMPString.  The explicitText string SHOULD NOT include any control
  characters (e.g., U+0000 to U+001F and U+007F to U+009F).  When
  the UTF8String encoding is used, all character sequences SHOULD be
  normalized according to Unicode normalization form C (NFC) [NFC].
-/
/-- DisplayText (4.2.1.4): IA5String, VisibleString, BMPString or UTF8String. -/
def isDisplayText : StringKind → Prop
  | .ia5 | .visible | .bmp | .utf8 => True
  | _ => False

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  DirectoryString ::= CHOICE {
        teletexString           TeletexString (SIZE (1..MAX)),
        printableString         PrintableString (SIZE (1..MAX)),
        universalString         UniversalString (SIZE (1..MAX)),
        utf8String              UTF8String (SIZE (1..MAX)),
        bmpString               BMPString (SIZE (1..MAX)) }

RFC 5280 Appendix A.1:
  -- Directory string type --

  DirectoryString ::= CHOICE {
        teletexString       TeletexString   (SIZE (1..MAX)),
        printableString     PrintableString (SIZE (1..MAX)),
        universalString     UniversalString (SIZE (1..MAX)),
        utf8String          UTF8String      (SIZE (1..MAX)),
        bmpString           BMPString       (SIZE (1..MAX)) }
-/
def DirectoryStringSyntax (s : Str) : Prop := isDirectoryString s.kind ∧ s.SizeIn 1 none

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName

RFC 5280 4.2.1.6:
  GeneralName ::= CHOICE {
       otherName                       [0]     OtherName,
       rfc822Name                      [1]     IA5String,
       dNSName                         [2]     IA5String,
       x400Address                     [3]     ORAddress,
       directoryName                   [4]     Name,
       ediPartyName                    [5]     EDIPartyName,
       uniformResourceIdentifier       [6]     IA5String,
       iPAddress                       [7]     OCTET STRING,
       registeredID                    [8]     OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
  -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax

  AnotherName ::= SEQUENCE {
       type-id    OBJECT IDENTIFIER,
       value      [0] EXPLICIT ANY DEFINED BY type-id }

RFC 5280 Appendix A.2:
  EDIPartyName ::= SEQUENCE {
       nameAssigner              [0]  DirectoryString OPTIONAL,
       partyName                 [1]  DirectoryString }
-/
inductive GeneralName where
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    OtherName ::= SEQUENCE {
         type-id    OBJECT IDENTIFIER,
         value      [0] EXPLICIT ANY DEFINED BY type-id }

  RFC 5280 Appendix A.2:
    -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
    -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax

    AnotherName ::= SEQUENCE {
         type-id    OBJECT IDENTIFIER,
         value      [0] EXPLICIT ANY DEFINED BY type-id }

  RFC 5280 4.2.1.6:
    The subjectAltName MAY carry additional name types through the use of
    the otherName field.  The format and semantics of the name are
    indicated through the OBJECT IDENTIFIER in the type-id field.  The
    name itself is conveyed as value field in otherName.  For example,
    Kerberos [RFC4120] format names can be encoded into the otherName,
    using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
    the PrincipalName.
  -/
  /-- [0] OtherName: SEQUENCE { type-id OID, value [0] EXPLICIT ANY } -/
  | otherName (typeId : Oid) (value : Node)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an Internet mail address,
    the address MUST be stored in the rfc822Name.  The format of an
    rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
    A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
    no phrase (such as a common name) before it, has no comment (text
    surrounded in parentheses) after it, and is not surrounded by "<" and
    ">".  Rules for encoding Internet mail addresses that include
    internationalized domain names are specified in Section 7.5.
  -/
  /-- [1] IA5String -/
  | rfc822Name (s : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a domain name system
    label, the domain name MUST be stored in the dNSName (an IA5String).
    The name MUST be in the "preferred name syntax", as specified by
    Section 3.5 of [RFC1034] and as modified by Section 2.1 of
    [RFC1123].  Note that while uppercase and lowercase letters are
    allowed in domain names, no significance is attached to the case.  In
    addition, while the string " " is a legal domain name, subjectAltName
    extensions with a dNSName of " " MUST NOT be used.  Finally, the use
    of the DNS representation for Internet mail addresses
    (subscriber.example.com instead of subscriber@example.com) MUST NOT
    be used; such identities are to be encoded as rfc822Name.  Rules for
    encoding internationalized domain names are specified in Section 7.2.
  -/
  /-- [2] IA5String -/
  | dNSName (s : Bytes)
  /- RFC text (verbatim):
  RFC 5280 Appendix A.2:
    GeneralName ::= CHOICE {
         otherName                 [0]  AnotherName,
         rfc822Name                [1]  IA5String,
         dNSName                   [2]  IA5String,
         x400Address               [3]  ORAddress,
         directoryName             [4]  Name,
         ediPartyName              [5]  EDIPartyName,
         uniformResourceIdentifier [6]  IA5String,
         iPAddress                 [7]  OCTET STRING,
         registeredID              [8]  OBJECT IDENTIFIER }

  RFC 5280 Appendix A.1:
    -- X.400 address syntax starts here

    ORAddress ::= SEQUENCE {
       built-in-standard-attributes BuiltInStandardAttributes,
       built-in-domain-defined-attributes
                       BuiltInDomainDefinedAttributes OPTIONAL,
       -- see also teletex-domain-defined-attributes
       extension-attributes ExtensionAttributes OPTIONAL }
  -/
  /-- [3] ORAddress (implicit): the components of its SEQUENCE, checked by
  `ORAddressSyntax` -/
  | x400Address (components : List Node)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a DN in the directoryName,
    the encoding rules are the same as those specified for the issuer
    field in Section 4.1.2.4.  The DN MUST be unique for each subject
    entity certified by the one CA as defined by the issuer field.  A CA
    MAY issue more than one certificate with the same DN to the same
    subject entity.
  -/
  /-- [4] Name; explicit, since Name is a CHOICE -/
  | directoryName (n : DName)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    EDIPartyName ::= SEQUENCE {
         nameAssigner            [0]     DirectoryString OPTIONAL,
         partyName               [1]     DirectoryString }

  RFC 5280 Appendix A.2:
    EDIPartyName ::= SEQUENCE {
         nameAssigner              [0]  DirectoryString OPTIONAL,
         partyName                 [1]  DirectoryString }
  -/
  /-- [5] EDIPartyName: SEQUENCE { nameAssigner [0] DirectoryString OPTIONAL,
  partyName [1] DirectoryString }; the inner tags are explicit (CHOICE) -/
  | ediPartyName (nameAssigner : Option Str) (partyName : Str)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains a URI, the name MUST be
    stored in the uniformResourceIdentifier (an IA5String).  The name
    MUST NOT be a relative URI, and it MUST follow the URI syntax and
    encoding rules specified in [RFC3986].  The name MUST include both a
    scheme (e.g., "http" or "ftp") and a scheme-specific-part.  URIs that
    include an authority ([RFC3986], Section 3.2) MUST include a fully
    qualified domain name or IP address as the host.  Rules for encoding
    Internationalized Resource Identifiers (IRIs) are specified in
    Section 7.4.
  -/
  /-- [6] IA5String -/
  | uniformResourceIdentifier (s : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }

  RFC 5280 4.2.1.6:
    When the subjectAltName extension contains an iPAddress, the address
    MUST be stored in the octet string in "network byte order", as
    specified in [RFC791].  The least significant bit (LSB) of each octet
    is the LSB of the corresponding byte in the network address.  For IP
    version 4, as specified in [RFC791], the octet string MUST contain
    exactly four octets.  For IP version 6, as specified in
    [RFC2460], the octet string MUST contain exactly sixteen octets.

  RFC 5280 4.2.1.10:
    The syntax of iPAddress MUST be as described in Section 4.2.1.6 with
    the following additions specifically for name constraints.  For IPv4
    addresses, the iPAddress field of GeneralName MUST contain eight (8)
    octets, encoded in the style of RFC 4632 (CIDR) to represent an
    address range [RFC4632].  For IPv6 addresses, the iPAddress field
    MUST contain 32 octets similarly encoded.  For example, a name
    constraint for "class C" subnet 192.0.2.0 is represented as the
    octets C0 00 02 00 FF FF FF 00, representing the CIDR notation
    192.0.2.0/24 (mask 255.255.255.0).
  -/
  /-- [7] OCTET STRING -/
  | iPAddress (b : Bytes)
  /- RFC text (verbatim):
  RFC 5280 4.2.1.6:
    GeneralName ::= CHOICE {
         otherName                       [0]     OtherName,
         rfc822Name                      [1]     IA5String,
         dNSName                         [2]     IA5String,
         x400Address                     [3]     ORAddress,
         directoryName                   [4]     Name,
         ediPartyName                    [5]     EDIPartyName,
         uniformResourceIdentifier       [6]     IA5String,
         iPAddress                       [7]     OCTET STRING,
         registeredID                    [8]     OBJECT IDENTIFIER }
  -/
  /-- [8] OBJECT IDENTIFIER -/
  | registeredID (o : Oid)
  deriving Repr

/- RFC text (verbatim):
RFC 5280 Appendix A.2:
  GeneralName ::= CHOICE {
       otherName                 [0]  AnotherName,
       rfc822Name                [1]  IA5String,
       dNSName                   [2]  IA5String,
       x400Address               [3]  ORAddress,
       directoryName             [4]  Name,
       ediPartyName              [5]  EDIPartyName,
       uniformResourceIdentifier [6]  IA5String,
       iPAddress                 [7]  OCTET STRING,
       registeredID              [8]  OBJECT IDENTIFIER }

RFC 5280 Appendix A.2:
  -- AnotherName replaces OTHER-NAME ::= TYPE-IDENTIFIER, as
  -- TYPE-IDENTIFIER is not supported in the '88 ASN.1 syntax

  AnotherName ::= SEQUENCE {
       type-id    OBJECT IDENTIFIER,
       value      [0] EXPLICIT ANY DEFINED BY type-id }

RFC 5280 Appendix A.2:
  EDIPartyName ::= SEQUENCE {
       nameAssigner              [0]  DirectoryString OPTIONAL,
       partyName                 [1]  DirectoryString }

RFC 5280 4.1:
  The X.509 v3 certificate basic syntax is as follows.  For signature
  calculation, the data that is to be signed is encoded using the ASN.1
  distinguished encoding rules (DER) [X.690].  ASN.1 DER encoding is a
  tag, length, value encoding system for each element.
-/
def GeneralName.der : GeneralName → Node
  | .otherName o v => .cons (Tag.ctx 0) [oidDer o, .cons (Tag.ctx 0) [v]]
  | .rfc822Name s => .prim (Tag.ctx 1) s
  | .dNSName s => .prim (Tag.ctx 2) s
  | .x400Address cs => .cons (Tag.ctx 3) cs
  | .directoryName n => .cons (Tag.ctx 4) [n.der]
  | .ediPartyName a p => .cons (Tag.ctx 5) (optDer a (fun s => .cons (Tag.ctx 0) [s.der]) ++ [.cons (Tag.ctx 1) [p.der]])
  | .uniformResourceIdentifier s => .prim (Tag.ctx 6) s
  | .iPAddress b => .prim (Tag.ctx 7) b
  | .registeredID o => .prim (Tag.ctx 8) o.content

/- No RFC rule: maps each general name to its name form (the CHOICE alternative) -/
def GeneralName.form : GeneralName → NameForm
  | .otherName .. => .otherName
  | .rfc822Name .. => .rfc822Name
  | .dNSName .. => .dNSName
  | .x400Address .. => .x400Address
  | .directoryName .. => .directoryName
  | .ediPartyName .. => .ediPartyName
  | .uniformResourceIdentifier .. => .uniformResourceIdentifier
  | .iPAddress .. => .iPAddress
  | .registeredID .. => .registeredID

/- RFC text (verbatim):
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

RFC 5280 4.2.1.6:
  The subject alternative name extension allows identities to be bound
  to the subject of the certificate.  These identities may be included
  in addition to or in place of the identity in the subject field of
  the certificate.  Defined options include an Internet electronic mail
  address, a DNS name, an IP address, and a Uniform Resource Identifier
  (URI).  Other options exist, including completely local definitions.
  Multiple name forms, and multiple instances of each name form, MAY be
  included.  Whenever such identities are to be bound into a
  certificate, the subject alternative name (or issuer alternative
  name) extension MUST be used; however, a DNS name MAY also be
  represented in the subject field using the domainComponent attribute
  as described in Section 4.1.2.4.  Note that where such names are
  represented in the subject field implementations are not required to
  convert them into DNS names.

RFC 5280 4.2.1.6:
  The subjectAltName MAY carry additional name types through the use of
  the otherName field.  The format and semantics of the name are
  indicated through the OBJECT IDENTIFIER in the type-id field.  The
  name itself is conveyed as value field in otherName.  For example,
  Kerberos [RFC4120] format names can be encoded into the otherName,
  using a Kerberos 5 principal name OID and a SEQUENCE of the Realm and
  the PrincipalName.
-/
/-- The implementation can process this general name at this place. -/
def Recognition.ProcessesName (R : Recognition) (site : NameSite) : GeneralName → Prop
  | .otherName o _ => R.processesOtherName site o = true
  | g => R.processesNameForm site g.form = true

end

end X509Spec
