import X509.Spec.ProtoSpec.Tail1

section

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }
-/
def oidAtGenerationQualifier : Oid := idAt 44
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520CommonName

  id-at-commonName        AttributeType ::= { id-at 3 }

  -- Naming attributes of type X520CommonName:
  --   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
  --
  -- Expanded to avoid parameterized type:
  X520CommonName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-common-name)),
        printableString   PrintableString (SIZE (1..ub-common-name)),
        universalString   UniversalString (SIZE (1..ub-common-name)),
        utf8String        UTF8String      (SIZE (1..ub-common-name)),
        bmpString         BMPString       (SIZE (1..ub-common-name)) }
-/
def oidAtCommonName : Oid := idAt 3
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520LocalityName

  id-at-localityName      AttributeType ::= { id-at 7 }

  -- Naming attributes of type X520LocalityName:
  --   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
  --
  -- Expanded to avoid parameterized type:
  X520LocalityName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-locality-name)),
        printableString   PrintableString (SIZE (1..ub-locality-name)),
        universalString   UniversalString (SIZE (1..ub-locality-name)),
        utf8String        UTF8String      (SIZE (1..ub-locality-name)),
        bmpString         BMPString       (SIZE (1..ub-locality-name)) }
-/
def oidAtLocalityName : Oid := idAt 7
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520StateOrProvinceName

  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }

  -- Naming attributes of type X520StateOrProvinceName:
  --   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
  --
  -- Expanded to avoid parameterized type:
  X520StateOrProvinceName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-state-name)),
        printableString   PrintableString (SIZE (1..ub-state-name)),
        universalString   UniversalString (SIZE (1..ub-state-name)),
        utf8String        UTF8String      (SIZE (1..ub-state-name)),
        bmpString         BMPString       (SIZE (1..ub-state-name)) }
-/
def oidAtStateOrProvinceName : Oid := idAt 8
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationName

  id-at-organizationName  AttributeType ::= { id-at 10 }

  -- Naming attributes of type X520OrganizationName:
  --   X520OrganizationName ::=
  --          DirectoryName (SIZE (1..ub-organization-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organization-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organization-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organization-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organization-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organization-name))  }
-/
def oidAtOrganizationName : Oid := idAt 10
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationalUnitName

  id-at-organizationalUnitName AttributeType ::= { id-at 11 }

  -- Naming attributes of type X520OrganizationalUnitName:
  --   X520OrganizationalUnitName ::=
  --          DirectoryName (SIZE (1..ub-organizational-unit-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationalUnitName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organizational-unit-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organizational-unit-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organizational-unit-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organizational-unit-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organizational-unit-name)) }
-/
def oidAtOrganizationalUnitName : Oid := idAt 11
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Title

  id-at-title             AttributeType ::= { id-at 12 }

  -- Naming attributes of type X520Title:
  --   X520Title ::= DirectoryName (SIZE (1..ub-title))
  --
  -- Expanded to avoid parameterized type:
  X520Title ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-title)),
        printableString   PrintableString (SIZE (1..ub-title)),
        universalString   UniversalString (SIZE (1..ub-title)),
        utf8String        UTF8String      (SIZE (1..ub-title)),
        bmpString         BMPString       (SIZE (1..ub-title)) }
-/
def oidAtTitle : Oid := idAt 12
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520dnQualifier

  id-at-dnQualifier       AttributeType ::= { id-at 46 }

  X520dnQualifier ::=     PrintableString
-/
def oidAtDnQualifier : Oid := idAt 46
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520countryName (digraph from IS 3166)

  id-at-countryName       AttributeType ::= { id-at 6 }

  X520countryName ::=     PrintableString (SIZE (2))
-/
def oidAtCountryName : Oid := idAt 6
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520SerialNumber

  id-at-serialNumber      AttributeType ::= { id-at 5 }

  X520SerialNumber ::=    PrintableString (SIZE (1..ub-serial-number))
-/
def oidAtSerialNumber : Oid := idAt 5
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Pseudonym

  id-at-pseudonym         AttributeType ::= { id-at 65 }

  -- Naming attributes of type X520Pseudonym:
  --   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
  --
  -- Expanded to avoid parameterized type:
  X520Pseudonym ::= CHOICE {
     teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
     printableString   PrintableString (SIZE (1..ub-pseudonym)),
     universalString   UniversalString (SIZE (1..ub-pseudonym)),
     utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
     bmpString         BMPString       (SIZE (1..ub-pseudonym)) }
-/
def oidAtPseudonym : Oid := idAt 65
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type DomainComponent (from RFC 4519)

  id-domainComponent   AttributeType ::= { 0 9 2342 19200300 100 1 25 }

  DomainComponent ::=  IA5String
-/
def oidDomainComponent : Oid := ⟨[0, 9, 2342, 19200300, 100, 1, 25]⟩
/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Legacy attributes

  pkcs-9 OBJECT IDENTIFIER ::=
         { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 9 }

  id-emailAddress      AttributeType ::= { pkcs-9 1 }

  EmailAddress ::=     IA5String (SIZE (1..ub-emailaddress-length))
-/
def oidEmailAddress : Oid := ⟨[1, 2, 840, 113549, 1, 9, 1]⟩

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520CommonName

  id-at-commonName        AttributeType ::= { id-at 3 }

  -- Naming attributes of type X520CommonName:
  --   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
  --
  -- Expanded to avoid parameterized type:
  X520CommonName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-common-name)),
        printableString   PrintableString (SIZE (1..ub-common-name)),
        universalString   UniversalString (SIZE (1..ub-common-name)),
        utf8String        UTF8String      (SIZE (1..ub-common-name)),
        bmpString         BMPString       (SIZE (1..ub-common-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520LocalityName

  id-at-localityName      AttributeType ::= { id-at 7 }

  -- Naming attributes of type X520LocalityName:
  --   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
  --
  -- Expanded to avoid parameterized type:
  X520LocalityName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-locality-name)),
        printableString   PrintableString (SIZE (1..ub-locality-name)),
        universalString   UniversalString (SIZE (1..ub-locality-name)),
        utf8String        UTF8String      (SIZE (1..ub-locality-name)),
        bmpString         BMPString       (SIZE (1..ub-locality-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520StateOrProvinceName

  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }

  -- Naming attributes of type X520StateOrProvinceName:
  --   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
  --
  -- Expanded to avoid parameterized type:
  X520StateOrProvinceName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-state-name)),
        printableString   PrintableString (SIZE (1..ub-state-name)),
        universalString   UniversalString (SIZE (1..ub-state-name)),
        utf8String        UTF8String      (SIZE (1..ub-state-name)),
        bmpString         BMPString       (SIZE (1..ub-state-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationName

  id-at-organizationName  AttributeType ::= { id-at 10 }

  -- Naming attributes of type X520OrganizationName:
  --   X520OrganizationName ::=
  --          DirectoryName (SIZE (1..ub-organization-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organization-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organization-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organization-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organization-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organization-name))  }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationalUnitName

  id-at-organizationalUnitName AttributeType ::= { id-at 11 }

  -- Naming attributes of type X520OrganizationalUnitName:
  --   X520OrganizationalUnitName ::=
  --          DirectoryName (SIZE (1..ub-organizational-unit-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationalUnitName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organizational-unit-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organizational-unit-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organizational-unit-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organizational-unit-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organizational-unit-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Title

  id-at-title             AttributeType ::= { id-at 12 }

  -- Naming attributes of type X520Title:
  --   X520Title ::= DirectoryName (SIZE (1..ub-title))
  --
  -- Expanded to avoid parameterized type:
  X520Title ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-title)),
        printableString   PrintableString (SIZE (1..ub-title)),
        universalString   UniversalString (SIZE (1..ub-title)),
        utf8String        UTF8String      (SIZE (1..ub-title)),
        bmpString         BMPString       (SIZE (1..ub-title)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Pseudonym

  id-at-pseudonym         AttributeType ::= { id-at 65 }

  -- Naming attributes of type X520Pseudonym:
  --   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
  --
  -- Expanded to avoid parameterized type:
  X520Pseudonym ::= CHOICE {
     teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
     printableString   PrintableString (SIZE (1..ub-pseudonym)),
     universalString   UniversalString (SIZE (1..ub-pseudonym)),
     utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
     bmpString         BMPString       (SIZE (1..ub-pseudonym)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds
  ub-name INTEGER ::= 32768
  ub-common-name INTEGER ::= 64
  ub-locality-name INTEGER ::= 128
  ub-state-name INTEGER ::= 128
  ub-organization-name INTEGER ::= 64
  ub-organizational-unit-name INTEGER ::= 64
  ub-title INTEGER ::= 64

  ub-pseudonym INTEGER ::= 128
-/
/-- Upper bounds (Appendix A.1) of the attributes whose value is a
DirectoryString. -/
def directoryStringBound (o : Oid) : Option Nat :=
  if o = oidAtName ∨ o = oidAtSurname ∨ o = oidAtGivenName ∨ o = oidAtInitials ∨
     o = oidAtGenerationQualifier then some 32768          -- ub-name
  else if o = oidAtCommonName then some 64                 -- ub-common-name
  else if o = oidAtLocalityName then some 128              -- ub-locality-name
  else if o = oidAtStateOrProvinceName then some 128       -- ub-state-name
  else if o = oidAtOrganizationName then some 64           -- ub-organization-name
  else if o = oidAtOrganizationalUnitName then some 64     -- ub-organizational-unit-name
  else if o = oidAtTitle then some 64                      -- ub-title
  else if o = oidAtPseudonym then some 128                 -- ub-pseudonym
  else none

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
  Standard sets of attributes have been defined in the X.500 series of
  specifications [X.520].  Implementations of this specification MUST
  be prepared to receive the following standard attribute types in
  issuer and subject (Section 4.1.2.6) names:

     * country,
     * organization,
     * organizational unit,
     * distinguished name qualifier,
     * state or province name,
     * common name (e.g., "Susan Housley"), and
     * serial number.

RFC 5280 4.1.2.4:
  In addition, implementations of this specification SHOULD be prepared
  to receive the following standard attribute types in issuer and
  subject names:

     * locality,
     * title,
     * surname,
     * given name,
     * initials,
     * pseudonym, and
     * generation qualifier (e.g., "Jr.", "3rd", or "IV").

RFC 5280 4.1.2.4:
  The syntax and associated object identifiers (OIDs) for these
  attribute types are provided in the ASN.1 modules in Appendix A.

RFC 5280 4.1.2.4:
  In addition, implementations of this specification MUST be prepared
  to receive the domainComponent attribute, as defined in [RFC4519].
  The Domain Name System (DNS) provides a hierarchical resource
  labeling system.  This attribute provides a convenient mechanism for
  organizations that wish to use DNs that parallel their DNS names.
  This is not a replacement for the dNSName component of the
  alternative name extensions.  Implementations are not required to
  convert such names into DNS names.  The syntax and associated OID for
  this attribute type are provided in the ASN.1 modules in Appendix A.
  Rules for encoding internationalized domain names for use with the
  domainComponent attribute type are specified in Section 7.3.

RFC 5280 Appendix A.1:
  -- suggested naming attributes: Definition of the following
  --   information object set may be augmented to meet local
  --   requirements.  Note that deleting members of the set may
  --   prevent interoperability with conforming implementations.
  -- presented in pairs: the AttributeType followed by the
  --   type definition for the corresponding AttributeValue

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520name

  id-at-name                AttributeType ::= { id-at 41 }
  id-at-surname             AttributeType ::= { id-at  4 }
  id-at-givenName           AttributeType ::= { id-at 42 }
  id-at-initials            AttributeType ::= { id-at 43 }
  id-at-generationQualifier AttributeType ::= { id-at 44 }

  -- Naming attributes of type X520Name:
  --   X520name ::= DirectoryString (SIZE (1..ub-name))
  --
  -- Expanded to avoid parameterized type:
  X520name ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-name)),
        printableString   PrintableString (SIZE (1..ub-name)),
        universalString   UniversalString (SIZE (1..ub-name)),
        utf8String        UTF8String      (SIZE (1..ub-name)),
        bmpString         BMPString       (SIZE (1..ub-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520CommonName

  id-at-commonName        AttributeType ::= { id-at 3 }

  -- Naming attributes of type X520CommonName:
  --   X520CommonName ::= DirectoryName (SIZE (1..ub-common-name))
  --
  -- Expanded to avoid parameterized type:
  X520CommonName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-common-name)),
        printableString   PrintableString (SIZE (1..ub-common-name)),
        universalString   UniversalString (SIZE (1..ub-common-name)),
        utf8String        UTF8String      (SIZE (1..ub-common-name)),
        bmpString         BMPString       (SIZE (1..ub-common-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520LocalityName

  id-at-localityName      AttributeType ::= { id-at 7 }

  -- Naming attributes of type X520LocalityName:
  --   X520LocalityName ::= DirectoryName (SIZE (1..ub-locality-name))
  --
  -- Expanded to avoid parameterized type:
  X520LocalityName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-locality-name)),
        printableString   PrintableString (SIZE (1..ub-locality-name)),
        universalString   UniversalString (SIZE (1..ub-locality-name)),
        utf8String        UTF8String      (SIZE (1..ub-locality-name)),
        bmpString         BMPString       (SIZE (1..ub-locality-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520StateOrProvinceName

  id-at-stateOrProvinceName AttributeType ::= { id-at 8 }

  -- Naming attributes of type X520StateOrProvinceName:
  --   X520StateOrProvinceName ::= DirectoryName (SIZE (1..ub-state-name))
  --
  -- Expanded to avoid parameterized type:
  X520StateOrProvinceName ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-state-name)),
        printableString   PrintableString (SIZE (1..ub-state-name)),
        universalString   UniversalString (SIZE (1..ub-state-name)),
        utf8String        UTF8String      (SIZE (1..ub-state-name)),
        bmpString         BMPString       (SIZE (1..ub-state-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationName

  id-at-organizationName  AttributeType ::= { id-at 10 }

  -- Naming attributes of type X520OrganizationName:
  --   X520OrganizationName ::=
  --          DirectoryName (SIZE (1..ub-organization-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organization-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organization-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organization-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organization-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organization-name))  }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520OrganizationalUnitName

  id-at-organizationalUnitName AttributeType ::= { id-at 11 }

  -- Naming attributes of type X520OrganizationalUnitName:
  --   X520OrganizationalUnitName ::=
  --          DirectoryName (SIZE (1..ub-organizational-unit-name))
  --
  -- Expanded to avoid parameterized type:
  X520OrganizationalUnitName ::= CHOICE {
        teletexString     TeletexString
                            (SIZE (1..ub-organizational-unit-name)),
        printableString   PrintableString
                            (SIZE (1..ub-organizational-unit-name)),
        universalString   UniversalString
                            (SIZE (1..ub-organizational-unit-name)),
        utf8String        UTF8String
                            (SIZE (1..ub-organizational-unit-name)),
        bmpString         BMPString
                            (SIZE (1..ub-organizational-unit-name)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Title

  id-at-title             AttributeType ::= { id-at 12 }

  -- Naming attributes of type X520Title:
  --   X520Title ::= DirectoryName (SIZE (1..ub-title))
  --
  -- Expanded to avoid parameterized type:
  X520Title ::= CHOICE {
        teletexString     TeletexString   (SIZE (1..ub-title)),
        printableString   PrintableString (SIZE (1..ub-title)),
        universalString   UniversalString (SIZE (1..ub-title)),
        utf8String        UTF8String      (SIZE (1..ub-title)),
        bmpString         BMPString       (SIZE (1..ub-title)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520dnQualifier

  id-at-dnQualifier       AttributeType ::= { id-at 46 }

  X520dnQualifier ::=     PrintableString

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520countryName (digraph from IS 3166)

  id-at-countryName       AttributeType ::= { id-at 6 }

  X520countryName ::=     PrintableString (SIZE (2))

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520SerialNumber

  id-at-serialNumber      AttributeType ::= { id-at 5 }

  X520SerialNumber ::=    PrintableString (SIZE (1..ub-serial-number))

RFC 5280 Appendix A.1:
  -- Naming attributes of type X520Pseudonym

  id-at-pseudonym         AttributeType ::= { id-at 65 }

  -- Naming attributes of type X520Pseudonym:
  --   X520Pseudonym ::= DirectoryName (SIZE (1..ub-pseudonym))
  --
  -- Expanded to avoid parameterized type:
  X520Pseudonym ::= CHOICE {
     teletexString     TeletexString   (SIZE (1..ub-pseudonym)),
     printableString   PrintableString (SIZE (1..ub-pseudonym)),
     universalString   UniversalString (SIZE (1..ub-pseudonym)),
     utf8String        UTF8String      (SIZE (1..ub-pseudonym)),
     bmpString         BMPString       (SIZE (1..ub-pseudonym)) }

RFC 5280 Appendix A.1:
  -- Naming attributes of type DomainComponent (from RFC 4519)

  id-domainComponent   AttributeType ::= { 0 9 2342 19200300 100 1 25 }

  DomainComponent ::=  IA5String

RFC 5280 Appendix A.1:
  -- Legacy attributes

  pkcs-9 OBJECT IDENTIFIER ::=
         { iso(1) member-body(2) us(840) rsadsi(113549) pkcs(1) 9 }

  id-emailAddress      AttributeType ::= { pkcs-9 1 }

  EmailAddress ::=     IA5String (SIZE (1..ub-emailaddress-length))

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds
  ub-name INTEGER ::= 32768
  ub-common-name INTEGER ::= 64
  ub-locality-name INTEGER ::= 128
  ub-state-name INTEGER ::= 128
  ub-organization-name INTEGER ::= 64
  ub-organizational-unit-name INTEGER ::= 64
  ub-title INTEGER ::= 64
  ub-serial-number INTEGER ::= 64

  ub-emailaddress-length INTEGER ::= 255

  ub-pseudonym INTEGER ::= 128
-/
/-- The value has the syntax Appendix A.1 gives its attribute type. Types
outside the list are unconstrained (ANY). -/
def AttributeValueOk (type : Oid) (v : Node) : Prop :=
  (∀ ub, directoryStringBound type = some ub →
    ∃ s : Str, v = s.der ∧ isDirectoryString s.kind ∧ s.SizeIn 1 (some ub)) ∧
  (type = oidAtCountryName → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 2 (some 2)) ∧
  (type = oidAtSerialNumber → ∃ c, v = Str.der ⟨.printable, c⟩ ∧ Str.SizeIn ⟨.printable, c⟩ 1 (some 64)) ∧
  (type = oidAtDnQualifier → ∃ c, v = Str.der ⟨.printable, c⟩) ∧
  (type = oidDomainComponent → ∃ c, v = Str.der ⟨.ia5, c⟩) ∧
  (type = oidEmailAddress → ∃ c, v = Str.der ⟨.ia5, c⟩ ∧ Str.SizeIn ⟨.ia5, c⟩ 1 (some 255))

/- RFC text (verbatim):
RFC 5280 4.1.2.4:
   As noted above, distinguished names are composed of attributes.  This
   specification does not restrict the set of attribute types that may
   appear in names.  However, conforming implementations MUST be
   prepared to receive certificates with issuer names containing the set
   of attribute types defined below.  This specification RECOMMENDS
   support for additional attribute types.

RFC 5280 4.1.2.4:
   Standard sets of attributes have been defined in the X.500 series of
   specifications [X.520].  Implementations of this specification MUST
   be prepared to receive the following standard attribute types in
   issuer and subject (Section 4.1.2.6) names:

RFC 5280 4.1.2.4:
      * country,
      * organization,
      * organizational unit,
      * distinguished name qualifier,
      * state or province name,
      * common name (e.g., "Susan Housley"), and
      * serial number.

RFC 5280 4.1.2.4:
   In addition, implementations of this specification MUST be prepared
   to receive the domainComponent attribute, as defined in [RFC4519].
   The Domain Name System (DNS) provides a hierarchical resource
   labeling system.  This attribute provides a convenient mechanism for
   organizations that wish to use DNs that parallel their DNS names.
   This is not a replacement for the dNSName component of the
   alternative name extensions.  Implementations are not required to
   convert such names into DNS names.  The syntax and associated OID for
   this attribute type are provided in the ASN.1 modules in Appendix A.
   Rules for encoding internationalized domain names for use with the
   domainComponent attribute type are specified in Section 7.3.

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
/-- The attribute types every implementation "MUST be prepared to receive"
in issuer and subject names (4.1.2.4, 4.1.2.6): country, organization,
organizational unit, distinguished name qualifier, state or province name,
common name, serial number, and domainComponent. -/
def mustReceiveAttributeTypes : List Oid :=
  [oidAtCountryName, oidAtOrganizationName, oidAtOrganizationalUnitName, oidAtDnQualifier,
   oidAtStateOrProvinceName, oidAtCommonName, oidAtSerialNumber, oidDomainComponent]

/-! ### IP address constraint shape (4.2.1.10) -/

/- RFC text (verbatim):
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
/-- A CIDR mask: ones, then zeros (RFC 4632). -/
def PrefixMask (m : Bytes) : Prop :=
  ∃ k, m.flatMap Asn1Spec.octetBits = List.replicate k true ++ List.replicate (8 * m.length - k) false

/-! ### The SmtpUTF8Mailbox name form (RFC 9598 3) -/

/- RFC text (verbatim):
RFC 9598 3:
   id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }

   SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))
   -- SmtpUTF8Mailbox conforms to Mailbox as specified
   -- in Section 3.3 of RFC 6531. Additionally, all domain
   -- labels included in the SmtpUTF8Mailbox value are
   -- encoded as LDH labels. In particular, domain labels
   -- are not encoded as U-labels and instead are encoded
   -- using their A-label representation.

RFC 9598 Appendix A:
   id-on OBJECT IDENTIFIER ::= { id-pkix 8 }
-/
/-- id-on-SmtpUTF8Mailbox: "{ id-on 9 }" (RFC 9598 3), id-on being
id-pkix 8. -/
def oidSmtpUTF8Mailbox : Oid := idPkix [8, 9]

/- RFC text (verbatim):
RFC 9598 3:
   id-on-SmtpUTF8Mailbox OBJECT IDENTIFIER ::= { id-on 9 }

   SmtpUTF8Mailbox ::= UTF8String (SIZE (1..MAX))
   -- SmtpUTF8Mailbox conforms to Mailbox as specified
   -- in Section 3.3 of RFC 6531. Additionally, all domain
   -- labels included in the SmtpUTF8Mailbox value are
   -- encoded as LDH labels. In particular, domain labels
   -- are not encoded as U-labels and instead are encoded
   -- using their A-label representation.

RFC 9598 3:
   When the subjectAltName (or issuerAltName) extension contains an
   internationalized email address with a non-ASCII Local-part, the
   address MUST be stored in the SmtpUTF8Mailbox name form of otherName.
   The format of SmtpUTF8Mailbox is a modified version of the
   internationalized Mailbox that was defined in Section 3.3 of
   [RFC6531], which was derived from Mailbox as defined in Section 4.1.2
   of [RFC5321].  [RFC6531] defines the following ABNF rules for Mailbox
   whose parts are modified for internationalization: Local-part, Dot-
   string, Quoted-string, QcontentSMTP, Domain, and Atom.  In
   particular, Local-part was updated to also support UTF8-non-ascii.
   UTF8-non-ascii was described by Section 3.1 of [RFC6532].  Also,
   domain was extended to support U-labels, as defined in [RFC5890].

RFC 9598 3:
   SmtpUTF8Mailbox is encoded as UTF8String.  The UTF8String encoding
   MUST NOT contain a Byte Order Mark (BOM) [RFC3629] to aid consistency
   across implementations, particularly for comparison.
-/
/-- The address an SmtpUTF8Mailbox otherName carries: "SmtpUTF8Mailbox ::=
UTF8String" (RFC 9598 3), its octets. -/
def GeneralName.smtpUtf8Mailbox? : GeneralName → Option Bytes
  | .otherName o (.prim t c) =>
    if o = oidSmtpUTF8Mailbox ∧ t = Tag.univ Asn1Spec.StringKind.utf8.tagNumber then some c else none
  | _ => none


end

end X509Spec

end
