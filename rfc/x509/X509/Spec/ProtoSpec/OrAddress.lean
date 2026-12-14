import X509.Spec.ProtoSpec.GeneralName

namespace X509Spec

open Classical

noncomputable section

/-! ### ORAddress (4.2.1.6, Appendix A.1)

x400Address is "[3] ORAddress" in the implicitly tagged module (A.2), so
its value is the component list of the ORAddress SEQUENCE under tag [3].
ORAddress and its parts are defined in the explicitly tagged module A.1:
a tag marked IMPLICIT replaces the inner tag, any other tag wraps the
inner value; a tagged CHOICE is always wrapped. "specifications of Upper
Bounds MUST be regarded as mandatory" (A.1). Every SET here has
components with distinct tags; DER orders them by tag (X.690 10.3), which
for each of these SETs is their textual order. -/

/- No RFC rule: notation for one SEQUENCE or SET component, required or OPTIONAL (X.680 notation, not an RFC rule) -/
/-- One component of a SEQUENCE (or of a SET listed in DER tag order). -/
inductive Comp where
  /- No RFC rule: a required component (X.680 notation) -/
  | req (P : Node → Prop)
  /- No RFC rule: an OPTIONAL component (X.680 notation) -/
  | opt (P : Node → Prop)

/- No RFC rule: matches component values against a component list (X.680 notation) -/
/-- The values `cs` are the components described, in order, each optional
one present or absent. -/
def SeqComps : List Comp → List Node → Prop
  | [], cs => cs = []
  | .req P :: ps, cs => ∃ d r, cs = d :: r ∧ P d ∧ SeqComps ps r
  | .opt P :: ps, cs => SeqComps ps cs ∨ ∃ d r, cs = d :: r ∧ P d ∧ SeqComps ps r

/- No RFC rule: a tagged string with a SIZE range (X.680 notation) -/
/-- A string of kind `k` under tag `t` with SIZE (lo..hi) in characters. -/
def StrAt (t : Tag) (k : StringKind) (lo hi : Nat) (d : Node) : Prop :=
  ∃ c, d = .prim t c ∧ Str.SizeIn ⟨k, c⟩ lo (some hi)

/- No RFC rule: a universally tagged string with a SIZE range (X.680 notation) -/
/-- A string of kind `k` under its universal tag with SIZE (lo..hi). -/
def UStr (k : StringKind) (lo hi : Nat) (d : Node) : Prop := StrAt (Tag.univ k.tagNumber) k lo hi d

/- No RFC rule: SEQUENCE SIZE OF and SET SIZE OF element rule (X.680 notation) -/
/-- SEQUENCE SIZE (lo..hi) OF, or SET SIZE (lo..hi) OF, element rule. -/
def SizeOf (lo hi : Nat) (P : Node → Prop) (cs : List Node) : Prop :=
  lo ≤ cs.length ∧ cs.length ≤ hi ∧ ∀ d ∈ cs, P d

/- No RFC rule: a tagged INTEGER in a value range (X.680 notation) -/
/-- An INTEGER under tag `t` with a value in lo..hi. -/
def IntIn (t : Tag) (lo hi : Int) (d : Node) : Prop :=
  ∃ v, d = .prim t (intContent v) ∧ lo ≤ v ∧ v ≤ hi

/- No RFC rule: a CHOICE of NumericString and PrintableString with SIZE ranges (X.680 notation) -/
/-- A choice between NumericString and PrintableString of the given sizes. -/
def NumOrPrint (nlo nhi plo phi : Nat) (d : Node) : Prop :=
  UStr .numeric nlo nhi d ∨ UStr .printable plo phi d

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  CountryName ::= [APPLICATION 1] CHOICE {
     x121-dcc-code         NumericString
                             (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code  PrintableString
                             (SIZE (ub-country-name-alpha-length)) }

RFC 5280 Appendix A.1:
  physical-delivery-country-name INTEGER ::= 8

  PhysicalDeliveryCountryName ::= CHOICE {
     x121-dcc-code NumericString (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code PrintableString
                                 (SIZE (ub-country-name-alpha-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
-/
/-- CountryName ::= [APPLICATION 1] CHOICE { x121-dcc-code NumericString
(SIZE (ub-country-name-numeric-length = 3)), iso-3166-alpha2-code
PrintableString (SIZE (ub-country-name-alpha-length = 2)) }. Also the
type of PhysicalDeliveryCountryName, untagged. -/
def CountryChoice (d : Node) : Prop := NumOrPrint 3 3 2 2 d

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  PersonalName ::= SET {
     surname     [0] IMPLICIT PrintableString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT PrintableString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT PrintableString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT PrintableString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }
    -- see also teletex-personal-name

RFC 5280 Appendix A.1:
  teletex-personal-name INTEGER ::= 4

  TeletexPersonalName ::= SET {
     surname     [0] IMPLICIT TeletexString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT TeletexString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT TeletexString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT TeletexString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5

  ub-surname-length INTEGER ::= 40
-/
-- Also ITU-T X.690 clause 10.3 (not an RFC; its text is not quoted here).
/-- PersonalName and TeletexPersonalName: SET { surname [0] IMPLICIT
(SIZE (1..40)), given-name [1] IMPLICIT (SIZE (1..16)) OPTIONAL, initials
[2] IMPLICIT (SIZE (1..5)) OPTIONAL, generation-qualifier [3] IMPLICIT
(SIZE (1..3)) OPTIONAL }, strings of kind `k`. -/
def PersonalNameComps (k : StringKind) (cs : List Node) : Prop :=
  SeqComps [.req (StrAt (Tag.ctx 0) k 1 40), .opt (StrAt (Tag.ctx 1) k 1 16), .opt (StrAt (Tag.ctx 2) k 1 5),
    .opt (StrAt (Tag.ctx 3) k 1 3)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Built-in Standard Attributes

  BuiltInStandardAttributes ::= SEQUENCE {
     country-name                  CountryName OPTIONAL,
     administration-domain-name    AdministrationDomainName OPTIONAL,
     network-address           [0] IMPLICIT NetworkAddress OPTIONAL,
       -- see also extended-network-address
     terminal-identifier       [1] IMPLICIT TerminalIdentifier OPTIONAL,
     private-domain-name       [2] PrivateDomainName OPTIONAL,
     organization-name         [3] IMPLICIT OrganizationName OPTIONAL,
       -- see also teletex-organization-name
     numeric-user-identifier   [4] IMPLICIT NumericUserIdentifier
                                   OPTIONAL,
     personal-name             [5] IMPLICIT PersonalName OPTIONAL,
       -- see also teletex-personal-name
     organizational-unit-names [6] IMPLICIT OrganizationalUnitNames
                                   OPTIONAL }
       -- see also teletex-organizational-unit-names

RFC 5280 Appendix A.1:
  CountryName ::= [APPLICATION 1] CHOICE {
     x121-dcc-code         NumericString
                             (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code  PrintableString
                             (SIZE (ub-country-name-alpha-length)) }

RFC 5280 Appendix A.1:
  AdministrationDomainName ::= [APPLICATION 2] CHOICE {
     numeric   NumericString   (SIZE (0..ub-domain-name-length)),
     printable PrintableString (SIZE (0..ub-domain-name-length)) }

RFC 5280 Appendix A.1:
  NetworkAddress ::= X121Address  -- see also extended-network-address

  X121Address ::= NumericString (SIZE (1..ub-x121-address-length))

RFC 5280 Appendix A.1:
  TerminalIdentifier ::= PrintableString (SIZE (1..ub-terminal-id-length))

RFC 5280 Appendix A.1:
  PrivateDomainName ::= CHOICE {
     numeric   NumericString   (SIZE (1..ub-domain-name-length)),
     printable PrintableString (SIZE (1..ub-domain-name-length)) }

RFC 5280 Appendix A.1:
  OrganizationName ::= PrintableString
                              (SIZE (1..ub-organization-name-length))
    -- see also teletex-organization-name

RFC 5280 Appendix A.1:
  NumericUserIdentifier ::= NumericString
                              (SIZE (1..ub-numeric-user-id-length))

RFC 5280 Appendix A.1:
  PersonalName ::= SET {
     surname     [0] IMPLICIT PrintableString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT PrintableString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT PrintableString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT PrintableString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }
    -- see also teletex-personal-name

RFC 5280 Appendix A.1:
  OrganizationalUnitNames ::= SEQUENCE SIZE (1..ub-organizational-units)
                               OF OrganizationalUnitName
    -- see also teletex-organizational-unit-names

  OrganizationalUnitName ::= PrintableString (SIZE
                      (1..ub-organizational-unit-name-length))

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3

  ub-domain-name-length INTEGER ::= 16

  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5

  ub-numeric-user-id-length INTEGER ::= 32
  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4

  ub-surname-length INTEGER ::= 40
  ub-terminal-id-length INTEGER ::= 24

  ub-x121-address-length INTEGER ::= 16
-/
/-- BuiltInStandardAttributes ::= SEQUENCE { country-name, administration-
domain-name, network-address [0] IMPLICIT, terminal-identifier [1]
IMPLICIT, private-domain-name [2], organization-name [3] IMPLICIT,
numeric-user-identifier [4] IMPLICIT, personal-name [5] IMPLICIT,
organizational-unit-names [6] IMPLICIT }, every component OPTIONAL. -/
def BuiltInStandardAttributesOk (d : Node) : Prop :=
  ∃ cs, d = seqDer cs ∧ SeqComps [
    -- CountryName ::= [APPLICATION 1] CHOICE
    .opt (fun x => ∃ v, x = .cons ⟨.application, 1⟩ [v] ∧ CountryChoice v),
    -- AdministrationDomainName ::= [APPLICATION 2] CHOICE { numeric
    -- NumericString (SIZE (0..16)), printable PrintableString (SIZE (0..16)) }
    .opt (fun x => ∃ v, x = .cons ⟨.application, 2⟩ [v] ∧ NumOrPrint 0 16 0 16 v),
    -- NetworkAddress ::= X121Address ::= NumericString (SIZE (1..16))
    .opt (StrAt (Tag.ctx 0) .numeric 1 16),
    -- TerminalIdentifier ::= PrintableString (SIZE (1..24))
    .opt (StrAt (Tag.ctx 1) .printable 1 24),
    -- PrivateDomainName ::= CHOICE { NumericString (SIZE (1..16)),
    -- PrintableString (SIZE (1..16)) }
    .opt (fun x => ∃ v, x = .cons (Tag.ctx 2) [v] ∧ NumOrPrint 1 16 1 16 v),
    -- OrganizationName ::= PrintableString (SIZE (1..64))
    .opt (StrAt (Tag.ctx 3) .printable 1 64),
    -- NumericUserIdentifier ::= NumericString (SIZE (1..32))
    .opt (StrAt (Tag.ctx 4) .numeric 1 32),
    -- PersonalName
    .opt (fun x => ∃ ps, x = .cons (Tag.ctx 5) ps ∧ PersonalNameComps .printable ps),
    -- OrganizationalUnitNames ::= SEQUENCE SIZE (1..4) OF PrintableString (SIZE (1..32))
    .opt (fun x => ∃ us, x = .cons (Tag.ctx 6) us ∧ SizeOf 1 4 (UStr .printable 1 32) us)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Built-in Domain-defined Attributes

  BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE
                      (1..ub-domain-defined-attributes) OF
                      BuiltInDomainDefinedAttribute

  BuiltInDomainDefinedAttribute ::= SEQUENCE {
     type PrintableString (SIZE
                     (1..ub-domain-defined-attribute-type-length)),
     value PrintableString (SIZE
                     (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  -- Extension Domain-defined Attributes

  teletex-domain-defined-attributes INTEGER ::= 6

  TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
     (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute

  TeletexDomainDefinedAttribute ::= SEQUENCE {
          type TeletexString
                 (SIZE (1..ub-domain-defined-attribute-type-length)),
          value TeletexString
                 (SIZE (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
-/
/-- A domain-defined attribute: SEQUENCE { type (SIZE (1..8)), value
(SIZE (1..128)) }, strings of kind `k`. -/
def DomainDefinedAttributeOk (k : StringKind) (d : Node) : Prop :=
  ∃ t v, d = seqDer [t, v] ∧ UStr k 1 8 t ∧ UStr k 1 128 v

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Built-in Domain-defined Attributes

  BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE
                      (1..ub-domain-defined-attributes) OF
                      BuiltInDomainDefinedAttribute

  BuiltInDomainDefinedAttribute ::= SEQUENCE {
     type PrintableString (SIZE
                     (1..ub-domain-defined-attribute-type-length)),
     value PrintableString (SIZE
                     (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  -- Extension Domain-defined Attributes

  teletex-domain-defined-attributes INTEGER ::= 6

  TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
     (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute

  TeletexDomainDefinedAttribute ::= SEQUENCE {
          type TeletexString
                 (SIZE (1..ub-domain-defined-attribute-type-length)),
          value TeletexString
                 (SIZE (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
-/
/-- BuiltInDomainDefinedAttributes ::= SEQUENCE SIZE (1..4) OF
BuiltInDomainDefinedAttribute (PrintableString); also
TeletexDomainDefinedAttributes with TeletexString. -/
def DomainDefinedAttributesOk (k : StringKind) (d : Node) : Prop :=
  ∃ xs, d = seqDer xs ∧ SizeOf 1 4 (DomainDefinedAttributeOk k) xs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  PDSParameter ::= SET {
     printable-string PrintableString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-pds-parameter-length INTEGER ::= 30
-/
-- Also ITU-T X.690 clause 10.3 (not an RFC; its text is not quoted here).
/-- PDSParameter ::= SET { printable-string PrintableString
(SIZE (1..30)) OPTIONAL, teletex-string TeletexString (SIZE (1..30)) OPTIONAL } -/
def PDSParameterOk (d : Node) : Prop :=
  ∃ cs, d = setDer cs ∧ SeqComps [.opt (UStr .printable 1 30), .opt (UStr .teletex 1 30)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  unformatted-postal-address INTEGER ::= 16

  UnformattedPostalAddress ::= SET {
     printable-address SEQUENCE SIZE (1..ub-pds-physical-address-lines)
          OF PrintableString (SIZE (1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
          (SIZE (1..ub-unformatted-address-length)) OPTIONAL }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6

  ub-unformatted-address-length INTEGER ::= 180
-/
-- Also ITU-T X.690 clause 10.3 (not an RFC; its text is not quoted here).
/-- UnformattedPostalAddress ::= SET { printable-address SEQUENCE SIZE
(1..6) OF PrintableString (SIZE (1..30)) OPTIONAL, teletex-string
TeletexString (SIZE (1..180)) OPTIONAL } -/
def UnformattedPostalAddressOk (d : Node) : Prop :=
  ∃ cs, d = setDer cs ∧
    SeqComps [.opt (fun x => ∃ ls, x = seqDer ls ∧ SizeOf 1 6 (UStr .printable 1 30) ls),
      .opt (UStr .teletex 1 180)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
/-- PresentationAddress ::= SEQUENCE { pSelector [0] EXPLICIT OCTET STRING
OPTIONAL, sSelector [1] EXPLICIT OCTET STRING OPTIONAL, tSelector [2]
EXPLICIT OCTET STRING OPTIONAL, nAddresses [3] EXPLICIT SET SIZE (1..MAX)
OF OCTET STRING }; the SET OF in DER order (X.690 11.6). -/
def PresentationAddressComps (cs : List Node) : Prop :=
  let octets : Node → Prop := fun x => ∃ b, x = octetsDer b
  SeqComps [.opt (fun x => ∃ o, x = .cons (Tag.ctx 0) [o] ∧ octets o),
    .opt (fun x => ∃ o, x = .cons (Tag.ctx 1) [o] ∧ octets o),
    .opt (fun x => ∃ o, x = .cons (Tag.ctx 2) [o] ∧ octets o),
    .req (fun x => ∃ ns, x = .cons (Tag.ctx 3) [setDer ns] ∧ ns ≠ [] ∧ (∀ n ∈ ns, octets n) ∧ SetOfOrder .der ns)] cs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  extended-network-address INTEGER ::= 22

  ExtendedNetworkAddress ::= CHOICE {
     e163-4-address SEQUENCE {
        number      [0] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-number-length)),
        sub-address [1] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-sub-address-length))
                         OPTIONAL },
     psap-address   [0] IMPLICIT PresentationAddress }

RFC 5280 Appendix A.1:
  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
-/
/-- ExtendedNetworkAddress ::= CHOICE { e163-4-address SEQUENCE { number
[0] IMPLICIT NumericString (SIZE (1..15)), sub-address [1] IMPLICIT
NumericString (SIZE (1..40)) OPTIONAL }, psap-address [0] IMPLICIT
PresentationAddress } -/
def ExtendedNetworkAddressOk (d : Node) : Prop :=
  (∃ cs, d = seqDer cs ∧ SeqComps [.req (StrAt (Tag.ctx 0) .numeric 1 15), .opt (StrAt (Tag.ctx 1) .numeric 1 40)] cs) ∨
  (∃ cs, d = .cons (Tag.ctx 0) cs ∧ PresentationAddressComps cs)

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Extension types and attribute values

  common-name INTEGER ::= 1

  CommonName ::= PrintableString (SIZE (1..ub-common-name-length))

  teletex-common-name INTEGER ::= 2

  TeletexCommonName ::= TeletexString (SIZE (1..ub-common-name-length))

  teletex-organization-name INTEGER ::= 3

  TeletexOrganizationName ::=
                  TeletexString (SIZE (1..ub-organization-name-length))

  teletex-personal-name INTEGER ::= 4

  TeletexPersonalName ::= SET {
     surname     [0] IMPLICIT TeletexString
                      (SIZE (1..ub-surname-length)),
     given-name  [1] IMPLICIT TeletexString
                      (SIZE (1..ub-given-name-length)) OPTIONAL,
     initials    [2] IMPLICIT TeletexString
                      (SIZE (1..ub-initials-length)) OPTIONAL,
     generation-qualifier [3] IMPLICIT TeletexString
                      (SIZE (1..ub-generation-qualifier-length))
                      OPTIONAL }

  teletex-organizational-unit-names INTEGER ::= 5

  TeletexOrganizationalUnitNames ::= SEQUENCE SIZE
        (1..ub-organizational-units) OF TeletexOrganizationalUnitName

  TeletexOrganizationalUnitName ::= TeletexString
                    (SIZE (1..ub-organizational-unit-name-length))

  pds-name INTEGER ::= 7

  PDSName ::= PrintableString (SIZE (1..ub-pds-name-length))

  physical-delivery-country-name INTEGER ::= 8

  PhysicalDeliveryCountryName ::= CHOICE {
     x121-dcc-code NumericString (SIZE (ub-country-name-numeric-length)),
     iso-3166-alpha2-code PrintableString
                                 (SIZE (ub-country-name-alpha-length)) }

  postal-code INTEGER ::= 9

  PostalCode ::= CHOICE {
     numeric-code   NumericString (SIZE (1..ub-postal-code-length)),
     printable-code PrintableString (SIZE (1..ub-postal-code-length)) }

  physical-delivery-office-name INTEGER ::= 10

  PhysicalDeliveryOfficeName ::= PDSParameter

  physical-delivery-office-number INTEGER ::= 11

  PhysicalDeliveryOfficeNumber ::= PDSParameter

  extension-OR-address-components INTEGER ::= 12

  ExtensionORAddressComponents ::= PDSParameter

  physical-delivery-personal-name INTEGER ::= 13

  PhysicalDeliveryPersonalName ::= PDSParameter

  physical-delivery-organization-name INTEGER ::= 14

  PhysicalDeliveryOrganizationName ::= PDSParameter

  extension-physical-delivery-address-components INTEGER ::= 15

  ExtensionPhysicalDeliveryAddressComponents ::= PDSParameter

  unformatted-postal-address INTEGER ::= 16

  UnformattedPostalAddress ::= SET {
     printable-address SEQUENCE SIZE (1..ub-pds-physical-address-lines)
          OF PrintableString (SIZE (1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
          (SIZE (1..ub-unformatted-address-length)) OPTIONAL }

  street-address INTEGER ::= 17

  StreetAddress ::= PDSParameter

  post-office-box-address INTEGER ::= 18

  PostOfficeBoxAddress ::= PDSParameter

  poste-restante-address INTEGER ::= 19

  PosteRestanteAddress ::= PDSParameter

  unique-postal-name INTEGER ::= 20

  UniquePostalName ::= PDSParameter

  local-postal-attributes INTEGER ::= 21

  LocalPostalAttributes ::= PDSParameter

  PDSParameter ::= SET {
     printable-string PrintableString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL,
     teletex-string TeletexString
                  (SIZE(1..ub-pds-parameter-length)) OPTIONAL }

  extended-network-address INTEGER ::= 22

  ExtendedNetworkAddress ::= CHOICE {
     e163-4-address SEQUENCE {
        number      [0] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-number-length)),
        sub-address [1] IMPLICIT NumericString
                         (SIZE (1..ub-e163-4-sub-address-length))
                         OPTIONAL },
     psap-address   [0] IMPLICIT PresentationAddress }

  PresentationAddress ::= SEQUENCE {
      pSelector     [0] EXPLICIT OCTET STRING OPTIONAL,
      sSelector     [1] EXPLICIT OCTET STRING OPTIONAL,
      tSelector     [2] EXPLICIT OCTET STRING OPTIONAL,
      nAddresses    [3] EXPLICIT SET SIZE (1..MAX) OF OCTET STRING }

  terminal-type  INTEGER ::= 23

  TerminalType ::= INTEGER {
     telex        (3),
     teletex      (4),
     g3-facsimile (5),
     g4-facsimile (6),
     ia5-terminal (7),
     videotex     (8) } (0..ub-integer-options)

RFC 5280 Appendix A.1:
  -- Extension Domain-defined Attributes

  teletex-domain-defined-attributes INTEGER ::= 6

  TeletexDomainDefinedAttributes ::= SEQUENCE SIZE
     (1..ub-domain-defined-attributes) OF TeletexDomainDefinedAttribute

  TeletexDomainDefinedAttribute ::= SEQUENCE {
          type TeletexString
                 (SIZE (1..ub-domain-defined-attribute-type-length)),
          value TeletexString
                 (SIZE (1..ub-domain-defined-attribute-value-length)) }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-common-name-length INTEGER ::= 64
  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128

  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5
  ub-integer-options INTEGER ::= 256

  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4
  ub-pds-name-length INTEGER ::= 16
  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6
  ub-postal-code-length INTEGER ::= 16

  ub-surname-length INTEGER ::= 40

  ub-unformatted-address-length INTEGER ::= 180
-/
/-- The value of an extension attribute, by its extension-attribute-type
(Appendix A.1, "Extension types and attribute values"). Types A.1 does not
define are ANY. -/
def ExtensionAttributeValueOk (n : Int) (v : Node) : Prop :=
  -- common-name 1: PrintableString (SIZE (1..ub-common-name-length = 64))
  if n = 1 then UStr .printable 1 64 v
  -- teletex-common-name 2, teletex-organization-name 3: TeletexString (SIZE (1..64))
  else if n = 2 ∨ n = 3 then UStr .teletex 1 64 v
  -- teletex-personal-name 4
  else if n = 4 then ∃ ps, v = setDer ps ∧ PersonalNameComps .teletex ps
  -- teletex-organizational-unit-names 5: SEQUENCE SIZE (1..4) OF TeletexString (SIZE (1..32))
  else if n = 5 then ∃ us, v = seqDer us ∧ SizeOf 1 4 (UStr .teletex 1 32) us
  -- teletex-domain-defined-attributes 6
  else if n = 6 then DomainDefinedAttributesOk .teletex v
  -- pds-name 7: PrintableString (SIZE (1..16))
  else if n = 7 then UStr .printable 1 16 v
  -- physical-delivery-country-name 8
  else if n = 8 then CountryChoice v
  -- postal-code 9: CHOICE { NumericString (SIZE (1..16)), PrintableString (SIZE (1..16)) }
  else if n = 9 then NumOrPrint 1 16 1 16 v
  -- 10..15 and 17..21: PDSParameter
  else if (10 ≤ n ∧ n ≤ 15) ∨ (17 ≤ n ∧ n ≤ 21) then PDSParameterOk v
  -- unformatted-postal-address 16
  else if n = 16 then UnformattedPostalAddressOk v
  -- extended-network-address 22
  else if n = 22 then ExtendedNetworkAddressOk v
  -- terminal-type 23: INTEGER (0..ub-integer-options = 256)
  else if n = 23 then IntIn (Tag.univ 2) 0 256 v
  else True

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Extension Attributes

  ExtensionAttributes ::= SET SIZE (1..ub-extension-attributes) OF
                 ExtensionAttribute

  ExtensionAttribute ::=  SEQUENCE {
     extension-attribute-type [0] IMPLICIT INTEGER
                     (0..ub-extension-attributes),
     extension-attribute-value [1]
                     ANY DEFINED BY extension-attribute-type }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-extension-attributes INTEGER ::= 256
-/
/-- ExtensionAttribute ::= SEQUENCE { extension-attribute-type [0] IMPLICIT
INTEGER (0..ub-extension-attributes = 256), extension-attribute-value [1]
ANY DEFINED BY extension-attribute-type } -/
def ExtensionAttributeOk (d : Node) : Prop :=
  ∃ n v, d = seqDer [.prim (Tag.ctx 0) (intContent n), .cons (Tag.ctx 1) [v]] ∧ 0 ≤ n ∧ n ≤ 256 ∧
    ExtensionAttributeValueOk n v

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- Extension Attributes

  ExtensionAttributes ::= SET SIZE (1..ub-extension-attributes) OF
                 ExtensionAttribute

  ExtensionAttribute ::=  SEQUENCE {
     extension-attribute-type [0] IMPLICIT INTEGER
                     (0..ub-extension-attributes),
     extension-attribute-value [1]
                     ANY DEFINED BY extension-attribute-type }

RFC 5280 Appendix A.1:
  --  specifications of Upper Bounds MUST be regarded as mandatory
  --  from Annex B of ITU-T X.411 Reference Definition of MTS Parameter
  --  Upper Bounds

  -- Upper Bounds

  ub-extension-attributes INTEGER ::= 256
-/
-- Also ITU-T X.690 clause 11.6 (not an RFC; its text is not quoted here).
/-- ExtensionAttributes ::= SET SIZE (1..256) OF ExtensionAttribute, in DER
SET OF order (X.690 11.6). -/
def ExtensionAttributesOk (d : Node) : Prop :=
  ∃ xs, d = setDer xs ∧ SizeOf 1 256 ExtensionAttributeOk xs ∧ SetOfOrder .der xs

/- RFC text (verbatim):
RFC 5280 Appendix A.1:
  -- X.400 address syntax starts here

  ORAddress ::= SEQUENCE {
     built-in-standard-attributes BuiltInStandardAttributes,
     built-in-domain-defined-attributes
                     BuiltInDomainDefinedAttributes OPTIONAL,
     -- see also teletex-domain-defined-attributes
     extension-attributes ExtensionAttributes OPTIONAL }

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
  ub-match INTEGER ::= 128
  ub-emailaddress-length INTEGER ::= 255
  ub-common-name-length INTEGER ::= 64
  ub-country-name-alpha-length INTEGER ::= 2
  ub-country-name-numeric-length INTEGER ::= 3
  ub-domain-defined-attributes INTEGER ::= 4
  ub-domain-defined-attribute-type-length INTEGER ::= 8
  ub-domain-defined-attribute-value-length INTEGER ::= 128
  ub-domain-name-length INTEGER ::= 16
  ub-extension-attributes INTEGER ::= 256
  ub-e163-4-number-length INTEGER ::= 15
  ub-e163-4-sub-address-length INTEGER ::= 40
  ub-generation-qualifier-length INTEGER ::= 3
  ub-given-name-length INTEGER ::= 16
  ub-initials-length INTEGER ::= 5
  ub-integer-options INTEGER ::= 256
  ub-numeric-user-id-length INTEGER ::= 32
  ub-organization-name-length INTEGER ::= 64
  ub-organizational-unit-name-length INTEGER ::= 32
  ub-organizational-units INTEGER ::= 4
  ub-pds-name-length INTEGER ::= 16
  ub-pds-parameter-length INTEGER ::= 30
  ub-pds-physical-address-lines INTEGER ::= 6
  ub-postal-code-length INTEGER ::= 16
  ub-pseudonym INTEGER ::= 128
  ub-surname-length INTEGER ::= 40
  ub-terminal-id-length INTEGER ::= 24
  ub-unformatted-address-length INTEGER ::= 180
  ub-x121-address-length INTEGER ::= 16
-/
/-- ORAddress ::= SEQUENCE { built-in-standard-attributes,
built-in-domain-defined-attributes OPTIONAL, extension-attributes OPTIONAL } -/
def ORAddressSyntax (cs : List Node) : Prop :=
  SeqComps [.req BuiltInStandardAttributesOk, .opt (DomainDefinedAttributesOk .printable),
    .opt ExtensionAttributesOk] cs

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
  If the subjectAltName extension is present, the sequence MUST contain
  at least one entry.  Unlike the subject field, conforming CAs MUST
  NOT issue certificates with subjectAltNames containing empty
  GeneralName fields.  For example, an rfc822Name is represented as an
  IA5String.  While an empty string is a valid IA5String, such an
  rfc822Name is not permitted by this profile.  The behavior of clients
  that encounter such a certificate when processing a certification
  path is not defined by this profile.
-/
def isIA5 (s : Bytes) : Prop := ∀ c ∈ s.codes, c < 128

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
  OtherName ::= SEQUENCE {
       type-id    OBJECT IDENTIFIER,
       value      [0] EXPLICIT ANY DEFINED BY type-id }

RFC 5280 4.2.1.6:
  EDIPartyName ::= SEQUENCE {
       nameAssigner            [0]     DirectoryString OPTIONAL,
       partyName               [1]     DirectoryString }

RFC 5280 Appendix A.1:
  -- X.400 address syntax starts here

  ORAddress ::= SEQUENCE {
     built-in-standard-attributes BuiltInStandardAttributes,
     built-in-domain-defined-attributes
                     BuiltInDomainDefinedAttributes OPTIONAL,
     -- see also teletex-domain-defined-attributes
     extension-attributes ExtensionAttributes OPTIONAL }

RFC 5280 4.2.1.6:
  When the subjectAltName extension contains a DN in the directoryName,
  the encoding rules are the same as those specified for the issuer
  field in Section 4.1.2.4.  The DN MUST be unique for each subject
  entity certified by the one CA as defined by the issuer field.  A CA
  MAY issue more than one certificate with the same DN to the same
  subject entity.
-/
def GeneralName.Syntax : GeneralName → Prop
  | .otherName o _ => o.valid
  | .rfc822Name s => isIA5 s
  | .dNSName s => isIA5 s
  | .x400Address cs => ORAddressSyntax cs
  | .directoryName n => n.Syntax
  | .ediPartyName a p => (∀ s, a = some s → DirectoryStringSyntax s) ∧ DirectoryStringSyntax p
  | .uniformResourceIdentifier s => isIA5 s
  | .iPAddress _ => True
  | .registeredID o => o.valid

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
  GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName

RFC 5280 4.2.1.6:
  If the subjectAltName extension is present, the sequence MUST contain
  at least one entry.  Unlike the subject field, conforming CAs MUST
  NOT issue certificates with subjectAltNames containing empty
  GeneralName fields.  For example, an rfc822Name is represented as an
  IA5String.  While an empty string is a valid IA5String, such an
  rfc822Name is not permitted by this profile.  The behavior of clients
  that encounter such a certificate when processing a certification
  path is not defined by this profile.
-/
/-- GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName -/
def GeneralNamesSyntax (gs : List GeneralName) : Prop := gs ≠ [] ∧ ∀ g ∈ gs, g.Syntax

/- No RFC rule: the component encodings of a GeneralNames sequence -/
def generalNamesChildren (gs : List GeneralName) : List Node := gs.map GeneralName.der

end

end X509Spec
