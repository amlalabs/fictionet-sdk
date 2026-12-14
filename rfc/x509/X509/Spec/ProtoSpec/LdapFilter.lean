import X509.Spec.ProtoSpec.LdapCore

namespace X509Spec

open Classical

noncomputable section

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")

RFC 4515 3:
   The <valueencoding> rule ensures that the entire filter string is a
   valid UTF-8 string and provides that the octets that represent the
   ASCII characters "*" (ASCII 0x2a), "(" (ASCII 0x28), ")" (ASCII
   0x29), "\" (ASCII 0x5c), and NUL (ASCII 0x00) are represented as a
   backslash "\" (ASCII 0x5c) followed by the two hexadecimal digits
   representing the value of the encoded octet.
-/
/-- RFC 4515 3: valueencoding = 0*(normal / escaped); normal = UTF1SUBSET /
UTFMB; escaped = ESC HEX HEX. UTFMB octets are checked by the UTF-8 rule
on the whole filter (`LdapFilter`). -/
inductive ValueEncoding : List Nat → Prop
  | nil : ValueEncoding []
  /- RFC text (verbatim):
  RFC 4515 3:
        assertionvalue = valueencoding
        ; The <valueencoding> rule is used to encode an <AssertionValue>
        ; from Section 4.1.6 of [RFC4511].
        valueencoding  = 0*(normal / escaped)
        normal         = UTF1SUBSET / UTFMB
        escaped        = ESC HEX HEX
        UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                            ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                            ; RPAREN, ASTERISK, and ESC.
  -/
  | normal {c : Nat} {r : List Nat} : (isUtf1Subset c ∨ 128 ≤ c) → ValueEncoding r → ValueEncoding (c :: r)
  /- RFC text (verbatim):
  RFC 4515 3:
        assertionvalue = valueencoding
        ; The <valueencoding> rule is used to encode an <AssertionValue>
        ; from Section 4.1.6 of [RFC4511].
        valueencoding  = 0*(normal / escaped)
        normal         = UTF1SUBSET / UTFMB
        escaped        = ESC HEX HEX
        UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                            ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                            ; RPAREN, ASTERISK, and ESC.

  RFC 4515 3:
     The <valueencoding> rule ensures that the entire filter string is a
     valid UTF-8 string and provides that the octets that represent the
     ASCII characters "*" (ASCII 0x2a), "(" (ASCII 0x28), ")" (ASCII
     0x29), "\" (ASCII 0x5c), and NUL (ASCII 0x00) are represented as a
     backslash "\" (ASCII 0x5c) followed by the two hexadecimal digits
     representing the value of the encoded octet.
  -/
  | escaped {h1 h2 : Nat} {r : List Nat} :
      isHexDig h1 → isHexDig h2 → ValueEncoding r → ValueEncoding (92 :: h1 :: h2 :: r)

/- RFC text (verbatim):
RFC 4515 3:
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
-/
/-- RFC 4515 3: any = ASTERISK *(assertionvalue ASTERISK) -/
def FilterAny (s : List Nat) : Prop :=
  ∃ vs : List (List Nat), s = 42 :: vs.flatMap (fun v => v ++ [42]) ∧ ∀ v ∈ vs, ValueEncoding v

/- RFC text (verbatim):
RFC 4515 3:
      dnattrs        = COLON "dn"

RFC 2234 2.3:
   ABNF permits specifying literal text string directly, enclosed in
   quotation-marks.  Hence:

        command     =  "command string"

   Literal text strings are interpreted as a concatenated set of
   printable characters.

        NOTE:     ABNF strings are case-insensitive and
                  the character set for these strings is us-ascii.

   Hence:

        rulename = "abc"

   and:

        rulename = "aBc"

   will match "abc", "Abc", "aBc", "abC", "ABc", "aBC", "AbC" and "ABC".
-/
/-- RFC 4515 3: dnattrs = COLON "dn" (case-insensitive literal) -/
def FilterDnAttrs (s : List Nat) : Prop := ∃ d, s = 58 :: d ∧ CiEq d [100, 110]

/- RFC text (verbatim):
RFC 4515 3:
      matchingrule   = COLON oid
-/
/-- RFC 4515 3: matchingrule = COLON oid -/
def FilterMatchingRule (s : List Nat) : Prop := ∃ o, s = 58 :: o ∧ LdapOid o

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")
-/
/-- RFC 4515 3: item = simple / present / substring / extensible -/
def FilterItem (s : List Nat) : Prop :=
  -- simple = attr filtertype assertionvalue
  (∃ a ft v, s = a ++ ft ++ v ∧ AttributeDescription a ∧
     ft ∈ [[61], [126, 61], [62, 61], [60, 61]] ∧ ValueEncoding v) ∨
  -- present = attr EQUALS ASTERISK
  (∃ a, s = a ++ [61, 42] ∧ AttributeDescription a) ∨
  -- substring = attr EQUALS [initial] any [final]
  (∃ a i an f, s = a ++ [61] ++ i ++ an ++ f ∧ AttributeDescription a ∧ ValueEncoding i ∧
     FilterAny an ∧ ValueEncoding f) ∨
  -- extensible = ( attr [dnattrs] [matchingrule] COLON EQUALS assertionvalue )
  (∃ a da mr v, s = a ++ da ++ mr ++ [58, 61] ++ v ∧ AttributeDescription a ∧
     (da = [] ∨ FilterDnAttrs da) ∧ (mr = [] ∨ FilterMatchingRule mr) ∧ ValueEncoding v) ∨
  --   / ( [dnattrs] matchingrule COLON EQUALS assertionvalue )
  (∃ da mr v, s = da ++ mr ++ [58, 61] ++ v ∧ (da = [] ∨ FilterDnAttrs da) ∧
     FilterMatchingRule mr ∧ ValueEncoding v)

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

      filter         = LPAREN filtercomp RPAREN
      filtercomp     = and / or / not / item
      and            = AMPERSAND filterlist
      or             = VERTBAR filterlist
      not            = EXCLAMATION filter
      filterlist     = 1*filter
      item           = simple / present / substring / extensible
      simple         = attr filtertype assertionvalue
      filtertype     = equal / approx / greaterorequal / lessorequal
      equal          = EQUALS
      approx         = TILDE EQUALS
      greaterorequal = RANGLE EQUALS
      lessorequal    = LANGLE EQUALS
      extensible     = ( attr [dnattrs]
                           [matchingrule] COLON EQUALS assertionvalue )
                       / ( [dnattrs]
                            matchingrule COLON EQUALS assertionvalue )
      present        = attr EQUALS ASTERISK
      substring      = attr EQUALS [initial] any [final]
      initial        = assertionvalue
      any            = ASTERISK *(assertionvalue ASTERISK)
      final          = assertionvalue
      attr           = attributedescription
                         ; The attributedescription rule is defined in
                         ; Section 2.5 of [RFC4512].
      dnattrs        = COLON "dn"
      matchingrule   = COLON oid
      assertionvalue = valueencoding
      ; The <valueencoding> rule is used to encode an <AssertionValue>
      ; from Section 4.1.6 of [RFC4511].
      valueencoding  = 0*(normal / escaped)
      normal         = UTF1SUBSET / UTFMB
      escaped        = ESC HEX HEX
      UTF1SUBSET     = %x01-27 / %x2B-5B / %x5D-7F
                          ; UTF1SUBSET excludes 0x00 (NUL), LPAREN,
                          ; RPAREN, ASTERISK, and ESC.
      EXCLAMATION    = %x21 ; exclamation mark ("!")
      AMPERSAND      = %x26 ; ampersand (or AND symbol) ("&")
      ASTERISK       = %x2A ; asterisk ("*")
      COLON          = %x3A ; colon (":")
      VERTBAR        = %x7C ; vertical bar (or pipe) ("|")
      TILDE          = %x7E ; tilde ("~")
-/
/-- RFC 4515 3: filter = LPAREN filtercomp RPAREN; filtercomp = and / or /
not / item; and = AMPERSAND filterlist; or = VERTBAR filterlist; not =
EXCLAMATION filter; filterlist = 1*filter -/
inductive FilterSyntax : List Nat → Prop
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
        filterlist     = 1*filter
        item           = simple / present / substring / extensible
  -/
  | item {s : List Nat} : FilterItem s → FilterSyntax (40 :: s ++ [41])
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
        filterlist     = 1*filter
  -/
  | and {fs : List (List Nat)} :
      fs ≠ [] → (∀ f ∈ fs, FilterSyntax f) → FilterSyntax (40 :: 38 :: fs.flatten ++ [41])
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
        filterlist     = 1*filter
  -/
  | or {fs : List (List Nat)} :
      fs ≠ [] → (∀ f ∈ fs, FilterSyntax f) → FilterSyntax (40 :: 124 :: fs.flatten ++ [41])
  /- RFC text (verbatim):
  RFC 4515 3:
        filter         = LPAREN filtercomp RPAREN
        filtercomp     = and / or / not / item
        and            = AMPERSAND filterlist
        or             = VERTBAR filterlist
        not            = EXCLAMATION filter
  -/
  | not {f : List Nat} : FilterSyntax f → FilterSyntax (40 :: 33 :: f ++ [41])

/- RFC text (verbatim):
RFC 4515 3:
3.  String Search Filter Definition

   The string representation of an LDAP search filter is a string of
   UTF-8 [RFC3629] encoded Unicode characters [Unicode] that is defined
   by the following grammar, following the ABNF notation defined in
   [RFC4234].  The productions used that are not defined here are
   defined in Section 1.4 (Common ABNF Productions) of [RFC4512] unless
   otherwise noted.  The filter format uses a prefix notation.

RFC 4515 3:
   The <valueencoding> rule ensures that the entire filter string is a
   valid UTF-8 string and provides that the octets that represent the
   ASCII characters "*" (ASCII 0x2a), "(" (ASCII 0x28), ")" (ASCII
   0x29), "\" (ASCII 0x5c), and NUL (ASCII 0x00) are represented as a
   backslash "\" (ASCII 0x5c) followed by the two hexadecimal digits
   representing the value of the encoded octet.

RFC 4515 3:
   As indicated by the <valueencoding> rule, implementations MUST escape
   all octets greater than 0x7F that are not part of a valid UTF-8
   encoding sequence when they generate a string representation of a
   search filter.  Implementations SHOULD accept as input strings that
   are not valid UTF-8 strings.  This is necessary because RFC 2254 did
   not clearly define the term "string representation" (and in
   particular did not mention that the string representation of an LDAP
   search filter is a string of UTF-8-encoded Unicode characters).
-/
/-- RFC 4515 3: the filter is a UTF-8 string with the grammar above. -/
def LdapFilter (s : List Nat) : Prop := (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ s = cps.flatMap utf8Encode) ∧ FilterSyntax s

/- RFC text (verbatim):
RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.
-/
/-- One field of an LDAP URL: no literal '?' ("It is the single Reserved
character '?' and occurs inside a <dn>, <filter>, or other element of an
LDAP URL", RFC 4516 2.1) and its decoded octets satisfy `ok`. -/
def LdapField (raw : List Nat) (ok : List Nat → Prop) : Prop :=
  63 ∉ raw ∧ ∃ d, PctDecode raw d ∧ ok d

/- RFC text (verbatim):
RFC 4516 2:
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

RFC 4516 2:
   The <extensions> construct provides the LDAP URL with an
   extensibility mechanism, allowing the capabilities of the URL to be
   extended in the future.  Extensions are a simple comma-separated list
   of type=value pairs, where the =value portion MAY be omitted for
   options not requiring it.  Each type=value pair is a separate
   extension.  These LDAP URL extensions are not necessarily related to
   any of the LDAP extension mechanisms.  Extensions may be supported or
   unsupported by the client resolving the URL.  An extension prefixed
   with a '!' character (ASCII 0x21) is critical.  An extension not
   prefixed with a '!' character is non-critical.

RFC 4511 4.1.2:
4.1.2.  String Types

   The LDAPString is a notational convenience to indicate that, although
   strings of LDAPString type encode as ASN.1 OCTET STRING types, the
   [ISO10646] character set (a superset of [Unicode]) is used, encoded
   following the UTF-8 [RFC3629] algorithm.  Note that Unicode
   characters U+0000 through U+007F are the same as ASCII 0 through 127,
   respectively, and have the same single octet UTF-8 encoding.  Other
   Unicode characters have a multiple octet UTF-8 encoding.

        LDAPString ::= OCTET STRING -- UTF-8 encoded,
                                    -- [ISO10646] characters

RFC 4516 2.1:
   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.
-/
/-- RFC 4516 2: extension = [EXCLAMATION] extype [EQUALS exvalue];
extype = oid; exvalue = LDAPString (UTF-8, RFC 4511 4.1.2; RFC 4516 2.1
allows NUL octets here only). -/
def LdapExtension (d : List Nat) : Prop :=
  ∃ bang t v, d = bang ++ t ++ v ∧ (bang = [] ∨ bang = [33]) ∧ LdapOid t ∧
    (v = [] ∨ ∃ x, v = 61 :: x ∧ (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ x = cps.flatMap utf8Encode))

/- RFC text (verbatim):
RFC 4516 2:
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.
-/
/-- RFC 4516 2: extensions = extension *(COMMA extension). A comma inside
an exvalue is percent-encoded (2.1), so the literal commas separate. -/
def LdapExtensions (raw : List Nat) : Prop :=
  63 ∉ raw ∧ ∃ parts : List (List Nat), parts ≠ [] ∧ raw = [44].intercalate parts ∧
    ∀ part ∈ parts, 44 ∉ part ∧ ∃ d, PctDecode part d ∧ LdapExtension d

/- RFC text (verbatim):
RFC 4516 2:
2.  URL Definition

   An LDAP URL begins with the protocol prefix "ldap" and is defined by
   the following grammar, following the ABNF notation defined in
   [RFC4234].

      ldapurl     = scheme COLON SLASH SLASH [host [COLON port]]
                       [SLASH dn [QUESTION [attributes]
                       [QUESTION [scope] [QUESTION [filter]
                       [QUESTION extensions]]]]]
                                      ; <host> and <port> are defined
                                      ;   in Sections 3.2.2 and 3.2.3
                                      ;   of [RFC3986].
                                      ; <filter> is from Section 3 of
                                      ;   [RFC4515], subject to the
                                      ;   provisions of the
                                      ;   "Percent-Encoding" section
                                      ;   below.

      scheme      = "ldap"
      dn          = distinguishedName ; From Section 3 of [RFC4514],
                                      ; subject to the provisions of
                                      ; the "Percent-Encoding"
                                      ; section below.

      attributes  = attrdesc *(COMMA attrdesc)
      attrdesc    = selector *(COMMA selector)
      selector    = attributeSelector ; From Section 4.5.1 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      scope       = "base" / "one" / "sub"
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      EXCLAMATION = %x21              ; exclamation mark ("!")
      SLASH       = %x2F              ; forward slash ("/")
      COLON       = %x3A              ; colon (":")
      QUESTION    = %x3F              ; question mark ("?")

RFC 4516 2:
   The <scope> construct is used to specify the scope of the search to
   perform in the given LDAP server.  The allowable scopes are "base"
   for a base object search, "one" for a one-level search, or "sub" for
   a subtree search.
-/
/-- RFC 4516 2: the fields after <attributes>:
[QUESTION [scope] [QUESTION [filter] [QUESTION extensions]]];
scope = "base" / "one" / "sub". -/
def LdapAfterAttributes (q : List Nat) : Prop :=
  q = [] ∨ ∃ scRaw q3, q = 63 :: scRaw ++ q3 ∧
    LdapField scRaw (fun d => d = [] ∨ CiEq d [98, 97, 115, 101] ∨ CiEq d [111, 110, 101] ∨ CiEq d [115, 117, 98]) ∧
    (q3 = [] ∨ ∃ fRaw q4, q3 = 63 :: fRaw ++ q4 ∧ LdapField fRaw (fun d => d = [] ∨ LdapFilter d) ∧
      (q4 = [] ∨ ∃ eRaw, q4 = 63 :: eRaw ∧ LdapExtensions eRaw))

/- RFC text (verbatim):
RFC 4516 2:
      attributes  = attrdesc *(COMMA attrdesc)
      attrdesc    = selector *(COMMA selector)
      selector    = attributeSelector ; From Section 4.5.1 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

RFC 4511 4.5.1.8:
4.5.1.8.  SearchRequest.attributes

   A selection list of the attributes to be returned from each entry
   that matches the search filter.  Attributes that are subtypes of
   listed attributes are implicitly included.  LDAPString values of this
   field are constrained to the following Augmented Backus-Naur Form
   (ABNF) [RFC4234]:

      attributeSelector = attributedescription / selectorspecial

      selectorspecial = noattrs / alluserattrs

      noattrs = %x31.2E.31 ; "1.1"

      alluserattrs = %x2A ; asterisk ("*")

      The <attributedescription> production is defined in Section 2.5 of
      [RFC4512].
-/
/-- RFC 4516 2: attributes = attrdesc *(COMMA attrdesc); attrdesc =
selector *(COMMA selector): one or more selectors separated by commas.
`sels` is the decoded list, `none` when the field is empty. -/
def LdapAttributesField (raw : List Nat) (sels : Option (List (List Nat))) : Prop :=
  63 ∉ raw ∧
  ((raw = [] ∧ sels = none) ∨
   ∃ (d : List Nat) (xs : List (List Nat)), raw ≠ [] ∧ PctDecode raw d ∧ xs ≠ [] ∧ (∀ x ∈ xs, AttributeSelector x) ∧
     d = [44].intercalate xs ∧ sels = some xs)

/- RFC text (verbatim):
RFC 4516 2:
2.  URL Definition

   An LDAP URL begins with the protocol prefix "ldap" and is defined by
   the following grammar, following the ABNF notation defined in
   [RFC4234].

      ldapurl     = scheme COLON SLASH SLASH [host [COLON port]]
                       [SLASH dn [QUESTION [attributes]
                       [QUESTION [scope] [QUESTION [filter]
                       [QUESTION extensions]]]]]
                                      ; <host> and <port> are defined
                                      ;   in Sections 3.2.2 and 3.2.3
                                      ;   of [RFC3986].
                                      ; <filter> is from Section 3 of
                                      ;   [RFC4515], subject to the
                                      ;   provisions of the
                                      ;   "Percent-Encoding" section
                                      ;   below.

      scheme      = "ldap"
      dn          = distinguishedName ; From Section 3 of [RFC4514],
                                      ; subject to the provisions of
                                      ; the "Percent-Encoding"
                                      ; section below.

      attributes  = attrdesc *(COMMA attrdesc)
      attrdesc    = selector *(COMMA selector)
      selector    = attributeSelector ; From Section 4.5.1 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      scope       = "base" / "one" / "sub"
      extensions  = extension *(COMMA extension)
      extension   = [EXCLAMATION] extype [EQUALS exvalue]
      extype      = oid               ; From section 1.4 of [RFC4512].

      exvalue     = LDAPString        ; From section 4.1.2 of
                                      ; [RFC4511], subject to the
                                      ; provisions of the
                                      ; "Percent-Encoding" section
                                      ; below.

      EXCLAMATION = %x21              ; exclamation mark ("!")
      SLASH       = %x2F              ; forward slash ("/")
      COLON       = %x3A              ; colon (":")
      QUESTION    = %x3F              ; question mark ("?")

RFC 4516 2:
   The "ldap" prefix indicates an entry or entries accessible from the
   LDAP server running on the given hostname at the given portnumber.
   Note that the <host> may contain literal IPv6 addresses as specified
   in Section 3.2.2 of [RFC3986].

   The <dn> is an LDAP Distinguished Name using the string format
   described in [RFC4514].  It identifies the base object of the LDAP
   search or the target of a non-search operation.

RFC 4516 2.1:
2.1.  Percent-Encoding

   A generated LDAP URL MUST consist only of the restricted set of
   characters included in one of the following three productions defined
   in [RFC3986]:

         <reserved>
         <unreserved>
         <pct-encoded>

   Implementations SHOULD accept other valid UTF-8 strings [RFC3629] as
   input.  An octet MUST be encoded using the percent-encoding mechanism
   described in section 2.1 of [RFC3986] in any of these situations:

      The octet is not in the reserved set defined in section 2.2 of
      [RFC3986] or in the unreserved set defined in section 2.3 of
      [RFC3986].

      It is the single Reserved character '?' and occurs inside a <dn>,
      <filter>, or other element of an LDAP URL.

      It is a comma character ',' that occurs inside an <exvalue>.

   Note that before the percent-encoding mechanism is applied, the
   extensions component of the LDAP URL may contain one or more null
   (zero) bytes.  No other component may.

RFC 5280 4.2.1.13:
   If the DistributionPointName contains a general name of type URI, the
   following semantics MUST be assumed: the URI is a pointer to the
   current CRL for the associated reasons and will be issued by the
   associated cRLIssuer.  When the HTTP or FTP URI scheme is used, the
   URI MUST point to a single DER encoded CRL as specified in
   [RFC2585].  HTTP server implementations accessed via the URI SHOULD
   specify the media type application/pkix-crl in the content-type
   header field of the response.  When the LDAP URI scheme [RFC4516] is
   used, the URI MUST include a <dn> field containing the distinguished
   name of the entry holding the CRL, MUST include a single <attrdesc>
   that contains an appropriate attribute description for the attribute
   that holds the CRL [RFC4523], and SHOULD include a <host>
   (e.g., <ldap://ldap.example.com/cn=example%20CA,dc=example,dc=com?
   certificateRevocationList;binary>).  Omitting the <host> (e.g.,
   <ldap:///cn=CA,dc=example,dc=com?authorityRevocationList;binary>) has
   the effect of relying on whatever a priori knowledge the client might
   have to contact an appropriate server.  When present,
   DistributionPointName SHOULD include at least one LDAP or HTTP URI.

RFC 5280 4.2.2.1:
   Where the information is available via LDAP, the accessLocation
   SHOULD be a uniformResourceIdentifier.  The LDAP URI [RFC4516] MUST
   include a <dn> field containing the distinguished name of the entry
   holding the certificates, MUST include an <attributes> field that
   lists appropriate attribute descriptions for the attributes that hold
   the DER encoded certificates or cross-certificate pairs [RFC4523],
   and SHOULD include a <host> (e.g., <ldap://ldap.example.com/cn=CA,
   dc=example,dc=com?cACertificate;binary,crossCertificatePair;binary>).
   Omitting the <host> (e.g., <ldap:///cn=exampleCA,dc=example,dc=com?
   cACertificate;binary>) has the effect of relying on whatever a priori
   knowledge the client might have to contact an appropriate server.
-/
/-- RFC 4516 2:
ldapurl = scheme COLON SLASH SLASH [host [COLON port]]
          [SLASH dn [QUESTION [attributes] [QUESTION [scope]
          [QUESTION [filter] [QUESTION extensions]]]]]
with scheme = "ldap" and host and port from RFC 3986 3.2.2, 3.2.3. `dn`
is the decoded <dn> field (`none` when the URL has no SLASH dn part),
`sels` the decoded <attributes> field. -/
def LdapUrl (s : List Nat) (dn : Option (List Nat)) (sels : Option (List (List Nat))) : Prop :=
  ∃ sch hp rest, s = sch ++ [58, 47, 47] ++ hp ++ rest ∧ CiEq sch [108, 100, 97, 112] ∧
    (hp = [] ∨ ∃ h pt, hp = h ++ pt ∧ UriHost h ∧ (pt = [] ∨ ∃ p, pt = 58 :: p ∧ ∀ c ∈ p, isDigit c)) ∧
    ((rest = [] ∧ dn = none ∧ sels = none) ∨
     ∃ dnRaw d q, rest = 47 :: dnRaw ++ q ∧ LdapField dnRaw (fun x => x = d) ∧
       DistinguishedNameString d ∧ dn = some d ∧
       ((q = [] ∧ sels = none) ∨
        ∃ aRaw q2, q = 63 :: aRaw ++ q2 ∧ LdapAttributesField aRaw sels ∧ LdapAfterAttributes q2))

/- RFC text (verbatim):
RFC 3986 3.1:
   Scheme names consist of a sequence of characters beginning with a
   letter and followed by any combination of letters, digits, plus
   ("+"), period ("."), or hyphen ("-").  Although schemes are case-
   insensitive, the canonical form is lowercase and documents that
   specify schemes must do so with lowercase letters.  An implementation
   should accept uppercase letters as equivalent to lowercase in scheme
   names (e.g., allow "HTTP" as well as "http") for the sake of
   robustness but should only produce lowercase scheme names for
   consistency.

      scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )

RFC 4516 2:
      scheme      = "ldap"
-/
/-- The URI uses the LDAP scheme (scheme names are case-insensitive,
RFC 3986 3.1). -/
def UsesLdapScheme (s : List Nat) : Prop := ∃ sch r, s = sch ++ 58 :: r ∧ CiEq sch [108, 100, 97, 112]

end

end X509Spec
