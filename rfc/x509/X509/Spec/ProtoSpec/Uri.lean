import X509.Spec.ProtoSpec.Mailbox

namespace X509Spec

open Classical

noncomputable section

/-! ### RFC 3986 URI (the uniformResourceIdentifier syntax, RFC 5280 4.2.1.6) -/

/- RFC text (verbatim):
RFC 3986 2.3:
2.3.  Unreserved Characters

   Characters that are allowed in a URI but do not have a reserved
   purpose are called unreserved.  These include uppercase and lowercase
   letters, decimal digits, hyphen, period, underscore, and tilde.

      unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"
-/
def isUnreserved (c : Nat) : Prop := isAlpha c ∨ isDigit c ∨ c ∈ [45, 46, 95, 126]
/- RFC text (verbatim):
RFC 3986 2.2:
2.2.  Reserved Characters

   URIs include components and subcomponents that are delimited by
   characters in the "reserved" set.  These characters are called
   "reserved" because they may (or may not) be defined as delimiters by
   the generic syntax, by each scheme-specific syntax, or by the
   implementation-specific syntax of a URI's dereferencing algorithm.
   If data for a URI component would conflict with a reserved
   character's purpose as a delimiter, then the conflicting data must be
   percent-encoded before the URI is formed.
      reserved    = gen-delims / sub-delims

      gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

      sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                  / "*" / "+" / "," / ";" / "="
-/
def isSubDelim (c : Nat) : Prop := c ∈ [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]

/- RFC text (verbatim):
RFC 3986 2.2:
2.2.  Reserved Characters

   URIs include components and subcomponents that are delimited by
   characters in the "reserved" set.  These characters are called
   "reserved" because they may (or may not) be defined as delimiters by
   the generic syntax, by each scheme-specific syntax, or by the
   implementation-specific syntax of a URI's dereferencing algorithm.
   If data for a URI component would conflict with a reserved
   character's purpose as a delimiter, then the conflicting data must be
   percent-encoded before the URI is formed.
      reserved    = gen-delims / sub-delims

      gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

      sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                  / "*" / "+" / "," / ";" / "="
-/
/-- RFC 3986 2.2: reserved = gen-delims / sub-delims -/
def isReserved (c : Nat) : Prop := c ∈ [58, 47, 63, 35, 91, 93, 64] ∨ isSubDelim c

/- No RFC rule: value of a hexadecimal digit -/
def hexVal (c : Nat) : Nat := if isDigit c then c - 48 else if isUpper c then c - 55 else c - 87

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

RFC 3986 2.1:
2.1.  Percent-Encoding

   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG

   The uppercase hexadecimal digits 'A' through 'F' are equivalent to
   the lowercase digits 'a' through 'f', respectively.  If two URIs
   differ only in the case of hexadecimal digits used in percent-encoded
   octets, they are equivalent.  For consistency, URI producers and
   normalizers should use uppercase hexadecimal digits for all percent-
   encodings.
-/
/-- RFC 4516 2.1: "A generated LDAP URL MUST consist only of the restricted
set of characters included in one of the following three productions
defined in [RFC3986]: <reserved> <unreserved> <pct-encoded>". `raw`
percent-decodes to the octets `dec`. -/
inductive PctDecode : List Nat → List Nat → Prop
  | nil : PctDecode [] []
  /- RFC text (verbatim):
  RFC 4516 2.1:
     A generated LDAP URL MUST consist only of the restricted set of
     characters included in one of the following three productions defined
     in [RFC3986]:

           <reserved>
           <unreserved>
           <pct-encoded>

  RFC 3986 2.2:
        reserved    = gen-delims / sub-delims

        gen-delims  = ":" / "/" / "?" / "#" / "[" / "]" / "@"

        sub-delims  = "!" / "$" / "&" / "'" / "(" / ")"
                    / "*" / "+" / "," / ";" / "="

  RFC 3986 2.3:
        unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"
  -/
  | char {c : Nat} {r d : List Nat} :
      (isUnreserved c ∨ isReserved c) → PctDecode r d → PctDecode (c :: r) (c :: d)
  /- RFC text (verbatim):
  RFC 3986 2.1:
     A percent-encoding mechanism is used to represent a data octet in a
     component when that octet's corresponding character is outside the
     allowed set or is being used as a delimiter of, or within, the
     component.  A percent-encoded octet is encoded as a character
     triplet, consisting of the percent character "%" followed by the two
     hexadecimal digits representing that octet's numeric value.  For
     example, "%20" is the percent-encoding for the binary octet
     "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
     character (SP).  Section 2.4 describes when percent-encoding and
     decoding is applied.

        pct-encoded = "%" HEXDIG HEXDIG

     The uppercase hexadecimal digits 'A' through 'F' are equivalent to
     the lowercase digits 'a' through 'f', respectively.  If two URIs
     differ only in the case of hexadecimal digits used in percent-encoded
     octets, they are equivalent.  For consistency, URI producers and
     normalizers should use uppercase hexadecimal digits for all percent-
     encodings.
  -/
  | pct {h1 h2 : Nat} {r d : List Nat} :
      isHexDig h1 → isHexDig h2 → PctDecode r d → PctDecode (37 :: h1 :: h2 :: r) ((hexVal h1 * 16 + hexVal h2) :: d)

/- RFC text (verbatim):
RFC 3986 2.1:
2.1.  Percent-Encoding

   A percent-encoding mechanism is used to represent a data octet in a
   component when that octet's corresponding character is outside the
   allowed set or is being used as a delimiter of, or within, the
   component.  A percent-encoded octet is encoded as a character
   triplet, consisting of the percent character "%" followed by the two
   hexadecimal digits representing that octet's numeric value.  For
   example, "%20" is the percent-encoding for the binary octet
   "00100000" (ABNF: %x20), which in US-ASCII corresponds to the space
   character (SP).  Section 2.4 describes when percent-encoding and
   decoding is applied.

      pct-encoded = "%" HEXDIG HEXDIG

   The uppercase hexadecimal digits 'A' through 'F' are equivalent to
   the lowercase digits 'a' through 'f', respectively.  If two URIs
   differ only in the case of hexadecimal digits used in percent-encoded
   octets, they are equivalent.  For consistency, URI producers and
   normalizers should use uppercase hexadecimal digits for all percent-
   encodings.
-/
/-- *( ok / pct-encoded ) -/
inductive PctRun (ok : Nat → Prop) : List Nat → Prop
  | nil : PctRun ok []
  | char {c : Nat} {r : List Nat} : ok c → PctRun ok r → PctRun ok (c :: r)
  /- RFC text (verbatim):
  RFC 3986 2.1:
        pct-encoded = "%" HEXDIG HEXDIG

     The uppercase hexadecimal digits 'A' through 'F' are equivalent to
     the lowercase digits 'a' through 'f', respectively.  If two URIs
     differ only in the case of hexadecimal digits used in percent-encoded
     octets, they are equivalent.  For consistency, URI producers and
     normalizers should use uppercase hexadecimal digits for all percent-
     encodings.
  -/
  | pct {h1 h2 : Nat} {r : List Nat} : isHexDig h1 → isHexDig h2 → PctRun ok r → PctRun ok (37 :: h1 :: h2 :: r)

/- RFC text (verbatim):
RFC 3986 3.3:
      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def isPcharPlain (c : Nat) : Prop := isUnreserved c ∨ isSubDelim c ∨ c = 58 ∨ c = 64

/- RFC text (verbatim):
RFC 3986 3.3:
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def Segment (s : List Nat) : Prop := PctRun isPcharPlain s
/- RFC text (verbatim):
RFC 3986 3.3:
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def SegmentNz (s : List Nat) : Prop := s ≠ [] ∧ Segment s

/- No RFC rule: writes each segment after a slash -/
def slashSegments (segs : List (List Nat)) : List Nat := segs.flatMap (fun g => 47 :: g)

/- RFC text (verbatim):
RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def PathAbempty (s : List Nat) : Prop := ∃ segs, (∀ g ∈ segs, Segment g) ∧ s = slashSegments segs

/- RFC text (verbatim):
RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def PathAbsolute (s : List Nat) : Prop :=
  s = [47] ∨ ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = 47 :: first ++ slashSegments segs

/- RFC text (verbatim):
RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def PathRootless (s : List Nat) : Prop :=
  ∃ first segs, SegmentNz first ∧ (∀ g ∈ segs, Segment g) ∧ s = first ++ slashSegments segs

/- RFC text (verbatim):
RFC 3986 3.1:
3.1.  Scheme

   Each URI begins with a scheme name that refers to a specification for
   assigning identifiers within that scheme.  As such, the URI syntax is
   a federated and extensible naming system wherein each scheme's
   specification may further restrict the syntax and semantics of
   identifiers using that scheme.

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
-/
def Scheme (s : List Nat) : Prop :=
  ∃ c r, s = c :: r ∧ isAlpha c ∧ ∀ x ∈ r, isAlpha x ∨ isDigit x ∨ x ∈ [43, 45, 46]

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv4 literal address is represented in
   dotted-decimal notation (a sequence of four decimal numbers in the
   range 0 to 255, separated by "."), as described in [RFC1123] by
   reference to [RFC0952].  Note that other forms of dotted notation may
   be interpreted on some platforms, as described in Section 7.4, but
   only the dotted-decimal form of four octets is allowed by this
   grammar.

      IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet

      dec-octet   = DIGIT                 ; 0-9
                  / %x31-39 DIGIT         ; 10-99
                  / "1" 2DIGIT            ; 100-199
                  / "2" %x30-34 DIGIT     ; 200-249
                  / "25" %x30-35          ; 250-255
-/
/-- dec-octet: 0..255 without leading zeros. -/
def DecOctet (s : List Nat) : Prop :=
  Snum s ∧ (s.length = 1 ∨ ∀ c, s.head? = some c → c ≠ 48)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv4 literal address is represented in
   dotted-decimal notation (a sequence of four decimal numbers in the
   range 0 to 255, separated by "."), as described in [RFC1123] by
   reference to [RFC0952].  Note that other forms of dotted notation may
   be interpreted on some platforms, as described in Section 7.4, but
   only the dotted-decimal form of four octets is allowed by this
   grammar.

      IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet

      dec-octet   = DIGIT                 ; 0-9
                  / %x31-39 DIGIT         ; 10-99
                  / "1" 2DIGIT            ; 100-199
                  / "2" %x30-34 DIGIT     ; 200-249
                  / "25" %x30-35          ; 250-255
-/
def IPv4address (s : List Nat) : Prop :=
  ∃ a b c d, DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv6 literal address is represented inside
   the square brackets without a preceding version flag.  The ABNF
   provided here is a translation of the text definition of an IPv6
   literal address provided in [RFC3513].  This syntax does not support
   IPv6 scoped addressing zone identifiers.

   A 128-bit IPv6 address is divided into eight 16-bit pieces.  Each
   piece is represented numerically in case-insensitive hexadecimal,
   using one to four hexadecimal digits (leading zeroes are permitted).
   The eight encoded pieces are given most-significant first, separated
   by colon characters.  Optionally, the least-significant two pieces
   may instead be represented in IPv4 address textual format.  A
   sequence of one or more consecutive zero-valued 16-bit pieces within
   the address may be elided, omitting all their digits and leaving
   exactly two consecutive colons in their place to mark the elision.

      IPv6address =                            6( h16 ":" ) ls32
                  /                       "::" 5( h16 ":" ) ls32
                  / [               h16 ] "::" 4( h16 ":" ) ls32
                  / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                  / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                  / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                  / [ *4( h16 ":" ) h16 ] "::"              ls32
                  / [ *5( h16 ":" ) h16 ] "::"              h16
                  / [ *6( h16 ":" ) h16 ] "::"

      ls32        = ( h16 ":" h16 ) / IPv4address
                  ; least-significant 32 bits of address

      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/
/-- The part of an IPv6address after "::" (or the whole address without
one): nothing, h16 groups, or h16 groups ending in an IPv4address, which
counts as two groups. `n` is the group count. -/
def V6Tail (s : List Nat) (n : Nat) : Prop :=
  (s = [] ∧ n = 0) ∨
  (∃ gs, gs ≠ [] ∧ HexGroups s gs ∧ n = gs.length) ∨
  (∃ v4, IPv4address v4 ∧ s = v4 ∧ n = 2) ∨
  (∃ a gs v4, gs ≠ [] ∧ HexGroups a gs ∧ IPv4address v4 ∧ s = a ++ [58] ++ v4 ∧ n = gs.length + 2)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an IPv6 literal address is represented inside
   the square brackets without a preceding version flag.  The ABNF
   provided here is a translation of the text definition of an IPv6
   literal address provided in [RFC3513].  This syntax does not support
   IPv6 scoped addressing zone identifiers.

   A 128-bit IPv6 address is divided into eight 16-bit pieces.  Each
   piece is represented numerically in case-insensitive hexadecimal,
   using one to four hexadecimal digits (leading zeroes are permitted).
   The eight encoded pieces are given most-significant first, separated
   by colon characters.  Optionally, the least-significant two pieces
   may instead be represented in IPv4 address textual format.  A
   sequence of one or more consecutive zero-valued 16-bit pieces within
   the address may be elided, omitting all their digits and leaving
   exactly two consecutive colons in their place to mark the elision.

      IPv6address =                            6( h16 ":" ) ls32
                  /                       "::" 5( h16 ":" ) ls32
                  / [               h16 ] "::" 4( h16 ":" ) ls32
                  / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                  / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                  / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                  / [ *4( h16 ":" ) h16 ] "::"              ls32
                  / [ *5( h16 ":" ) h16 ] "::"              h16
                  / [ *6( h16 ":" ) h16 ] "::"

      ls32        = ( h16 ":" h16 ) / IPv4address
                  ; least-significant 32 bits of address

      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/
/-- IPv6address of RFC 3986 3.2.2: its nine alternatives say exactly that
there are eight groups without "::", or at most seven with one "::", where
a trailing IPv4address counts as two groups and follows the "::" if any. -/
def IPv6address (s : List Nat) : Prop :=
  (s ≠ [] ∧ V6Tail s 8) ∨
  (∃ a ga b n, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ V6Tail b n ∧ ga.length + n ≤ 7)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an Internet Protocol literal address, version 6
   [RFC3513] or later, is distinguished by enclosing the IP literal
   within square brackets ("[" and "]").  This is the only place where
   square bracket characters are allowed in the URI syntax.  In
   anticipation of future, as-yet-undefined IP literal address formats,
   an implementation may use an optional version flag to indicate such a
   format explicitly rather than rely on heuristic determination.

      IP-literal = "[" ( IPv6address / IPvFuture  ) "]"

      IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )

   The version flag does not indicate the IP version; rather, it
   indicates future versions of the literal format.  As such,
   implementations must not provide the version flag for the existing
   IPv4 and IPv6 literal address forms described below.  If a URI
   containing an IP-literal that starts with "v" (case-insensitive),
   indicating that the version flag is present, is dereferenced by an
   application that does not know the meaning of that version flag, then
   the application should return an appropriate error for "address
   mechanism not supported".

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
/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) -/
def IPvFuture (s : List Nat) : Prop :=
  ∃ v h r, s = [v] ++ h ++ [46] ++ r ∧ foldCase v = 118 ∧ h ≠ [] ∧ (∀ c ∈ h, isHexDig c) ∧
    r ≠ [] ∧ ∀ c ∈ r, isUnreserved c ∨ isSubDelim c ∨ c = 58

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by an Internet Protocol literal address, version 6
   [RFC3513] or later, is distinguished by enclosing the IP literal
   within square brackets ("[" and "]").  This is the only place where
   square bracket characters are allowed in the URI syntax.  In
   anticipation of future, as-yet-undefined IP literal address formats,
   an implementation may use an optional version flag to indicate such a
   format explicitly rather than rely on heuristic determination.

      IP-literal = "[" ( IPv6address / IPvFuture  ) "]"

      IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )
-/
def IPLiteral (s : List Nat) : Prop := ∃ inner, s = 91 :: inner ++ [93] ∧ (IPv6address inner ∨ IPvFuture inner)

/- RFC text (verbatim):
RFC 3986 3.2.2:
   A host identified by a registered name is a sequence of characters
   usually intended for lookup within a locally defined host or service
   name registry, though the URI's scheme-specific semantics may require
   that a specific registry (or fixed name table) be used instead.  The
   most common name registry mechanism is the Domain Name System (DNS).
   A registered name intended for lookup in the DNS uses the syntax
   defined in Section 3.5 of [RFC1034] and Section 2.1 of [RFC1123].
   Such a name consists of a sequence of domain labels separated by ".",
   each domain label starting and ending with an alphanumeric character
   and possibly also containing "-" characters.  The rightmost domain
   label of a fully qualified domain name in DNS may be followed by a
   single "." and should be if it is necessary to distinguish between
   the complete domain name and some local domain.

      reg-name    = *( unreserved / pct-encoded / sub-delims )

   If the URI scheme defines a default for host, then that default
   applies when the host subcomponent is undefined or when the
   registered name is empty (zero length).  For example, the "file" URI
   scheme is defined so that no authority, an empty host, and
   "localhost" all mean the end-user's machine, whereas the "http"
   scheme considers a missing authority or empty host invalid.

   This specification does not mandate a particular registered name
   lookup technology and therefore does not restrict the syntax of reg-
   name beyond what is necessary for interoperability.  Instead, it
   delegates the issue of registered name syntax conformance to the
   operating system of each application performing URI resolution, and
   that operating system decides what it will allow for the purpose of
   host identification.  A URI resolution implementation might use DNS,
   host tables, yellow pages, NetInfo, WINS, or any other system for
   lookup of registered names.  However, a globally scoped naming
   system, such as DNS fully qualified domain names, is necessary for
   URIs intended to have global scope.  URI producers should use names
   that conform to the DNS syntax, even when use of DNS is not
   immediately apparent, and should limit these names to no more than
   255 characters in length.

   The reg-name syntax allows percent-encoded octets in order to
   represent non-ASCII registered names in a uniform way that is
   independent of the underlying name resolution technology.  Non-ASCII
   characters must first be encoded according to UTF-8 [STD63], and then
   each octet of the corresponding UTF-8 sequence must be percent-
   encoded to be represented as URI characters.  URI producing
   applications must not use percent-encoding in host unless it is used
   to represent a UTF-8 character sequence.  When a non-ASCII registered
   name represents an internationalized domain name intended for
   resolution via the DNS, the name must be transformed to the IDNA
   encoding [RFC3490] prior to name lookup.  URI producers should
   provide these registered names in the IDNA encoding, rather than a
   percent-encoding, if they wish to maximize interoperability with
   legacy URI resolvers.
-/
/-- reg-name = *( unreserved / pct-encoded / sub-delims ) (RFC 3986 3.2.2),
where percent-encoding stands only for UTF-8: "URI producing applications
must not use percent-encoding in host unless it is used to represent a
UTF-8 character sequence." -/
def RegName (s : List Nat) : Prop :=
  PctRun (fun c => isUnreserved c ∨ isSubDelim c) s ∧ ∃ d, PctDecode s d ∧ (∃ cps : List Nat, (∀ c ∈ cps, Charsets.IsScalar c) ∧ d = cps.flatMap utf8Encode)

/- RFC text (verbatim):
RFC 3986 3.2.2:
3.2.2.  Host

   The host subcomponent of authority is identified by an IP literal
   encapsulated within square brackets, an IPv4 address in dotted-
   decimal form, or a registered name.  The host subcomponent is case-
   insensitive.  The presence of a host subcomponent within a URI does
   not imply that the scheme requires access to the given host on the
   Internet.  In many cases, the host syntax is used only for the sake
   of reusing the existing registration process created and deployed for
   DNS, thus obtaining a globally unique name without the cost of
   deploying another registry.  However, such use comes with its own
   costs: domain name ownership may change over time for reasons not
   anticipated by the URI producer.  In other cases, the data within the
   host component identifies a registered name that has nothing to do
   with an Internet host.  We use the name "host" for the ABNF rule
   because that is its most common purpose, not its only purpose.

      host        = IP-literal / IPv4address / reg-name

   The syntax rule for host is ambiguous because it does not completely
   distinguish between an IPv4address and a reg-name.  In order to
   disambiguate the syntax, we apply the "first-match-wins" algorithm:
   If host matches the rule for IPv4address, then it should be
   considered an IPv4 address literal and not a reg-name.  Although host
   is case-insensitive, producers and normalizers should use lowercase
   for registered names and hexadecimal addresses for the sake of
   uniformity, while only using uppercase letters for percent-encodings.
-/
def UriHost (s : List Nat) : Prop := IPLiteral s ∨ IPv4address s ∨ RegName s

/- RFC text (verbatim):
RFC 3986 3.2:
3.2.  Authority

   Many URI schemes include a hierarchical element for a naming
   authority so that governance of the name space defined by the
   remainder of the URI is delegated to that authority (which may, in
   turn, delegate it further).  The generic syntax provides a common
   means for distinguishing an authority based on a registered name or
   server address, along with optional port and user information.

   The authority component is preceded by a double slash ("//") and is
   terminated by the next slash ("/"), question mark ("?"), or number
   sign ("#") character, or by the end of the URI.
      authority   = [ userinfo "@" ] host [ ":" port ]

   URI producers and normalizers should omit the ":" delimiter that
   separates host from port if the port component is empty.  Some
   schemes do not allow the userinfo and/or port subcomponents.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  Non-
   validating parsers (those that merely separate a URI reference into
   its major components) will often ignore the subcomponent structure of
   authority, treating it as an opaque string from the double-slash to
   the first terminating delimiter, until such time as the URI is
   dereferenced.

RFC 3986 3.2.1:
3.2.1.  User Information

   The userinfo subcomponent may consist of a user name and, optionally,
   scheme-specific information about how to gain authorization to access
   the resource.  The user information, if present, is followed by a
   commercial at-sign ("@") that delimits it from the host.

      userinfo    = *( unreserved / pct-encoded / sub-delims / ":" )

RFC 3986 3.2.3:
3.2.3.  Port

   The port subcomponent of authority is designated by an optional port
   number in decimal following the host and delimited from it by a
   single colon (":") character.

      port        = *DIGIT
-/
/-- authority = [ userinfo "@" ] host [ ":" port ], with the host further
restricted by `hostOk`. -/
def Authority (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ ui h pt, s = ui ++ h ++ pt ∧
    (ui = [] ∨ ∃ u, ui = u ++ [64] ∧ PctRun (fun c => isUnreserved c ∨ isSubDelim c ∨ c = 58) u) ∧
    UriHost h ∧ hostOk h ∧
    (pt = [] ∨ ∃ p, pt = 58 :: p ∧ ∀ c ∈ p, isDigit c)

/- RFC text (verbatim):
RFC 3986 3:
3.  Syntax Components

   The generic URI syntax consists of a hierarchical sequence of
   components referred to as the scheme, authority, path, query, and
   fragment.

      URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty

   The scheme and path components are required, though the path may be
   empty (no characters).  When authority is present, the path must
   either be empty or begin with a slash ("/") character.  When
   authority is not present, the path cannot begin with two slash
   characters ("//").  These restrictions result in five different ABNF
   rules for a path (Section 3.3), only one of which will match any
   given URI reference.

RFC 3986 3.3:
3.3.  Path

   The path component contains data, usually organized in hierarchical
   form, that, along with data in the non-hierarchical query component
   (Section 3.4), serves to identify a resource within the scope of the
   URI's scheme and naming authority (if any).  The path is terminated
   by the first question mark ("?") or number sign ("#") character, or
   by the end of the URI.

   If a URI contains an authority component, then the path component
   must either be empty or begin with a slash ("/") character.  If a URI
   does not contain an authority component, then the path cannot begin
   with two slash characters ("//").  In addition, a URI reference
   (Section 4.1) may be a relative-path reference, in which case the
   first path segment cannot contain a colon (":") character.  The ABNF
   requires five separate rules to disambiguate these cases, only one of
   which will match the path substring within a given URI reference.  We
   use the generic term "path component" to describe the URI substring
   matched by the parser to one of these rules.

      path          = path-abempty    ; begins with "/" or is empty
                    / path-absolute   ; begins with "/" but not "//"
                    / path-noscheme   ; begins with a non-colon segment
                    / path-rootless   ; begins with a segment
                    / path-empty      ; zero characters

      path-abempty  = *( "/" segment )
      path-absolute = "/" [ segment-nz *( "/" segment ) ]
      path-noscheme = segment-nz-nc *( "/" segment )
      path-rootless = segment-nz *( "/" segment )
      path-empty    = 0<pchar>
      segment       = *pchar
      segment-nz    = 1*pchar
      segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )
                    ; non-zero-length segment without any colon ":"

      pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
def HierPart (hostOk : List Nat → Prop) (s : List Nat) : Prop :=
  (∃ a p, s = [47, 47] ++ a ++ p ∧ Authority hostOk a ∧ PathAbempty p) ∨
  PathAbsolute s ∨ PathRootless s ∨ s = []

/- RFC text (verbatim):
RFC 3986 3.4:
3.4.  Query

   The query component contains non-hierarchical data that, along with
   data in the path component (Section 3.3), serves to identify a
   resource within the scope of the URI's scheme and naming authority
   (if any).  The query component is indicated by the first question
   mark ("?") character and terminated by a number sign ("#") character
   or by the end of the URI.
      query       = *( pchar / "/" / "?" )

RFC 3986 3.5:
3.5.  Fragment

   The fragment identifier component of a URI allows indirect
   identification of a secondary resource by reference to a primary
   resource and additional identifying information.  The identified
   secondary resource may be some portion or subset of the primary
   resource, some view on representations of the primary resource, or
   some other resource defined or described by those representations.  A
   fragment identifier component is indicated by the presence of a
   number sign ("#") character and terminated by the end of the URI.

      fragment    = *( pchar / "/" / "?" )
-/
def QueryOrFragment (s : List Nat) : Prop := PctRun (fun c => isPcharPlain c ∨ c = 47 ∨ c = 63) s

/- RFC text (verbatim):
RFC 3986 3:
3.  Syntax Components

   The generic URI syntax consists of a hierarchical sequence of
   components referred to as the scheme, authority, path, query, and
   fragment.

      URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty

   The scheme and path components are required, though the path may be
   empty (no characters).  When authority is present, the path must
   either be empty or begin with a slash ("/") character.  When
   authority is not present, the path cannot begin with two slash
   characters ("//").  These restrictions result in five different ABNF
   rules for a path (Section 3.3), only one of which will match any
   given URI reference.

RFC 3986 4.3:
4.3.  Absolute URI

   Some protocol elements allow only the absolute form of a URI without
   a fragment identifier.  For example, defining a base URI for later
   use by relative references calls for an absolute-URI syntax rule that
   does not allow a fragment.

      absolute-URI  = scheme ":" hier-part [ "?" query ]
-/
/-- URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ] (RFC 3986 3).
`ssp` is the scheme-specific part: hier-part with its query. -/
def UriWith (hostOk : List Nat → Prop) (s : List Nat) (ssp : List Nat) : Prop :=
  ∃ sch h q f, s = sch ++ [58] ++ h ++ q ++ f ∧ ssp = h ++ q ∧ Scheme sch ∧ HierPart hostOk h ∧
    (q = [] ∨ ∃ q', q = 63 :: q' ∧ QueryOrFragment q') ∧
    (f = [] ∨ ∃ f', f = 35 :: f' ∧ QueryOrFragment f')

/- RFC text (verbatim):
RFC 3986 3:
3.  Syntax Components

   The generic URI syntax consists of a hierarchical sequence of
   components referred to as the scheme, authority, path, query, and
   fragment.

      URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

      hier-part   = "//" authority path-abempty
                  / path-absolute
                  / path-rootless
                  / path-empty

   The scheme and path components are required, though the path may be
   empty (no characters).  When authority is present, the path must
   either be empty or begin with a slash ("/") character.  When
   authority is not present, the path cannot begin with two slash
   characters ("//").  These restrictions result in five different ABNF
   rules for a path (Section 3.3), only one of which will match any
   given URI reference.
-/
def Uri3986 (s : List Nat) : Prop := ∃ ssp, UriWith (fun _ => True) s ssp

/- RFC text (verbatim):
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

   As specified in [RFC3986], the scheme name is not case-sensitive
   (e.g., "http" is equivalent to "HTTP").  The host part, if present,
   is also not case-sensitive, but other components of the scheme-
   specific-part may be case-sensitive.  Rules for comparing URIs are
   specified in Section 7.4.

RFC 3986 4.3:
4.3.  Absolute URI

   Some protocol elements allow only the absolute form of a URI without
   a fragment identifier.  For example, defining a base URI for later
   use by relative references calls for an absolute-URI syntax rule that
   does not allow a fragment.

      absolute-URI  = scheme ":" hier-part [ "?" query ]
-/
/-- RFC 5280 4.2.1.6: an RFC 3986 URI, not relative, with a scheme and a
non-empty scheme-specific part; when it has an authority, its host is a
fully qualified domain name or an IP address. -/
def Uri5280 (s : List Nat) : Prop :=
  ∃ ssp, ssp ≠ [] ∧
    UriWith (fun h => DnsSubdomain h ∨ IPv4address h ∨ ∃ i, h = 91 :: i ++ [93] ∧ IPv6address i) s ssp

end

end X509Spec
