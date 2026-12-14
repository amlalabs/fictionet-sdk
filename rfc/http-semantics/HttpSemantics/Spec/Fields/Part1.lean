import WirePrelude

section

/-! HTTP field syntax and meaning, RFC 9110 sections 5 and 7.6.1.
These are specifications over octets, with no implementation imports.
-/

namespace HttpSemantics

/- RFC 9110 §5, verbatim:

   HTTP uses "fields" to provide data in the form of extensible name/
   value pairs with a registered key namespace.  Fields are sent and
   received within the header and trailer sections of messages
   (Section 6).
-/

/-- RFC 9110 section 5: octets use the common wire prelude. -/
abbrev Byte := Wire.Byte
/- RFC 9110 §5, verbatim:

   HTTP uses "fields" to provide data in the form of extensible name/
   value pairs with a registered key namespace.  Fields are sent and
   received within the header and trailer sections of messages
   (Section 6).
-/

/-- RFC 9110 section 5: fields are octet strings, not Unicode strings. -/
abbrev Bytes := Wire.Bytes

/- RFC 9110 §2.1, verbatim:

   This specification uses the Augmented Backus-Naur Form (ABNF)
   notation of [RFC5234], extended with the notation for case-
   sensitivity in strings defined in [RFC7405].

   It also uses a list extension, defined in Section 5.6.1, that allows
   for compact definition of comma-separated lists using a "#" operator
   (similar to how the "*" operator indicates repetition).  Appendix A
   shows the collected grammar with all list operators expanded to
   standard ABNF notation.

   As a convention, ABNF rule names prefixed with "obs-" denote obsolete
   grammar rules that appear for historical reasons.

   The following core rules are included by reference, as defined in
   Appendix B.1 of [RFC5234]: ALPHA (letters), CR (carriage return),
   CRLF (CR LF), CTL (controls), DIGIT (decimal 0-9), DQUOTE (double
   quote), HEXDIG (hexadecimal 0-9/A-F/a-f), HTAB (horizontal tab), LF
   (line feed), OCTET (any 8-bit sequence of data), SP (space), and
   VCHAR (any visible US-ASCII character).

   Section 5.6 defines some generic syntactic components for field
   values.

   This specification uses the terms "character", "character encoding
   scheme", "charset", and "protocol element" as they are defined in
   [RFC6365].
-/

/-- ASCII literals used by the RFC grammars (RFC 9110 section 2.1). -/
def ascii (s : String) : Bytes := s.toUTF8.toList.map (fun b => Wire.byte b.toNat)

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- RFC 5234 Appendix B.1, used by RFC 9110 section 5.6.2. -/
def digit (b : Byte) : Bool := 48 ≤ b.val && b.val ≤ 57
/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- RFC 5234 Appendix B.1, used by RFC 9110 section 5.6.2. -/
def alpha (b : Byte) : Bool := (65 ≤ b.val && b.val ≤ 90) || (97 ≤ b.val && b.val ≤ 122)
/- RFC 9113 §8.2.1, verbatim:

   Failure to validate fields can be exploited for request smuggling
   attacks.  In particular, unvalidated fields might enable attacks when
   messages are forwarded using HTTP/1.1 [HTTP/1.1], where characters
   such as carriage return (CR), line feed (LF), and COLON are used as
   delimiters.  Implementations MUST perform the following minimal
   validation of field names and values:

   *  A field name MUST NOT contain characters in the ranges 0x00-0x20,
      0x41-0x5a, or 0x7f-0xff (all ranges inclusive).  This specifically
      excludes all non-visible ASCII characters, ASCII SP (0x20), and
      uppercase characters ('A' to 'Z', ASCII 0x41 to 0x5a).

   *  With the exception of pseudo-header fields (Section 8.3), which
      have a name that starts with a single colon, field names MUST NOT
      include a colon (ASCII COLON, 0x3a).

   *  A field value MUST NOT contain the zero value (ASCII NUL, 0x00),
      line feed (ASCII LF, 0x0a), or carriage return (ASCII CR, 0x0d) at
      any position.

   *  A field value MUST NOT start or end with an ASCII whitespace
      character (ASCII SP or HTAB, 0x20 or 0x09).
-/

/- RFC 9114 §4.2, verbatim:

   Field names are strings containing a subset of ASCII characters.
   Properties of HTTP field names and values are discussed in more
   detail in Section 5.1 of [HTTP].  Characters in field names MUST be
   converted to lowercase prior to their encoding.  A request or
   response containing uppercase characters in field names MUST be
   treated as malformed.
-/

/-- RFC 9113 section 8.2.1; RFC 9114 section 4.2: uppercase ASCII. -/
def upper (b : Byte) : Bool := 65 ≤ b.val && b.val ≤ 90
/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

   Field names are case-insensitive and ought to be registered within
   the "Hypertext Transfer Protocol (HTTP) Field Name Registry"; see
   Section 16.3.1.

   The interpretation of a field does not change between minor versions
   of the same major HTTP version, though the default behavior of a
   recipient in the absence of such a field can change.  Unless
   specified otherwise, fields are defined for all versions of HTTP.  In
   particular, the Host and Connection fields ought to be recognized by
   all HTTP implementations whether or not they advertise conformance
   with HTTP/1.1.

   New fields can be introduced without changing the protocol version if
   their defined semantics allow them to be safely ignored by recipients
   that do not recognize them; see Section 16.3.

   A proxy MUST forward unrecognized header fields unless the field name
   is listed in the Connection header field (Section 7.6.1) or the proxy
   is specifically configured to block, or otherwise transform, such
   fields.  Other recipients SHOULD ignore unrecognized header and
   trailer fields.  Adhering to these requirements allows HTTP's
   functionality to be extended without updating or removing deployed
   intermediaries.
-/

/-- RFC 9110 section 5.1: ASCII case folding, leaving every other byte intact. -/
def lowerByte (b : Byte) : Byte := if upper b then Wire.byte (b.val + 32) else b
/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

   Field names are case-insensitive and ought to be registered within
   the "Hypertext Transfer Protocol (HTTP) Field Name Registry"; see
   Section 16.3.1.

   The interpretation of a field does not change between minor versions
   of the same major HTTP version, though the default behavior of a
   recipient in the absence of such a field can change.  Unless
   specified otherwise, fields are defined for all versions of HTTP.  In
   particular, the Host and Connection fields ought to be recognized by
   all HTTP implementations whether or not they advertise conformance
   with HTTP/1.1.

   New fields can be introduced without changing the protocol version if
   their defined semantics allow them to be safely ignored by recipients
   that do not recognize them; see Section 16.3.

   A proxy MUST forward unrecognized header fields unless the field name
   is listed in the Connection header field (Section 7.6.1) or the proxy
   is specifically configured to block, or otherwise transform, such
   fields.  Other recipients SHOULD ignore unrecognized header and
   trailer fields.  Adhering to these requirements allows HTTP's
   functionality to be extended without updating or removing deployed
   intermediaries.
-/

/-- RFC 9110 section 5.1: field names compare after ASCII case folding. -/
def lower (bs : Bytes) : Bytes := bs.map lowerByte
/- RFC 9110 §5.1, verbatim:

   A field name labels the corresponding field value as having the
   semantics defined by that name.  For example, the Date header field
   is defined in Section 6.6.1 as containing the origination timestamp
   for the message in which it appears.

     field-name     = token

   Field names are case-insensitive and ought to be registered within
   the "Hypertext Transfer Protocol (HTTP) Field Name Registry"; see
   Section 16.3.1.

   The interpretation of a field does not change between minor versions
   of the same major HTTP version, though the default behavior of a
   recipient in the absence of such a field can change.  Unless
   specified otherwise, fields are defined for all versions of HTTP.  In
   particular, the Host and Connection fields ought to be recognized by
   all HTTP implementations whether or not they advertise conformance
   with HTTP/1.1.

   New fields can be introduced without changing the protocol version if
   their defined semantics allow them to be safely ignored by recipients
   that do not recognize them; see Section 16.3.

   A proxy MUST forward unrecognized header fields unless the field name
   is listed in the Connection header field (Section 7.6.1) or the proxy
   is specifically configured to block, or otherwise transform, such
   fields.  Other recipients SHOULD ignore unrecognized header and
   trailer fields.  Adhering to these requirements allows HTTP's
   functionality to be extended without updating or removing deployed
   intermediaries.
-/

/-- RFC 9110 section 5.1: case-insensitive equality, independent of locale. -/
def sameName (a b : Bytes) : Bool := lower a == lower b

/- RFC 9110 §5.6.2, verbatim:

   Tokens are short textual identifiers that do not include whitespace
   or delimiters.

     token          = 1*tchar

     tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                    / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                    / DIGIT / ALPHA
                    ; any VCHAR, except delimiters

   Many HTTP field values are defined using common syntax components,
   separated by whitespace or specific delimiting characters.
   Delimiters are chosen from the set of US-ASCII visual characters not
   allowed in a token (DQUOTE and "(),/:;<=>?@[\]{}").
-/

/-- RFC 9110 section 5.6.2: the complete tchar production. -/
def tchar (b : Byte) : Bool := digit b || alpha b || (ascii "!#$%&'*+-.^_`|~").contains b
/- RFC 9110 §5.1, verbatim:

     field-name     = token
-/

/- RFC 9110 §5.6.2, verbatim:

     token          = 1*tchar
-/

/-- RFC 9110 sections 5.1 and 5.6.2: field-name = token = 1*tchar. -/
def fieldName (bs : Bytes) : Bool := !bs.isEmpty && bs.all tchar
/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- RFC 9110 section 5.6.3: OWS and BWS consist of SP and HTAB. -/
def wsp (b : Byte) : Bool := b.val == 32 || b.val == 9
/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- RFC 9110 section 5.6.3: optional whitespace. -/
def ows (bs : Bytes) : Bool := bs.all wsp
/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- RFC 9110 section 5.6.3: required whitespace. -/
def rws (bs : Bytes) : Bool := !bs.isEmpty && ows bs
/- RFC 9110 §5.5, verbatim:

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.
-/

/-- RFC 9110 section 5.5: leading and trailing whitespace is excluded. -/
def trim (bs : Bytes) : Bytes := ((bs.dropWhile wsp).reverse.dropWhile wsp).reverse
/- RFC 9110 §5.5, verbatim:

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.
-/

/-- RFC 9110 section 5.5: VCHAR or obs-text, including 0x80 through 0xff. -/
def fieldVchar (b : Byte) : Bool := (33 ≤ b.val && b.val ≤ 126) || 128 ≤ b.val
/- RFC 9110 §5.5, verbatim:

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.
-/

/-- RFC 9110 section 5.5: the characters allowed inside a field value. -/
def fieldChars (bs : Bytes) : Bool := bs.all (fun b => fieldVchar b || wsp b)
/- RFC 9110 §5.5, verbatim:

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF
-/

/-- RFC 9110 section 5.5: field-value = *field-content. Empty is allowed;
nonempty values begin and end with field-vchar. -/
def fieldValue (bs : Bytes) : Bool :=
  fieldChars bs && !bs.head?.any wsp && !bs.getLast?.any wsp
/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

/-- RFC 9110 section 5.5: the three dangerous characters requiring rejection
or replacement with SP before any interpretation or forwarding. -/
def dangerous (b : Byte) : Bool := b.val == 0 || b.val == 10 || b.val == 13
/- RFC 9110 §5.5, verbatim:

   HTTP field values consist of a sequence of characters in a format
   defined by the field's grammar.  Each field's grammar is usually
   defined using ABNF ([RFC5234]).

     field-value    = *field-content
     field-content  = field-vchar
                      [ 1*( SP / HTAB / field-vchar ) field-vchar ]
     field-vchar    = VCHAR / obs-text
     obs-text       = %x80-FF

   A field value does not include leading or trailing whitespace.  When
   a specific version of HTTP allows such whitespace to appear in a
   message, a field parsing implementation MUST exclude such whitespace
   prior to evaluating the field value.

   Field values are usually constrained to the range of US-ASCII
   characters [USASCII].  Fields needing a greater range of characters
   can use an encoding, such as the one defined in [RFC8187].
   Historically, HTTP allowed field content with text in the ISO-8859-1
   charset [ISO-8859-1], supporting other charsets only through use of
   [RFC2047] encoding.  Specifications for newly defined fields SHOULD
   limit their values to visible US-ASCII octets (VCHAR), SP, and HTAB.
   A recipient SHOULD treat other allowed octets in field content (i.e.,
   obs-text) as opaque data.

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).

   Fields that only anticipate a single member as the field value are
   referred to as "singleton fields".

   Fields that allow multiple members as the field value are referred to
   as "list-based fields".  The list operator extension of Section 5.6.1
   is used as a common notation for defining field values that can
   contain multiple members.

   Because commas (",") are used as the delimiter between members, they
   need to be treated with care if they are allowed as data within a
   member.  This is true for both list-based and singleton fields, since
   a singleton field might be erroneously sent with multiple members and
   detecting such errors improves interoperability.  Fields that expect
   to contain a comma within a member, such as within an HTTP-date or
   URI-reference element, ought to be defined with delimiters around
   that element to distinguish any comma within that data from potential
   list separators.

   For example, a textual date and a URI (either of which might contain
   a comma) could be safely carried in list-based field values like
   these:

   Example-URIs: "http://example.com/a.html,foo",
                 "http://without-a-comma.example.com/"
   Example-Dates: "Sat, 04 May 1996", "Wed, 14 Sep 2005"

   Note that double-quote delimiters are almost always used with the
   quoted-string production (Section 5.6.4); using a different syntax
   inside double-quotes will likely cause unnecessary confusion.

   Many fields (such as Content-Type, defined in Section 8.3) use a
   common syntax for parameters that allows both unquoted (token) and
   quoted (quoted-string) syntax for a parameter value (Section 5.6.6).
   Use of common syntax allows recipients to reuse existing parser
   components.  When allowing both forms, the meaning of a parameter
   value ought to be the same whether it was received as a token or a
   quoted string.

      |  *Note:* For defining field value syntax, this specification
      |  uses an ABNF rule named after the field name to define the
      |  allowed grammar for that field's value (after said value has
      |  been extracted from the underlying messaging syntax and
      |  multiple instances combined into a list).
-/

/-- RFC 9110 section 5.5: replace every CR, LF and NUL, rather than deleting it. -/
def repair (bs : Bytes) : Bytes := bs.map (fun b => if dangerous b then Wire.byte 32 else b)
/- RFC 9110 §5.5, verbatim:

   Field values containing CR, LF, or NUL characters are invalid and
   dangerous, due to the varying ways that implementations might parse
   and interpret those characters; a recipient of CR, LF, or NUL within
   a field value MUST either reject the message or replace each of those
   characters with SP before further processing or forwarding of that
   message.  Field values containing other CTL characters are also
   invalid; however, recipients MAY retain such characters for the sake
   of robustness when they appear within a safe context (e.g., an
   application-specific quoted string that will not be processed by any
   downstream HTTP parser).
-/

/-- RFC 9110 section 5.5: other controls may only be retained in a safe context.
`safeContext` is evidence supplied by the particular field's semantics. General
HTTP forwarding does not establish such evidence. Valid generic values have
one meaning; dangerous values permit rejection or complete SP replacement. -/
def ReceiveValue (safeContext : Bool) (raw : Bytes) (out : Option Bytes) : Prop :=
  let cleaned := repair raw
  let allowed := fieldChars cleaned || safeContext
  (out = none ∧ (raw.any dangerous = true ∨ fieldChars cleaned = false)) ∨
  (allowed = true ∧ out = some (trim cleaned))

/- RFC 9110 §5.6.3, verbatim:

   This specification uses three rules to denote the use of linear
   whitespace: OWS (optional whitespace), RWS (required whitespace), and
   BWS ("bad" whitespace).

   The OWS rule is used where zero or more linear whitespace octets
   might appear.  For protocol elements where optional whitespace is
   preferred to improve readability, a sender SHOULD generate the
   optional whitespace as a single SP; otherwise, a sender SHOULD NOT
   generate optional whitespace except as needed to overwrite invalid or
   unwanted protocol elements during in-place message filtering.

   The RWS rule is used when at least one linear whitespace octet is
   required to separate field tokens.  A sender SHOULD generate RWS as a
   single SP.

   OWS and RWS have the same semantics as a single SP.  Any content
   known to be defined as OWS or RWS MAY be replaced with a single SP
   before interpreting it or forwarding the message downstream.

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.

   BWS has no semantics.  Any content known to be defined as BWS MAY be
   removed before interpreting it or forwarding the message downstream.

     OWS            = *( SP / HTAB )
                    ; optional whitespace
     RWS            = 1*( SP / HTAB )
                    ; required whitespace
     BWS            = OWS
                    ; "bad" whitespace
-/

/-- RFC 9110 section 5.6.3: BWS is not generated and has no received meaning. -/
def SendBws (raw : Bytes) : Prop := raw = []
/- RFC 9110 §5.6.3, verbatim:

   The BWS rule is used where the grammar allows optional whitespace
   only for historical reasons.  A sender MUST NOT generate BWS in
   messages.  A recipient MUST parse for such bad whitespace and remove
   it before interpreting the protocol element.
-/

/-- RFC 9110 section 5.6.3: recipients parse and remove BWS. -/
def ReceiveBws (raw meaning : Bytes) : Prop := ows raw = true ∧ meaning = []

/- RFC 9110 §5.6.4, verbatim:

   A string of text is parsed as a single value if it is quoted using
   double-quote marks.

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.

     quoted-pair    = "\" ( HTAB / SP / VCHAR / obs-text )

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/-- RFC 9110 section 5.6.4: qdtext. -/
def qdtext (b : Byte) : Bool :=
  wsp b || b.val == 33 || (35 ≤ b.val && b.val ≤ 91) ||
  (93 ≤ b.val && b.val ≤ 126) || 128 ≤ b.val
/- RFC 9110 §5.6.4, verbatim:

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/-- RFC 9110 section 5.6.4: the byte after a quoted-pair backslash. -/
def quotedPairChar (b : Byte) : Bool := wsp b || fieldVchar b
/- RFC 9110 §5.6.4, verbatim:

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.
-/

/-- RFC 9110 section 5.6.4: quoted-pair denotes precisely its following byte. -/
inductive QuotedBody : Bytes → Bytes → Prop where
  | nil : QuotedBody [] []
  | plain {b raw value} : qdtext b = true → QuotedBody raw value →
      QuotedBody (b :: raw) (b :: value)
  | pair {b raw value} : quotedPairChar b = true → QuotedBody raw value →
      QuotedBody (Wire.byte 92 :: b :: raw) (b :: value)
/- RFC 9110 §5.6.4, verbatim:

   A string of text is parsed as a single value if it is quoted using
   double-quote marks.

     quoted-string  = DQUOTE *( qdtext / quoted-pair ) DQUOTE
     qdtext         = HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text

   The backslash octet ("\") can be used as a single-octet quoting
   mechanism within quoted-string and comment constructs.  Recipients
   that process the value of a quoted-string MUST handle a quoted-pair
   as if it were replaced by the octet following the backslash.

     quoted-pair    = "\" ( HTAB / SP / VCHAR / obs-text )

   A sender SHOULD NOT generate a quoted-pair in a quoted-string except
   where necessary to quote DQUOTE and backslash octets occurring within
   that string.  A sender SHOULD NOT generate a quoted-pair in a comment
   except where necessary to quote parentheses ["(" and ")"] and
   backslash octets occurring within that comment.
-/

/-- RFC 9110 section 5.6.4: quotes delimit a single value, including commas. -/
def Quoted (raw value : Bytes) : Prop :=
  ∃ body, raw = Wire.byte 34 :: (body ++ [Wire.byte 34]) ∧ QuotedBody body value
/- RFC 9110 §5.6.6, verbatim:

     parameters      = *( OWS ";" OWS [ parameter ] )
     parameter       = parameter-name "=" parameter-value
     parameter-name  = token
     parameter-value = ( token / quoted-string )

   A parameter value that matches the token production can be
   transmitted either as a token or within a quoted-string.  The quoted
   and unquoted values are equivalent.
-/

/-- RFC 9110 section 5.6.6: token and quoted parameter values have the same meaning. -/
def TokenOrQuoted (raw value : Bytes) : Prop :=
  (fieldName raw = true ∧ value = raw) ∨ Quoted raw value
/- RFC 9110 §5.6.6, verbatim:

      |  *Note:* Parameters do not allow whitespace (not even "bad"
      |  whitespace) around the "=" character.
-/

/-- RFC 9110 section 5.6.6: no whitespace, including BWS, around equals. -/
def Parameter (raw fname value : Bytes) : Prop :=
  ∃ v, raw = fname ++ [Wire.byte 61] ++ v ∧ fieldName fname = true ∧ TokenOrQuoted v value
/- RFC 9110 §5.6.5, verbatim:

   Comments can be included in some HTTP fields by surrounding the
   comment text with parentheses.  Comments are only allowed in fields
   containing "comment" as part of their field value definition.

     comment        = "(" *( ctext / quoted-pair / comment ) ")"
     ctext          = HTAB / SP / %x21-27 / %x2A-5B / %x5D-7E / obs-text
-/

/-- RFC 9110 section 5.6.5: ctext excludes parentheses and backslash. -/
def ctext (b : Byte) : Bool :=
  wsp b || (33 ≤ b.val && b.val ≤ 39) || (42 ≤ b.val && b.val ≤ 91) ||
    (93 ≤ b.val && b.val ≤ 126) || 128 ≤ b.val
/- RFC 9110 §5.6.5, verbatim:

   Comments can be included in some HTTP fields by surrounding the
   comment text with parentheses.  Comments are only allowed in fields
   containing "comment" as part of their field value definition.

     comment        = "(" *( ctext / quoted-pair / comment ) ")"
     ctext          = HTAB / SP / %x21-27 / %x2A-5B / %x5D-7E / obs-text
-/

/-- RFC 9110 section 5.6.5: comments may nest only where the field grammar
allows them. Quoted-pair permits an escaped parenthesis or backslash. -/
inductive CommentBody : Bytes → Prop where
  | nil : CommentBody []
  | plain {b rest} : ctext b = true → CommentBody rest → CommentBody (b :: rest)
  | pair {b rest} : quotedPairChar b = true → CommentBody rest → CommentBody (Wire.byte 92 :: b :: rest)
  | nested {body rest} : CommentBody body → CommentBody rest →
      CommentBody (Wire.byte 40 :: (body ++ Wire.byte 41 :: rest))
/- RFC 9110 §5.6.5, verbatim:

     comment        = "(" *( ctext / quoted-pair / comment ) ")"
     ctext          = HTAB / SP / %x21-27 / %x2A-5B / %x5D-7E / obs-text
-/

/-- RFC 9110 section 5.6.5: comment = "(" *( ctext / quoted-pair / comment ) ")". -/
def Comment (raw : Bytes) : Prop :=
  ∃ body, raw = Wire.byte 40 :: (body ++ [Wire.byte 41]) ∧ CommentBody body
/- RFC 9110 §5.6.6, verbatim:

   Parameters are instances of name/value pairs; they are often used in
   field values as a common syntax for appending auxiliary information
   to an item.  Each parameter is usually delimited by an immediately
   preceding semicolon.

   Parameter names are case-insensitive.  Parameter values might or
   might not be case-sensitive, depending on the semantics of the
   parameter name.  Examples of parameters and some equivalent forms can
   be seen in media types (Section 8.3.1) and the Accept header field
   (Section 12.5.1).

      |  *Note:* Parameters do not allow whitespace (not even "bad"
      |  whitespace) around the "=" character.
-/

/-- RFC 9110 section 5.6.6: the generic parameter sequence; an empty
semicolon slot is allowed, but whitespace around equals is not. Parameter names
are returned folded, while parameter values retain their field-defined case. -/
inductive Parameters : Bytes → List (Bytes × Bytes) → Prop where
  | nil : Parameters [] []
  | empty {before after rest values} : ows before = true → ows after = true →
      Parameters rest values → Parameters (before ++ [Wire.byte 59] ++ after ++ rest) values
  | value {before after raw fname value rest values} : ows before = true → ows after = true →
      Parameter raw fname value → Parameters rest values →
      Parameters (before ++ [Wire.byte 59] ++ after ++ raw ++ rest) ((lower fname, value) :: values)

/- RFC 9110 §5.6.1.1, verbatim:

   In any production that uses the list construct, a sender MUST NOT
   generate empty list elements.  In other words, a sender has to
   generate lists that satisfy the following syntax:

     1#element => element *( OWS "," OWS element )

   and:

     #element => [ 1#element ]

   and for n >= 1 and m > 1:

     <n>#<m>element => element <n-1>*<m-1>( OWS "," OWS element )

   Appendix A shows the collected ABNF for senders after the list
   constructs have been expanded.
-/

/- RFC 9110 §5.6.1.2, verbatim:

   Empty elements do not contribute to the count of elements present.  A
   recipient MUST parse and ignore a reasonable number of empty list
   elements: enough to handle common mistakes by senders that merge
   values, but not so much that they could be used as a denial-of-
   service mechanism.  In other words, a recipient MUST accept lists
   that satisfy the following syntax:

     #element => [ element ] *( OWS "," OWS [ element ] )

   Note that because of the potential presence of empty list elements,
   the RFC 5234 ABNF cannot enforce the cardinality of list elements,
   and consequently all cases are mapped as if there was no cardinality
   specified.

   For example, given these ABNF productions:

     example-list      = 1#example-list-elmt
     example-list-elmt = token ; see Section 5.6.2

   Then the following are valid values for example-list (not including
   the double quotes, which are present for delimitation only):

     "foo,bar"
     "foo ,bar,"
     "foo , ,bar,charlie"

   In contrast, the following values would be invalid, since at least
   one non-empty element is required by the example-list production:

     ""
     ","
     ",   ,"
-/

/-- RFC 9110 sections 5.6.1.1 and 5.6.1.2: an element grammar, not a split
on every comma. An element may contain a comma in a quoted string. -/
abbrev Language := Bytes → Prop
/- RFC 9110 §5.6.1.1, verbatim:

   In any production that uses the list construct, a sender MUST NOT
   generate empty list elements.  In other words, a sender has to
   generate lists that satisfy the following syntax:
-/

/-- RFC 9110 section 5.6.1.1: generated lists have no empty elements. -/
inductive SendListTail (element : Language) : Bytes → List Bytes → Prop where
  | nil : SendListTail element [] []
  | cons {before after item raw items} : ows before = true → ows after = true →
      item ≠ [] → element item → SendListTail element raw items →
      SendListTail element (before ++ [Wire.byte 44] ++ after ++ item ++ raw) (item :: items)
/- RFC 9110 §5.6.1.1, verbatim:

   In any production that uses the list construct, a sender MUST NOT
   generate empty list elements.  In other words, a sender has to
   generate lists that satisfy the following syntax:
-/

/-- RFC 9110 section 5.6.1.1: #element, with semantic cardinality bounds.
`none` means no upper bound. Empty whole lists remain permitted at minimum zero. -/
def SendList (element : Language) (minimum : Nat) (maximum : Option Nat)
    (raw : Bytes) (items : List Bytes) : Prop :=
  minimum ≤ items.length ∧ (∀ n, maximum = some n → items.length ≤ n) ∧
  ((raw = [] ∧ items = []) ∨
   ∃ item tail rest, raw = item ++ tail ∧ items = item :: rest ∧
     item ≠ [] ∧ element item ∧ SendListTail element tail rest)
/- RFC 9110 §5.6.1.2, verbatim:

   Empty elements do not contribute to the count of elements present.  A
   recipient MUST parse and ignore a reasonable number of empty list
   elements: enough to handle common mistakes by senders that merge
   values, but not so much that they could be used as a denial-of-
   service mechanism.  In other words, a recipient MUST accept lists
   that satisfy the following syntax:
-/

/-- RFC 9110 section 5.6.1.2: optional list elements; empties do not count. -/
def ListElement (element : Language) (raw : Bytes) (item : Option Bytes) : Prop :=
  (raw = [] ∧ item = none) ∨ (raw ≠ [] ∧ element raw ∧ item = some raw)

end HttpSemantics

end
