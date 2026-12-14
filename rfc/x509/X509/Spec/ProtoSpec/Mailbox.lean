import X509.Spec.ProtoSpec.DerTime

namespace X509Spec

open Classical

noncomputable section

/-! ## Part 2. Name syntaxes imported by section 4.2.1.6 -/

/- RFC text (verbatim):
RFC 1034 3.5:
The following syntax will result in fewer problems with many
applications that use domain names (e.g., mail, TELNET).

<domain> ::= <subdomain> | " "

<subdomain> ::= <label> | <subdomain> "." <label>

<label> ::= <letter> [ [ <ldh-str> ] <let-dig> ]

<ldh-str> ::= <let-dig-hyp> | <let-dig-hyp> <ldh-str>

<let-dig-hyp> ::= <let-dig> | "-"

<let-dig> ::= <letter> | <digit>

<letter> ::= any one of the 52 alphabetic characters A through Z in
upper case and a through z in lower case

<digit> ::= any one of the ten digits 0 through 9

Note that while upper and lower case letters are allowed in domain
names, no significance is attached to the case.  That is, two names with
the same spelling but different case are to be treated as if identical.

The labels must follow the rules for ARPANET host names.  They must
start with a letter, end with a letter or digit, and have as interior
characters only letters, digits, and hyphen.  There are also some
restrictions on the length.  Labels must be 63 characters or less.

RFC 1123 2.1:
   2.1  Host Names and Numbers

      The syntax of a legal Internet host name was specified in RFC-952
      [DNS:4].  One aspect of host name syntax is hereby changed: the
      restriction on the first character is relaxed to allow either a
      letter or a digit.  Host software MUST support this more liberal
      syntax.

      Host software MUST handle host names of up to 63 characters and
      SHOULD handle host names of up to 255 characters.
-/
/-- RFC 1034 3.5, as changed by RFC 1123 2.1: a label starts and ends with
a letter or digit, has letters, digits and hyphens inside, and is at most
63 characters. -/
def DnsLabel (l : List Nat) : Prop :=
  1 ≤ l.length ∧ l.length ≤ 63 ∧ (∀ c ∈ l, isLdh c) ∧
  (∀ c, l.head? = some c → isLetDig c) ∧ (∀ c, l.getLast? = some c → isLetDig c)

/- RFC text (verbatim):
RFC 1034 3.5:
<domain> ::= <subdomain> | " "

<subdomain> ::= <label> | <subdomain> "." <label>

RFC 1034 3.1:
To simplify implementations, the total number of octets that represent a
domain name (i.e., the sum of all label octets and label lengths) is
limited to 255.
-/
/-- <subdomain> of RFC 1034 3.5: labels joined by dots; the whole name is
at most 255 octets in wire form (RFC 1034 3.1). -/
def DnsSubdomain (s : List Nat) : Prop :=
  ∃ labels : List (List Nat), labels ≠ [] ∧ (∀ l ∈ labels, DnsLabel l) ∧
    s = [46].intercalate labels ∧ (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/- RFC text (verbatim):
RFC 1034 3.5:
<domain> ::= <subdomain> | " "

<subdomain> ::= <label> | <subdomain> "." <label>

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
/-- The "preferred name syntax" of RFC 5280 4.2.1.6, specified by RFC 1034
3.5: <domain> ::= <subdomain> | " ". -/
def DnsPreferred (s : List Nat) : Prop := s = [32] ∨ DnsSubdomain s

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   Finally, the semantics of subject alternative names that include
   wildcard characters (e.g., as a placeholder for a set of names) are
   not addressed by this specification.  Applications with specific
   requirements MAY use such names, but they must define the semantics.
-/
/-- A star may replace a run of characters in a wildcard name. RFC 5280
4.2.1.6 does not impose TLS's whole-leftmost-label convention. This
relation describes possible expansions, not application name matching. -/
inductive StarExpansion : List Nat → List Nat → Prop
  | nil : StarExpansion [] []
  | literal {c : Nat} {ps ns : List Nat} :
      c ≠ 42 → StarExpansion ps ns → StarExpansion (c :: ps) (c :: ns)
  | star {ps ns run : List Nat} :
      StarExpansion ps ns → StarExpansion (42 :: ps) (run ++ ns)

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   Finally, the semantics of subject alternative names that include
   wildcard characters (e.g., as a placeholder for a set of names) are
   not addressed by this specification.  Applications with specific
   requirements MAY use such names, but they must define the semantics.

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
/-- RFC 5280 4.2.1.6 permits application-defined wildcard names. A star
pattern must have a possible DNS-name expansion; stars may occur in any
label and need not occupy a whole label. Applications may refuse these
names, and their identity-matching semantics remain application-specific. -/
def DnsWildcard (s : List Nat) : Prop :=
  42 ∈ s ∧ ∃ n, StarExpansion s n ∧ DnsSubdomain n

/-! ### RFC 2821 4.1.2 Mailbox (the rfc822Name syntax, RFC 5280 4.2.1.6)

RFC 2821 also says ASCII control characters (0-31, 127) MUST NOT be used in
mailbox names; with that, qtext loses NO-WS-CTL and quoted-pair is a
backslash and one printable character or space (RFC 2822 3.2.2, obs-qp). -/

/- RFC text (verbatim):
RFC 2822 3.2.4:
atext           =       ALPHA / DIGIT / ; Any character except controls,
                        "!" / "#" /     ;  SP, and specials.
                        "$" / "%" /     ;  Used for atoms
                        "&" / "'" /
                        "*" / "+" /
                        "-" / "/" /
                        "=" / "?" /
                        "^" / "_" /
                        "`" / "{" /
                        "|" / "}" /
                        "~"

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- atext (RFC 2822 3.2.4). -/
def isAtext (c : Nat) : Prop :=
  isAlpha c ∨ isDigit c ∨
  c ∈ [33, 35, 36, 37, 38, 39, 42, 43, 45, 47, 61, 63, 94, 95, 96, 123, 124, 125, 126]

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE
-/
def Atom (a : List Nat) : Prop := a ≠ [] ∧ ∀ c ∈ a, isAtext c

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE
-/
def DotString (s : List Nat) : Prop :=
  ∃ atoms : List (List Nat), atoms ≠ [] ∧ (∀ a ∈ atoms, Atom a) ∧ s = [46].intercalate atoms

/- RFC text (verbatim):
RFC 2822 3.2.5:
qtext           =       NO-WS-CTL /     ; Non white space controls

                        %d33 /          ; The rest of the US-ASCII
                        %d35-91 /       ;  characters not including "\"
                        %d93-126        ;  or the quote character

qcontent        =       qtext / quoted-pair

RFC 2822 3.2.1:
NO-WS-CTL       =       %d1-8 /         ; US-ASCII control characters
                        %d11 /          ;  that do not include the
                        %d12 /          ;  carriage return, line feed,
                        %d14-31 /       ;  and white space characters
                        %d127

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
def isQtext (c : Nat) : Prop := c = 33 ∨ (35 ≤ c ∧ c ≤ 91) ∨ (93 ≤ c ∧ c ≤ 126)

/- RFC text (verbatim):
RFC 2822 3.2.2:
quoted-pair     =       ("\" text) / obs-qp

   Where any quoted-pair appears, it is to be interpreted as the text
   character alone.  That is to say, the "\" character that appears as
   part of a quoted-pair is semantically "invisible".

RFC 2822 3.2.1:
text            =       %d1-9 /         ; Characters excluding CR and LF
                        %d11 /
                        %d12 /
                        %d14-127 /
                        obs-text

RFC 2822 4.1:
obs-qp          =       "\" (%d0-127)

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- A run of characters from `ok` and quoted pairs (backslash, then a
character 32..126). -/
inductive Quoted (ok : Nat → Prop) : List Nat → Prop
  | nil : Quoted ok []
  | char {c : Nat} {r : List Nat} : ok c → Quoted ok r → Quoted ok (c :: r)
  /- RFC text (verbatim):
  RFC 2822 3.2.2:
  quoted-pair     =       ("\" text) / obs-qp

     Where any quoted-pair appears, it is to be interpreted as the text
     character alone.  That is to say, the "\" character that appears as
     part of a quoted-pair is semantically "invisible".

  RFC 2822 3.2.1:
  text            =       %d1-9 /         ; Characters excluding CR and LF
                          %d11 /
                          %d12 /
                          %d14-127 /
                          obs-text

  RFC 2821 4.1.2:
     Systems MUST NOT define mailboxes in such a way as to require the use
     in SMTP of non-ASCII characters (octets with the high order bit set
     to one) or ASCII "control characters" (decimal value 0-31 and 127).
     These characters MUST NOT be used in MAIL or RCPT commands or other
     commands that require mailbox names.
  -/
  | pair {c : Nat} {r : List Nat} : 32 ≤ c → c ≤ 126 → Quoted ok r → Quoted ok (92 :: c :: r)

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE

RFC 2822 3.2.5:
qcontent        =       qtext / quoted-pair
-/
def QuotedString (s : List Nat) : Prop := ∃ inner, s = 34 :: inner ++ [34] ∧ Quoted isQtext inner

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE
-/
def LocalPart (s : List Nat) : Prop := DotString s ∨ QuotedString s

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE

RFC 2821 4.1.3:
      Let-dig = ALPHA / DIGIT
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig

RFC 2821 4.1.2:
   To promote interoperability and consistent with long-standing
   guidance about conservative use of the DNS in naming and applications
   (e.g., see section 2.3.1 of the base DNS document, RFC1035 [22]),
   characters outside the set of alphas, digits, and hyphen MUST NOT
   appear in domain name labels for SMTP clients or servers.  In
   particular, the underscore character is not permitted.  SMTP servers
   that receive a command in which invalid character codes have been
   employed, and for which there are no other reasons for rejection,
   MUST reject that command with a 501 response.
-/
/-- sub-domain = Let-dig [Ldh-str] (RFC 2821 4.1.2, 4.1.3). -/
def SubDomain (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.head? = some c → isLetDig c) ∧
  (∀ c, s.getLast? = some c → isLetDig c)

/- RFC text (verbatim):
RFC 2821 4.1.3:
      Snum = 1*3DIGIT  ; representing a decimal integer
            ; value in the range 0 through 255
-/
/-- Snum = 1*3DIGIT, value 0..255 (RFC 2821 4.1.3). -/
def Snum (s : List Nat) : Prop := 1 ≤ s.length ∧ s.length ≤ 3 ∧ (∀ c ∈ s, isDigit c) ∧ decValue s ≤ 255

/- RFC text (verbatim):
RFC 2821 4.1.3:
      IPv4-address-literal = Snum 3("." Snum)

RFC 2821 4.1.3:
      Snum = 1*3DIGIT  ; representing a decimal integer
            ; value in the range 0 through 255
-/
def IPv4AddressLiteral (s : List Nat) : Prop :=
  ∃ a b c d, Snum a ∧ Snum b ∧ Snum c ∧ Snum d ∧ s = a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d

/- RFC text (verbatim):
RFC 2821 4.1.3:
      IPv6-hex  = 1*4HEXDIG

RFC 3986 3.2.2:
      h16         = 1*4HEXDIG
                  ; 16 bits of address represented in hexadecimal
-/
def H16 (g : List Nat) : Prop := 1 ≤ g.length ∧ g.length ≤ 4 ∧ ∀ c ∈ g, isHexDig c

/- No RFC rule: joins hexadecimal groups with colons, as RFC 2821 4.1.3 and RFC 3986 3.2.2 write them -/
/-- `s` is the groups `gs` joined by colons. -/
def HexGroups (s : List Nat) (gs : List (List Nat)) : Prop :=
  (∀ g ∈ gs, H16 g) ∧ s = [58].intercalate gs

/- RFC text (verbatim):
RFC 2821 4.1.3:
      IPv6-addr = IPv6-full / IPv6-comp / IPv6v4-full / IPv6v4-comp
      IPv6-hex  = 1*4HEXDIG
      IPv6-full = IPv6-hex 7(":" IPv6-hex)
      IPv6-comp = [IPv6-hex *5(":" IPv6-hex)] "::" [IPv6-hex *5(":"
                 IPv6-hex)]
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 6 groups in addition to the "::" may be
            ; present
      IPv6v4-full = IPv6-hex 5(":" IPv6-hex) ":" IPv4-address-literal
      IPv6v4-comp = [IPv6-hex *3(":" IPv6-hex)] "::"
                   [IPv6-hex *3(":" IPv6-hex) ":"] IPv4-address-literal
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 4 groups in addition to the "::" and
            ; IPv4-address-literal may be present
-/
/-- IPv6-addr of RFC 2821 4.1.3. -/
def IPv6Addr2821 (s : List Nat) : Prop :=
  (∃ gs, gs.length = 8 ∧ HexGroups s gs) ∨
  (∃ a b ga gb, s = a ++ [58, 58] ++ b ∧ HexGroups a ga ∧ HexGroups b gb ∧
     ga.length ≤ 6 ∧ gb.length ≤ 6 ∧ ga.length + gb.length ≤ 6) ∨
  (∃ a v4 gs, s = a ++ [58] ++ v4 ∧ gs.length = 6 ∧ HexGroups a gs ∧ IPv4AddressLiteral v4) ∨
  (∃ a b v4 ga gb, s = a ++ [58, 58] ++ b ++ v4 ∧ HexGroups a ga ∧
     ((gb = [] ∧ b = []) ∨ (gb ≠ [] ∧ ∃ b', b = b' ++ [58] ∧ HexGroups b' gb)) ∧
     ga.length ≤ 4 ∧ gb.length ≤ 4 ∧ ga.length + gb.length ≤ 4 ∧ IPv4AddressLiteral v4)

/- RFC text (verbatim):
RFC 2821 4.1.3:
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig
-/
/-- Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig -/
def LdhStr (s : List Nat) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s, isLdh c) ∧ (∀ c, s.getLast? = some c → isLetDig c)

/- RFC text (verbatim):
RFC 2822 3.4.1:
domain-literal  =       [CFWS] "[" *([FWS] dcontent) [FWS] "]" [CFWS]

dcontent        =       dtext / quoted-pair

dtext           =       NO-WS-CTL /     ; Non white space controls

                        %d33-90 /       ; The rest of the US-ASCII
                        %d94-126        ;  characters not including "[",
                                        ;  "]", or "\"

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- dtext without controls (RFC 2822 3.4.1, with the RFC 2821 rule). -/
def isDtext (c : Nat) : Prop := (33 ≤ c ∧ c ≤ 90) ∨ (94 ≤ c ∧ c ≤ 126)

/- RFC text (verbatim):
RFC 2821 4.1.2:
      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

RFC 2821 4.1.3:
   Specifically:

      IPv4-address-literal = Snum 3("." Snum)
      IPv6-address-literal = "IPv6:" IPv6-addr
      General-address-literal = Standardized-tag ":" 1*dcontent
      Standardized-tag = Ldh-str
            ; MUST be specified in a standards-track RFC
            ; and registered with IANA

      Snum = 1*3DIGIT  ; representing a decimal integer
            ; value in the range 0 through 255
      Let-dig = ALPHA / DIGIT
      Ldh-str = *( ALPHA / DIGIT / "-" ) Let-dig

      IPv6-addr = IPv6-full / IPv6-comp / IPv6v4-full / IPv6v4-comp
      IPv6-hex  = 1*4HEXDIG
      IPv6-full = IPv6-hex 7(":" IPv6-hex)
      IPv6-comp = [IPv6-hex *5(":" IPv6-hex)] "::" [IPv6-hex *5(":"
                 IPv6-hex)]
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 6 groups in addition to the "::" may be
            ; present
      IPv6v4-full = IPv6-hex 5(":" IPv6-hex) ":" IPv4-address-literal
      IPv6v4-comp = [IPv6-hex *3(":" IPv6-hex)] "::"
                   [IPv6-hex *3(":" IPv6-hex) ":"] IPv4-address-literal
            ; The "::" represents at least 2 16-bit groups of zeros
            ; No more than 4 groups in addition to the "::" and
            ; IPv4-address-literal may be present

RFC 2822 3.4.1:
dcontent        =       dtext / quoted-pair

dtext           =       NO-WS-CTL /     ; Non white space controls

                        %d33-90 /       ; The rest of the US-ASCII
                        %d94-126        ;  characters not including "[",
                                        ;  "]", or "\"
-/
def AddressLiteral (s : List Nat) : Prop :=
  IPv4AddressLiteral s ∨
  (∃ tag a, s = tag ++ a ∧ CiEq tag [73, 80, 118, 54, 58] ∧ IPv6Addr2821 a) ∨
  (∃ tag d, s = tag ++ [58] ++ d ∧ LdhStr tag ∧ ¬ CiEq tag [73, 80, 118, 54] ∧
    d ≠ [] ∧ Quoted isDtext d)

/- RFC text (verbatim):
RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

RFC 2821 4.1.2:
   To promote interoperability and consistent with long-standing
   guidance about conservative use of the DNS in naming and applications
   (e.g., see section 2.3.1 of the base DNS document, RFC1035 [22]),
   characters outside the set of alphas, digits, and hyphen MUST NOT
   appear in domain name labels for SMTP clients or servers.  In
   particular, the underscore character is not permitted.  SMTP servers
   that receive a command in which invalid character codes have been
   employed, and for which there are no other reasons for rejection,
   MUST reject that command with a 501 response.
-/
/-- Domain = (sub-domain 1*("." sub-domain)) / address-literal -/
def MailDomain (s : List Nat) : Prop :=
  (∃ subs : List (List Nat), 2 ≤ subs.length ∧ (∀ x ∈ subs, SubDomain x) ∧ s = [46].intercalate subs) ∨
  (∃ lit, s = 91 :: lit ++ [93] ∧ AddressLiteral lit)

/- RFC text (verbatim):
RFC 5280 4.2.1.6:
   When the subjectAltName extension contains an Internet mail address,
   the address MUST be stored in the rfc822Name.  The format of an
   rfc822Name is a "Mailbox" as defined in Section 4.1.2 of [RFC2821].
   A Mailbox has the form "Local-part@Domain".  Note that a Mailbox has
   no phrase (such as a common name) before it, has no comment (text
   surrounded in parentheses) after it, and is not surrounded by "<" and
   ">".  Rules for encoding Internet mail addresses that include
   internationalized domain names are specified in Section 7.5.

RFC 2821 4.1.2:
      Domain = (sub-domain 1*("." sub-domain)) / address-literal
      sub-domain = Let-dig [Ldh-str]

      address-literal = "[" IPv4-address-literal /
                            IPv6-address-literal /
                            General-address-literal "]"
            ; See section 4.1.3

      Mailbox = Local-part "@" Domain

      Local-part = Dot-string / Quoted-string
            ; MAY be case-sensitive

      Dot-string = Atom *("." Atom)

      Atom = 1*atext

      Quoted-string = DQUOTE *qcontent DQUOTE

RFC 2821 4.1.2:
   Systems MUST NOT define mailboxes in such a way as to require the use
   in SMTP of non-ASCII characters (octets with the high order bit set
   to one) or ASCII "control characters" (decimal value 0-31 and 127).
   These characters MUST NOT be used in MAIL or RCPT commands or other
   commands that require mailbox names.
-/
/-- Mailbox = Local-part "@" Domain -/
def Mailbox (s : List Nat) : Prop := ∃ lp d, s = lp ++ [64] ++ d ∧ LocalPart lp ∧ MailDomain d

end

end X509Spec
