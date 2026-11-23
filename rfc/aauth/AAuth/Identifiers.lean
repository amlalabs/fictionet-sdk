module

@[expose] public section

/-! The identifier and URL grammars of draft-hardt-oauth-aauth-protocol-11
§5.2 (agent identifiers), §11.1.1 (server identifiers) and §11.1.2 (endpoint
and other URLs), over the exact characters of the value. -/

namespace AAuth.Identifiers

/- States no RFC rule: the exact characters of a wire value. -/
/-- The characters of an identifier as written. §§5.2 and 11.1.1 require
    exact string comparison, which is equality of these lists. -/
abbrev Text := List Char

/- RFC text (verbatim):
RFC 5234 B.1:
           ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def lowerLetter (c : Char) : Bool := 97 ≤ c.toNat && c.toNat ≤ 122
/- RFC text (verbatim):
RFC 5234 B.1:
           ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def upperLetter (c : Char) : Bool := 65 ≤ c.toNat && c.toNat ≤ 90
/- RFC text (verbatim):
RFC 5234 B.1:
           DIGIT          =  %x30-39
-/
def digit (c : Char) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/- States no RFC rule: removes a fixed prefix from a string. -/
/-- The remainder of `text` after `expected`, when `text` starts with it. -/
def stripPrefix : Text → Text → Option Text
  | [], text => some text
  | _ :: _, [] => none
  | a :: expected, b :: text => if a == b then stripPrefix expected text else none

/- States no RFC rule: splits a string at the first occurrence of a character. -/
/-- The pieces of `text` between occurrences of `separator`. -/
def splitAt (separator : Char) : Text → List Text
  | [] => [[]]
  | c :: rest =>
    if c == separator then [] :: splitAt separator rest
    else match splitAt separator rest with
      | [] => [[c]]
      | first :: more => (c :: first) :: more

/- States no RFC rule: splits a string at the first character of a class. -/
/-- The text before and after the first `separator`. -/
def splitFirst (separator : Char) : Text → Option (Text × Text)
  | [] => none
  | c :: rest =>
    if c == separator then some ([], rest)
    else (splitFirst separator rest).map fun (before, after) => (c :: before, after)

/- RFC text (verbatim):
RFC 1123 2.1:
     2.1  Host Names and Numbers

        The syntax of a legal Internet host name was specified in RFC-952
        [DNS:4].  One aspect of host name syntax is hereby changed: the
        restriction on the first character is relaxed to allow either a
        letter or a digit.  Host software MUST support this more liberal
        syntax.

        Host software MUST handle host names of up to 63 characters and
        SHOULD handle host names of up to 255 characters.

        Whenever a user inputs the identity of an Internet host, it SHOULD
        be possible to enter either (1) a host domain name or (2) an IP
        address in dotted-decimal ("#.#.#.#") form.  The host SHOULD check
        the string syntactically for a dotted-decimal number before
        looking it up in the Domain Name System.

        DISCUSSION:
             This last requirement is not intended to specify the complete
             syntactic form for entering a dotted-decimal host number;
             that is considered to be a user-interface issue.  For
             example, a dotted-decimal number must be enclosed within
             "[ ]" brackets for SMTP mail (see Section 5.2.17).  This
             notation could be made universal within a host system,
             simplifying the syntactic checking for a dotted-decimal
             number.

             If a dotted-decimal number can be entered without such
             identifying delimiters, then a full syntactic check must be
             made, because a segment of a host domain name is now allowed
             to begin with a digit and could legally be entirely numeric
             (see Section 6.1.2.4).  However, a valid host name can never
             have the dotted-decimal form #.#.#.#, since at least the
             highest-level component label will be alphabetic.

     2.2  Using Domain Name Service

        Host domain names MUST be translated to IP addresses as described
        in Section 6.1.

        Applications using domain name services MUST be able to cope with

RFC 5890 2.3.1:
  2.3.1.  LDH Label

     This is the classical label form used, albeit with some additional
     restrictions, in hostnames [RFC0952].  Its syntax is identical to
     that described as the "preferred name syntax" in Section 3.5 of RFC
     1034 [RFC1034] as modified by RFC 1123 [RFC1123].  Briefly, it is a

     string consisting of ASCII letters, digits, and the hyphen with the
     further restriction that the hyphen cannot appear at the beginning or
     end of the string.  Like all DNS labels, its total length must not
     exceed 63 octets.

     LDH labels include the specialized labels used by IDNA (described as
     "A-labels" below) and some additional restricted forms (also
     described below).

     To facilitate clear description, two new subsets of LDH labels are
     created by the introduction of IDNA.  These are called Reserved LDH
     labels (R-LDH labels) and Non-Reserved LDH labels (NR-LDH labels).
     Reserved LDH labels, known as "tagged domain names" in some other
     contexts, have the property that they contain "--" in the third and
     fourth characters but which otherwise conform to LDH label rules.
     Only a subset of the R-LDH labels can be used in IDNA-aware
     applications.  That subset consists of the class of labels that begin
     with the prefix "xn--" (case independent), but otherwise conform to
     the rules for LDH labels.  That subset is called "XN-labels" in this
     set of documents.  XN-labels are further divided into those whose
     remaining characters (after the "xn--") are valid output of the
     Punycode algorithm [RFC3492] and those that are not (see below).  The
     XN-labels that are valid Punycode output are known as "A-labels" if
     they also meet the other criteria for IDNA-validity described below.
     Because LDH labels (and, indeed, any DNS label) must not be more than
     63 octets in length, the portion of an XN-label derived from the
     Punycode algorithm is limited to no more than 59 ASCII characters.
     Non-Reserved LDH labels are the set of valid LDH labels that do not
     have "--" in the third and fourth positions.

     A consequence of the restrictions on valid characters in the native
     Unicode character form (see U-labels) turns out to be that mixed-case
     annotation, of the sort outlined in Appendix A of RFC 3492 [RFC3492],
     is never useful.  Therefore, since a valid A-label is the result of
     Punycode encoding of a U-label, A-labels should be produced only in
     lowercase, despite matching other (mixed-case or uppercase) potential
     labels in the DNS.

     Some strings that are prefixed with "xn--" to form labels may not be
     the output of the Punycode algorithm, may fail the other tests
     outlined below, or may violate other IDNA restrictions and thus are
     also not valid IDNA labels.  They are called "Fake A-labels" for
     convenience.

     Labels within the class of R-LDH labels that are not prefixed with
     "xn--" are also not valid IDNA labels.  To allow for future use of
     mechanisms similar to IDNA, those labels MUST NOT be processed as

     ordinary LDH labels by IDNA-conforming programs and SHOULD NOT be
     mixed with IDNA labels in the same zone.

     These distinctions among possible LDH labels are only of significance
     for software that is IDNA-aware or for future extensions that use
     extensions based on the same "prefix and encoding" model.  For
     IDNA-aware systems, the valid label types are: A-labels, U-labels,
     and NR-LDH labels.

     IDNA labels come in two flavors: an ACE-encoded form and a Unicode
     (native character) form.  These are referred to as A-labels and
     U-labels, respectively, and are described in detail in the next
     section.

                                      ASCII Label
        __________________________________________________________________
        |                                                                |
        |     ____________________ LDH Label (1) (4) ________________    |
        |    |  ___________________________________                  |   |
        |    |  |IDN Reserved LDH Labels          |                  |   |
        |    |  | ("??--") or R-LDH Labels        | _______________  |   |
        |    |  | _______________________________ | |NON-RESERVED |  |   |
        |    |  | |       XN-labels             | | | LDH Labels  |  |   |
        |    |  | | _____________   ___________ | | | (NR-LDH     |  |   |
        |    |  | | | A-labels  |   | Fake (3) || | |   labels)   |  |   |
        |    |  | | | "xn--"(2) |   | A-labels || | |_____________|  |   |
        |    |  | | |___________|   |__________|| |                  |   |
        |    |  | |_____________________________| |                  |   |
        |    |  |_________________________________|                  |   |
        |    |_______________________________________________________|   |
        |                                                                |
        |       _____________NON-LDH label________                       |
        |       |      ______________________    |                       |
        |       |      | Underscore labels  |    |                       |
        |       |      |  e.g., _tcp        |    |                       |
        |       |      |____________________|    |                       |
        |       |      | Labels with leading|    |                       |
        |       |      | or trailing        |    |                       |
        |       |      | hyphens "-abcd"    |    |                       |
        |       |      | or "xyz-"          |    |                       |
        |       |      | or "-uvw-"         |    |                       |
        |       |      |____________________|    |                       |
        |       |      | Labels with other  |    |                       |
        |       |      | non-LDH ASCII chars|    |                       |
        |       |      | e.g., #$%_         |    |                       |
        |       |      |____________________|    |                       |
        |       |________________________________|                       |
        |________________________________________________________________|

               (1) ASCII letters (uppercase and lowercase), digits,
                      hyphen.  Hyphen may not appear in first or last
                      position.  No more than 63 octets.
               (2) Note that the string following "xn--" must
                      be the valid output of the Punycode algorithm
                      and must be convertible into valid U-label form.
               (3) Note that a Fake A-label has a prefix "xn--"
                      but the remainder of the label is NOT the valid
                      output of the Punycode algorithm.
               (4) LDH label subtypes are indistinguishable to
                      applications that are not IDNA-aware.

      Figure 1: IDNA and Related DNS Terminology Space -- ASCII Labels

                          __________________________
                          |  Non-ASCII             |
                          |                        |
                          |    ___________________ |
                          |    | U-label (5)     | |
                          |    |_________________| |
                          |    |                 | |
                          |    |  Binary Label   | |
                          |    | (including      | |
                          |    |  high bit on)   | |
                          |    |_________________| |
                          |    |                 | |
                          |    | Bit String      | |
                          |    |   Label         | |
                          |    |_________________| |
                          |________________________|

               (5) To applications that are not IDNA-aware, U-labels
                      are indistinguishable from Binary ones.

                          Figure 2: Non-ASCII Labels

draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
/-- One label of a host name: letters, digits and hyphens, 1 to 63 of them,
    with no hyphen at either end (RFC 1123 §2.1, RFC 5890 §2.3.1).
    draft-hardt-oauth-aauth-protocol-11 §11.1.1: "MUST be lowercase", and "Internationalized domain names MUST use the
    ASCII-Compatible Encoding (ACE) form (A-labels)", so every character is
    a lowercase ASCII letter, a digit or a hyphen. -/
def label (text : Text) : Bool :=
  !text.isEmpty && text.length ≤ 63 &&
    text.all (fun c => lowerLetter c || digit c || c == '-') &&
    text.head? != some '-' && text.getLast? != some '-'

/- RFC text (verbatim):
RFC 1035 2.3.4:
  2.3.4. Size limits

  Various objects and parameters in the DNS have size limits.  They are
  listed below.  Some could be easily changed, others are more
  fundamental.

  labels          63 octets or less

  names           255 octets or less

  TTL             positive values of a signed 32 bit number.

  UDP messages    512 octets or less
-/
/-- A lowercase domain name in A-label form: labels joined by periods, at
    most 253 characters (RFC 1035 §2.3.4). -/
def domain (host : Text) : Bool :=
  host.length ≤ 253 && (splitAt '.' host).all label

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
def httpsScheme : Text := ['h', 't', 't', 'p', 's', ':', '/', '/']
/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
def httpScheme : Text := ['h', 't', 't', 'p', ':', '/', '/']
/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
def aauthScheme : Text := ['a', 'a', 'u', 't', 'h', ':']

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
/-- The host of a server identifier (§11.1.1): the identifier "MUST use the
    https scheme", "MUST contain only scheme and host (no port, path, query,
    or fragment)", "MUST NOT include a trailing slash" and "MUST be
    lowercase". `none` when the value is not a server identifier. -/
def serverHost (identifier : Text) : Option Text :=
  (stripPrefix httpsScheme identifier).filter domain

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.1:
  11.1.1.  Server Identifiers

     The issuer values in metadata documents that identify agent
     providers, resources, access servers, and person servers MUST conform
     to the following:

     *  MUST use the https scheme
     *  MUST contain only scheme and host (no port, path, query, or
        fragment)
     *  MUST NOT include a trailing slash
     *  MUST be lowercase
     *  Internationalized domain names MUST use the ASCII-Compatible
        Encoding (ACE) form (A-labels) as defined in [RFC5890]

     Valid identifiers:

     *  https://agent.example
     *  https://xn--nxasmq6b.example (internationalized domain in ACE
        form)

     Invalid identifiers:

     *  http://agent.example (not HTTPS)
     *  https://Agent.Example (not lowercase)
     *  https://agent.example:8443 (contains port)
     *  https://agent.example/v1 (contains path)
     *  https://agent.example/ (trailing slash)

     Implementations MUST perform exact string comparison on server
     identifiers.
-/
/-- §11.1.1 server identifiers. -/
def serverIdentifier (identifier : Text) : Bool := (serverHost identifier).isSome

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2: the local part "MUST consist of ASCII letters (A-Za-z), digits
    (0-9), hyphen (-), underscore (_), plus (+), and period (.)". -/
def localCharacter (c : Char) : Bool :=
  lowerLetter c || upperLetter c || digit c || c == '-' || c == '_' || c == '+' || c == '.'

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- The local part and domain of an agent identifier `aauth:local@domain`
    (§5.2). "The local part MUST NOT be empty and MUST NOT exceed 255
    characters. The domain part MUST be a valid domain name conforming to the
    server identifier requirements Section 11.1.1 (without scheme)." -/
def agentParts (identifier : Text) : Option (Text × Text) :=
  ((stripPrefix aauthScheme identifier).bind (splitFirst '@')).filter fun (name, host) =>
    !name.isEmpty && name.length ≤ 255 && name.all localCharacter && domain host

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2 agent identifiers. -/
def agentIdentifier (identifier : Text) : Bool := (agentParts identifier).isSome

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2: "A top-level agent's local part MUST NOT contain +." -/
def topLevelAgent (identifier : Text) : Bool :=
  match agentParts identifier with
  | some (name, _) => !name.contains '+'
  | none => false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2: "A sub-agent's local part MUST be its parent's local part,
    followed by +, followed by a non-empty discriminator". The identifiers
    share the agent provider's domain. This is how a sub-agent is named; the
    draft forbids deciding parentage from it ("Parties MUST NOT parse the
    local part for protocol decisions"). -/
def namedUnder (parent child : Text) : Bool :=
  match agentParts parent, agentParts child with
  | some (parentName, parentHost), some (childName, childHost) =>
    parentHost == childHost &&
      match stripPrefix (parentName ++ ['+']) childName with
      | some discriminator => !discriminator.isEmpty
      | none => false
  | _, _ => false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 5.2:
  5.2.  Agent Identifiers

     An AP assigns each agent an identifier: a URI using the aauth scheme,
     of the form aauth:local@domain, where domain is the AP's domain.  The
     local part MUST consist of ASCII letters (A-Za-z), digits (0-9),
     hyphen (-), underscore (_), plus (+), and period (.).  The local part
     MUST NOT be empty and MUST NOT exceed 255 characters.  The domain
     part MUST be a valid domain name conforming to the server identifier
     requirements Section 11.1.1 (without scheme).

     The plus character (+) is RESERVED as the sub-agent delimiter
     Section 10.2.  A top-level agent's local part MUST NOT contain +. A
     sub-agent's local part MUST be its parent's local part, followed by
     +, followed by a non-empty discriminator (for example,
     planner.7f3c+search1).  This naming is for operational readability
     only — a sub-agent's identifier shows its parent at a glance in logs.
     Parties MUST NOT parse the local part for protocol decisions; the
     parent_agent claim Section 10.2 is the authoritative sub-agent marker
     and names the parent.

     Valid agent identifiers:

     *  aauth:assistant-v2@agent.example
     *  aauth:planner.7f3c@vendor.example (top-level)
     *  aauth:planner.7f3c+search1@vendor.example (sub-agent of
        planner.7f3c)

     Invalid agent identifiers:

     *  My Agent@agent.example (space in local part)
     *  @agent.example (empty local part)
     *  agent@http://agent.example (domain includes scheme)

     Implementations MUST perform exact string comparison on agent
     identifiers (case-sensitive): aauth:Agent@agent.example and
     aauth:agent@agent.example are different agents, and an implementation
     MUST NOT case-fold the local part.

     An agent identifier is stable across key rotations.  The agent token
     binds it to the agent's current signing key.
-/
/-- §5.2: an agent identifier has the form `aauth:local@domain`, "where
    domain is the AP's domain". `provider` is the agent provider's server
    identifier. -/
def agentOfProvider (provider identifier : Text) : Bool :=
  match serverHost provider, agentParts identifier with
  | some host, some (_, agentHost) => host == agentHost
  | _, _ => false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
/-- §11.1.2: the `auth_token_endpoint`, `person_token_endpoint`,
    `authorization_endpoint`, `mission_endpoint` and `callback_endpoint`
    values "MUST use the https scheme and MUST NOT contain a query string or
    a fragment". -/
def endpointUrl (url : Text) : Bool :=
  match stripPrefix httpsScheme url with
  | some rest => !(rest.takeWhile (· != '/')).isEmpty && !rest.contains '?' && !rest.contains '#'
  | none => false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
/-- §11.1.2: "The jwks_uri, tos_uri, policy_uri, logo_uri, and logo_dark_uri
    values MUST use the https scheme." -/
def httpsUrl (url : Text) : Bool :=
  match stripPrefix httpsScheme url with
  | some rest => !rest.isEmpty
  | none => false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
/-- §11.1.2: with `localhost_callback_allowed`, "the agent MAY use a
    loopback callback URL with the http scheme (http://localhost or
    http://127.0.0.1, any port)" in place of its `callback_endpoint`. The
    exception changes the scheme and host only. -/
def loopbackCallback (url : Text) : Bool :=
  match stripPrefix httpScheme url with
  | some rest =>
    let authority := rest.takeWhile (· != '/')
    let host := authority.takeWhile (· != ':')
    let port := (authority.dropWhile (· != ':')).drop 1
    (host == ['l', 'o', 'c', 'a', 'l', 'h', 'o', 's', 't'] ||
        host == ['1', '2', '7', '.', '0', '.', '0', '.', '1']) &&
      port.all digit && !rest.contains '?' && !rest.contains '#'
  | none => false

/- RFC text (verbatim):
draft-hardt-oauth-aauth-protocol-11 11.1.2:
  11.1.2.  Endpoint and Other URLs

     The auth_token_endpoint, person_token_endpoint,
     authorization_endpoint, mission_endpoint, and callback_endpoint
     values MUST use the https scheme and MUST NOT contain a query string
     or a fragment.  The jwks_uri, tos_uri, policy_uri, logo_uri, and
     logo_dark_uri values MUST use the https scheme.

     One exception: when localhost_callback_allowed is true in the agent's
     metadata, the agent MAY use a loopback callback URL with the http
     scheme (http://localhost or http://127.0.0.1, any port) as the
     callback parameter to the interaction endpoint, in place of its
     callback_endpoint.
-/
/-- The callback an agent may give the interaction endpoint (§11.1.2). -/
def callbackUrl (localhostCallbackAllowed : Bool) (url : Text) : Bool :=
  endpointUrl url || (localhostCallbackAllowed && loopbackCallback url)

theorem agentOfProvider_identifier {provider identifier : Text}
    (owned : agentOfProvider provider identifier = true) :
    serverIdentifier provider = true ∧ agentIdentifier identifier = true := by
  unfold agentOfProvider at owned
  unfold serverIdentifier agentIdentifier
  cases host : serverHost provider <;> cases parts : agentParts identifier <;>
    simp_all

theorem topLevelAgent_identifier {identifier : Text} (top : topLevelAgent identifier = true) :
    agentIdentifier identifier = true := by
  unfold topLevelAgent at top
  unfold agentIdentifier
  cases parts : agentParts identifier <;> simp_all

/-! The draft's own examples (§§5.2 and 11.1.1). -/

example : serverIdentifier "https://agent.example".toList = true := by decide
example : serverIdentifier "https://xn--nxasmq6b.example".toList = true := by decide
example : serverIdentifier "http://agent.example".toList = false := by decide
example : serverIdentifier "https://Agent.Example".toList = false := by decide
example : serverIdentifier "https://agent.example:8443".toList = false := by decide
example : serverIdentifier "https://agent.example/v1".toList = false := by decide
example : serverIdentifier "https://agent.example/".toList = false := by decide

example : agentIdentifier "aauth:assistant-v2@agent.example".toList = true := by decide
example : topLevelAgent "aauth:planner.7f3c@vendor.example".toList = true := by decide
example : topLevelAgent "aauth:planner.7f3c+search1@vendor.example".toList = false := by decide
example : namedUnder "aauth:planner.7f3c@vendor.example".toList
    "aauth:planner.7f3c+search1@vendor.example".toList = true := by decide
example : agentIdentifier "aauth:My Agent@agent.example".toList = false := by decide
example : agentIdentifier "aauth:@agent.example".toList = false := by decide
example : agentIdentifier "aauth:agent@http://agent.example".toList = false := by decide
example : "aauth:Agent@agent.example".toList ≠ "aauth:agent@agent.example".toList := by decide
example : agentOfProvider "https://agent.example".toList
    "aauth:assistant-v2@agent.example".toList = true := by decide
example : agentOfProvider "https://agent.example".toList
    "aauth:assistant-v2@vendor.example".toList = false := by decide

example : endpointUrl "https://ps.example/token".toList = true := by decide
example : endpointUrl "https://ps.example/token?x=1".toList = false := by decide
example : endpointUrl "http://ps.example/token".toList = false := by decide
example : callbackUrl true "http://localhost:8123/callback".toList = true := by decide
example : callbackUrl true "http://127.0.0.1/callback".toList = true := by decide
example : callbackUrl false "http://localhost:8123/callback".toList = false := by decide
example : callbackUrl true "http://example.com/callback".toList = false := by decide

end AAuth.Identifiers
