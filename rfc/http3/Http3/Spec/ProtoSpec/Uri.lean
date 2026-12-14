import Http3.Spec.ProtoSpec.Fields

section

namespace Http3Spec

/-! URI components (RFC 3986), for the values of :scheme, :authority and :path. -/

/- RFC 3986 §2.3, verbatim:

   Characters that are allowed in a URI but do not have a reserved
   purpose are called unreserved.  These include uppercase and lowercase
   letters, decimal digits, hyphen, period, underscore, and tilde.

      unreserved  = ALPHA / DIGIT / "-" / "." / "_" / "~"

   URIs that differ in the replacement of an unreserved character with
   its corresponding percent-encoded US-ASCII octet are equivalent: they
   identify the same resource.  However, URI comparison implementations
   do not always perform normalization prior to comparison (see Section
   6).  For consistency, percent-encoded octets in the ranges of ALPHA
   (%41-%5A and %61-%7A), DIGIT (%30-%39), hyphen (%2D), period (%2E),
   underscore (%5F), or tilde (%7E) should not be created by URI
   producers and, when found in a URI, should be decoded to their
   corresponding unreserved characters by URI normalizers.
-/

/-- unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" (RFC 3986 §2.3). -/
def isUnreserved (b : UInt8) : Bool :=
  HttpSemantics.unreserved (semanticsByte b)

/- RFC 3986 §2.2, verbatim:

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

   The purpose of reserved characters is to provide a set of delimiting
   characters that are distinguishable from other data within a URI.
   URIs that differ in the replacement of a reserved character with its
   corresponding percent-encoded octet are not equivalent.  Percent-
   encoding a reserved character, or decoding a percent-encoded octet
   that corresponds to a reserved character, will change how the URI is
   interpreted by most applications.  Thus, characters in the reserved
   set are protected from normalization and are therefore safe to be
   used by scheme-specific and producer-specific algorithms for
   delimiting data subcomponents within a URI.

   A subset of the reserved characters (gen-delims) is used as
   delimiters of the generic URI components described in Section 3.  A
   component's ABNF syntax rule will not use the reserved or gen-delims
   rule names directly; instead, each syntax rule lists the characters
   allowed within that component (i.e., not delimiting it), and any of
   those characters that are also in the reserved set are "reserved" for
   use as subcomponent delimiters within the component.  Only the most
   common subcomponents are defined by this specification; other
   subcomponents may be defined by a URI scheme's specification, or by
   the implementation-specific syntax of a URI's dereferencing
   algorithm, provided that such subcomponents are delimited by
   characters in the reserved set allowed within that component.

   URI producing applications should percent-encode data octets that
   correspond to characters in the reserved set unless these characters
   are specifically allowed by the URI scheme to represent data in that
   component.  If a reserved character is found in a URI component and
   no delimiting role is known for that character, then it must be
   interpreted as representing the data octet corresponding to that
   character's encoding in US-ASCII.
-/

/-- sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="
(RFC 3986 §2.2). -/
def isSubDelim (b : UInt8) : Bool := HttpSemantics.subdelim (semanticsByte b)

/-- pchar = unreserved / pct-encoded / sub-delims / ":" / "@" (RFC 3986 §3.3), without
pct-encoded, which `pctOk` handles. -/
def isPchar (b : UInt8) : Bool := HttpSemantics.pchar (semanticsByte b)

/- RFC 3986 §2.1, verbatim:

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

/-- A string of `allowed` characters and pct-encoded octets, pct-encoded = "%" HEXDIG
HEXDIG (RFC 3986 §2.1). -/
def pctOk (allowed : UInt8 → Bool) (bs : Bytes) : Bool :=
  HttpSemantics.uriChars (fun b => allowed (protocolByte b)) (semanticsBytes bs)

/- RFC 3986 §3.2, verbatim:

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
-/

/- RFC 9110 §8.6, verbatim:

   A user agent SHOULD send Content-Length in a request when the method
   defines a meaning for enclosed content and it is not sending
   Transfer-Encoding.  For example, a user agent normally sends Content-
   Length in a POST request even when the value is 0 (indicating empty
   content).  A user agent SHOULD NOT send a Content-Length header field
   when the request message does not contain content and the method
   semantics do not anticipate such data.

   A server MAY send a Content-Length header field in a response to a
   HEAD request (Section 9.3.2); a server MUST NOT send Content-Length
   in such a response unless its field value equals the decimal number
   of octets that would have been sent in the content of a response if
   the same request had used the GET method.

   A server MAY send a Content-Length header field in a 304 (Not
   Modified) response to a conditional GET request (Section 15.4.5); a
   server MUST NOT send Content-Length in such a response unless its
   field value equals the decimal number of octets that would have been
   sent in the content of a 200 (OK) response to the same request.

   A server MUST NOT send a Content-Length header field in any response
   with a status code of 1xx (Informational) or 204 (No Content).  A
   server MUST NOT send a Content-Length header field in any 2xx
   (Successful) response to a CONNECT request (Section 9.3.6).

   Aside from the cases defined above, in the absence of Transfer-
   Encoding, an origin server SHOULD send a Content-Length header field
   when the content size is known prior to sending the complete header
   section.  This will allow downstream recipients to measure transfer
   progress, know when a received message is complete, and potentially
   reuse the connection for additional requests.

   Any Content-Length field value greater than or equal to zero is
   valid.  Since there is no predefined limit to the length of content,
   a recipient MUST anticipate potentially large decimal numerals and
   prevent parsing errors due to integer conversion overflows or
   precision loss due to integer conversion (Section 17.5).

   As a result, a sender MUST NOT forward a message with a Content-
   Length header field value that is known to be incorrect.

   Likewise, a sender MUST NOT forward a message with a Content-Length
   header field value that does not match the ABNF above, with one
   exception: a recipient of a Content-Length header field value
   consisting of the same decimal value repeated as a comma-separated
   list (e.g, "Content-Length: 42, 42") MAY either reject the message as
   invalid or replace that invalid field value with a single instance of
   the decimal value, since this likely indicates that a duplicate was
   generated or combined by an upstream message processor.
-/

/-- Split URI and field components at `sep` ("" gives [""])
(RFC 3986 §3.2 to §3.4; RFC 9110 §8.6). -/
def splitOnByte (sep : UInt8) (bs : Bytes) : List Bytes :=
  ((semanticsBytes bs).splitOn (semanticsByte sep)).map protocolBytes

/- RFC 3986 §3.2, verbatim:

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
-/

/-- Split a URI component at its first delimiter (RFC 3986 §3.2 to §3.4). -/
def splitFirst (sep : UInt8) (bs : Bytes) : Bytes × Option Bytes :=
  let p := HttpSemantics.splitFirst (semanticsByte sep) (semanticsBytes bs)
  (protocolBytes p.1, p.2.map protocolBytes)

/- RFC 3986 §3.1, verbatim:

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

   Individual schemes are not specified by this document.  The process
   for registration of new URI schemes is defined separately by [BCP35].
   The scheme registry maintains the mapping between scheme names and
   their specifications.  Advice for designers of new URI schemes can be
   found in [RFC2718].  URI scheme specifications must define their own
   syntax so that all strings matching their scheme-specific syntax will
   also match the <absolute-URI> grammar, as described in Section 4.3.

   When presented with a URI that violates one or more scheme-specific
   restrictions, the scheme-specific resolution process should flag the
   reference as an error rather than ignore the unused parts; doing so
   reduces the number of equivalent URIs and helps detect abuses of the
   generic syntax, which might indicate that the URI has been
   constructed to mislead the user (Section 7.6).
-/

/-- scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) (RFC 3986 §3.1). -/
def isScheme (s : Bytes) : Bool :=
  HttpSemantics.scheme (semanticsBytes s)

/-- dec-octet: 0 to 255 in decimal without leading zeros (RFC 3986 §3.2.2). -/
def isDecOctet (g : Bytes) : Bool :=
  HttpSemantics.decOctet (semanticsBytes g)

/-- IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet (RFC 3986 §3.2.2). -/
def isIPv4 (bs : Bytes) : Bool :=
  HttpSemantics.ipv4 (semanticsBytes bs)

/-- h16 = 1*4HEXDIG (RFC 3986 §3.2.2). -/
def isH16 (g : Bytes) : Bool := HttpSemantics.h16 (semanticsBytes g)

/-- The number of 16-bit pieces in one side of an IPv6 address (the part before or after
"::", or the whole address), each an h16 separated by ":", where the last piece of
the address may be an IPv4address standing for two pieces (ls32, RFC 3986 §3.2.2).
`none` if the side is not of that form. -/
def ipv6Pieces (side : Bytes) (endsAddress : Bool) : Option Nat :=
  HttpSemantics.ipv6Pieces (semanticsBytes side) endsAddress

/-- The bytes before and after the first "::", if any (RFC 3986 §3.2.2). -/
def splitDoubleColon (bs : Bytes) : Option (Bytes × Bytes) :=
  (HttpSemantics.doubleColon (semanticsBytes bs)).map
    (fun p => (protocolBytes p.1, protocolBytes p.2))

/-- IPv6address (RFC 3986 §3.2.2): eight pieces, or at most seven around a single "::"
that stands for one or more zero pieces; the nine ABNF alternatives are exactly these
cases. -/
def isIPv6 (bs : Bytes) : Bool :=
  HttpSemantics.ipv6 (semanticsBytes bs)

/-- IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" ) (RFC 3986 §3.2.2). -/
def isIPvFuture (bs : Bytes) : Bool :=
  HttpSemantics.ipvFuture (semanticsBytes bs)

/-- host = IP-literal / IPv4address / reg-name, IP-literal = "[" ( IPv6address /
IPvFuture ) "]", reg-name = *( unreserved / pct-encoded / sub-delims ) (RFC 3986
§3.2.2). Every IPv4address is also a reg-name. -/
def isHost (h : Bytes) : Bool :=
  HttpSemantics.host (semanticsBytes h)

/- RFC 3986 §3.2, verbatim:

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
-/

/-- Splitting host [ ":" port ]: an IP-literal ends at "]"; a reg-name or IPv4address
cannot contain ":", so the first ":" starts the port. `none` if an IP-literal is not
closed or is followed by something other than ":" (RFC 3986 §3.2). -/
def parseHostPort (hp : Bytes) : Option (Bytes × Option Bytes) :=
  (HttpSemantics.hostPort (semanticsBytes hp)).map
    (fun p => (protocolBytes p.1, p.2.map protocolBytes))

/- RFC 3986 §3.2.3, verbatim:

   The port subcomponent of authority is designated by an optional port
   number in decimal following the host and delimited from it by a
   single colon (":") character.

      port        = *DIGIT

   A scheme may define a default port.  For example, the "http" scheme
   defines a default port of "80", corresponding to its reserved TCP
   port number.  The type of port designated by the port number (e.g.,
   TCP, UDP, SCTP) is defined by the URI scheme.  URI producers and
   normalizers should omit the port component and its ":" delimiter if
   port is empty or if its value would be the same as that of the
   scheme's default.
-/

/-- port = *DIGIT (RFC 3986 §3.2.3). -/
def isPort (p : Bytes) : Bool := p.all isDigit

/- RFC 3986 §3.2, verbatim:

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
-/

/-- authority = [ userinfo "@" ] host [ ":" port ], userinfo = *( unreserved /
pct-encoded / sub-delims / ":" ) (RFC 3986 §3.2, §3.2.1). -/
def isAuthority (a : Bytes) : Bool :=
  HttpSemantics.authority (semanticsBytes a)

/- RFC 9110 §4.2.1, verbatim:

   The "http" URI scheme is hereby defined for minting identifiers
   within the hierarchical namespace governed by a potential HTTP origin
   server listening for TCP ([TCP]) connections on a given port.

     http-URI = "http" "://" authority path-abempty [ "?" query ]

   The origin server for an "http" URI is identified by the authority
   component, which includes a host identifier ([URI], Section 3.2.2)
   and optional port number ([URI], Section 3.2.3).  If the port
   subcomponent is empty or not given, TCP port 80 (the reserved port
   for WWW services) is the default.  The origin determines who has the
   right to respond authoritatively to requests that target the
   identified resource, as defined in Section 4.3.2.

   A sender MUST NOT generate an "http" URI with an empty host
   identifier.  A recipient that processes such a URI reference MUST
   reject it as invalid.

   The hierarchical path component and optional query component identify
   the target resource within that origin server's namespace.
-/

/- RFC 9114 §4.2.2, verbatim:

   An HTTP/3 implementation MAY impose a limit on the maximum size of
   the message header it will accept on an individual HTTP message.  A
   server that receives a larger header section than it is willing to
   handle can send an HTTP 431 (Request Header Fields Too Large) status
   code ([RFC6585]).  A client can discard responses that it cannot
   process.  The size of a field list is calculated based on the
   uncompressed size of fields, including the length of the name and
   value in bytes plus an overhead of 32 bytes for each field.

   If an implementation wishes to advise its peer of this limit, it can
   be conveyed as a number of bytes in the
   SETTINGS_MAX_FIELD_SECTION_SIZE parameter.  An implementation that
   has received this parameter SHOULD NOT send an HTTP message header
   that exceeds the indicated size, as the peer will likely refuse to
   process it.  However, an HTTP message can traverse one or more
   intermediaries before reaching the origin server; see Section 3.7 of
   [HTTP].  Because this limit is applied separately by each
   implementation that processes the message, messages below this limit
   are not guaranteed to be accepted.
-/

/-- The host of an authority with no userinfo is empty. RFC 9110 §4.2.1 and §4.2.2:
an "http" or "https" URI with an empty host identifier is invalid. -/
def emptyHost (a : Bytes) : Bool :=
  match parseHostPort a with
  | some (h, _) => h.isEmpty
  | none => true

/- RFC 9110 §9.3.6, verbatim:

   CONNECT uses a special form of request target, unique to this method,
   consisting of only the host and port number of the tunnel
   destination, separated by a colon.  There is no default port; a
   client MUST send the port number even if the CONNECT request is based
   on a URI reference that contains an authority component with an
   elided port (Section 4.1).  For example,
-/

/- RFC 9114 §4.4, verbatim:

   A CONNECT request MUST be constructed as follows:

   *  The :method pseudo-header field is set to "CONNECT"

   *  The :scheme and :path pseudo-header fields are omitted

   *  The :authority pseudo-header field contains the host and port to
      connect to (equivalent to the authority-form of the request-target
      of CONNECT requests; see Section 7.1 of [HTTP]).
-/

/-- The :authority of a CONNECT request: "the host and port to connect to (equivalent to
the authority-form of the request-target of CONNECT requests; see Section 7.1 of
[HTTP])" (§4.4). authority-form = uri-host ":" port (RFC 9110 §7.1), with no userinfo;
"There is no default port; a client MUST send the port number" (RFC 9110 §9.3.6), so
the port is not empty; and a host to connect to is not empty. The old digit-only
port check also admitted numbers outside the TCP port range. The shared CONNECT
rule checks the actual port domain (RFC 9110 section 9.3.6). -/
def isAuthorityForm (a : Bytes) : Bool :=
  HttpSemantics.connectAuthority (semanticsBytes a)

/-- path-absolute = "/" [ segment-nz *( "/" segment ) ], segment = *pchar, segment-nz =
1*pchar (RFC 3986 §3.3): a "/" not followed by a second "/", then pchars and "/". -/
def isPathAbsolute (p : Bytes) : Bool :=
  match p with
  | [] => false
  | c :: rest => c == 0x2f && rest.head? != some 0x2f && pctOk (fun b => isPchar b || b == 0x2f) rest

/- RFC 3986 §3.4, verbatim:

   The query component contains non-hierarchical data that, along with
   data in the path component (Section 3.3), serves to identify a
   resource within the scope of the URI's scheme and naming authority
   (if any).  The query component is indicated by the first question
   mark ("?") character and terminated by a number sign ("#") character
   or by the end of the URI.

      query       = *( pchar / "/" / "?" )

   The characters slash ("/") and question mark ("?") may represent data
   within the query component.  Beware that some older, erroneous
   implementations may not handle such data correctly when it is used as
   the base URI for relative references (Section 5.1), apparently
   because they fail to distinguish query data from path data when
   looking for hierarchical separators.  However, as query components
   are often used to carry identifying information in the form of
   "key=value" pairs and one frequently used value is a reference to
   another URI, it is sometimes better for usability to avoid percent-
   encoding those characters.
-/

/-- query = *( pchar / "/" / "?" ) (RFC 3986 §3.4). -/
def isQuery (q : Bytes) : Bool := pctOk (fun b => isPchar b || b == 0x2f || b == 0x3f) q


end Http3Spec

end
