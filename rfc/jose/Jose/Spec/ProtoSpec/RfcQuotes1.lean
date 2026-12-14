module

/-! Verbatim RFC quotes for `Jose.Spec.ProtoSpec` (part 1). -/

/- RFC text (verbatim):
RFC 7515 5.2:
     1.  Parse the JWS representation to extract the serialized values for
         the components of the JWS.  When using the JWS Compact
         Serialization, these components are the base64url-encoded
         representations of the JWS Protected Header, the JWS Payload, and
         the JWS Signature, and when using the JWS JSON Serialization,
         these components also include the unencoded JWS Unprotected
         Header value.  When using the JWS Compact Serialization, the JWS
         Protected Header, the JWS Payload, and the JWS Signature are
         represented as base64url-encoded values in that order, with each
         value being separated from the next by a single period ('.')
         character, resulting in exactly two delimiting period characters
         being used.  The JWS JSON Serialization is described in
         Section 7.2.
-/

/- RFC text (verbatim):
RFC 7515 4:
     For a JWS, the members of the JSON object(s) representing the JOSE
     Header describe the digital signature or MAC applied to the JWS
     Protected Header and the JWS Payload and optionally additional
     properties of the JWS.  The Header Parameter names within the JOSE
     Header MUST be unique; JWS parsers MUST either reject JWSs with
     duplicate Header Parameter names or use a JSON parser that returns
     only the lexically last duplicate member name, as specified in
     Section 15.12 ("The JSON Object") of ECMAScript 5.1 [ECMAScript].

RFC 7519 4:
     The JWT Claims Set represents a JSON object whose members are the
     claims conveyed by the JWT.  The Claim Names within a JWT Claims Set
     MUST be unique; JWT parsers MUST either reject JWTs with duplicate
     Claim Names or use a JSON parser that returns only the lexically last
     duplicate member name, as specified in Section 15.12 ("The JSON
     Object") of ECMAScript 5.1 [ECMAScript].

RFC 7517 4:
     The member names within a JWK MUST be unique; JWK parsers MUST either
     reject JWKs with duplicate member names or use a JSON parser that
     returns only the lexically last duplicate member name, as specified
     in Section 15.12 (The JSON Object) of ECMAScript 5.1 [ECMAScript].
-/

/- RFC text (verbatim):
RFC 7515 4:
     For a JWS, the members of the JSON object(s) representing the JOSE
     Header describe the digital signature or MAC applied to the JWS
     Protected Header and the JWS Payload and optionally additional
     properties of the JWS.  The Header Parameter names within the JOSE
     Header MUST be unique; JWS parsers MUST either reject JWSs with
     duplicate Header Parameter names or use a JSON parser that returns
     only the lexically last duplicate member name, as specified in
     Section 15.12 ("The JSON Object") of ECMAScript 5.1 [ECMAScript].

RFC 7519 4:
     The JWT Claims Set represents a JSON object whose members are the
     claims conveyed by the JWT.  The Claim Names within a JWT Claims Set
     MUST be unique; JWT parsers MUST either reject JWTs with duplicate
     Claim Names or use a JSON parser that returns only the lexically last
     duplicate member name, as specified in Section 15.12 ("The JSON
     Object") of ECMAScript 5.1 [ECMAScript].

RFC 7517 4:
     The member names within a JWK MUST be unique; JWK parsers MUST either
     reject JWKs with duplicate member names or use a JSON parser that
     returns only the lexically last duplicate member name, as specified
     in Section 15.12 (The JSON Object) of ECMAScript 5.1 [ECMAScript].

RFC 7517 5:
     The member names within a JWK Set MUST be unique; JWK Set parsers
     MUST either reject JWK Sets with duplicate member names or use a JSON
     parser that returns only the lexically last duplicate member name, as
     specified in Section 15.12 ("The JSON Object") of ECMAScript 5.1
     [ECMAScript].
-/

/- RFC text (verbatim):
RFC 7515 4:
     properties of the JWS.  The Header Parameter names within the JOSE
     Header MUST be unique; JWS parsers MUST either reject JWSs with
     duplicate Header Parameter names or use a JSON parser that returns
     only the lexically last duplicate member name, as specified in
     Section 15.12 ("The JSON Object") of ECMAScript 5.1 [ECMAScript].
-/

/- RFC text (verbatim):
RFC 7515 4:
     For a JWS, the members of the JSON object(s) representing the JOSE
     Header describe the digital signature or MAC applied to the JWS
     Protected Header and the JWS Payload and optionally additional
     properties of the JWS.  The Header Parameter names within the JOSE
     Header MUST be unique; JWS parsers MUST either reject JWSs with
     duplicate Header Parameter names or use a JSON parser that returns
     only the lexically last duplicate member name, as specified in
     Section 15.12 ("The JSON Object") of ECMAScript 5.1 [ECMAScript].

RFC 7515 5.2:
     4.  If using the JWS Compact Serialization, let the JOSE Header be
         the JWS Protected Header.  Otherwise, when using the JWS JSON
         Serialization, let the JOSE Header be the union of the members of
         the corresponding JWS Protected Header and JWS Unprotected
         Header, all of which must be completely valid JSON objects.
         During this step, verify that the resulting JOSE Header does not
         contain duplicate Header Parameter names.  When using the JWS

         JSON Serialization, this restriction includes that the same
         Header Parameter name also MUST NOT occur in distinct JSON object
         values that together comprise the JOSE Header.
-/

/- RFC text (verbatim):
RFC 7515 4.1.9:
     Per RFC 2045 [RFC2045], all media type values, subtype values, and
     parameter names are case insensitive.  However, parameter values are
     case sensitive unless otherwise specified for the specific parameter.

     To keep messages compact in common situations, it is RECOMMENDED that
     producers omit an "application/" prefix of a media type value in a
     "typ" Header Parameter when no other '/' appears in the media type
     value.  A recipient using the media type value MUST treat it as if
     "application/" were prepended to any "typ" value not containing a
     '/'.  For instance, a "typ" value of "example" SHOULD be used to
     represent the "application/example" media type, whereas the media
     type "application/example;part="1/2"" cannot be shortened to
     "example;part="1/2"".

RFC 7515 4.1.10:
     Per RFC 2045 [RFC2045], all media type values, subtype values, and
     parameter names are case insensitive.  However, parameter values are
     case sensitive unless otherwise specified for the specific parameter.

     To keep messages compact in common situations, it is RECOMMENDED that
     producers omit an "application/" prefix of a media type value in a
     "cty" Header Parameter when no other '/' appears in the media type
     value.  A recipient using the media type value MUST treat it as if
     "application/" were prepended to any "cty" value not containing a
     '/'.  For instance, a "cty" value of "example" SHOULD be used to
     represent the "application/example" media type, whereas the media
     type "application/example;part="1/2"" cannot be shortened to
     "example;part="1/2"".
-/

/- RFC text (verbatim):
RFC 7515 4.1.11:
     The "crit" (critical) Header Parameter indicates that extensions to
     this specification and/or [JWA] are being used that MUST be
     understood and processed.  Its value is an array listing the Header
     Parameter names present in the JOSE Header that use those extensions.
     If any of the listed extension Header Parameters are not understood
     and supported by the recipient, then the JWS is invalid.  Producers
     MUST NOT include Header Parameter names defined by this specification
     or [JWA] for use with JWS, duplicate names, or names that do not
     occur as Header Parameter names within the JOSE Header in the "crit"
     list.  Producers MUST NOT use the empty list "[]" as the "crit"
     value.  Recipients MAY consider the JWS to be invalid if the critical
     list contains any Header Parameter names defined by this
     specification or [JWA] for use with JWS or if any other constraints
     on its use are violated.  When used, this Header Parameter MUST be
     integrity protected; therefore, it MUST occur only within the JWS
     Protected Header.  Use of this Header Parameter is OPTIONAL.  This
     Header Parameter MUST be understood and processed by implementations.
-/

/- RFC text (verbatim):
RFC 7515 4.1.11:
     The "crit" (critical) Header Parameter indicates that extensions to
     this specification and/or [JWA] are being used that MUST be
     understood and processed.  Its value is an array listing the Header
     Parameter names present in the JOSE Header that use those extensions.
     If any of the listed extension Header Parameters are not understood
     and supported by the recipient, then the JWS is invalid.  Producers
     MUST NOT include Header Parameter names defined by this specification
     or [JWA] for use with JWS, duplicate names, or names that do not
     occur as Header Parameter names within the JOSE Header in the "crit"
     list.  Producers MUST NOT use the empty list "[]" as the "crit"
     value.  Recipients MAY consider the JWS to be invalid if the critical
     list contains any Header Parameter names defined by this
     specification or [JWA] for use with JWS or if any other constraints
     on its use are violated.  When used, this Header Parameter MUST be
     integrity protected; therefore, it MUST occur only within the JWS
     Protected Header.  Use of this Header Parameter is OPTIONAL.  This
     Header Parameter MUST be understood and processed by implementations.
-/

/- RFC text (verbatim):
RFC 7515 4.1.11:
     Producers MUST NOT use the empty list "[]" as the "crit"
     value.  Recipients MAY consider the JWS to be invalid if the critical
     list contains any Header Parameter names defined by this
     specification or [JWA] for use with JWS or if any other constraints
     on its use are violated.
-/

/- RFC text (verbatim):
RFC 7515 4:
     Implementations are required to understand the specific Header
     Parameters defined by this specification that are designated as "MUST
     be understood" and process them in the manner defined in this
     specification.  All other Header Parameters defined by this

     specification that are not so designated MUST be ignored when not
     understood.  Unless listed as a critical Header Parameter, per
     Section 4.1.11, all Header Parameters not defined by this
     specification MUST be ignored when not understood.

RFC 7515 4.1.1:
     The "alg" (algorithm) Header Parameter identifies the cryptographic
     algorithm used to secure the JWS.  The JWS Signature value is not
     valid if the "alg" value does not represent a supported algorithm or
     if there is not a key for use with that algorithm associated with the
     party that digitally signed or MACed the content.  "alg" values
     should either be registered in the IANA "JSON Web Signature and
     Encryption Algorithms" registry established by [JWA] or be a value
     that contains a Collision-Resistant Name.  The "alg" value is a case-
     sensitive ASCII string containing a StringOrURI value.  This Header
     Parameter MUST be present and MUST be understood and processed by
     implementations.

RFC 7515 5.2:
     4.  If using the JWS Compact Serialization, let the JOSE Header be
         the JWS Protected Header.  Otherwise, when using the JWS JSON
         Serialization, let the JOSE Header be the union of the members of
         the corresponding JWS Protected Header and JWS Unprotected
         Header, all of which must be completely valid JSON objects.
         During this step, verify that the resulting JOSE Header does not
         contain duplicate Header Parameter names.  When using the JWS

         JSON Serialization, this restriction includes that the same
         Header Parameter name also MUST NOT occur in distinct JSON object
         values that together comprise the JOSE Header.

     5.  Verify that the implementation understands and can process all
         fields that it is required to support, whether required by this
         specification, by the algorithm being used, or by the "crit"
         Header Parameter value, and that the values of those parameters
         are also understood and supported.
-/

/- RFC text (verbatim):
RFC 7519 5.1:
     The "typ" (type) Header Parameter defined by [JWS] and [JWE] is used
     by JWT applications to declare the media type [IANA.MediaTypes] of
     this complete JWT.  This is intended for use by the JWT application
     when values that are not JWTs could also be present in an application
     data structure that can contain a JWT object; the application can use
     this value to disambiguate among the different kinds of objects that
     might be present.  It will typically not be used by applications when
     it is already known that the object is a JWT.  This parameter is
     ignored by JWT implementations; any processing of this parameter is
     performed by the JWT application.  If present, it is RECOMMENDED that
     its value be "JWT" to indicate that this object is a JWT.  While
     media type names are not case sensitive, it is RECOMMENDED that "JWT"
     always be spelled using uppercase characters for compatibility with
     legacy implementations.  Use of this Header Parameter is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 7519 4.1:
     The following Claim Names are registered in the IANA "JSON Web Token
     Claims" registry established by Section 10.1.  None of the claims
     defined below are intended to be mandatory to use or implement in all
     cases, but rather they provide a starting point for a set of useful,
     interoperable claims.  Applications using JWTs should define which
     specific claims they use and when they are required or optional.  All
     the names are short because a core goal of JWTs is for the
     representation to be compact.
-/

/- RFC text (verbatim):
RFC 7519 4.1.1:
     The "iss" (issuer) claim identifies the principal that issued the
     JWT.  The processing of this claim is generally application specific.
     The "iss" value is a case-sensitive string containing a StringOrURI
     value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.7:
     The "jti" (JWT ID) claim provides a unique identifier for the JWT.
     The identifier value MUST be assigned in a manner that ensures that
     there is a negligible probability that the same value will be
     accidentally assigned to a different data object; if the application
     uses multiple issuers, collisions MUST be prevented among values
     produced by different issuers as well.  The "jti" claim can be used
     to prevent the JWT from being replayed.  The "jti" value is a case-
     sensitive string.  Use of this claim is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 7519 2:
     NumericDate
        A JSON numeric value representing the number of seconds from
        1970-01-01T00:00:00Z UTC until the specified UTC date/time,
        ignoring leap seconds.  This is equivalent to the IEEE Std 1003.1,
        2013 Edition [POSIX.1] definition "Seconds Since the Epoch", in
        which each day is accounted for by exactly 86400 seconds, other
        than that non-integer values can be represented.  See RFC 3339
        [RFC3339] for details regarding date/times in general and UTC in
        particular.

RFC 7519 4.1.6:
     The "iat" (issued at) claim identifies the time at which the JWT was
     issued.  This claim can be used to determine the age of the JWT.  Its
     value MUST be a number containing a NumericDate value.  Use of this
     claim is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 7519 4.1.3:
     The "aud" (audience) claim identifies the recipients that the JWT is
     intended for.  Each principal intended to process the JWT MUST
     identify itself with a value in the audience claim.  If the principal
     processing the claim does not identify itself with a value in the
     "aud" claim when this claim is present, then the JWT MUST be
     rejected.  In the general case, the "aud" value is an array of case-
     sensitive strings, each containing a StringOrURI value.  In the
     special case when the JWT has one audience, the "aud" value MAY be a
     single case-sensitive string containing a StringOrURI value.  The
     interpretation of audience values is generally application specific.
     Use of this claim is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 7519 4.1:
     The following Claim Names are registered in the IANA "JSON Web Token
     Claims" registry established by Section 10.1.  None of the claims
     defined below are intended to be mandatory to use or implement in all
     cases, but rather they provide a starting point for a set of useful,
     interoperable claims.  Applications using JWTs should define which
     specific claims they use and when they are required or optional.  All
     the names are short because a core goal of JWTs is for the
     representation to be compact.
-/

/- RFC text (verbatim):
RFC 7519 4:
     The JWT Claims Set represents a JSON object whose members are the
     claims conveyed by the JWT.  The Claim Names within a JWT Claims Set
     MUST be unique; JWT parsers MUST either reject JWTs with duplicate
     Claim Names or use a JSON parser that returns only the lexically last
     duplicate member name, as specified in Section 15.12 ("The JSON
     Object") of ECMAScript 5.1 [ECMAScript].

     The set of claims that a JWT must contain to be considered valid is
     context dependent and is outside the scope of this specification.
     Specific applications of JWTs will require implementations to
     understand and process some claims in particular ways.  However, in
     the absence of such requirements, all claims that are not understood
     by implementations MUST be ignored.

RFC 7519 4.1.1:
     The "iss" (issuer) claim identifies the principal that issued the
     JWT.  The processing of this claim is generally application specific.
     The "iss" value is a case-sensitive string containing a StringOrURI
     value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.2:
     The "sub" (subject) claim identifies the principal that is the
     subject of the JWT.  The claims in a JWT are normally statements
     about the subject.  The subject value MUST either be scoped to be
     locally unique in the context of the issuer or be globally unique.
     The processing of this claim is generally application specific.  The
     "sub" value is a case-sensitive string containing a StringOrURI
     value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.3:
     The "aud" (audience) claim identifies the recipients that the JWT is
     intended for.  Each principal intended to process the JWT MUST
     identify itself with a value in the audience claim.  If the principal
     processing the claim does not identify itself with a value in the
     "aud" claim when this claim is present, then the JWT MUST be
     rejected.  In the general case, the "aud" value is an array of case-
     sensitive strings, each containing a StringOrURI value.  In the
     special case when the JWT has one audience, the "aud" value MAY be a
     single case-sensitive string containing a StringOrURI value.  The
     interpretation of audience values is generally application specific.
     Use of this claim is OPTIONAL.

RFC 7519 4.1.4:
  4.1.4.  "exp" (Expiration Time) Claim

     The "exp" (expiration time) claim identifies the expiration time on
     or after which the JWT MUST NOT be accepted for processing.  The
     processing of the "exp" claim requires that the current date/time
     MUST be before the expiration date/time listed in the "exp" claim.

     Implementers MAY provide for some small leeway, usually no more than
     a few minutes, to account for clock skew.  Its value MUST be a number
     containing a NumericDate value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.5:
     The "nbf" (not before) claim identifies the time before which the JWT
     MUST NOT be accepted for processing.  The processing of the "nbf"
     claim requires that the current date/time MUST be after or equal to
     the not-before date/time listed in the "nbf" claim.  Implementers MAY
     provide for some small leeway, usually no more than a few minutes, to
     account for clock skew.  Its value MUST be a number containing a
     NumericDate value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.6:
     The "iat" (issued at) claim identifies the time at which the JWT was
     issued.  This claim can be used to determine the age of the JWT.  Its
     value MUST be a number containing a NumericDate value.  Use of this
     claim is OPTIONAL.

RFC 7519 4.1.7:
     The "jti" (JWT ID) claim provides a unique identifier for the JWT.
     The identifier value MUST be assigned in a manner that ensures that
     there is a negligible probability that the same value will be
     accidentally assigned to a different data object; if the application
     uses multiple issuers, collisions MUST be prevented among values
     produced by different issuers as well.  The "jti" claim can be used
     to prevent the JWT from being replayed.  The "jti" value is a case-
     sensitive string.  Use of this claim is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 5234 B.1:
           ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/

/- RFC text (verbatim):
RFC 5234 B.1:
           DIGIT          =  %x30-39
-/

/- RFC text (verbatim):
RFC 5234 B.1:
           HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"

RFC 5234 2.3:
        ABNF strings are case insensitive and the character set for these
        strings is US-ASCII.
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     unreserved    = ALPHA / DIGIT / "-" / "." / "_" / "~"
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     sub-delims    = "!" / "$" / "&" / "'" / "(" / ")"
                   / "*" / "+" / "," / ";" / "="
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     pct-encoded   = "%" HEXDIG HEXDIG
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     scheme        = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     userinfo      = *( unreserved / pct-encoded / sub-delims / ":" )
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     dec-octet     = DIGIT                 ; 0-9
                   / %x31-39 DIGIT         ; 10-99
                   / "1" 2DIGIT            ; 100-199
                   / "2" %x30-34 DIGIT     ; 200-249
                   / "25" %x30-35          ; 250-255
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPv4address   = dec-octet "." dec-octet "." dec-octet "." dec-octet
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     h16           = 1*4HEXDIG
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     ls32          = ( h16 ":" h16 ) / IPv4address
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPv6address   =                            6( h16 ":" ) ls32
                   /                       "::" 5( h16 ":" ) ls32
                   / [               h16 ] "::" 4( h16 ":" ) ls32
                   / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                   / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                   / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                   / [ *4( h16 ":" ) h16 ] "::"              ls32
                   / [ *5( h16 ":" ) h16 ] "::"              h16
                   / [ *6( h16 ":" ) h16 ] "::"
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPv6address   =                            6( h16 ":" ) ls32
                   /                       "::" 5( h16 ":" ) ls32
                   / [               h16 ] "::" 4( h16 ":" ) ls32
                   / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                   / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                   / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                   / [ *4( h16 ":" ) h16 ] "::"              ls32
                   / [ *5( h16 ":" ) h16 ] "::"              h16
                   / [ *6( h16 ":" ) h16 ] "::"
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPv6address   =                            6( h16 ":" ) ls32
                   /                       "::" 5( h16 ":" ) ls32
                   / [               h16 ] "::" 4( h16 ":" ) ls32
                   / [ *1( h16 ":" ) h16 ] "::" 3( h16 ":" ) ls32
                   / [ *2( h16 ":" ) h16 ] "::" 2( h16 ":" ) ls32
                   / [ *3( h16 ":" ) h16 ] "::"    h16 ":"   ls32
                   / [ *4( h16 ":" ) h16 ] "::"              ls32
                   / [ *5( h16 ":" ) h16 ] "::"              h16
                   / [ *6( h16 ":" ) h16 ] "::"
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPvFuture     = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )

RFC 5234 2.3:
        ABNF strings are case insensitive and the character set for these
        strings is US-ASCII.
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IP-literal    = "[" ( IPv6address / IPvFuture  ) "]"
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     reg-name      = *( unreserved / pct-encoded / sub-delims )
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     host          = IP-literal / IPv4address / reg-name
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     authority     = [ userinfo "@" ] host [ ":" port ]
     userinfo      = *( unreserved / pct-encoded / sub-delims / ":" )
     host          = IP-literal / IPv4address / reg-name
     port          = *DIGIT
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     segment       = *pchar
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     segment-nz    = 1*pchar
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     path-abempty  = *( "/" segment )
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     path-absolute = "/" [ segment-nz *( "/" segment ) ]
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     path-rootless = segment-nz *( "/" segment )
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     hier-part     = "//" authority path-abempty
                   / path-absolute
                   / path-rootless
                   / path-empty

RFC 3986 Appendix A:
     path-empty    = 0<pchar>
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     query         = *( pchar / "/" / "?" )

     fragment      = *( pchar / "/" / "?" )
-/

/- RFC text (verbatim):
RFC 3986 Appendix A:
     URI           = scheme ":" hier-part [ "?" query ] [ "#" fragment ]

RFC 3986 3:
     The scheme and path components are required, though the path may be
     empty (no characters).  When authority is present, the path must
     either be empty or begin with a slash ("/") character.  When
     authority is not present, the path cannot begin with two slash
     characters ("//").  These restrictions result in five different ABNF
     rules for a path (Section 3.3), only one of which will match any
     given URI reference.
-/

/- RFC text (verbatim):
RFC 7519 2:
     StringOrURI
        A JSON string value, with the additional requirement that while
        arbitrary string values MAY be used, any value containing a ":"
        character MUST be a URI [RFC3986].  StringOrURI values are
        compared as case-sensitive strings with no transformations or
        canonicalizations applied.

RFC 3986 3:
        URI         = scheme ":" hier-part [ "?" query ] [ "#" fragment ]
-/

/- RFC text (verbatim):
RFC 7519 2:
     StringOrURI
        A JSON string value, with the additional requirement that while
        arbitrary string values MAY be used, any value containing a ":"
        character MUST be a URI [RFC3986].  StringOrURI values are
        compared as case-sensitive strings with no transformations or
        canonicalizations applied.
-/

/- RFC text (verbatim):
RFC 7519 4.1.1:
     The "iss" (issuer) claim identifies the principal that issued the
     JWT.  The processing of this claim is generally application specific.
     The "iss" value is a case-sensitive string containing a StringOrURI
     value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.2:
     The "sub" (subject) claim identifies the principal that is the
     subject of the JWT.  The claims in a JWT are normally statements
     about the subject.  The subject value MUST either be scoped to be
     locally unique in the context of the issuer or be globally unique.
     The processing of this claim is generally application specific.  The
     "sub" value is a case-sensitive string containing a StringOrURI
     value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.3:
     The "aud" (audience) claim identifies the recipients that the JWT is
     intended for.  Each principal intended to process the JWT MUST
     identify itself with a value in the audience claim.  If the principal
     processing the claim does not identify itself with a value in the
     "aud" claim when this claim is present, then the JWT MUST be
     rejected.  In the general case, the "aud" value is an array of case-
     sensitive strings, each containing a StringOrURI value.  In the
     special case when the JWT has one audience, the "aud" value MAY be a
     single case-sensitive string containing a StringOrURI value.  The
     interpretation of audience values is generally application specific.
     Use of this claim is OPTIONAL.

RFC 7519 4.1.4:
  4.1.4.  "exp" (Expiration Time) Claim

     The "exp" (expiration time) claim identifies the expiration time on
     or after which the JWT MUST NOT be accepted for processing.  The
     processing of the "exp" claim requires that the current date/time
     MUST be before the expiration date/time listed in the "exp" claim.

     Implementers MAY provide for some small leeway, usually no more than
     a few minutes, to account for clock skew.  Its value MUST be a number
     containing a NumericDate value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.5:
     The "nbf" (not before) claim identifies the time before which the JWT
     MUST NOT be accepted for processing.  The processing of the "nbf"
     claim requires that the current date/time MUST be after or equal to
     the not-before date/time listed in the "nbf" claim.  Implementers MAY
     provide for some small leeway, usually no more than a few minutes, to
     account for clock skew.  Its value MUST be a number containing a
     NumericDate value.  Use of this claim is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 7519 4.1.4:
  4.1.4.  "exp" (Expiration Time) Claim

     The "exp" (expiration time) claim identifies the expiration time on
     or after which the JWT MUST NOT be accepted for processing.  The
     processing of the "exp" claim requires that the current date/time
     MUST be before the expiration date/time listed in the "exp" claim.

     Implementers MAY provide for some small leeway, usually no more than
     a few minutes, to account for clock skew.  Its value MUST be a number
     containing a NumericDate value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.5:
     The "nbf" (not before) claim identifies the time before which the JWT
     MUST NOT be accepted for processing.  The processing of the "nbf"
     claim requires that the current date/time MUST be after or equal to
     the not-before date/time listed in the "nbf" claim.  Implementers MAY
     provide for some small leeway, usually no more than a few minutes, to
     account for clock skew.  Its value MUST be a number containing a
     NumericDate value.  Use of this claim is OPTIONAL.
-/

/- RFC text (verbatim):
RFC 7519 4.1.3:
     The "aud" (audience) claim identifies the recipients that the JWT is
     intended for.  Each principal intended to process the JWT MUST
     identify itself with a value in the audience claim.  If the principal
     processing the claim does not identify itself with a value in the
     "aud" claim when this claim is present, then the JWT MUST be
     rejected.  In the general case, the "aud" value is an array of case-
     sensitive strings, each containing a StringOrURI value.  In the
     special case when the JWT has one audience, the "aud" value MAY be a
     single case-sensitive string containing a StringOrURI value.  The
     interpretation of audience values is generally application specific.
     Use of this claim is OPTIONAL.

RFC 7519 4.1.4:
  4.1.4.  "exp" (Expiration Time) Claim

     The "exp" (expiration time) claim identifies the expiration time on
     or after which the JWT MUST NOT be accepted for processing.  The
     processing of the "exp" claim requires that the current date/time
     MUST be before the expiration date/time listed in the "exp" claim.

     Implementers MAY provide for some small leeway, usually no more than
     a few minutes, to account for clock skew.  Its value MUST be a number
     containing a NumericDate value.  Use of this claim is OPTIONAL.

RFC 7519 4.1.5:
     The "nbf" (not before) claim identifies the time before which the JWT
     MUST NOT be accepted for processing.  The processing of the "nbf"
     claim requires that the current date/time MUST be after or equal to
     the not-before date/time listed in the "nbf" claim.  Implementers MAY
     provide for some small leeway, usually no more than a few minutes, to
     account for clock skew.  Its value MUST be a number containing a
     NumericDate value.  Use of this claim is OPTIONAL.
-/
