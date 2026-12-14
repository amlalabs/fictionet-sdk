module

/-! Verbatim RFC quotes for `Jose.Spec.ProtoSpec` (part 2). -/

/- RFC text (verbatim):
RFC 7515 2:
     JWS Signing Input
        The input to the digital signature or MAC computation.  Its value
        is ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
        BASE64URL(JWS Payload)).

RFC 7515 5.1:
     5.  Compute the JWS Signature in the manner defined for the
         particular algorithm being used over the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)).  The "alg" (algorithm) Header Parameter
         MUST be present in the JOSE Header, with the algorithm value
         accurately representing the algorithm used to construct the JWS
         Signature.
-/

/- RFC text (verbatim):
RFC 7515 5.1:
     8.  Create the desired serialized output.  The JWS Compact
         Serialization of this result is BASE64URL(UTF8(JWS Protected
         Header)) || '.' || BASE64URL(JWS Payload) || '.' || BASE64URL(JWS
         Signature).  The JWS JSON Serialization is described in
         Section 7.2.

RFC 7515 7.1:
  7.1.  JWS Compact Serialization

     The JWS Compact Serialization represents digitally signed or MACed
     content as a compact, URL-safe string.  This string is:

        BASE64URL(UTF8(JWS Protected Header)) || '.' ||
        BASE64URL(JWS Payload) || '.' ||
        BASE64URL(JWS Signature)

     Only one signature/MAC is supported by the JWS Compact Serialization
     and it provides no syntax to represent a JWS Unprotected Header
     value.
-/

/- RFC text (verbatim):
RFC 7515 5.2:
  5.2.  Message Signature or MAC Validation

     When validating a JWS, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fails, then the signature or MAC cannot be
     validated.

     When there are multiple JWS Signature values, it is an application
     decision which of the JWS Signature values must successfully validate
     for the JWS to be accepted.  In some cases, all must successfully
     validate, or the JWS will be considered invalid.  In other cases,
     only a specific JWS Signature value needs to be successfully
     validated.  However, in all cases, at least one JWS Signature value
     MUST successfully validate, or the JWS MUST be considered invalid.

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

     2.  Base64url-decode the encoded representation of the JWS Protected
         Header, following the restriction that no line breaks,
         whitespace, or other additional characters have been used.

     3.  Verify that the resulting octet sequence is a UTF-8-encoded
         representation of a completely valid JSON object conforming to
         RFC 7159 [RFC7159]; let the JWS Protected Header be this JSON
         object.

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

     6.  Base64url-decode the encoded representation of the JWS Payload,
         following the restriction that no line breaks, whitespace, or
         other additional characters have been used.

     7.  Base64url-decode the encoded representation of the JWS Signature,
         following the restriction that no line breaks, whitespace, or
         other additional characters have been used.

     8.  Validate the JWS Signature against the JWS Signing Input
         ASCII(BASE64URL(UTF8(JWS Protected Header)) || '.' ||
         BASE64URL(JWS Payload)) in the manner defined for the algorithm
         being used, which MUST be accurately represented by the value of
         the "alg" (algorithm) Header Parameter, which MUST be present.
         See Section 10.6 for security considerations on algorithm
         validation.  Record whether the validation succeeded or not.

     9.  If the JWS JSON Serialization is being used, repeat this process
         (steps 4-8) for each digital signature or MAC value contained in
         the representation.

     10. If none of the validations in step 9 succeeded, then the JWS MUST
         be considered invalid.  Otherwise, in the JWS JSON Serialization
         case, return a result to the application indicating which of the
         validations succeeded and failed.  In the JWS Compact
         Serialization case, the result can simply indicate whether or not
         the JWS was successfully validated.

     Finally, note that it is an application decision which algorithms may
     be used in a given context.  Even if a JWS can be successfully
     validated, unless the algorithm(s) used in the JWS are acceptable to
     the application, it SHOULD consider the JWS to be invalid.

RFC 7515 2:
     Base64url Encoding
        Base64 encoding using the URL- and filename-safe character set
        defined in Section 5 of RFC 4648 [RFC4648], with all trailing '='
        characters omitted (as permitted by Section 3.2) and without the
        inclusion of any line breaks, whitespace, or other additional
        characters.  Note that the base64url encoding of the empty octet
        sequence is the empty string.  (See Appendix C for notes on
        implementing base64url encoding without padding.)
-/

/- RFC text (verbatim):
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

RFC 7519 5.2:
     The "cty" (content type) Header Parameter defined by [JWS] and [JWE]
     is used by this specification to convey structural information about
     the JWT.

     In the normal case in which nested signing or encryption operations
     are not employed, the use of this Header Parameter is NOT
     RECOMMENDED.  In the case that nested signing or encryption is
     employed, this Header Parameter MUST be present; in this case, the
     value MUST be "JWT", to indicate that a Nested JWT is carried in this
     JWT.  While media type names are not case sensitive, it is
     RECOMMENDED that "JWT" always be spelled using uppercase characters
     for compatibility with legacy implementations.  See Appendix A.2 for
     an example of a Nested JWT.
-/

/- RFC text (verbatim):
RFC 7519 5.2:
     The "cty" (content type) Header Parameter defined by [JWS] and [JWE]
     is used by this specification to convey structural information about
     the JWT.

     In the normal case in which nested signing or encryption operations
     are not employed, the use of this Header Parameter is NOT
     RECOMMENDED.  In the case that nested signing or encryption is
     employed, this Header Parameter MUST be present; in this case, the
     value MUST be "JWT", to indicate that a Nested JWT is carried in this
     JWT.  While media type names are not case sensitive, it is
     RECOMMENDED that "JWT" always be spelled using uppercase characters
     for compatibility with legacy implementations.  See Appendix A.2 for
     an example of a Nested JWT.

RFC 7519 7.2:
     8.   If the JOSE Header contains a "cty" (content type) value of
          "JWT", then the Message is a JWT that was the subject of nested
          signing or encryption operations.  In this case, return to Step
          1, using the Message as the JWT.
-/

/- RFC text (verbatim):
RFC 7797 7:
     While it is legal to use "b64" with a "true" value, it is RECOMMENDED
     that "b64" simply be omitted in this case, since it would be
     selecting the behavior already specified in [JWS].

     For interoperability reasons, JSON Web Tokens [JWT] MUST NOT use
     "b64" with a "false" value.

RFC 7797 3:
     This Header Parameter modifies the JWS Payload representation and the
     JWS Signing Input computation in the following way:

     b64
        The "b64" (base64url-encode payload) Header Parameter determines
        whether the payload is represented in the JWS and the JWS Signing
        Input as ASCII(BASE64URL(JWS Payload)) or as the JWS Payload value
        itself with no encoding performed.  When the "b64" value is
        "false", the payload is represented simply as the JWS Payload
        value; otherwise, it is represented as ASCII(BASE64URL(JWS
        Payload)).  The "b64" value is a JSON boolean, with a default
        value of "true".  When used, this Header Parameter MUST be
        integrity protected; therefore, it MUST occur only within the JWS
        Protected Header.  Use of this Header Parameter is OPTIONAL.  If
        the JWS has multiple signatures and/or MACs, the "b64" Header
        Parameter value MUST be the same for all of them.  Note that
        unless the payload is detached, many payload values would cause
        errors parsing the resulting JWSs, as described in Section 5.
-/

/- RFC text (verbatim):
RFC 7519 7.2:
  7.2.  Validating a JWT

     When validating a JWT, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fail, then the JWT MUST be rejected -- that is,
     treated by the application as an invalid input.

     1.   Verify that the JWT contains at least one period ('.')
          character.

     2.   Let the Encoded JOSE Header be the portion of the JWT before the
          first period ('.') character.

     3.   Base64url decode the Encoded JOSE Header following the
          restriction that no line breaks, whitespace, or other additional
          characters have been used.

     4.   Verify that the resulting octet sequence is a UTF-8-encoded
          representation of a completely valid JSON object conforming to
          RFC 7159 [RFC7159]; let the JOSE Header be this JSON object.

     5.   Verify that the resulting JOSE Header includes only parameters
          and values whose syntax and semantics are both understood and
          supported or that are specified as being ignored when not
          understood.

     6.   Determine whether the JWT is a JWS or a JWE using any of the
          methods described in Section 9 of [JWE].

     7.   Depending upon whether the JWT is a JWS or JWE, there are two
          cases:

          *  If the JWT is a JWS, follow the steps specified in [JWS] for
             validating a JWS.  Let the Message be the result of base64url
             decoding the JWS Payload.

          *  Else, if the JWT is a JWE, follow the steps specified in
             [JWE] for validating a JWE.  Let the Message be the resulting
             plaintext.

     8.   If the JOSE Header contains a "cty" (content type) value of
          "JWT", then the Message is a JWT that was the subject of nested
          signing or encryption operations.  In this case, return to Step
          1, using the Message as the JWT.

     9.   Otherwise, base64url decode the Message following the
          restriction that no line breaks, whitespace, or other additional
          characters have been used.

     10.  Verify that the resulting octet sequence is a UTF-8-encoded
          representation of a completely valid JSON object conforming to
          RFC 7159 [RFC7159]; let the JWT Claims Set be this JSON object.

     Finally, note that it is an application decision which algorithms may
     be used in a given context.  Even if a JWT can be successfully
     validated, unless the algorithms used in the JWT are acceptable to
     the application, it SHOULD reject the JWT.
-/

/- The record of RFC 7519 erratum 8225 as https://www.rfc-editor.org/errata/eid8225
shows it. It is an erratum report with status Reported, not RFC 7519 text. Its
copy of what Section 7.2 says is left out here; that RFC 7519 7.2 text is
quoted above.

  Errata-ID: 8225

  Status:

  Reported

  Type:

  Technical

  Reported By:

  Alex Giannakakos

  Date Reported:

  2024-12-31

  It should say:

  7. Depending upon whether the JWT is a JWS or JWE, there are two
  cases:

  *  If the JWT is a JWS, follow the steps specified in [JWS] for
  validating a JWS. Let the Message be the result of base64url
  decoding the JWS Payload.

  *  Else, if the JWT is a JWE, follow the steps specified in
  [JWE] for validating a JWE. Let the Message be the resulting
  plaintext.

  8. If the JOSE Header contains a "cty" (content type) value of
  "JWT", then the Message is a JWT that was the subject of nested
  signing or encryption operations. In this case, return to Step
  1, using the Message as the JWT.

  9. Verify that the resulting octet sequence is a UTF-8-encoded
  representation of a completely valid JSON object conforming to
  RFC 7159 [RFC7159]; let the JWT Claims Set be this JSON object.

  Notes:

  If the JWT is a JWS, then the Message, as defined in step (7), is
  already base64url decoded.

  If the JWT is a JWE, then the Message, defined as the resulting
  plaintext in step (7) is not base64url encoded at all per [JWE].

  Repeating the base64url decode operation here would yield a bad octet
  sequence.

  The decoding instructions regarding line breaks, whitespace, and other
  characters, are also already part of the validations steps in [JWS]
  and may be redundant here. Otherwise, they could be moved to the
  relevant passage about base64url decryption in step (7).
-/

/- RFC text (verbatim):
RFC 7519 2:
     StringOrURI
        A JSON string value, with the additional requirement that while
        arbitrary string values MAY be used, any value containing a ":"
        character MUST be a URI [RFC3986].  StringOrURI values are
        compared as case-sensitive strings with no transformations or
        canonicalizations applied.

RFC 7519 7.2:
  7.2.  Validating a JWT

     When validating a JWT, the following steps are performed.  The order
     of the steps is not significant in cases where there are no
     dependencies between the inputs and outputs of the steps.  If any of
     the listed steps fail, then the JWT MUST be rejected -- that is,
     treated by the application as an invalid input.
-/

/- RFC text (verbatim):
RFC 8032 5.1.7:
     1.  To verify a signature on a message M using public key A, with F
         being 0 for Ed25519ctx, 1 for Ed25519ph, and if Ed25519ctx or
         Ed25519ph is being used, C being the context, first split the
         signature into two 32-octet halves.  Decode the first half as a
         point R, and the second half as an integer S, in the range
         0 <= s < L.  Decode the public key A as point A'.  If any of the
         decodings fail (including S being out of range), the signature is
         invalid.

     2.  Compute SHA512(dom2(F, C) || R || A || PH(M)), and interpret the
         64-octet digest as a little-endian integer k.

     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.
-/

/- RFC text (verbatim):
RFC 8032 5.1.7:
     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.
-/

/- RFC text (verbatim):
RFC 8032 5.1.7:
     1.  To verify a signature on a message M using public key A, with F
         being 0 for Ed25519ctx, 1 for Ed25519ph, and if Ed25519ctx or
         Ed25519ph is being used, C being the context, first split the
         signature into two 32-octet halves.  Decode the first half as a
         point R, and the second half as an integer S, in the range
         0 <= s < L.  Decode the public key A as point A'.  If any of the
         decodings fail (including S being out of range), the signature is
         invalid.

     2.  Compute SHA512(dom2(F, C) || R || A || PH(M)), and interpret the
         64-octet digest as a little-endian integer k.

     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.
-/

/- RFC text (verbatim):
RFC 7517 4.3:
     Its value is an array of key operation values.  Values defined by
     this specification are:

     o  "sign" (compute digital signature or MAC)
     o  "verify" (verify digital signature or MAC)
     o  "encrypt" (encrypt content)
     o  "decrypt" (decrypt content and validate decryption, if applicable)
     o  "wrapKey" (encrypt key)
     o  "unwrapKey" (decrypt key and validate decryption, if applicable)
     o  "deriveKey" (derive key)
     o  "deriveBits" (derive bits not to be used as a key)

RFC 7517 4.2:
     The "use" (public key use) parameter identifies the intended use of
     the public key.  The "use" parameter is employed to indicate whether
     a public key is used for encrypting data or verifying the signature
     on data.

     Values defined by this specification are:

     o  "sig" (signature)
     o  "enc" (encryption)
-/

/- RFC text (verbatim):
RFC 7517 4.3:
     Its value is an array of key operation values.  Values defined by
     this specification are:

     o  "sign" (compute digital signature or MAC)
     o  "verify" (verify digital signature or MAC)
     o  "encrypt" (encrypt content)
     o  "decrypt" (decrypt content and validate decryption, if applicable)
     o  "wrapKey" (encrypt key)
     o  "unwrapKey" (decrypt key and validate decryption, if applicable)
     o  "deriveKey" (derive key)
     o  "deriveBits" (derive bits not to be used as a key)

RFC 7517 4.2:
     When a key is used to wrap another key and a public key use
     designation for the first key is desired, the "enc" (encryption) key
     use value is used, since key wrapping is a kind of encryption.  The
     "enc" value is also to be used for public keys used for key agreement
     operations.
-/

/- RFC text (verbatim):
RFC 7517 4.3:
     The "use" and "key_ops" JWK members SHOULD NOT be used together;
     however, if both are used, the information they convey MUST be
     consistent.  Applications should specify which of these members they
     use, if either is to be used by the application.
-/

/- RFC text (verbatim):
RFC 7517 4.2:
     Values defined by this specification are:

     o  "sig" (signature)
     o  "enc" (encryption)

     Other values MAY be used.  The "use" value is a case-sensitive
     string.  Use of the "use" member is OPTIONAL, unless the application
     requires its presence.

RFC 7517 4.3:
     Its value is an array of key operation values.  Values defined by
     this specification are:

     o  "sign" (compute digital signature or MAC)
     o  "verify" (verify digital signature or MAC)
     o  "encrypt" (encrypt content)
     o  "decrypt" (decrypt content and validate decryption, if applicable)
     o  "wrapKey" (encrypt key)
     o  "unwrapKey" (decrypt key and validate decryption, if applicable)
     o  "deriveKey" (derive key)
     o  "deriveBits" (derive bits not to be used as a key)

     (Note that the "key_ops" values intentionally match the "KeyUsage"
     values defined in the Web Cryptography API
     [W3C.CR-WebCryptoAPI-20141211] specification.)

     Other values MAY be used.  The key operation values are case-
     sensitive strings.  Duplicate key operation values MUST NOT be
     present in the array.  Use of the "key_ops" member is OPTIONAL,
     unless the application requires its presence.

     Multiple unrelated key operations SHOULD NOT be specified for a key
     because of the potential vulnerabilities associated with using the
     same key with multiple algorithms.  Thus, the combinations "sign"
     with "verify", "encrypt" with "decrypt", and "wrapKey" with
     "unwrapKey" are permitted, but other combinations SHOULD NOT be used.

     Additional "key_ops" (key operations) values can be registered in the
     IANA "JSON Web Key Operations" registry established by Section 8.3.
     The same considerations about registering extension values apply to
     the "key_ops" member as do for the "use" member.

     The "use" and "key_ops" JWK members SHOULD NOT be used together;
     however, if both are used, the information they convey MUST be
     consistent.  Applications should specify which of these members they
     use, if either is to be used by the application.
-/

/- RFC text (verbatim):
RFC 8037 2:
     A new key type (kty) value "OKP" (Octet Key Pair) is defined for
     public key algorithms that use octet strings as private and public
     keys.  It has the following parameters:

     o  The parameter "kty" MUST be "OKP".

     o  The parameter "crv" MUST be present and contain the subtype of the
        key (from the "JSON Web Elliptic Curve" registry).

     o  The parameter "x" MUST be present and contain the public key
        encoded using the base64url [RFC4648] encoding.

     o  The parameter "d" MUST be present for private keys and contain the
        private key encoded using the base64url encoding.  This parameter
        MUST NOT be present for public keys.

     Note: Do not assume that there is an underlying elliptic curve,
     despite the existence of the "crv" and "x" parameters.  (For
     instance, this key type could be extended to represent Diffie-Hellman
     (DH) algorithms based on hyperelliptic surfaces.)

     When calculating JWK Thumbprints [RFC7638], the three public key
     fields are included in the hash input in lexicographic order: "crv",
     "kty", and "x".

RFC 7517 4.1:
     The "kty" (key type) parameter identifies the cryptographic algorithm
     family used with the key, such as "RSA" or "EC".  "kty" values should
     either be registered in the IANA "JSON Web Key Types" registry
     established by [JWA] or be a value that contains a Collision-
     Resistant Name.  The "kty" value is a case-sensitive string.  This
     member MUST be present in a JWK.

RFC 7517 4.3:
     The "use" and "key_ops" JWK members SHOULD NOT be used together;
     however, if both are used, the information they convey MUST be
     consistent.  Applications should specify which of these members they
     use, if either is to be used by the application.

RFC 7517 4.4:
     The "alg" (algorithm) parameter identifies the algorithm intended for
     use with the key.  The values used should either be registered in the
     IANA "JSON Web Signature and Encryption Algorithms" registry
     established by [JWA] or be a value that contains a Collision-
     Resistant Name.  The "alg" value is a case-sensitive ASCII string.
     Use of this member is OPTIONAL.

RFC 8032 5.1.5:
     The private key is 32 octets (256 bits, corresponding to b) of
     cryptographically secure random data.  See [RFC4086] for a discussion
     about randomness.

     The 32-byte public key is generated by the following steps.
-/

/- RFC text (verbatim):
RFC 7517 4:
     The member names within a JWK MUST be unique; JWK parsers MUST either
     reject JWKs with duplicate member names or use a JSON parser that
     returns only the lexically last duplicate member name, as specified
     in Section 15.12 (The JSON Object) of ECMAScript 5.1 [ECMAScript].

     Additional members can be present in the JWK; if not understood by
     implementations encountering them, they MUST be ignored.  Member
     names used for representing key parameters for different keys types
     need not be distinct.  Any new member name should either be
     registered in the IANA "JSON Web Key Parameters" registry established
     by Section 8.1 or be a value that contains a Collision-Resistant
     Name.
-/

/- RFC text (verbatim):
RFC 7517 5:
     A JWK Set is a JSON object that represents a set of JWKs.  The JSON
     object MUST have a "keys" member, with its value being an array of
     JWKs.  This JSON object MAY contain whitespace and/or line breaks.

     The member names within a JWK Set MUST be unique; JWK Set parsers
     MUST either reject JWK Sets with duplicate member names or use a JSON
     parser that returns only the lexically last duplicate member name, as
     specified in Section 15.12 ("The JSON Object") of ECMAScript 5.1
     [ECMAScript].

     Additional members can be present in the JWK Set; if not understood
     by implementations encountering them, they MUST be ignored.
     Parameters for representing additional properties of JWK Sets should
     either be registered in the IANA "JSON Web Key Set Parameters"
     registry established by Section 8.4 or be a value that contains a
     Collision-Resistant Name.

RFC 7517 5.1:
     The value of the "keys" parameter is an array of JWK values.  By
     default, the order of the JWK values within the array does not imply
     an order of preference among them, although applications of JWK Sets
     can choose to assign a meaning to the order for their purposes, if
     desired.
-/

/- RFC text (verbatim):
RFC 7517 5:
     Implementations SHOULD ignore JWKs within a JWK Set that use "kty"
     (key type) values that are not understood by them, that are missing
     required members, or for which values are out of the supported
     ranges.
-/

/- RFC text (verbatim):
RFC 7638 3:
     The thumbprint of a JSON Web Key (JWK) is computed as follows:

     1.  Construct a JSON object [RFC7159] containing only the required
         members of a JWK representing the key and with no whitespace or
         line breaks before or after any syntactic elements and with the
         required members ordered lexicographically by the Unicode
         [UNICODE] code points of the member names.  (This JSON object is
         itself a legal JWK representation of the key.)

     2.  Hash the octets of the UTF-8 representation of this JSON object
         with a cryptographic hash function H.  For example, SHA-256 [SHS]
         might be used as H.  See Section 3.4 for a discussion on the
         choice of hash function.

     The resulting value is the JWK Thumbprint with H of the JWK.  The
     details of this computation are further described in subsequent
     sections.

RFC 7638 3.3:
     The required members in the input to the hash function are ordered
     lexicographically by the Unicode code points of the member names.

     Characters in member names and member values MUST be represented
     without being escaped.  This means that thumbprints of JWKs that
     require such characters are not defined by this specification.  (This
     is not expected to limit the applicability of this specification, in
     practice, as the members of JWK representations are not expected to
     use any of these characters.)  The characters specified as requiring
     escaping by Section 7 of [RFC7159] are quotation mark, reverse
     solidus (a.k.a. backslash), and the control characters U+0000 through
     U+001F.

RFC 8037 2:
     When calculating JWK Thumbprints [RFC7638], the three public key
     fields are included in the hash input in lexicographic order: "crv",
     "kty", and "x".
-/

/- RFC text (verbatim):
RFC 7638 3.4:
     A specific hash function must be chosen by an application to compute
     the hash value of the hash input.  For example, SHA-256 [SHS] might
     be used as the hash function by the application.  While SHA-256 is a
     good default choice at the time of this writing, the hash function of
     choice can be expected to change over time as the cryptographic
     landscape evolves.

     Note that in many cases, only the party that creates a key will need
     to know the hash function used.  A typical usage is for the producer
     of the key to use the base64url-encoded JWK Thumbprint value as a
     "kid" (key ID) value.  In this case, the consumer of the "kid" treats
     it as an opaque value that it uses to select the key.

     However, in some cases, multiple parties will be reproducing the JWK
     Thumbprint calculation and comparing the results.  In these cases,
     the parties will need to know which hash function was used and use
     the same one.
-/

/- RFC text (verbatim):
RFC 7638 3.2:
     Only the required members of a key's representation are used when
     computing its JWK Thumbprint value.  As defined in "JSON Web Key
     (JWK)" [JWK] and "JSON Web Algorithms (JWA)" [JWA], the required
     members for an elliptic curve public key for the curves specified in
     Section 6.2.1.1 of RFC 7518 [JWA], in lexicographic order, are:

     o  "crv"
     o  "kty"
     o  "x"
     o  "y"

     The required members for an RSA public key, in lexicographic order,
     are:

     o  "e"
     o  "kty"
     o  "n"

     The required members for a symmetric key, in lexicographic order,
     are:

     o  "k"
     o  "kty"

     As other "kty" (key type) values are defined, the specifications
     defining them should be similarly consulted to determine which
     members, in addition to "kty", are required.

RFC 7638 3.3:
     The required members in the input to the hash function are ordered
     lexicographically by the Unicode code points of the member names.

     Characters in member names and member values MUST be represented
     without being escaped.  This means that thumbprints of JWKs that
     require such characters are not defined by this specification.  (This
     is not expected to limit the applicability of this specification, in
     practice, as the members of JWK representations are not expected to
     use any of these characters.)  The characters specified as requiring
     escaping by Section 7 of [RFC7159] are quotation mark, reverse
     solidus (a.k.a. backslash), and the control characters U+0000 through
     U+001F.

     If the JWK key type uses members whose values are themselves JSON
     objects, then the members of those objects MUST likewise be
     lexicographically ordered.  (As of the time of this writing, none are
     defined that do.)
-/
