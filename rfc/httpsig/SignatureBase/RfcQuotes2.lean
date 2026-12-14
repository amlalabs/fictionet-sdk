module

/-! Verbatim RFC quotes for `SignatureBase` (part 2). -/

/- RFC text (verbatim):
RFC 9421 2.3:
  2.3.  Signature Parameters

     HTTP message signatures have metadata properties that provide
     information regarding the signature's generation and verification,
     consisting of the ordered set of covered components and the ordered
     set of parameters, where the parameters include a timestamp of
     signature creation, identifiers for verification key material, and
     other utilities.  This metadata is represented by a special message
     component in the signature base for signature parameters; this
     special message component is treated slightly differently from other
     message components.  Specifically, the signature parameters message
     component is REQUIRED as the last line of the signature base
     (Section 2.5), and the component identifier MUST NOT be enumerated
     within the set of covered components for any signature, including
     itself.

     The signature parameters component name is @signature-params.

     The signature parameters component value is the serialization of the
     signature parameters for this signature, including the covered
     components ordered set with all associated parameters.  These
     parameters include any of the following:

     created:  Creation time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.  The inclusion of this
        parameter is RECOMMENDED.

     expires:  Expiration time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.

     nonce:  A random unique value generated for this signature as a
        String value.

     alg:  The HTTP message signature algorithm from the "HTTP Signature
        Algorithms" registry, as a String value.

     keyid:  The identifier for the key material as a String value.

     tag:  An application-specific tag for the signature as a String
        value.  This value is used by applications to help identify
        signatures relevant for specific applications or protocols.

     Additional parameters can be defined in the "HTTP Signature Metadata
     Parameters" registry (Section 6.3).  Note that the parameters are not
     in any general order, but once an ordering is chosen for a given set
     of parameters, it cannot be changed without altering the signature
     parameters value.

     The signature parameters component value is serialized as a
     parameterized Inner List using the rules provided in Section 4 of
     [STRUCTURED-FIELDS] as follows:

     1.  Let the output be an empty string.

     2.  Determine an order for the component identifiers of the covered
         components, not including the @signature-params component
         identifier itself.  Once this order is chosen, it cannot be
         changed.  This order MUST be the same order as that used in
         creating the signature base (Section 2.5).

     3.  Serialize the component identifiers of the covered components,
         including all parameters, as an ordered Inner List of String
         values according to Section 4.1.1.1 of [STRUCTURED-FIELDS]; then,
         append this to the output.  Note that the component identifiers
         can include their own parameters, and these parameters are
         ordered sets.  Once an order is chosen for a component's
         parameters, the order cannot be changed.

     4.  Determine an order for any signature parameters.  Once this order
         is chosen, it cannot be changed.

     5.  Append the parameters to the Inner List in order according to
         Section 4.1.1.2 of [STRUCTURED-FIELDS], skipping parameters that
         are not available or not used for this message signature.

     6.  The output contains the signature parameters component value.

     Note that the Inner List serialization from Section 4.1.1.1 of
     [STRUCTURED-FIELDS] is used for the covered component value instead
     of the List serialization from Section 4.1.1 of [STRUCTURED-FIELDS]
     in order to facilitate parallelism with this value's inclusion in the
     Signature-Input field, as discussed in Section 4.1.

     This example shows the serialized component value for the parameters
     of an example message signature:

     NOTE: '\' line wrapping per RFC 8792

     ("@target-uri" "@authority" "date" "cache-control")\
       ;keyid="test-key-rsa-pss";alg="rsa-pss-sha512";\
       created=1618884475;expires=1618884775

     Note that an HTTP message could contain multiple signatures
     (Section 4.3), but only the signature parameters used for a single
     signature are included in a given signature parameters entry.
-/

/- RFC text (verbatim):
RFC 9421 2.3:
  2.3.  Signature Parameters

     HTTP message signatures have metadata properties that provide
     information regarding the signature's generation and verification,
     consisting of the ordered set of covered components and the ordered
     set of parameters, where the parameters include a timestamp of
     signature creation, identifiers for verification key material, and
     other utilities.  This metadata is represented by a special message
     component in the signature base for signature parameters; this
     special message component is treated slightly differently from other
     message components.  Specifically, the signature parameters message
     component is REQUIRED as the last line of the signature base
     (Section 2.5), and the component identifier MUST NOT be enumerated
     within the set of covered components for any signature, including
     itself.

     The signature parameters component name is @signature-params.

     The signature parameters component value is the serialization of the
     signature parameters for this signature, including the covered
     components ordered set with all associated parameters.  These
     parameters include any of the following:

     created:  Creation time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.  The inclusion of this
        parameter is RECOMMENDED.

RFC 9421 2.5:
     3.  Append the signature parameters component (Section 2.3) according
         to the signature-params-line rule as follows:

         3.1.  Append the component identifier for the signature
               parameters serialized according to the component-identifier
               rule, i.e., the exact value "@signature-params" (including
               double quotes).

         3.2.  Append a single colon (:).

         3.3.  Append a single space (" ").

         3.4.  Append the signature parameters' canonicalized component
               values as defined in Section 2.3, i.e., Inner List
               Structured Field values with parameters.
-/

/- RFC text (verbatim):
RFC 9421 2:
     Within a single list of covered components, each component identifier
     MUST occur only once.  One component identifier is distinct from
     another if the component name differs or if any of the parameters
     differ for the same component name.  Multiple component identifiers
     having the same component name MAY be included if they have
     parameters that make them distinct, such as "foo";bar and "foo";baz.
     The order of parameters MUST be preserved when processing a component
     identifier (such as when parsing during verification), but the order
     of parameters is not significant when comparing two component
     identifiers for equality checks.  That is to say, "foo";bar;baz
     cannot be in the same message as "foo";baz;bar, since these two
     component identifiers are equivalent, but a system processing one
     form is not allowed to transform it into the other form.
-/

/- RFC text (verbatim):
RFC 9421 2.1.2:
     If a given field is known by the application to be a Dictionary
     Structured Field, an individual member in the value of that
     Dictionary is identified by using the parameter key and the
     Dictionary member key as a String value.
-/

/- RFC text (verbatim):
RFC 9421 2.1.2:
     Each parameterized key for a given field MUST NOT appear more than
     once in the signature base.  Parameterized keys MAY appear in any
     order in the signature base, regardless of the order they occur in
     the source Dictionary.
-/

/- RFC text (verbatim):
RFC 9421 2:
     Within a single list of covered components, each component identifier
     MUST occur only once.  One component identifier is distinct from
     another if the component name differs or if any of the parameters
     differ for the same component name.  Multiple component identifiers
     having the same component name MAY be included if they have
     parameters that make them distinct, such as "foo";bar and "foo";baz.
     The order of parameters MUST be preserved when processing a component
     identifier (such as when parsing during verification), but the order
     of parameters is not significant when comparing two component
     identifiers for equality checks.  That is to say, "foo";bar;baz
     cannot be in the same message as "foo";baz;bar, since these two
     component identifiers are equivalent, but a system processing one
     form is not allowed to transform it into the other form.

RFC 9421 2.1.2:
     Each parameterized key for a given field MUST NOT appear more than
     once in the signature base.  Parameterized keys MAY appear in any
     order in the signature base, regardless of the order they occur in
     the source Dictionary.

RFC 9421 2.5:
         2.1.  If the component identifier (including its parameters) has
               already been added to the signature base, produce an error.
-/

/- RFC text (verbatim):
RFC 9421 2.5:
         2.5.  Determine the component value for the component identifier.

               *  If the component identifier has a parameter that is not
                  understood, produce an error.

               *  If the component identifier has parameters that are
                  mutually incompatible with one another, such as bs and
                  sf, produce an error.

               *  If the component identifier contains the req parameter
                  and the target message is a request, produce an error.

               *  If the component identifier contains the req parameter
                  and the target message is a response, the context for
                  the component value is the related request message of
                  the target response message.  Otherwise, the context for
                  the component value is the target message.

               *  If the component name starts with an "at" (@) character,
                  derive the component's value from the message according
                  to the specific rules defined for the derived component,
                  as provided in Section 2.2, including processing of any
                  known valid parameters.  If the derived component name
                  is unknown or the value cannot be derived, produce an
                  error.

               *  If the component name does not start with an "at" (@)
                  character, canonicalize the HTTP field value as
                  described in Section 2.1, including processing of any
                  known valid parameters.  If the field cannot be found in
                  the message or the value cannot be obtained in the
                  context, produce an error.

RFC 9421 2.1:
     The component name for an HTTP field is the lowercased form of its
     field name as defined in Section 5.1 of [HTTP].  While HTTP field
     names are case insensitive, implementations MUST use lowercased field
     names (e.g., content-type, date, etag) when using them as component
     names.

RFC 9421 2.1:
     Multiple parameters MAY be specified together, though some
     combinations are redundant or incompatible.  For example, the sf
     parameter's functionality is already covered when the key parameter
     is used on a Dictionary item, since key requires strict serialization
     of the value.  The bs parameter, which requires the raw bytes of the
     field values from the message, is not compatible with the use of the
     sf or key parameters, which require the parsed data structures of the
     field values after combination.

RFC 9421 2.2:
     Derived component names MUST start with the "at" (@) character.  This
     differentiates derived component names from HTTP field names, which
     cannot contain the @ character as per Section 5.1 of [HTTP].
     Processors of HTTP message signatures MUST treat derived component
     names separately from field names, as discussed in Section 7.5.1.

     This specification defines the following derived components:

     @method  The method used for a request (Section 2.2.1).

     @target-uri  The full target URI for a request (Section 2.2.2).

     @authority  The authority of the target URI for a request
        (Section 2.2.3).

     @scheme  The scheme of the target URI for a request (Section 2.2.4).

     @request-target  The request target (Section 2.2.5).

     @path  The absolute path portion of the target URI for a request
        (Section 2.2.6).

     @query  The query portion of the target URI for a request
        (Section 2.2.7).

     @query-param  A parsed and encoded query parameter of the target URI
        for a request (Section 2.2.8).

     @status  The status code for a response (Section 2.2.9).

     Additional derived component names are defined in the "HTTP Signature
     Derived Component Names" registry (Section 6.4).

RFC 9421 2.3:
  2.3.  Signature Parameters

     HTTP message signatures have metadata properties that provide
     information regarding the signature's generation and verification,
     consisting of the ordered set of covered components and the ordered
     set of parameters, where the parameters include a timestamp of
     signature creation, identifiers for verification key material, and
     other utilities.  This metadata is represented by a special message
     component in the signature base for signature parameters; this
     special message component is treated slightly differently from other
     message components.  Specifically, the signature parameters message
     component is REQUIRED as the last line of the signature base
     (Section 2.5), and the component identifier MUST NOT be enumerated
     within the set of covered components for any signature, including
     itself.

     The signature parameters component name is @signature-params.

     The signature parameters component value is the serialization of the
     signature parameters for this signature, including the covered
     components ordered set with all associated parameters.  These
     parameters include any of the following:

     created:  Creation time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.  The inclusion of this
        parameter is RECOMMENDED.
-/

/- RFC text (verbatim):
RFC 9421 2.3:
  2.3.  Signature Parameters

     HTTP message signatures have metadata properties that provide
     information regarding the signature's generation and verification,
     consisting of the ordered set of covered components and the ordered
     set of parameters, where the parameters include a timestamp of
     signature creation, identifiers for verification key material, and
     other utilities.  This metadata is represented by a special message
     component in the signature base for signature parameters; this
     special message component is treated slightly differently from other
     message components.  Specifically, the signature parameters message
     component is REQUIRED as the last line of the signature base
     (Section 2.5), and the component identifier MUST NOT be enumerated
     within the set of covered components for any signature, including
     itself.

     The signature parameters component name is @signature-params.

     The signature parameters component value is the serialization of the
     signature parameters for this signature, including the covered
     components ordered set with all associated parameters.  These
     parameters include any of the following:

     created:  Creation time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.  The inclusion of this
        parameter is RECOMMENDED.

     expires:  Expiration time as a UNIX timestamp value of type Integer.
        Sub-second precision is not supported.

     nonce:  A random unique value generated for this signature as a
        String value.

     alg:  The HTTP message signature algorithm from the "HTTP Signature
        Algorithms" registry, as a String value.

     keyid:  The identifier for the key material as a String value.

     tag:  An application-specific tag for the signature as a String
        value.  This value is used by applications to help identify
        signatures relevant for specific applications or protocols.

     Additional parameters can be defined in the "HTTP Signature Metadata
     Parameters" registry (Section 6.3).  Note that the parameters are not
     in any general order, but once an ordering is chosen for a given set
     of parameters, it cannot be changed without altering the signature
     parameters value.

     The signature parameters component value is serialized as a
     parameterized Inner List using the rules provided in Section 4 of
     [STRUCTURED-FIELDS] as follows:

     1.  Let the output be an empty string.

     2.  Determine an order for the component identifiers of the covered
         components, not including the @signature-params component
         identifier itself.  Once this order is chosen, it cannot be
         changed.  This order MUST be the same order as that used in
         creating the signature base (Section 2.5).

     3.  Serialize the component identifiers of the covered components,
         including all parameters, as an ordered Inner List of String
         values according to Section 4.1.1.1 of [STRUCTURED-FIELDS]; then,
         append this to the output.  Note that the component identifiers
         can include their own parameters, and these parameters are
         ordered sets.  Once an order is chosen for a component's
         parameters, the order cannot be changed.

     4.  Determine an order for any signature parameters.  Once this order
         is chosen, it cannot be changed.

     5.  Append the parameters to the Inner List in order according to
         Section 4.1.1.2 of [STRUCTURED-FIELDS], skipping parameters that
         are not available or not used for this message signature.

     6.  The output contains the signature parameters component value.

     Note that the Inner List serialization from Section 4.1.1.1 of
     [STRUCTURED-FIELDS] is used for the covered component value instead
     of the List serialization from Section 4.1.1 of [STRUCTURED-FIELDS]
     in order to facilitate parallelism with this value's inclusion in the
     Signature-Input field, as discussed in Section 4.1.

     This example shows the serialized component value for the parameters
     of an example message signature:

     NOTE: '\' line wrapping per RFC 8792

     ("@target-uri" "@authority" "date" "cache-control")\
       ;keyid="test-key-rsa-pss";alg="rsa-pss-sha512";\
       created=1618884475;expires=1618884775

     Note that an HTTP message could contain multiple signatures
     (Section 4.3), but only the signature parameters used for a single
     signature are included in a given signature parameters entry.

RFC 9421 2:
     Within a single list of covered components, each component identifier
     MUST occur only once.  One component identifier is distinct from
     another if the component name differs or if any of the parameters
     differ for the same component name.  Multiple component identifiers
     having the same component name MAY be included if they have
     parameters that make them distinct, such as "foo";bar and "foo";baz.
     The order of parameters MUST be preserved when processing a component
     identifier (such as when parsing during verification), but the order
     of parameters is not significant when comparing two component
     identifiers for equality checks.  That is to say, "foo";bar;baz
     cannot be in the same message as "foo";baz;bar, since these two
     component identifiers are equivalent, but a system processing one
     form is not allowed to transform it into the other form.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     1.  Create an ordered list of the field values of each instance of
         the field in the message, in the order they occur (or will occur)
         in the message.

     2.  Strip leading and trailing whitespace from each item in the list.
         Note that since HTTP field values are not allowed to contain
         leading and trailing whitespace, this would be a no-op in a
         compliant implementation.

RFC 9421 2.1.3:
         3.1.  Strip leading and trailing whitespace from the field value.
               Note that since HTTP field values are not allowed to
               contain leading and trailing whitespace, this would be a
               no-op in a compliant implementation.
-/

/- RFC text (verbatim):
RFC 9110 5.6.3:
       OWS            = *( SP / HTAB )
                      ; optional whitespace
-/

/- RFC text (verbatim):
RFC 9112 5.2:
  5.2.  Obsolete Line Folding

     Historically, HTTP/1.x field values could be extended over multiple
     lines by preceding each extra line with at least one space or
     horizontal tab (obs-fold).  This specification deprecates such line
     folding except within the "message/http" media type (Section 10.1).

       obs-fold     = OWS CRLF RWS
                    ; obsolete line folding

     A sender MUST NOT generate a message that includes line folding
     (i.e., that has any field line value that contains a match to the
     obs-fold rule) unless the message is intended for packaging within
     the "message/http" media type.

     A server that receives an obs-fold in a request message that is not
     within a "message/http" container MUST either reject the message by
     sending a 400 (Bad Request), preferably with a representation
     explaining that obsolete line folding is unacceptable, or replace
     each received obs-fold with one or more SP octets prior to
     interpreting the field value or forwarding the message downstream.

     A proxy or gateway that receives an obs-fold in a response message
     that is not within a "message/http" container MUST either discard the
     message and replace it with a 502 (Bad Gateway) response, preferably
     with a representation explaining that unacceptable line folding was
     received, or replace each received obs-fold with one or more SP
     octets prior to interpreting the field value or forwarding the
     message downstream.

     A user agent that receives an obs-fold in a response message that is
     not within a "message/http" container MUST replace each received
     obs-fold with one or more SP octets prior to interpreting the field
     value.
-/

/- RFC text (verbatim):
RFC 9112 5.2:
  5.2.  Obsolete Line Folding

     Historically, HTTP/1.x field values could be extended over multiple
     lines by preceding each extra line with at least one space or
     horizontal tab (obs-fold).  This specification deprecates such line
     folding except within the "message/http" media type (Section 10.1).

       obs-fold     = OWS CRLF RWS
                    ; obsolete line folding

     A sender MUST NOT generate a message that includes line folding
     (i.e., that has any field line value that contains a match to the
     obs-fold rule) unless the message is intended for packaging within
     the "message/http" media type.

     A server that receives an obs-fold in a request message that is not
     within a "message/http" container MUST either reject the message by
     sending a 400 (Bad Request), preferably with a representation
     explaining that obsolete line folding is unacceptable, or replace
     each received obs-fold with one or more SP octets prior to
     interpreting the field value or forwarding the message downstream.

     A proxy or gateway that receives an obs-fold in a response message
     that is not within a "message/http" container MUST either discard the
     message and replace it with a 502 (Bad Gateway) response, preferably
     with a representation explaining that unacceptable line folding was
     received, or replace each received obs-fold with one or more SP
     octets prior to interpreting the field value or forwarding the
     message downstream.

     A user agent that receives an obs-fold in a response message that is
     not within a "message/http" container MUST replace each received
     obs-fold with one or more SP octets prior to interpreting the field
     value.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     3.  Remove any obsolete line folding within the line, and replace it
         with a single space (" "), as discussed in Section 5.2 of
         [HTTP/1.1].  Note that this behavior is specific to HTTP/1.1 and
         does not apply to other versions of the HTTP specification, which
         do not allow internal line folding.

RFC 9421 2.1.3:
         3.2.  Remove any obsolete line folding within the line, and
               replace it with a single space (" "), as discussed in
               Section 5.2 of [HTTP/1.1].  Note that this behavior is
               specific to [HTTP/1.1] and does not apply to other versions
               of the HTTP specification.

RFC 9112 5.2:
  5.2.  Obsolete Line Folding

     Historically, HTTP/1.x field values could be extended over multiple
     lines by preceding each extra line with at least one space or
     horizontal tab (obs-fold).  This specification deprecates such line
     folding except within the "message/http" media type (Section 10.1).

       obs-fold     = OWS CRLF RWS
                    ; obsolete line folding

     A sender MUST NOT generate a message that includes line folding
     (i.e., that has any field line value that contains a match to the
     obs-fold rule) unless the message is intended for packaging within
     the "message/http" media type.

     A server that receives an obs-fold in a request message that is not
     within a "message/http" container MUST either reject the message by
     sending a 400 (Bad Request), preferably with a representation
     explaining that obsolete line folding is unacceptable, or replace
     each received obs-fold with one or more SP octets prior to
     interpreting the field value or forwarding the message downstream.

     A proxy or gateway that receives an obs-fold in a response message
     that is not within a "message/http" container MUST either discard the
     message and replace it with a 502 (Bad Gateway) response, preferably
     with a representation explaining that unacceptable line folding was
     received, or replace each received obs-fold with one or more SP
     octets prior to interpreting the field value or forwarding the
     message downstream.

     A user agent that receives an obs-fold in a response message that is
     not within a "message/http" container MUST replace each received
     obs-fold with one or more SP octets prior to interpreting the field
     value.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     3.  Remove any obsolete line folding within the line, and replace it
         with a single space (" "), as discussed in Section 5.2 of
         [HTTP/1.1].  Note that this behavior is specific to HTTP/1.1 and
         does not apply to other versions of the HTTP specification, which
         do not allow internal line folding.

RFC 9112 5.2:
  5.2.  Obsolete Line Folding

     Historically, HTTP/1.x field values could be extended over multiple
     lines by preceding each extra line with at least one space or
     horizontal tab (obs-fold).  This specification deprecates such line
     folding except within the "message/http" media type (Section 10.1).

       obs-fold     = OWS CRLF RWS
                    ; obsolete line folding

     A sender MUST NOT generate a message that includes line folding
     (i.e., that has any field line value that contains a match to the
     obs-fold rule) unless the message is intended for packaging within
     the "message/http" media type.

     A server that receives an obs-fold in a request message that is not
     within a "message/http" container MUST either reject the message by
     sending a 400 (Bad Request), preferably with a representation
     explaining that obsolete line folding is unacceptable, or replace
     each received obs-fold with one or more SP octets prior to
     interpreting the field value or forwarding the message downstream.

     A proxy or gateway that receives an obs-fold in a response message
     that is not within a "message/http" container MUST either discard the
     message and replace it with a 502 (Bad Gateway) response, preferably
     with a representation explaining that unacceptable line folding was
     received, or replace each received obs-fold with one or more SP
     octets prior to interpreting the field value or forwarding the
     message downstream.

     A user agent that receives an obs-fold in a response message that is
     not within a "message/http" container MUST replace each received
     obs-fold with one or more SP octets prior to interpreting the field
     value.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     The component value for an HTTP field is the field value for the
     named field as defined in Section 5.5 of [HTTP].  The field value
     MUST be taken from the named header field of the target message
     unless this behavior is overridden by additional parameters and
     rules, such as the req and tr flags, below.  For most fields, the

RFC 9421 2.1:
     If the correctly combined value is not directly available for a given
     field by an implementation, the following algorithm will produce
     canonicalized results for list-based fields:

     1.  Create an ordered list of the field values of each instance of
         the field in the message, in the order they occur (or will occur)
         in the message.

     2.  Strip leading and trailing whitespace from each item in the list.
         Note that since HTTP field values are not allowed to contain
         leading and trailing whitespace, this would be a no-op in a
         compliant implementation.

     3.  Remove any obsolete line folding within the line, and replace it
         with a single space (" "), as discussed in Section 5.2 of
         [HTTP/1.1].  Note that this behavior is specific to HTTP/1.1 and
         does not apply to other versions of the HTTP specification, which
         do not allow internal line folding.

     4.  Concatenate the list of values with a single comma (",") and a
         single space (" ") between each item.

     The resulting string is the component value for the field.

RFC 9421 2.1.4:
     If the signer wants to include a trailer field in the signature, the
     signer MUST include the tr Boolean parameter to indicate that the
     value MUST be taken from the trailer fields and not from the header
     fields.

     For example, given the following message:

     HTTP/1.1 200 OK
     Content-Type: text/plain
     Transfer-Encoding: chunked
     Trailer: Expires

     4
     HTTP
     7
     Message
     a
     Signatures
     0
     Expires: Wed, 9 Nov 2022 07:28:00 GMT

     The signer decides to add both the Trailer header field and the
     Expires trailer field to the signature base, along with the status
     code derived component:

     "@status": 200
     "trailer": Expires
     "expires";tr: Wed, 9 Nov 2022 07:28:00 GMT

     If a field is available as both a header and a trailer in a message,
     both values MAY be signed, but the values MUST be signed separately.
     The values of header fields and trailer fields of the same name MUST
     NOT be combined for purposes of the signature.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     The component value for an HTTP field is the field value for the
     named field as defined in Section 5.5 of [HTTP].  The field value
     MUST be taken from the named header field of the target message
     unless this behavior is overridden by additional parameters and
     rules, such as the req and tr flags, below.  For most fields, the
     field value is an ASCII string as recommended by [HTTP], and the
     component value is exactly that string.  Other encodings could exist
     in some implementations, and all non-ASCII field values MUST be
     encoded to ASCII before being added to the signature base.  The bs
     parameter, as described in Section 2.1.3, provides a method for
     wrapping such problematic field values.

RFC 9421 2.5:
     signature-base = *( signature-base-line LF ) signature-params-line
     signature-base-line = component-identifier ":" SP
         ( derived-component-value / *field-content )
         ; no obs-fold nor obs-text
     component-identifier = component-name parameters
     component-name = sf-string
     derived-component-value = *( VCHAR / SP )

RFC 9421 2.5:
     4.  Produce an error if the output string contains any non-ASCII
         characters [ASCII].
-/
