module

/-! Verbatim RFC quotes for `SignatureBase` (part 1). -/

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

RFC 9110 5.2:
  5.2.  Field Lines and Combined Field Value

     Field sections are composed of any number of "field lines", each with
     a "field name" (see Section 5.1) identifying the field, and a "field
     line value" that conveys data for that instance of the field.

     When a field name is only present once in a section, the combined
     "field value" for that field consists of the corresponding field line
     value.  When a field name is repeated within a section, its combined
     field value consists of the list of corresponding field line values
     within that section, concatenated in order, with each field line
     value separated by a comma.

     For example, this section:

     Example-Field: Foo, Bar
     Example-Field: Baz

     contains two field lines, both with the field name "Example-Field".
     The first field line has a field line value of "Foo, Bar", while the
     second field line value is "Baz".  The field value for "Example-
     Field" is the list "Foo, Bar, Baz".
-/

/- RFC text (verbatim):
RFC 9421 2.2.8:
  2.2.8.  Query Parameters

     If the query portion of a request target URI uses HTML form
     parameters in the format defined in Section 5 ("application/
     x-www-form-urlencoded") of [HTMLURL], the @query-param derived
     component allows addressing of these individual query parameters.
     The query parameters MUST be parsed according to Section 5.1
     ("application/x-www-form-urlencoded parsing") of [HTMLURL], resulting
     in a list of (nameString, valueString) tuples.  The REQUIRED name
     parameter of each component identifier contains the encoded
     nameString of a single query parameter as a String value.  The
     component value of a single named parameter is the encoded
     valueString of that single query parameter.  Several different named
     query parameters MAY be included in the covered components.  Single
     named parameters MAY occur in any order in the covered components,
     regardless of the order they occur in the query string.

     The value of the name parameter and the component value of a single
     named parameter are calculated via the following process:

     1.  Parse the nameString or valueString of the named query parameter
         defined by Section 5.1 ("application/x-www-form-urlencoded
         parsing") of [HTMLURL]; this is the value after percent-encoded
         octets are decoded.

     2.  Encode the nameString or valueString using the "percent-encode
         after encoding" process defined by Section 5.2 ("application/
         x-www-form-urlencoded serializing") of [HTMLURL]; this results in
         an ASCII string [ASCII].

     3.  Output the ASCII string.

     Note that the component value does not include any leading question

RFC 9421 2:
     The signature context for deriving these values MUST be accessible to
     both the signer and the verifier of the message.  The context MUST be
     the same across all components in a given signature.  For example, it
     would be an error to use the raw query string for the @query derived
     component but combined query and form parameters for the @query-param
     derived component.  For more considerations regarding the message
     component context, see Section 7.4.3.
-/

/- RFC text (verbatim):
RFC 9421 2.2:
  2.2.  Derived Components

     In addition to HTTP fields, there are a number of different
     components that can be derived from the control data, signature
     context, or other aspects of the HTTP message being signed.  Such
     derived components can be included in the signature base by defining
     a component name, possible parameters, message targets, and the
     derivation method for its component value.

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

     Derived component values are taken from the context of the target
     message for the signature.  This context includes information about
     the message itself, such as its control data, as well as any
     additional state and context held by the signer or verifier.  In
     particular, when signing a response, the signer can include any
     derived components from the originating request by using the req
     parameter (Section 2.4).

     request:  Values derived from, and results applied to, an HTTP
        request message as described in Section 3.4 of [HTTP].  If the
        target message of the signature is a response, derived components
        that target request messages can be included by using the req
        parameter as defined in Section 2.4.

     response:  Values derived from, and results applied to, an HTTP
        response message as described in Section 3.4 of [HTTP].

     request, response:  Values derived from, and results applied to,
        either a request message or a response message.

     A derived component definition MUST define all target message types
     to which it can be applied.

     Derived component values MUST be limited to printable characters and
     spaces and MUST NOT contain any newline characters.  Derived
     component values MUST NOT start or end with whitespace characters.

RFC 9421 2:
     The signature context for deriving these values MUST be accessible to
     both the signer and the verifier of the message.  The context MUST be
     the same across all components in a given signature.  For example, it
     would be an error to use the raw query string for the @query derived
     component but combined query and form parameters for the @query-param
     derived component.  For more considerations regarding the message
     component context, see Section 7.4.3.
-/

/- RFC text (verbatim):
RFC 9421 2.2:
     Derived component values are taken from the context of the target
     message for the signature.  This context includes information about
     the message itself, such as its control data, as well as any
     additional state and context held by the signer or verifier.  In
     particular, when signing a response, the signer can include any
     derived components from the originating request by using the req
     parameter (Section 2.4).

     request:  Values derived from, and results applied to, an HTTP
        request message as described in Section 3.4 of [HTTP].  If the
        target message of the signature is a response, derived components
        that target request messages can be included by using the req
        parameter as defined in Section 2.4.

     response:  Values derived from, and results applied to, an HTTP
        response message as described in Section 3.4 of [HTTP].

     request, response:  Values derived from, and results applied to,
        either a request message or a response message.

     A derived component definition MUST define all target message types
     to which it can be applied.

     Derived component values MUST be limited to printable characters and
     spaces and MUST NOT contain any newline characters.  Derived
     component values MUST NOT start or end with whitespace characters.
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

RFC 9421 2.1.4:
  2.1.4.  Trailer Fields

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

     Since trailer fields could be merged into the header fields or
     dropped entirely by intermediaries as per Section 6.5.1 of [HTTP], it
     is NOT RECOMMENDED to include trailers in the signature unless the
     signer knows that the verifier will have access to the values of the
     trailers as sent.
-/

/- RFC text (verbatim):
RFC 9421 2:
     The signature context for deriving these values MUST be accessible to
     both the signer and the verifier of the message.  The context MUST be
     the same across all components in a given signature.  For example, it
     would be an error to use the raw query string for the @query derived
     component but combined query and form parameters for the @query-param
     derived component.  For more considerations regarding the message
     component context, see Section 7.4.3.

RFC 9421 2.4:
  2.4.  Signing Request Components in a Response Message

     When a request message results in a signed response message, the
     signer can include portions of the request message in the signature
     base by adding the req parameter to the component identifier.

     req  A Boolean flag indicating that the component value is derived
        from the request that triggered this response message and not from
        the response message directly.

     This parameter can be applied to both HTTP fields and derived
     components that target the request, with the same semantics.  The
     component value for a message component using this parameter is
     calculated in the same manner as it is normally, but data is pulled
     from the request message instead of the target response message to
     which the signature is applied.

     Note that the same component name MAY be included with and without
     the req parameter in a single signature base, indicating the same
     named component from both the request message and the response
     message.

     The req parameter MAY be combined with other parameters as
     appropriate for the component identifier, such as the key parameter
     for a Dictionary field.

     For example, when serving a response for this request:

     NOTE: '\' line wrapping per RFC 8792

     POST /foo?param=Value&Pet=dog HTTP/1.1
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     Any HTTP field component identifiers MAY have the following
     parameters in specific circumstances, each described in detail in
     their own sections:

     sf  A Boolean flag indicating that the component value is serialized
        using strict encoding of the Structured Field value
        (Section 2.1.1).

     key  A String parameter used to select a single member value from a
        Dictionary Structured Field (Section 2.1.2).

     bs  A Boolean flag indicating that individual field values are
        encoded using Byte Sequence data structures before being combined
        into the component value (Section 2.1.3).

     req  A Boolean flag for signed responses indicating that the
        component value is derived from the request that triggered this
        response message and not from the response message directly.  Note
        that this parameter can also be applied to any derived component
        identifiers that target the request (Section 2.4).

     tr  A Boolean flag indicating that the field value is taken from the
        trailers of the message as defined in Section 6.5 of [HTTP].  If
        this flag is absent, the field value is taken from the header
        fields of the message as defined in Section 6.3 of [HTTP]
        (Section 2.1.4).

     Multiple parameters MAY be specified together, though some
     combinations are redundant or incompatible.  For example, the sf
     parameter's functionality is already covered when the key parameter
     is used on a Dictionary item, since key requires strict serialization
     of the value.  The bs parameter, which requires the raw bytes of the
     field values from the message, is not compatible with the use of the
     sf or key parameters, which require the parsed data structures of the
     field values after combination.

     Additional parameters can be defined in the "HTTP Signature Component
     Parameters" registry established in Section 6.5.

RFC 9421 2.2.8:
  2.2.8.  Query Parameters

     If the query portion of a request target URI uses HTML form
     parameters in the format defined in Section 5 ("application/
     x-www-form-urlencoded") of [HTMLURL], the @query-param derived
     component allows addressing of these individual query parameters.
     The query parameters MUST be parsed according to Section 5.1
     ("application/x-www-form-urlencoded parsing") of [HTMLURL], resulting
     in a list of (nameString, valueString) tuples.  The REQUIRED name
     parameter of each component identifier contains the encoded
     nameString of a single query parameter as a String value.  The
     component value of a single named parameter is the encoded
     valueString of that single query parameter.  Several different named
     query parameters MAY be included in the covered components.  Single
     named parameters MAY occur in any order in the covered components,
     regardless of the order they occur in the query string.

     The value of the name parameter and the component value of a single
     named parameter are calculated via the following process:

     1.  Parse the nameString or valueString of the named query parameter
         defined by Section 5.1 ("application/x-www-form-urlencoded
         parsing") of [HTMLURL]; this is the value after percent-encoded
         octets are decoded.

     2.  Encode the nameString or valueString using the "percent-encode
         after encoding" process defined by Section 5.2 ("application/
         x-www-form-urlencoded serializing") of [HTMLURL]; this results in
         an ASCII string [ASCII].

     3.  Output the ASCII string.

     Note that the component value does not include any leading question
-/

/- RFC text (verbatim):
RFC 9421 2:
     A component identifier is composed of a component name and any
     parameters associated with that name.  Each component name is either
     an HTTP field name (Section 2.1) or a registered derived component
     name (Section 2.2).  The possible parameters for a component
     identifier are dependent on the component identifier.  The "HTTP
     Signature Component Parameters" registry, which catalogs all possible
     parameters, is defined in Section 6.5.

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
RFC 9421 2.5:
     To create the signature base, the signer or verifier concatenates
     entries for each component identifier in the signature's covered
     components (including their parameters) using the following
     algorithm.  All errors produced as described MUST fail the algorithm
     immediately, without outputting a signature base.

RFC 9421 2.5:
     If covered components reference a component identifier that cannot be
     resolved to a component value in the message, the implementation MUST
     produce an error and not create a signature base.  Such situations
     include, but are not limited to, the following:

     *  The signer or verifier does not understand the derived component
        name.

     *  The component name identifies a field that is not present in the
        message or whose value is malformed.

     *  The component identifier includes a parameter that is unknown or
        does not apply to the component identifier to which it is
        attached.

     *  The component identifier indicates that a Structured Field
        serialization is used (via the sf parameter), but the field in
        question is known to not be a Structured Field or the type of
        Structured Field is not known to the implementation.

     *  The component identifier is a Dictionary member identifier that
        references a field that is not present in the message, that is not
        a Dictionary Structured Field, or whose value is malformed.

     *  The component identifier is a Dictionary member identifier or a
        named query parameter identifier that references a member that is
        not present in the component value or whose value is malformed.
        For example, the identifier is "example-dict";key="c", and the
        value of the Example-Dict header field is a=1, b=2, which does not
        have the c value.
-/

/- RFC text (verbatim):
RFC 9110 5.6.2:
       token          = 1*tchar

       tchar          = "!" / "#" / "$" / "%" / "&" / "'" / "*"
                      / "+" / "-" / "." / "^" / "_" / "`" / "|" / "~"
                      / DIGIT / ALPHA
                      ; any VCHAR, except delimiters

RFC 9110 5.1:
  5.1.  Field Names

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

/- RFC text (verbatim):
RFC 9651 4.1.1.3:
  4.1.1.3.  Serializing a Key

     Given a key as input_key, return an ASCII string suitable for use in
     an HTTP field value.

     1.  Convert input_key into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If input_key contains characters not in lcalpha, DIGIT, "_", "-",
         ".", or "*", fail serialization.

     3.  If the first character of input_key is not lcalpha or "*", fail
         serialization.

     4.  Let output be an empty string.

     5.  Append input_key to output.

     6.  Return output.
-/

/- RFC text (verbatim):
RFC 9421 2.5:
     signature-base = *( signature-base-line LF ) signature-params-line
     signature-base-line = component-identifier ":" SP
         ( derived-component-value / *field-content )
         ; no obs-fold nor obs-text
     component-identifier = component-name parameters
     component-name = sf-string
     derived-component-value = *( VCHAR / SP )
     signature-params-line = DQUOTE "@signature-params" DQUOTE
          ":" SP inner-list
-/

/- RFC text (verbatim):
RFC 9421 2.2:
     Derived component names MUST start with the "at" (@) character.  This
     differentiates derived component names from HTTP field names, which
     cannot contain the @ character as per Section 5.1 of [HTTP].
     Processors of HTTP message signatures MUST treat derived component
     names separately from field names, as discussed in Section 7.5.1.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     The component name for an HTTP field is the lowercased form of its
     field name as defined in Section 5.1 of [HTTP].  While HTTP field
     names are case insensitive, implementations MUST use lowercased field
     names (e.g., content-type, date, etag) when using them as component
     names.
-/

/- RFC text (verbatim):
RFC 9651 4.1.6:
  4.1.6.  Serializing a String

     Given a String as input_string, return an ASCII string suitable for
     use in an HTTP field value.

     1.  Convert input_string into a sequence of ASCII characters; if
         conversion fails, fail serialization.

     2.  If input_string contains characters in the range %x00-1f or %x7f-
         ff (i.e., not in VCHAR or SP), fail serialization.

     3.  Let output be the string DQUOTE.

     4.  For each character char in input_string:

         1.  If char is "\" or DQUOTE:

             1.  Append "\" to output.

         2.  Append char to output.

     5.  Append DQUOTE to output.

     6.  Return output.

RFC 9421 2.5:
     Component identifiers are serialized using the strict serialization
     rules defined by [STRUCTURED-FIELDS], Section 4.  The component
     identifier has a component name, which is a String Item value
     serialized using the sf-string ABNF rule.  The component identifier
     MAY also include defined parameters that are serialized using the
     parameters ABNF rule.  The signature parameters line defined in
     Section 2.3 follows this same pattern, but the component identifier
     is a String Item with a fixed value and no parameters, and the
     component value is always an Inner List with optional parameters.
-/

/- RFC text (verbatim):
RFC 9421 2.1:
     Any HTTP field component identifiers MAY have the following
     parameters in specific circumstances, each described in detail in
     their own sections:

     sf  A Boolean flag indicating that the component value is serialized
        using strict encoding of the Structured Field value
        (Section 2.1.1).

     key  A String parameter used to select a single member value from a
        Dictionary Structured Field (Section 2.1.2).

     bs  A Boolean flag indicating that individual field values are
        encoded using Byte Sequence data structures before being combined
        into the component value (Section 2.1.3).

     req  A Boolean flag for signed responses indicating that the
        component value is derived from the request that triggered this
        response message and not from the response message directly.  Note
        that this parameter can also be applied to any derived component
        identifiers that target the request (Section 2.4).

     tr  A Boolean flag indicating that the field value is taken from the
        trailers of the message as defined in Section 6.5 of [HTTP].  If
        this flag is absent, the field value is taken from the header
        fields of the message as defined in Section 6.3 of [HTTP]
        (Section 2.1.4).
-/

/- RFC text (verbatim):
RFC 9421 2.5:
     Component identifiers are serialized using the strict serialization
     rules defined by [STRUCTURED-FIELDS], Section 4.  The component
     identifier has a component name, which is a String Item value
     serialized using the sf-string ABNF rule.  The component identifier
     MAY also include defined parameters that are serialized using the
     parameters ABNF rule.  The signature parameters line defined in
     Section 2.3 follows this same pattern, but the component identifier
     is a String Item with a fixed value and no parameters, and the
     component value is always an Inner List with optional parameters.

     Note that this means the serialization of the component name itself
     is encased in double quotes, with parameters following as a
     semicolon-separated list, such as "cache-control", "@authority",
     "@signature-params", or "example-dictionary";key="foo".

RFC 9651 4.1.1.2:
  4.1.1.2.  Serializing Parameters

     Given an ordered Dictionary as input_parameters (each member having a
     param_key and a param_value), return an ASCII string suitable for use
     in an HTTP field value.

     1.  Let output be an empty string.

     2.  For each param_key with a value of param_value in
         input_parameters:

         1.  Append ";" to output.

         2.  Append the result of running Serializing a Key
             (Section 4.1.1.3) with param_key to output.

         3.  If param_value is not Boolean true:

             1.  Append "=" to output.

             2.  Append the result of running Serializing a bare Item
                 (Section 4.1.3.1) with param_value to output.

     3.  Return output.
-/

/- RFC text (verbatim):
RFC 9421 2.5:
     Component identifiers are serialized using the strict serialization
     rules defined by [STRUCTURED-FIELDS], Section 4.  The component
     identifier has a component name, which is a String Item value
     serialized using the sf-string ABNF rule.  The component identifier
     MAY also include defined parameters that are serialized using the
     parameters ABNF rule.  The signature parameters line defined in
     Section 2.3 follows this same pattern, but the component identifier
     is a String Item with a fixed value and no parameters, and the
     component value is always an Inner List with optional parameters.

     Note that this means the serialization of the component name itself
     is encased in double quotes, with parameters following as a
     semicolon-separated list, such as "cache-control", "@authority",
     "@signature-params", or "example-dictionary";key="foo".

RFC 9421 2.5:
         2.1.  If the component identifier (including its parameters) has
               already been added to the signature base, produce an error.

         2.2.  Append the component identifier for the covered component
               serialized according to the component-identifier ABNF rule.
               Note that this serialization places the component name in
               double quotes and appends any parameters outside of the
               quotes.
-/
