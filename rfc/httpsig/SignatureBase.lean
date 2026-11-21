module

public import StructuredFields
public import SignatureBase.Query

@[expose] public section

namespace SignatureBase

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
/-- The octets of each field line as HTTP field parsing delivers them. An
    HTTP/1.1 line may still hold obsolete folding; `unfold` removes it. -/
abbrev FieldLines := List (String × List UInt8)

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
inductive QueryFormat where
  | uninterpreted | form
  deriving Repr, DecidableEq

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
/-- Request context from HTTP, including the reconstructed target URI and the
    separately available components. The port contains its original digits,
    including any leading zeros. The query format records whether the query
    portion uses HTML form parameters under RFC 9421 §2.2.8. -/
structure Request where
  method : String
  targetUri : Option String := none
  host : Option String := none
  port : Option String := none
  scheme : Option String := none
  requestTarget : Option String := none
  path : Option String := none
  query : Option String := none
  queryFormat : QueryFormat := .uninterpreted
  deriving Repr, DecidableEq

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
inductive Control where
  | request (request : Request)
  | response (status : Nat)
  deriving Repr, DecidableEq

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
structure Message where
  control : Control
  headers : FieldLines := []
  trailers : FieldLines := []
  deriving Repr, DecidableEq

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
structure Context where
  target : Message
  relatedRequest : Option Message := none
  deriving Repr, DecidableEq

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
inductive ComponentParam where
  | sf | key (key : String) | bs | tr | req | name (name : String)
  deriving Repr, DecidableEq, BEq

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
structure Component where
  name : String
  params : List ComponentParam := []
  deriving Repr, DecidableEq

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
structure Input where
  components : List Component
  metadata : List (String × StructuredFields.Bare) := []
  deriving Repr, DecidableEq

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
inductive Error where
  | invalidComponent | duplicateComponent | invalidMetadata | unavailable
  | invalidValue | invalidLabel | duplicateLabel | mismatchedLabels | malformedField
  deriving Repr, DecidableEq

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
def tchar (c : Char) : Bool :=
  (c.isAlpha && c.toNat < 128) || c.isDigit || "!#$%&'*+-.^`_|~".contains c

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
def sfKey (s : String) : Bool :=
  (StructuredFields.serializeKey s.toList).isSome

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
def printable (c : Char) : Bool := 32 ≤ c.toNat && c.toNat ≤ 126

/- RFC text (verbatim):
RFC 9421 2.2:
     Derived component names MUST start with the "at" (@) character.  This
     differentiates derived component names from HTTP field names, which
     cannot contain the @ character as per Section 5.1 of [HTTP].
     Processors of HTTP message signatures MUST treat derived component
     names separately from field names, as discussed in Section 7.5.1.
-/
def derivedName (name : String) : Bool := name.toList.head? == some '@'

/- RFC text (verbatim):
RFC 9421 2.1:
     The component name for an HTTP field is the lowercased form of its
     field name as defined in Section 5.1 of [HTTP].  While HTTP field
     names are case insensitive, implementations MUST use lowercased field
     names (e.g., content-type, date, etag) when using them as component
     names.
-/
def lowercase (s : String) : String :=
  String.ofList (s.toList.map StructuredFields.lowerASCII)

/- States no RFC rule: joins strings with a separator. -/
def joinWith (separator : String) (values : List String) : String :=
  String.ofList (separator.toList.intercalate (values.map String.toList))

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
def sfString (s : String) : String :=
  "\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '"' || c == '\\' then ['\\', c] else [c]) ++ "\""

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
def paramName : ComponentParam → String
  | .sf => "sf" | .key _ => "key" | .bs => "bs" | .tr => "tr" | .req => "req"
  | .name _ => "name"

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
def renderParam : ComponentParam → String
  | .key k => ";key=" ++ sfString k
  | .name n => ";name=" ++ sfString n
  | p => ";" ++ paramName p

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
def renderComponent (c : Component) : String :=
  sfString c.name ++ joinWith "" (c.params.map renderParam)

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
def metadataValueValid (name : String) (value : StructuredFields.Bare) : Bool :=
  let definedType := if ["created", "expires"].contains name then
      match value with | .integer _ => true | _ => false
    else if ["nonce", "alg", "keyid", "tag"].contains name then
      match value with | .string _ => true | _ => false
    else true
  definedType && (StructuredFields.serializeBare value).isSome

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
def parameterLineValue (input : Input) : String :=
  "(" ++ joinWith " " (input.components.map renderComponent) ++ ")" ++
    String.ofList ((StructuredFields.serializeParameters
      (input.metadata.map fun (k, v) => (k.toList, v))).getD [])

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
def sameComponent (a b : Component) : Bool :=
  a.name == b.name && a.params.length == b.params.length &&
    a.params.all (fun p => b.params.contains p)

/- RFC text (verbatim):
RFC 9421 2.1.2:
     If a given field is known by the application to be a Dictionary
     Structured Field, an individual member in the value of that
     Dictionary is identified by using the parameter key and the
     Dictionary member key as a String value.
-/
def dictionaryKey (c : Component) : Option String :=
  c.params.findSome? (fun p => match p with | .key k => some k | _ => none)

/- RFC text (verbatim):
RFC 9421 2.1.2:
     Each parameterized key for a given field MUST NOT appear more than
     once in the signature base.  Parameterized keys MAY appear in any
     order in the signature base, regardless of the order they occur in
     the source Dictionary.
-/
def sameDictionaryMember (a b : Component) : Bool :=
  a.name == b.name && a.params.contains .req == b.params.contains .req &&
    a.params.contains .tr == b.params.contains .tr &&
    (dictionaryKey a).isSome && dictionaryKey a == dictionaryKey b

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
def uniqueComponents : List Component → Bool
  | [] => true
  | c :: cs => !(cs.any (fun d => sameComponent c d || sameDictionaryMember c d)) &&
      uniqueComponents cs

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
def validateComponent (component : Component) : Bool := Id.run do
  let name := component.name
  let params := component.params
  let names := params.map paramName
  if !(names.eraseDups.length == names.length) then return false
  if derivedName name then
    if name == "@query-param" then
      return names.contains "name" && params.all (fun p =>
        match p with
        | .req => true
        | .name n => n.toList.all printable
        | _ => false)
    return ["@method", "@target-uri", "@authority", "@scheme",
      "@request-target", "@path", "@query", "@status"].contains name &&
      params.all (fun p => p == .req) && !(name == "@status" && names.contains "req")
  if name.toList.isEmpty || !(name.toList.all tchar) || name != lowercase name then return false
  if names.contains "name" then return false
  if names.contains "bs" && (names.contains "sf" || names.contains "key") then return false
  return params.all (fun p => match p with | .key k => sfKey k | _ => true)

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
def validateInput (input : Input) : Except Error Unit := do
  if !(input.components.all validateComponent) then throw .invalidComponent
  if !(uniqueComponents input.components) then throw .duplicateComponent
  let keys := input.metadata.map Prod.fst
  if keys.eraseDups.length != keys.length ||
      !(input.metadata.all (fun (k, v) => sfKey k && metadataValueValid k v)) then
    throw .invalidMetadata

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
def trimOWS (line : List UInt8) : List UInt8 :=
  let ows := fun b : UInt8 => b == 32 || b == 9
  ((line.dropWhile ows).reverse.dropWhile ows).reverse

/- RFC text (verbatim):
RFC 9110 5.6.3:
       OWS            = *( SP / HTAB )
                      ; optional whitespace
-/
def isOWS (b : UInt8) : Bool := b == 32 || b == 9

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
/-- Whether CR is followed by LF and at least one SP or HTAB, the `CRLF RWS`
    of `obs-fold = OWS CRLF RWS` (RFC 9112 §5.2). -/
def foldFollows : List UInt8 → Bool
  | lineFeed :: next :: _ => lineFeed == 10 && isOWS next
  | _ => false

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
/-- The octets before the run of SP and HTAB that ends `text`. -/
def withoutTrailingOWS (text : List UInt8) : List UInt8 :=
  (text.reverse.dropWhile isOWS).reverse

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
/-- RFC 9421 §2.1 step 3 and §2.1.3 step 3.2: "Remove any obsolete line
    folding within the line, and replace it with a single space". A fold is
    `OWS CRLF RWS` (RFC 9112 §5.2), so the SP and HTAB octets before the CRLF
    are part of it. Each step handles the text up to the next CR; a CR that
    starts no fold is kept. Every step that continues consumes a CR, so the
    line's length is enough `steps`. -/
def unfoldWithin : Nat → List UInt8 → List UInt8
  | 0, line => line
  | steps + 1, line =>
    let text := line.takeWhile (· != 13)
    match line.dropWhile (· != 13) with
    | [] => text
    | cr :: tail =>
      if foldFollows tail then
        withoutTrailingOWS text ++ 32 :: unfoldWithin steps ((tail.drop 1).dropWhile isOWS)
      else text ++ cr :: unfoldWithin steps tail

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
/-- One field line with every obsolete fold replaced by a single SP. -/
def unfold (line : List UInt8) : List UInt8 := unfoldWithin line.length line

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
/-- RFC 9421 §2.1 steps 1 to 3: the occurrences of the named field in order,
    each stripped of leading and trailing whitespace and then unfolded. -/
def fieldLines (message : Message) (name : String) (trailer : Bool) : List (List UInt8) :=
  let fields := if trailer then message.trailers else message.headers
  fields.filterMap fun (key, value) =>
    if lowercase key == name then some (unfold (trimOWS value)) else none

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
def asciiOctets (bytes : List UInt8) : Option String :=
  if bytes.all (fun b => b == 9 || (32 ≤ b && b ≤ 126)) then
    some (String.ofList (bytes.map fun b => Char.ofNat b.toNat))
  else none

/- RFC text (verbatim):
RFC 9421 2.1.3:
     If this parameter is included with a component identifier, the
     component value MUST be calculated using the following algorithm:

     1.  Let the input be the ordered set of values for a field, in the
         order they appear in the message.

     2.  Create an empty List for accumulating processed field values.

     3.  For each field value in the set:

         3.1.  Strip leading and trailing whitespace from the field value.
               Note that since HTTP field values are not allowed to
               contain leading and trailing whitespace, this would be a
               no-op in a compliant implementation.

         3.2.  Remove any obsolete line folding within the line, and
               replace it with a single space (" "), as discussed in
               Section 5.2 of [HTTP/1.1].  Note that this behavior is
               specific to [HTTP/1.1] and does not apply to other versions
               of the HTTP specification.

         3.3.  Encode the bytes of the resulting field value as a Byte
               Sequence.  Note that most fields are restricted to ASCII
               characters, but other octets could be included in the value
               in some implementations.

         3.4.  Add the Byte Sequence to the List accumulator.

     4.  The intermediate result is a List of Byte Sequence values.

     5.  Follow the strict serialization of a List as described in
         Section 4.1.1 of [STRUCTURED-FIELDS], and return this output.

RFC 9651 4.1.8:
  4.1.8.  Serializing a Byte Sequence

     Given a Byte Sequence as input_bytes, return an ASCII string suitable
     for use in an HTTP field value.

     1.  If input_bytes is not a sequence of bytes, fail serialization.

     2.  Let output be an empty string.

     3.  Append ":" to output.

     4.  Append the result of base64-encoding input_bytes as per
         [RFC4648], Section 4, taking account of the requirements below.

     5.  Append ":" to output.

     6.  Return output.

     The encoded data is required to be padded with "=", as per [RFC4648],
     Section 3.2.

     Likewise, encoded data SHOULD have pad bits set to zero, as per
     [RFC4648], Section 3.5, unless it is not possible to do so due to
     implementation constraints.
-/
def byteSequence (bytes : List UInt8) : String :=
  ":" ++ String.ofList (StructuredFields.encode64 bytes) ++ ":"

/- RFC text (verbatim):
RFC 9421 2.1.1:
     If the value of an HTTP field is known by the application to be a
     Structured Field type (as defined in [STRUCTURED-FIELDS] or its
     extensions or updates) and the expected type of the Structured Field
     is known, the signer MAY include the sf parameter in the component
     identifier.  If this parameter is included with a component
     identifier, the HTTP field value MUST be serialized using the formal
     serialization rules specified in Section 4 of [STRUCTURED-FIELDS] (or
     the applicable formal serialization section of its extensions or
     updates) applicable to the type of the HTTP field.  Note that this
     process will replace any optional internal whitespace with a single
     space character, among other potential transformations of the value.

     If multiple field values occur within a message, these values MUST be
     combined into a single List or Dictionary structure before
     serialization.

     If the application does not know the type of the field or does not
     know how to serialize the type of the field, the use of this flag
     will produce an error.  As a consequence, the signer can only
     reliably sign fields using this flag when the verifier's system knows
     the type as well.

RFC 9421 2.1.2:
     If multiple field values occur within a message, these values MUST be
     combined into a single Dictionary structure before serialization.

     An individual member value of a Dictionary Structured Field is
     canonicalized by applying the serialization algorithm described in
     Section 4.1.2 of [STRUCTURED-FIELDS] on the member_value and its
     parameters, not including the Dictionary key itself.  Specifically,
     the value is serialized as an Item or Inner List (the two possible
     values of a Dictionary member), with all parameters and possible
     subfields serialized using the strict serialization rules defined in
     Section 4 of [STRUCTURED-FIELDS] (or the applicable section of its
     extensions or updates).

     Each parameterized key for a given field MUST NOT appear more than
     once in the signature base.  Parameterized keys MAY appear in any
     order in the signature base, regardless of the order they occur in
     the source Dictionary.

     If a Dictionary key is named as a covered component but it does not
     occur in the Dictionary, this MUST cause an error in the signature
     base generation.
-/
/-- The Structured Field boundary accepts the field name and the trimmed octets
    of each occurrence in wire order. It yields strict serialization of the
    entire combined field, or of its named Dictionary member, respectively.
    A parser or type-lookup failure is represented by `none`. -/
structure StructuredFields where
  canonical : String → List (List UInt8) → Option String
  member : String → String → List (List UInt8) → Option String

/- RFC text (verbatim):
RFC 9421 2.1.1:
     If the application does not know the type of the field or does not
     know how to serialize the type of the field, the use of this flag
     will produce an error.  As a consequence, the signer can only
     reliably sign fields using this flag when the verifier's system knows
     the type as well.
-/
def noStructuredFields : StructuredFields := ⟨fun _ _ => none, fun _ _ _ => none⟩

/- RFC text (verbatim):
RFC 9421 2.1.1:
     If the value of an HTTP field is known by the application to be a
     Structured Field type (as defined in [STRUCTURED-FIELDS] or its
     extensions or updates) and the expected type of the Structured Field
     is known, the signer MAY include the sf parameter in the component
     identifier.  If this parameter is included with a component
     identifier, the HTTP field value MUST be serialized using the formal
     serialization rules specified in Section 4 of [STRUCTURED-FIELDS] (or
     the applicable formal serialization section of its extensions or
     updates) applicable to the type of the HTTP field.  Note that this
     process will replace any optional internal whitespace with a single
     space character, among other potential transformations of the value.

     If multiple field values occur within a message, these values MUST be
     combined into a single List or Dictionary structure before
     serialization.

RFC 9421 2.1.2:
     If multiple field values occur within a message, these values MUST be
     combined into a single Dictionary structure before serialization.

     An individual member value of a Dictionary Structured Field is
     canonicalized by applying the serialization algorithm described in
     Section 4.1.2 of [STRUCTURED-FIELDS] on the member_value and its
     parameters, not including the Dictionary key itself.  Specifically,
     the value is serialized as an Item or Inner List (the two possible
     values of a Dictionary member), with all parameters and possible
     subfields serialized using the strict serialization rules defined in
     Section 4 of [STRUCTURED-FIELDS] (or the applicable section of its
     extensions or updates).

     Each parameterized key for a given field MUST NOT appear more than
     once in the signature base.  Parameterized keys MAY appear in any
     order in the signature base, regardless of the order they occur in
     the source Dictionary.

     If a Dictionary key is named as a covered component but it does not
     occur in the Dictionary, this MUST cause an error in the signature
     base generation.
-/
def structuredFields (kind : String → Option StructuredFields.Kind) : StructuredFields where
  canonical name values := do
    let kind ← kind name
    let field ← StructuredFields.parseBytes kind ([44, 32].intercalate values)
    String.ofList <$> StructuredFields.serialize field
  member name key values := do
    let some .dictionary := kind name | none
    let .dictionary entries ← StructuredFields.parseBytes .dictionary ([44, 32].intercalate values)
      | none
    let value ← StructuredFields.byKey entries key.toList
    String.ofList <$> StructuredFields.serializeMember value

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

     Unless overridden by additional parameters and rules, HTTP field
     values MUST be combined into a single value as defined in Section 5.2
     of [HTTP] to create the component value.  Specifically, HTTP fields
     sent as multiple fields MUST be combined by concatenating the values
     using a single comma and a single space as a separator ("," + " ").
     Note that intermediaries are allowed to combine values of HTTP fields
     with any amount of whitespace between the commas, and if this
     behavior is not accounted for by the verifier, the signature can
     fail, since the signer and verifier will see a different component
     value in their respective signature bases.  For robustness, it is
     RECOMMENDED that signed messages include only a single instance of
     any field covered under the signature, particularly with the value
     for any list-based fields serialized using the algorithm below.  This
     approach increases the chances of the field value remaining untouched
     through intermediaries.  Where that approach is not possible and
     multiple instances of a field need to be sent separately, it is
     RECOMMENDED that signers and verifiers process any list-based fields
     taking all individual field values and combining them based on the
     strict algorithm below, to counter possible intermediary behavior.
     When the field in question is a Structured Field of type List or
     Dictionary, this effect can be accomplished more directly by
     requiring the strict Structured Field serialization of the field
     value, as described in Section 2.1.1.

     Note that some HTTP fields, such as Set-Cookie [COOKIE], do not
     follow a syntax that allows for the combination of field values in
     this manner (such that the combined output is unambiguous from
     multiple inputs).  Even though the component value is never parsed by
     the message signature process and is used only as part of the
     signature base (Section 2.5), caution needs to be taken when
     including such fields in signatures, since the combined value could
     be ambiguous.  The bs parameter, as described in Section 2.1.3,
     provides a method for wrapping such problematic fields.  See
     Section 7.5.6 for more discussion regarding this issue.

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

RFC 9421 2.1.1:
     If the value of an HTTP field is known by the application to be a
     Structured Field type (as defined in [STRUCTURED-FIELDS] or its
     extensions or updates) and the expected type of the Structured Field
     is known, the signer MAY include the sf parameter in the component
     identifier.  If this parameter is included with a component
     identifier, the HTTP field value MUST be serialized using the formal
     serialization rules specified in Section 4 of [STRUCTURED-FIELDS] (or
     the applicable formal serialization section of its extensions or
     updates) applicable to the type of the HTTP field.  Note that this
     process will replace any optional internal whitespace with a single
     space character, among other potential transformations of the value.

     If multiple field values occur within a message, these values MUST be
     combined into a single List or Dictionary structure before
     serialization.

RFC 9421 2.1.2:
     If multiple field values occur within a message, these values MUST be
     combined into a single Dictionary structure before serialization.

     An individual member value of a Dictionary Structured Field is
     canonicalized by applying the serialization algorithm described in
     Section 4.1.2 of [STRUCTURED-FIELDS] on the member_value and its
     parameters, not including the Dictionary key itself.  Specifically,
     the value is serialized as an Item or Inner List (the two possible
     values of a Dictionary member), with all parameters and possible
     subfields serialized using the strict serialization rules defined in
     Section 4 of [STRUCTURED-FIELDS] (or the applicable section of its
     extensions or updates).

     Each parameterized key for a given field MUST NOT appear more than
     once in the signature base.  Parameterized keys MAY appear in any
     order in the signature base, regardless of the order they occur in
     the source Dictionary.

     If a Dictionary key is named as a covered component but it does not
     occur in the Dictionary, this MUST cause an error in the signature
     base generation.

RFC 9421 2.1.3:
     If this parameter is included with a component identifier, the
     component value MUST be calculated using the following algorithm:

     1.  Let the input be the ordered set of values for a field, in the
         order they appear in the message.

     2.  Create an empty List for accumulating processed field values.

     3.  For each field value in the set:

         3.1.  Strip leading and trailing whitespace from the field value.
               Note that since HTTP field values are not allowed to
               contain leading and trailing whitespace, this would be a
               no-op in a compliant implementation.

         3.2.  Remove any obsolete line folding within the line, and
               replace it with a single space (" "), as discussed in
               Section 5.2 of [HTTP/1.1].  Note that this behavior is
               specific to [HTTP/1.1] and does not apply to other versions
               of the HTTP specification.

         3.3.  Encode the bytes of the resulting field value as a Byte
               Sequence.  Note that most fields are restricted to ASCII
               characters, but other octets could be included in the value
               in some implementations.

         3.4.  Add the Byte Sequence to the List accumulator.

     4.  The intermediate result is a List of Byte Sequence values.

     5.  Follow the strict serialization of a List as described in
         Section 4.1.1 of [STRUCTURED-FIELDS], and return this output.
-/
def fieldValue (sf : StructuredFields) (message : Message) (c : Component) : Option String :=
  let values := fieldLines message c.name (c.params.contains .tr)
  if values.isEmpty then none
  else match dictionaryKey c with
    | some k => sf.member c.name k values
    | none =>
      if c.params.contains .sf then sf.canonical c.name values
      else if c.params.contains .bs then some (joinWith ", " (values.map byteSequence))
      else (values.mapM asciiOctets).map (joinWith ", ")

/- RFC text (verbatim):
RFC 9421 2.2.3:
  2.2.3.  Authority

     The @authority derived component refers to the authority component of
     the target URI of the HTTP request message, as defined in [HTTP],
     Section 7.2.  In HTTP/1.1, this is usually conveyed using the Host
     header field, while in HTTP/2 and HTTP/3 it is conveyed using the
     :authority pseudo-header.  The value is the fully qualified authority
     component of the request, comprised of the host and, optionally, port
     of the request target, as a string.  The component value MUST be
     normalized according to the rules provided in [HTTP], Section 4.2.3.
     Namely, the hostname is normalized to lowercase, and the default port
     is omitted.

     For example, the following request message:

     POST /path?param=value HTTP/1.1
     Host: www.example.com

     would result in the following @authority component value:

     www.example.com

     and the following signature base line:

     "@authority": www.example.com

     The @authority derived component SHOULD be used instead of signing
     the Host header field directly.  See Section 7.2.4.
-/
/-- RFC 9421 §2.2.3 lowercases the host and omits the default port. The
    significant digits determine whether a port is the scheme's default. -/
def authority (request : Request) : Option String := do
  let host ← request.host
  let scheme := request.scheme.map lowercase
  let suffix ← match request.port with
    | none => some ""
    | some port =>
        if !(port.toList.all StructuredFields.digits) then none else
        let significant := String.ofList (port.toList.dropWhile (· == '0'))
        some (if port = "" ∨ (scheme = some "http" ∧ significant = "80") ∨
          (scheme = some "https" ∧ significant = "443")
          then "" else ":" ++ port)
  return lowercase host ++ suffix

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
     mark (?) characters, equals sign (=) characters, or separating
     ampersand (&) characters.  Named query parameters with an empty
     valueString have an empty string as the component value.  Note that
     due to inconsistencies in implementations, some query parameter
     parsing libraries drop such empty values.

     If a query parameter is named as a covered component but it does not
     occur in the query parameters, this MUST cause an error in the
     signature base generation.

     For example, for the following request:

     GET /path?param=value&foo=bar&baz=batman&qux= HTTP/1.1
     Host: www.example.com

     Indicating the baz, qux, and param named query parameters would
     result in the following @query-param component values:

     _baz_: batman
-/
def queryValue (request : Request) (c : Component) : Option String := do
  if request.queryFormat ≠ .form then none else
  let name ← c.params.findSome? (fun p => match p with | .name n => some n | _ => none)
  let query ← request.query
  let pairs := encodedFormPairs query.toUTF8.toList
  match pairs.filter (fun pair => pair.1 == name) with
  | [(_, value)] => some value
  | _ => none

/- RFC text (verbatim):
RFC 9421 2.2.1:
  2.2.1.  Method

     The @method derived component refers to the HTTP method of a request
     message.  The component value is canonicalized by taking the value of
     the method as a string.  Note that the method name is case sensitive
     as per [HTTP], Section 9.1.  While conventionally standardized method
     names are uppercase [ASCII], no transformation to the input method
     value's case is performed.

     For example, the following request message:

     POST /path?param=value HTTP/1.1
     Host: www.example.com

     would result in the following @method component value:

     POST

     and the following signature base line:

     "@method": POST

RFC 9421 2.2.2:
  2.2.2.  Target URI

     The @target-uri derived component refers to the target URI of a
     request message.  The component value is the target URI of the
     request ([HTTP], Section 7.1), assembled from all available URI
     components, including the authority.

     For example, the following message sent over HTTPS:

     POST /path?param=value HTTP/1.1
     Host: www.example.com

     would result in the following @target-uri component value:

     https://www.example.com/path?param=value

     and the following signature base line:

     "@target-uri": https://www.example.com/path?param=value

RFC 9421 2.2.4:
  2.2.4.  Scheme

     The @scheme derived component refers to the scheme of the target URL
     of the HTTP request message.  The component value is the scheme as a
     lowercase string as defined in [HTTP], Section 4.2.  While the scheme
     itself is case insensitive, it MUST be normalized to lowercase for
     inclusion in the signature base.

     For example, the following request message sent over plain HTTP:

     POST /path?param=value HTTP/1.1
     Host: www.example.com

     would result in the following @scheme component value:

     http

     and the following signature base line:

     "@scheme": http

RFC 9421 2.2.5:
  2.2.5.  Request Target

     The @request-target derived component refers to the full request
     target of the HTTP request message, as defined in [HTTP],
     Section 7.1.  The component value of the request target can take
     different forms, depending on the type of request, as described
     below.

     For HTTP/1.1, the component value is equivalent to the request target
     portion of the request line.  However, this value is more difficult
     to reliably construct in other versions of HTTP.  Therefore, it is
     NOT RECOMMENDED that this component be used when versions of HTTP
     other than 1.1 might be in use.

     The origin form value is a combination of the absolute path and query
     components of the request URL.

     For example, the following request message:

     POST /path?param=value HTTP/1.1
     Host: www.example.com

     would result in the following @request-target component value:

     /path?param=value

     and the following signature base line:

     "@request-target": /path?param=value

     The following request to an HTTP proxy with the absolute-form value,
     containing the fully qualified target URI:

     GET https://www.example.com/path?param=value HTTP/1.1

     would result in the following @request-target component value:

     https://www.example.com/path?param=value

     and the following signature base line:

     "@request-target": https://www.example.com/path?param=value

     The following CONNECT request with an authority-form value,
     containing the host and port of the target:

     CONNECT www.example.com:80 HTTP/1.1
     Host: www.example.com

     would result in the following @request-target component value:

     www.example.com:80

     and the following signature base line:

     "@request-target": www.example.com:80

     The following OPTIONS request message with the asterisk-form value,
     containing a single asterisk (*) character:

     OPTIONS * HTTP/1.1
     Host: www.example.com

     would result in the following @request-target component value:

     *

     and the following signature base line:

     "@request-target": *

RFC 9421 2.2.6:
  2.2.6.  Path

     The @path derived component refers to the target path of the HTTP
     request message.  The component value is the absolute path of the
     request target defined by [URI], with no query component and no
     trailing question mark (?) character.  The value is normalized
     according to the rules provided in [HTTP], Section 4.2.3.  Namely, an
     empty path string is normalized as a single slash (/) character.
     Path components are represented by their values before decoding any
     percent-encoded octets, as described in the simple string comparison
     rules provided in Section 6.2.1 of [URI].

     For example, the following request message:

     GET /path?param=value HTTP/1.1
     Host: www.example.com

     would result in the following @path component value:

     /path

     and the following signature base line:

     "@path": /path

RFC 9421 2.2.7:
  2.2.7.  Query

     The @query derived component refers to the query component of the
     HTTP request message.  The component value is the entire normalized
     query string defined by [URI], including the leading ? character.
     The value is read using the simple string comparison rules provided
     in Section 6.2.1 of [URI].  Namely, percent-encoded octets are not
     decoded.

     For example, the following request message:

     GET /path?param=value&foo=bar&baz=bat%2Dman HTTP/1.1
     Host: www.example.com

     would result in the following @query component value:

     ?param=value&foo=bar&baz=bat%2Dman

     and the following signature base line:

     "@query": ?param=value&foo=bar&baz=bat%2Dman

     The following request message:

     POST /path?queryString HTTP/1.1
     Host: www.example.com

     would result in the following @query component value:

     ?queryString

     and the following signature base line:

     "@query": ?queryString

     Just like including an empty path component, the signer can include
     an empty query component to indicate that this component is not used
     in the message.  If the query string is absent from the request
     message, the component value is the leading ? character alone:

     ?

     resulting in the following signature base line:

     "@query": ?
-/
def requestValue (request : Request) (c : Component) : Option String :=
  match c.name with
  | "@method" => some request.method
  | "@target-uri" => request.targetUri
  | "@authority" => authority request
  | "@scheme" => request.scheme.map lowercase
  | "@request-target" => request.requestTarget
  | "@path" => request.path.map (fun p => if p.toList.isEmpty then "/" else p)
  | "@query" => some ("?" ++ request.query.getD "")
  | "@query-param" => queryValue request c
  | _ => none

/- RFC text (verbatim):
RFC 9421 2.2.9:
  2.2.9.  Status Code

     The @status derived component refers to the three-digit numeric HTTP
     status code of a response message as defined in [HTTP], Section 15.
     The component value is the serialized three-digit integer of the HTTP
     status code, with no descriptive text.

     For example, the following response message:

     HTTP/1.1 200 OK
     Date: Fri, 26 Mar 2010 00:05:00 GMT

     would result in the following @status component value:

     200

     and the following signature base line:

     "@status": 200

     The @status component identifier MUST NOT be used in a request
     message.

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
def derivedValue (message : Message) (c : Component) : Option String :=
  match message.control with
  | .request request => requestValue request c
  | .response status => if c.name == "@status" && 100 ≤ status && status ≤ 599
      then some (String.ofList (StructuredFields.natDigits status)) else none

/- RFC text (verbatim):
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

RFC 9421 2.5:
               *  If the component identifier contains the req parameter
                  and the target message is a request, produce an error.

               *  If the component identifier contains the req parameter
                  and the target message is a response, the context for
                  the component value is the related request message of
                  the target response message.  Otherwise, the context for
                  the component value is the target message.
-/
def selectMessage (context : Context) (c : Component) : Option Message :=
  if c.params.contains .req then
    match context.target.control, context.relatedRequest with
    | .response _, some request =>
      match request.control with | .request _ => some request | .response _ => none
    | _, _ => none
  else some context.target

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

RFC 9421 2:
     The component value associated with a component identifier is defined
     by the identifier itself.  Component values MUST NOT contain newline
     (\n) characters.  Some HTTP message components can undergo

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
def resolve (sf : StructuredFields) (context : Context) (c : Component) : Except Error String := do
  let some message := selectMessage context c | throw .unavailable
  let derived := derivedName c.name
  let some value := (if derived then derivedValue message c else fieldValue sf message c)
    | throw .unavailable
  if derived then
    if !(value.toList.all printable) || value.toList.head? == some ' ' ||
        value.toList.getLast? == some ' ' then
      throw .invalidValue
  else
    if !(value.toList.all fun c => c == '\t' || printable c) then throw .invalidValue
  return value

/- RFC text (verbatim):
RFC 9421 2.5:
     1.  Let the output be an empty string.

     2.  For each message component item in the covered components set (in
         order):

         2.1.  If the component identifier (including its parameters) has
               already been added to the signature base, produce an error.

         2.2.  Append the component identifier for the covered component
               serialized according to the component-identifier ABNF rule.
               Note that this serialization places the component name in
               double quotes and appends any parameters outside of the
               quotes.

         2.3.  Append a single colon (:).

         2.4.  Append a single space (" ").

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

         2.6.  Append the covered component's canonicalized component
               value.

         2.7.  Append a single newline (\n).
-/
/-- The ordered canonical message contribution for this signature. Changes to
    the HTTP context are observable only through this projection. -/
def project (sf : StructuredFields) (context : Context) (input : Input) :
    Except Error (List String) :=
  input.components.mapM (resolve sf context)

/- RFC text (verbatim):
RFC 9421 2.5:
     The output is the ordered set of bytes that form the signature base,
     which conforms to the following ABNF:

     signature-base = *( signature-base-line LF ) signature-params-line
     signature-base-line = component-identifier ":" SP
         ( derived-component-value / *field-content )
         ; no obs-fold nor obs-text
     component-identifier = component-name parameters
     component-name = sf-string
     derived-component-value = *( VCHAR / SP )
     signature-params-line = DQUOTE "@signature-params" DQUOTE
          ":" SP inner-list

RFC 9421 2.5:
     1.  Let the output be an empty string.

     2.  For each message component item in the covered components set (in
         order):

         2.1.  If the component identifier (including its parameters) has
               already been added to the signature base, produce an error.

         2.2.  Append the component identifier for the covered component
               serialized according to the component-identifier ABNF rule.
               Note that this serialization places the component name in
               double quotes and appends any parameters outside of the
               quotes.

         2.3.  Append a single colon (:).

         2.4.  Append a single space (" ").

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

         2.6.  Append the covered component's canonicalized component
               value.

         2.7.  Append a single newline (\n).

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
def lines (input : Input) (values : List String) : List (List Char) :=
  (input.components.zipWith (fun c v => (renderComponent c ++ ": " ++ v).toList) values) ++
    [("\"@signature-params\": " ++ parameterLineValue input).toList]

/- RFC text (verbatim):
RFC 9421 2.5:
  2.5.  Creating the Signature Base

     The signature base is an ASCII string [ASCII] containing the
     canonicalized HTTP message components covered by the signature.  The
     input to the signature base creation algorithm is the ordered set of
     covered component identifiers and their associated values, along with
     any additional signature parameters discussed in Section 2.3.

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

     The output is the ordered set of bytes that form the signature base,
     which conforms to the following ABNF:

     signature-base = *( signature-base-line LF ) signature-params-line
     signature-base-line = component-identifier ":" SP
         ( derived-component-value / *field-content )
         ; no obs-fold nor obs-text
     component-identifier = component-name parameters
     component-name = sf-string
     derived-component-value = *( VCHAR / SP )
     signature-params-line = DQUOTE "@signature-params" DQUOTE
          ":" SP inner-list

     To create the signature base, the signer or verifier concatenates
     entries for each component identifier in the signature's covered
     components (including their parameters) using the following
     algorithm.  All errors produced as described MUST fail the algorithm
     immediately, without outputting a signature base.

     1.  Let the output be an empty string.

     2.  For each message component item in the covered components set (in
         order):

         2.1.  If the component identifier (including its parameters) has
               already been added to the signature base, produce an error.

         2.2.  Append the component identifier for the covered component
               serialized according to the component-identifier ABNF rule.
               Note that this serialization places the component name in
               double quotes and appends any parameters outside of the
               quotes.

         2.3.  Append a single colon (:).

         2.4.  Append a single space (" ").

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

         2.6.  Append the covered component's canonicalized component
               value.

         2.7.  Append a single newline (\n).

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

     4.  Produce an error if the output string contains any non-ASCII
         characters [ASCII].

     5.  Return the output string.
-/
def signatureBase (sf : StructuredFields) (context : Context) (input : Input) :
    Except Error String :=
  match validateInput input, project sf context input with
  | .error e, _ | .ok _, .error e => .error e
  | .ok _, .ok values =>
    let payload := lines input values
    if payload.all (fun line => line.all (fun c => c.toNat < 128 && c != '\n')) then
      .ok (String.ofList (['\n'].intercalate payload))
    else .error .invalidValue

/-- All realizations of the same canonical projection have the same base.
    This includes changes to uncovered input and canonicalization collisions. -/
theorem projection_preserves_base (sf : StructuredFields) (a b : Context) (input : Input)
    (h : project sf a input = project sf b input) :
    signatureBase sf a input = signatureBase sf b input := by
  unfold signatureBase
  rw [h]

/-- A change outside all covered component resolutions preserves the base,
    even when unrelated headers, trailers, or derived request data differ. -/
theorem uncovered_changes_preserve_base (sf : StructuredFields) (a b : Context) (input : Input)
    (h : ∀ c ∈ input.components, resolve sf a c = resolve sf b c) :
    signatureBase sf a input = signatureBase sf b input := by
  apply projection_preserves_base
  unfold project
  generalize input.components = components at h ⊢
  induction components with
  | nil => rfl
  | cons c cs ih =>
    rw [List.mapM_cons, List.mapM_cons, h c (by simp), ih]
    intro d hd
    exact h d (by simp [hd])

theorem project_length (sf : StructuredFields) (context : Context) (input : Input)
    {values : List String} (h : project sf context input = .ok values) :
    values.length = input.components.length := by
  unfold project at h
  generalize input.components = components at h ⊢
  induction components generalizing values with
  | nil =>
    change Except.ok [] = Except.ok values at h
    simp [← Except.ok.inj h]
  | cons c cs ih =>
    rw [List.mapM_cons] at h
    cases hc : resolve sf context c with
    | error err => rw [hc] at h; contradiction
    | ok v =>
      cases hs : cs.mapM (resolve sf context) with
      | error err => rw [hc, hs] at h; contradiction
      | ok rest =>
        rw [hc, hs] at h
        change Except.ok (v :: rest) = Except.ok values at h
        simp [← Except.ok.inj h, ih hs]

private theorem recover_zip (cs : List Component) (a b : List String)
    (ha : a.length = cs.length) (hb : b.length = cs.length)
    (h : cs.zipWith (fun c v => (renderComponent c ++ ": " ++ v).toList) a =
      cs.zipWith (fun c v => (renderComponent c ++ ": " ++ v).toList) b) : a = b := by
  induction cs generalizing a b with
  | nil => simp_all
  | cons c cs ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp at ha hb
        simp only [List.zipWith_cons_cons, List.cons.injEq] at h
        have hv : x = y := by
          apply String.toList_injective
          simpa using h.1
        rw [hv, ih xs ys ha hb h.2]

private theorem base_success (sf : StructuredFields) (ctx : Context) (input : Input)
    (values : List String) (wire : String)
    (hp : project sf ctx input = .ok values)
    (hb : signatureBase sf ctx input = .ok wire) :
    wire.toList.splitOn '\n' = lines input values := by
  unfold signatureBase at hb
  cases hi : validateInput input with
  | error e => rw [hi] at hb; contradiction
  | ok u =>
    rw [hi, hp] at hb
    change (if (lines input values).all (fun line =>
        line.all (fun c => c.toNat < 128 && c != '\n')) then
      Except.ok (String.ofList (['\n'].intercalate (lines input values)))
      else Except.error Error.invalidValue) = .ok wire at hb
    split at hb
    · rename_i hvalid
      rw [← Except.ok.inj hb]
      rw [String.toList_ofList, List.splitOn_intercalate]
      · intro line hl hlf
        have hch := List.all_eq_true.mp (List.all_eq_true.mp hvalid line hl) '\n' hlf
        simp at hch
      · simp [lines]
    · contradiction

/-- For a fixed ordered Signature-Input, two successful bases are equal
    exactly when all covered canonical values are equal. -/
theorem successful_base_eq_iff (sf : StructuredFields) (a b : Context) (input : Input)
    (va vb : List String) (ba bb : String)
    (hpa : project sf a input = .ok va) (hpb : project sf b input = .ok vb)
    (hba : signatureBase sf a input = .ok ba) (hbb : signatureBase sf b input = .ok bb) :
    ba = bb ↔ va = vb := by
  constructor
  · intro h
    have ha := base_success sf a input va ba hpa hba
    have hb := base_success sf b input vb bb hpb hbb
    rw [h, hb] at ha
    unfold lines at ha
    exact recover_zip input.components va vb (project_length sf a input hpa)
      (project_length sf b input hpb) (List.append_cancel_right ha.symm)
  · intro h
    have hp : project sf a input = project sf b input := by rw [hpa, hpb, h]
    have hb := projection_preserves_base sf a b input hp
    rw [hba, hbb] at hb
    exact Except.ok.inj hb

/-- Successful output alone suffices to recover equality of the
    effective projections. -/
theorem successful_base_determines_projection (sf : StructuredFields) (a b : Context)
    (input : Input) (ba bb : String)
    (hba : signatureBase sf a input = .ok ba) (hbb : signatureBase sf b input = .ok bb) :
    ba = bb ↔ project sf a input = project sf b input := by
  have projectOk (ctx : Context) (wire : String)
      (hb : signatureBase sf ctx input = .ok wire) :
      ∃ vs, project sf ctx input = .ok vs := by
    unfold signatureBase at hb
    cases h : project sf ctx input with
    | ok vs => exact ⟨vs, rfl⟩
    | error err =>
      rw [h] at hb
      cases hv : validateInput input <;> rw [hv] at hb <;> contradiction
  obtain ⟨va, hpa⟩ := projectOk a ba hba
  obtain ⟨vb, hpb⟩ := projectOk b bb hbb
  rw [hpa, hpb, Except.ok.injEq]
  exact successful_base_eq_iff sf a b input va vb ba bb hpa hpb hba hbb

/-- Changing an effective covered value changes the wire base, assuming
    both sides can construct a base. The index is in coverage order. -/
theorem covered_value_changes_base (sf : StructuredFields) (a b : Context) (input : Input)
    (va vb : List String) (ba bb : String) (i : Nat)
    (hpa : project sf a input = .ok va) (hpb : project sf b input = .ok vb)
    (hba : signatureBase sf a input = .ok ba) (hbb : signatureBase sf b input = .ok bb)
    (changed : va[i]? ≠ vb[i]?) : ba ≠ bb := by
  intro h
  exact changed (congrArg (fun vs : List String => vs[i]?)
    ((successful_base_eq_iff sf a b input va vb ba bb hpa hpb hba hbb).mp h))

/- RFC text (verbatim):
RFC 9421 4.1:
  4.1.  The Signature-Input HTTP Field

     The Signature-Input field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more message signatures generated from components within the
     HTTP message.  Each member describes a single message signature.  The
     member's key is the label that uniquely identifies the message
     signature within the HTTP message.  The member's value is the covered
     components ordered set serialized as an Inner List, including all
     signature metadata parameters identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       created=1618884475;keyid="test-key-rsa-pss"

     To facilitate signature validation, the Signature-Input field value
-/
abbrev SignatureInputFields := List (List (String × Input))
/- RFC text (verbatim):
RFC 9421 4.2:
  4.2.  The Signature HTTP Field

     The Signature field is a Dictionary Structured Field (defined in
     Section 3.2 of [STRUCTURED-FIELDS]) containing one or more message
     signatures generated from the signature context of the target
     message.  The member's key is the label that uniquely identifies the
     message signature within the HTTP message.  The member's value is a
     Byte Sequence containing the signature value for the message
     signature identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature: sig1=:P0wLUszWQjoi54udOtydf9IWTfNhy+r53jGFj9XZuP4uKwxyJo\
       1RSHi+oEF1FuX6O29d+lbxwwBao1BAgadijW+7O/PyezlTnqAOVPWx9GlyntiCiHz\
-/
abbrev SignatureFields := List (List (String × List UInt8))

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static

RFC 9421 4.3:
  4.3.  Multiple Signatures

     Multiple distinct signatures MAY be included in a single message.
     Each distinct signature MUST have a unique label.  These multiple
     signatures could all be added by the same signer, or they could come
     from several different signers.  For example, a signer may include
     multiple signatures signing the same message components with
     different keys or algorithms to support verifiers with different
     capabilities, or a reverse proxy may include information about the
     client in fields when forwarding the request to a service host,
     including a signature over the client's original signature values.

     The following non-normative example starts with a signed request from
     the client.  A reverse proxy takes this request and validates the
     client's signature:
-/
/-- Apply this check to entries in the order supplied by all field lines,
    before generic Dictionary processing could overwrite a duplicate label. -/
def pairFields (inputs : SignatureInputFields) (signatures : SignatureFields) :
    Except Error (List (String × Input × List UInt8)) := do
  let inputs := inputs.flatten
  let signatures := signatures.flatten
  let inputLabels := inputs.map Prod.fst
  let signatureLabels := signatures.map Prod.fst
  if !(inputLabels.all sfKey && signatureLabels.all sfKey) then throw .invalidLabel
  if inputLabels.eraseDups.length != inputLabels.length ||
      signatureLabels.eraseDups.length != signatureLabels.length then throw .duplicateLabel
  if inputs.isEmpty || inputLabels.length != signatureLabels.length then throw .mismatchedLabels
  inputs.mapM fun (label, input) => do
    let some (_, signature) := signatures.find? (fun entry => entry.1 == label)
      | throw .mismatchedLabels
    validateInput input
    return (label, input, signature)

/- RFC text (verbatim):
RFC 9421 4.1:
  4.1.  The Signature-Input HTTP Field

     The Signature-Input field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more message signatures generated from components within the
     HTTP message.  Each member describes a single message signature.  The
     member's key is the label that uniquely identifies the message
     signature within the HTTP message.  The member's value is the covered
     components ordered set serialized as an Inner List, including all
     signature metadata parameters identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       created=1618884475;keyid="test-key-rsa-pss"

     To facilitate signature validation, the Signature-Input field value
-/
def renderSignatureInput (input : List (String × Input)) : String :=
  joinWith ", " (input.map fun (label, spec) => label ++ "=" ++ parameterLineValue spec)

/- RFC text (verbatim):
RFC 9421 4.2:
  4.2.  The Signature HTTP Field

     The Signature field is a Dictionary Structured Field (defined in
     Section 3.2 of [STRUCTURED-FIELDS]) containing one or more message
     signatures generated from the signature context of the target
     message.  The member's key is the label that uniquely identifies the
     message signature within the HTTP message.  The member's value is a
     Byte Sequence containing the signature value for the message
     signature identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature: sig1=:P0wLUszWQjoi54udOtydf9IWTfNhy+r53jGFj9XZuP4uKwxyJo\
       1RSHi+oEF1FuX6O29d+lbxwwBao1BAgadijW+7O/PyezlTnqAOVPWx9GlyntiCiHz\
-/
def renderSignature (signature : List (String × List UInt8)) : String :=
  joinWith ", " (signature.map fun (label, value) => label ++ "=" ++ byteSequence value)

/- RFC text (verbatim):
RFC 9421 2.5:
               *  If the component identifier has a parameter that is not
                  understood, produce an error.

               *  If the component identifier has parameters that are
                  mutually incompatible with one another, such as bs and
                  sf, produce an error.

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
def decodeComponentParam : StructuredFields.Key × StructuredFields.Bare →
    Except Error ComponentParam
  | (key, value) =>
    match String.ofList key, value with
    | "sf", .boolean true => .ok .sf
    | "bs", .boolean true => .ok .bs
    | "tr", .boolean true => .ok .tr
    | "req", .boolean true => .ok .req
    | "key", .string value => .ok (.key (String.ofList value))
    | "name", .string value => .ok (.name (String.ofList value))
    | _, _ => .error .invalidComponent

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
-/
def decodeComponent (item : StructuredFields.Item) : Except Error Component := do
  let .string name := item.bare | throw .invalidComponent
  return ⟨String.ofList name, ← item.parameters.mapM decodeComponentParam⟩

/- RFC text (verbatim):
RFC 9421 4.1:
  4.1.  The Signature-Input HTTP Field

     The Signature-Input field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more message signatures generated from components within the
     HTTP message.  Each member describes a single message signature.  The
     member's key is the label that uniquely identifies the message
     signature within the HTTP message.  The member's value is the covered
     components ordered set serialized as an Inner List, including all
     signature metadata parameters identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       created=1618884475;keyid="test-key-rsa-pss"

     To facilitate signature validation, the Signature-Input field value
-/
def decodeInput (member : StructuredFields.Member) : Except Error Input := do
  let .inner items params := member | throw .malformedField
  return ⟨← items.mapM decodeComponent, params.map fun (k, v) => (String.ofList k, v)⟩

/- RFC text (verbatim):
RFC 9421 4.2:
  4.2.  The Signature HTTP Field

     The Signature field is a Dictionary Structured Field (defined in
     Section 3.2 of [STRUCTURED-FIELDS]) containing one or more message
     signatures generated from the signature context of the target
     message.  The member's key is the label that uniquely identifies the
     message signature within the HTTP message.  The member's value is a
     Byte Sequence containing the signature value for the message
     signature identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature: sig1=:P0wLUszWQjoi54udOtydf9IWTfNhy+r53jGFj9XZuP4uKwxyJo\
       1RSHi+oEF1FuX6O29d+lbxwwBao1BAgadijW+7O/PyezlTnqAOVPWx9GlyntiCiHz\
-/
/-- RFC 9421 §4.2: "The member's value is a Byte Sequence". The section
    defines no parameters and does not make their presence an error (RFC 9651
    §2.3), so parameters on the Item do not affect the signature value. -/
def decodeSignature (member : StructuredFields.Member) : Except Error (List UInt8) :=
  match member with
  | .item ⟨.bytes value, _⟩ => .ok value
  | _ => .error .malformedField

/- RFC text (verbatim):
RFC 9421 4.1:
  4.1.  The Signature-Input HTTP Field

     The Signature-Input field is a Dictionary Structured Field (defined
     in Section 3.2 of [STRUCTURED-FIELDS]) containing the metadata for
     one or more message signatures generated from components within the
     HTTP message.  Each member describes a single message signature.  The
     member's key is the label that uniquely identifies the message
     signature within the HTTP message.  The member's value is the covered
     components ordered set serialized as an Inner List, including all
     signature metadata parameters identified by the label:

     NOTE: '\' line wrapping per RFC 8792

     Signature-Input: sig1=("@method" "@target-uri" "@authority" \
       "content-digest" "cache-control");\
       created=1618884475;keyid="test-key-rsa-pss"

     To facilitate signature validation, the Signature-Input field value

RFC 9651 4.2.2:
  4.2.2.  Parsing a Dictionary

     Given an ASCII string as input_string, return an ordered map whose
     values are (item_or_inner_list, parameters) tuples. input_string is
     modified to remove the parsed value.

     1.  Let dictionary be an empty, ordered map.

     2.  While input_string is not empty:

         1.   Let this_key be the result of running Parsing a Key
              (Section 4.2.3.3) with input_string.

         2.   If the first character of input_string is "=":

              1.  Consume the first character of input_string.

              2.  Let member be the result of running Parsing an Item or
                  Inner List (Section 4.2.1.1) with input_string.

         3.   Otherwise:

              1.  Let value be Boolean true.

              2.  Let parameters be the result of running Parsing
                  Parameters (Section 4.2.3.2) with input_string.

              3.  Let member be the tuple (value, parameters).

         4.   If dictionary already contains a key this_key (comparing
              character for character), overwrite its value with member.

         5.   Otherwise, append key this_key with value member to
              dictionary.

         6.   Discard any leading OWS characters from input_string.

         7.   If input_string is empty, return dictionary.

         8.   Consume the first character of input_string; if it is not
              ",", fail parsing.

         9.   Discard any leading OWS characters from input_string.

         10.  If input_string is empty, there is a trailing comma; fail
              parsing.

     3.  No structured data has been found; return dictionary (which is
         empty).

     Note that when duplicate Dictionary keys are encountered, all but the
     last instance are ignored.
-/
def decodeFieldLine (decode : StructuredFields.Member → Except Error α) (line : List UInt8) :
    Except Error (List (String × α)) := do
  let some str := asciiOctets (trimOWS line) | throw .malformedField
  let chars := str.toList
  if chars.isEmpty then return []
  let some entries := StructuredFields.commaSeparated StructuredFields.entry
    (fun acc entry => entry :: acc) (chars.length + 1) [] chars | throw .malformedField
  entries.reverse.mapM fun (label, member) => do
    return (String.ofList label, ← decode member)

/- RFC text (verbatim):
RFC 9651 4.2:
     When generating input_bytes, parsers MUST combine all field lines in
     the same section (header or trailer) that case-insensitively match
     the field name into one comma-separated field-value, as per
     Section 5.2 of [HTTP]; this assures that the entire field value is
     processed correctly.

RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
-/
/-- Combine the occurrences of one field name within one HTTP section
    before decoding its Dictionary. A present signature field has at least one member. -/
def decodeFieldSection (decode : StructuredFields.Member → Except Error α)
    (lines : List (List UInt8)) : Except Error (List (String × α)) := do
  if lines.isEmpty then return []
  let entries ← decodeFieldLine decode ([44, 32].intercalate (lines.map trimOWS))
  if entries.isEmpty then throw .malformedField
  return entries

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static

RFC 9421 4.3:
  4.3.  Multiple Signatures

     Multiple distinct signatures MAY be included in a single message.
     Each distinct signature MUST have a unique label.  These multiple
     signatures could all be added by the same signer, or they could come
     from several different signers.  For example, a signer may include
     multiple signatures signing the same message components with
     different keys or algorithms to support verifiers with different
     capabilities, or a reverse proxy may include information about the
     client in fields when forwarding the request to a service host,
     including a signature over the client's original signature values.

     The following non-normative example starts with a signed request from
     the client.  A reverse proxy takes this request and validates the
     client's signature:
-/
/-- Parse the header and trailer sections separately and enforce label
    uniqueness and pairing across the whole message. -/
def parseSignatureSections (headerInputs headerSignatures trailerInputs trailerSignatures : List (List UInt8)) :
    Except Error (List (String × Input × List UInt8)) := do
  let inputs ← decodeFieldSection decodeInput headerInputs
  let signatures ← decodeFieldSection decodeSignature headerSignatures
  let trailingInputs ← decodeFieldSection decodeInput trailerInputs
  let trailingSignatures ← decodeFieldSection decodeSignature trailerSignatures
  pairFields [inputs, trailingInputs] [signatures, trailingSignatures]

/- RFC text (verbatim):
RFC 9421 3.2:
  3.2.  Verifying a Signature

     Verification of an HTTP message signature is a process that takes as
     its input the signature context (including the target message,
     particularly its Signature and Signature-Input fields) and the
     requirements for the application.  The output of the verification is
     either a positive verification or an error.

     In order to verify a signature, a verifier MUST apply the following
     algorithm:

     1.  Parse the Signature and Signature-Input fields as described in
         Sections 4.1 and 4.2, and extract the signatures to be verified
         and their labels.

         1.1.  If there is more than one signature value present,
               determine which signature should be processed for this
               message based on the policy and configuration of the
               verifier.  If an applicable signature is not found, produce
               an error.

         1.2.  If the chosen Signature field value does not have a
               corresponding Signature-Input field value (i.e., one with
               the same label), produce an error.

     2.  Parse the values of the chosen Signature-Input field as a
         parameterized Inner List to get the ordered list of covered
         components and the signature parameters for the signature to be
         verified.

     3.  Parse the value of the corresponding Signature field to get the
         byte array value of the signature to be verified.

     4.  Examine the signature parameters to confirm that the signature
         meets the requirements described in this document, as well as any
         additional requirements defined by the application such as which
         message components are required to be covered by the signature
         (Section 3.2.1).

     5.  Determine the verification key material for this signature.  If
         the key material is known through external means such as static
-/
/-- Parse and pair signature fields supplied in one header section. -/
def parseSignatureFields (inputs signatures : List (List UInt8)) :
    Except Error (List (String × Input × List UInt8)) :=
  parseSignatureSections inputs signatures [] []

/- States no RFC rule: a list of component identifiers without parameters. -/
def plainComponents (names : List String) : List Component :=
  names.map fun name => ⟨name, []⟩

end SignatureBase
