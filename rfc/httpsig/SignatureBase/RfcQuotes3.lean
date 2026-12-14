module

/-! Verbatim RFC quotes for `SignatureBase` (part 3). -/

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

/- RFC text (verbatim):
RFC 9421 2.1.1:
     If the application does not know the type of the field or does not
     know how to serialize the type of the field, the use of this flag
     will produce an error.  As a consequence, the signer can only
     reliably sign fields using this flag when the verifier's system knows
     the type as well.
-/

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
