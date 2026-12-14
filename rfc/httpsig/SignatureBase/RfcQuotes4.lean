module

/-! Verbatim RFC quotes for `SignatureBase` (part 4). -/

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
