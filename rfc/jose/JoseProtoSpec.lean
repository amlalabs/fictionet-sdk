module

public import CryptoSpec.Ed25519

@[expose] public section

open Aeneas.Std Wire

namespace JoseProtoSpec

/- States no RFC rule: the UTF-8 octets of a literal name or punctuation, the UTF8() of RFC 7515 1.1. -/
/-- UTF-8 of literal member names and fixed JSON punctuation. -/
def utf8 (s : String) : Bytes := s.toUTF8.data.toList.map (fun b => byte b.toNat)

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
def dot : Wire.Byte := 46#u8

/- States no RFC rule: the JOSE view of a decoded JSON value; the JSON grammar is in rfc/json. -/
/-- The JOSE projection of JSON values after unescaping. The number is its
exact decimal value. `bool` is the literal `true` or `false`. Mixed arrays,
objects and `null` project to `.other`. -/
inductive Value where
  | text (value : Bytes)
  | number (value : Rat)
  | texts (values : List Bytes)
  | bool (value : Bool)
  | other
  deriving DecidableEq

/- States no RFC rule: a JSON object as its member occurrences in order. -/
abbrev Object := List (Bytes × Value)

/- States no RFC rule: the value of the first occurrence of a member name. -/
def lookup (fieldName : Bytes) (members : Object) : Option Value :=
  (members.find? (fun member => member.1 == fieldName)).map Prod.snd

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
def NamesUnique (members : Object) : Prop := (members.map Prod.fst).Nodup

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
/-- The receiving choices in RFC 7515 §4, RFC 7519 §4 and RFC 7517 §4.
Producers require `NamesUnique` on the original members. -/
inductive DuplicatePolicy where
  | reject
  | last

/- RFC text (verbatim):
RFC 7515 4:
     properties of the JWS.  The Header Parameter names within the JOSE
     Header MUST be unique; JWS parsers MUST either reject JWSs with
     duplicate Header Parameter names or use a JSON parser that returns
     only the lexically last duplicate member name, as specified in
     Section 15.12 ("The JSON Object") of ECMAScript 5.1 [ECMAScript].
-/
def lastMembers : Object → Object
  | [] => []
  | field :: rest =>
    if rest.any (fun later => later.1 == field.1) then lastMembers rest
    else field :: lastMembers rest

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
def resolveMembers (policy : DuplicatePolicy) (members : Object) : Option Object :=
  match policy with
  | .reject => if (members.map Prod.fst).Nodup then some members else none
  | .last => some (lastMembers members)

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
/-- RFC 7515 §§4.1.9–4.1.10. A recipient that uses the media type treats a
value without a slash as having the `application/` prefix. -/
def mediaType (value : Bytes) : Bytes :=
  if (47#u8 : Wire.Byte) ∈ value then value else utf8 "application/" ++ value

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
/-- RFC 7515 §4.1.11 producer rules for `crit` in compact serialization,
where every header parameter is protected. `reserved` covers the JWS
parameters defined by RFC 7515 and JWA. -/
def CriticalProducer (reserved : Bytes → Prop) (members : Object) : Prop :=
  match lookup (utf8 "crit") members with
  | none => True
  | some (.texts names) => names ≠ [] ∧ names.Nodup ∧
      ∀ field ∈ names, ¬ reserved field ∧ lookup field members ≠ none
  | _ => False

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
/-- RFC 7515 §4.1.11 recipients must understand and process every named
extension. Recipients may additionally enforce `CriticalProducer`. -/
def CriticalRecipient (supports : Bytes → Prop) (members : Object) : Prop :=
  match lookup (utf8 "crit") members with
  | none => True
  | some (.texts names) => ∀ field ∈ names, supports field
  | _ => False

/- RFC text (verbatim):
RFC 7515 4.1.11:
     Producers MUST NOT use the empty list "[]" as the "crit"
     value.  Recipients MAY consider the JWS to be invalid if the critical
     list contains any Header Parameter names defined by this
     specification or [JWA] for use with JWS or if any other constraints
     on its use are violated.
-/
/-- The recipient's choice RFC 7515 §4.1.11 allows for a `crit` list that
breaks the producer rules: accept it, or consider the JWS invalid. With
`rejectViolations reserved`, a list naming a parameter in `reserved` (the
names RFC 7515 and JWA define for JWS), an empty list, a duplicate, or a
name absent from the header makes the JWS invalid (`CriticalProducer`). -/
inductive CriticalChoice where
  | acceptViolations
  | rejectViolations (reserved : Bytes → Prop)

/- States no RFC rule: applies a CriticalChoice to a header; the rule is quoted on CriticalChoice. -/
def CriticalChoice.Holds : CriticalChoice → Object → Prop
  | .acceptViolations, _ => True
  | .rejectViolations reserved, members => CriticalProducer reserved members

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
/-- RFC 7515 §§4.1.1 and 5.2 recipient requirements for the compact header.
The supplied algorithm predicate identifies understood algorithms. -/
def CompactHeader (algorithm supports : Bytes → Prop) (members : Object) : Prop :=
  NamesUnique members ∧
    (∃ alg, lookup (utf8 "alg") members = some (.text alg) ∧ algorithm alg) ∧
    CriticalRecipient supports members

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
/-- RFC 7519 §5.1 permits omission of `typ` and recommends uppercase `JWT`
when used to denote a JWT. The application interprets the optional value. -/
def TypRecommendation (members : Object) : Prop :=
  lookup (utf8 "typ") members = none ∨ lookup (utf8 "typ") members = some (.text (utf8 "JWT"))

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
structure Claims where
  iss : Option Bytes
  sub : Option Bytes
  aud : Option (List Bytes)
  exp : Option Rat
  nbf : Option Rat
  iat : Option Rat
  jti : Option Bytes
  deriving DecidableEq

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
def TextValue : Value → Option Bytes
  | .text s => some s
  | _ => none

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
def NumberValue : Value → Option Rat
  | .number n => some n
  | _ => none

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
def AudienceValue : Value → Option (List Bytes)
  | .text s => some [s]
  | .texts ss => some ss
  | _ => none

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
/-- Required shape of a present claim. Absence is allowed by RFC 7519 §4.1. -/
def OptionalClaim {α : Type} (view : Value → Option α) (member : Option Value)
    (claim : Option α) : Prop :=
  match member with
  | none => claim = none
  | some v => ∃ a, view v = some a ∧ claim = some a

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
def ClaimsGrammar (members : Object) (claims : Claims) : Prop :=
  NamesUnique members ∧
    OptionalClaim TextValue (lookup (utf8 "iss") members) claims.iss ∧
    OptionalClaim TextValue (lookup (utf8 "sub") members) claims.sub ∧
    OptionalClaim AudienceValue (lookup (utf8 "aud") members) claims.aud ∧
    OptionalClaim NumberValue (lookup (utf8 "exp") members) claims.exp ∧
    OptionalClaim NumberValue (lookup (utf8 "nbf") members) claims.nbf ∧
    OptionalClaim NumberValue (lookup (utf8 "iat") members) claims.iat ∧
    OptionalClaim TextValue (lookup (utf8 "jti") members) claims.jti

/- States no RFC rule: computes OptionalClaim. -/
def readOptional {α : Type} (view : Value → Option α) (member : Option Value) :
    Option (Option α) :=
  match member with
  | none => some none
  | some v => (view v).map some

/- States no RFC rule: computes ClaimsGrammar with duplicate refusal. -/
def readClaims (members : Object) : Option Claims := do
  if ¬ (members.map Prod.fst).Nodup then none else
    let iss ← readOptional TextValue (lookup (utf8 "iss") members)
    let sub ← readOptional TextValue (lookup (utf8 "sub") members)
    let aud ← readOptional AudienceValue (lookup (utf8 "aud") members)
    let exp ← readOptional NumberValue (lookup (utf8 "exp") members)
    let nbf ← readOptional NumberValue (lookup (utf8 "nbf") members)
    let iat ← readOptional NumberValue (lookup (utf8 "iat") members)
    let jti ← readOptional TextValue (lookup (utf8 "jti") members)
    some ⟨iss, sub, aud, exp, nbf, iat, jti⟩

/-! ### RFC 3986 URI

The collected ABNF of RFC 3986 Appendix A, production by production. ABNF
string literals are case-insensitive (RFC 5234 §2.3), so `HEXDIG` and the
`v` of `IPvFuture` match either case. -/
namespace Rfc3986

/- RFC text (verbatim):
RFC 5234 B.1:
           ALPHA          =  %x41-5A / %x61-7A   ; A-Z / a-z
-/
def alpha (b : Wire.Byte) : Prop := (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122)

/- RFC text (verbatim):
RFC 5234 B.1:
           DIGIT          =  %x30-39
-/
def digit (b : Wire.Byte) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

/- RFC text (verbatim):
RFC 5234 B.1:
           HEXDIG         =  DIGIT / "A" / "B" / "C" / "D" / "E" / "F"

RFC 5234 2.3:
        ABNF strings are case insensitive and the character set for these
        strings is US-ASCII.
-/
def hexdig (b : Wire.Byte) : Prop :=
  digit b ∨ (65 ≤ b.val ∧ b.val ≤ 70) ∨ (97 ≤ b.val ∧ b.val ≤ 102)

/- RFC text (verbatim):
RFC 3986 Appendix A:
     unreserved    = ALPHA / DIGIT / "-" / "." / "_" / "~"
-/
/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` -/
def unreserved (b : Wire.Byte) : Prop := alpha b ∨ digit b ∨ b.val ∈ [45, 46, 95, 126]

/- RFC text (verbatim):
RFC 3986 Appendix A:
     sub-delims    = "!" / "$" / "&" / "'" / "(" / ")"
                   / "*" / "+" / "," / ";" / "="
-/
/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="` -/
def subDelim (b : Wire.Byte) : Prop := b.val ∈ [33, 36, 38, 39, 40, 41, 42, 43, 44, 59, 61]

/- RFC text (verbatim):
RFC 3986 Appendix A:
     pct-encoded   = "%" HEXDIG HEXDIG
-/
/-- `*( plain / pct-encoded )` with `pct-encoded = "%" HEXDIG HEXDIG`. -/
inductive Run (plain : Wire.Byte → Prop) : Bytes → Prop where
  | nil : Run plain []
  | plain {b : Wire.Byte} {rest : Bytes} : plain b → Run plain rest → Run plain (b :: rest)
  | escaped {high low : Wire.Byte} {rest : Bytes} :
      hexdig high → hexdig low → Run plain rest → Run plain (37#u8 :: high :: low :: rest)

/- RFC text (verbatim):
RFC 3986 Appendix A:
     pchar         = unreserved / pct-encoded / sub-delims / ":" / "@"
-/
/-- The characters of `pchar` other than `pct-encoded`:
`unreserved / sub-delims / ":" / "@"`. -/
def pcharPlain (b : Wire.Byte) : Prop := unreserved b ∨ subDelim b ∨ b.val = 58 ∨ b.val = 64

/- RFC text (verbatim):
RFC 3986 Appendix A:
     scheme        = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
-/
/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def Scheme (s : Bytes) : Prop :=
  ∃ first rest, s = first :: rest ∧ alpha first ∧
    ∀ b ∈ rest, alpha b ∨ digit b ∨ b.val ∈ [43, 45, 46]

/- RFC text (verbatim):
RFC 3986 Appendix A:
     userinfo      = *( unreserved / pct-encoded / sub-delims / ":" )
-/
/-- `userinfo = *( unreserved / pct-encoded / sub-delims / ":" )` -/
def Userinfo (s : Bytes) : Prop := Run (fun b => unreserved b ∨ subDelim b ∨ b.val = 58) s

/- RFC text (verbatim):
RFC 3986 Appendix A:
     dec-octet     = DIGIT                 ; 0-9
                   / %x31-39 DIGIT         ; 10-99
                   / "1" 2DIGIT            ; 100-199
                   / "2" %x30-34 DIGIT     ; 200-249
                   / "25" %x30-35          ; 250-255
-/
/-- `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35` -/
def DecOctet (s : Bytes) : Prop :=
  (∃ a, s = [a] ∧ digit a) ∨
  (∃ a b, s = [a, b] ∧ 49 ≤ a.val ∧ a.val ≤ 57 ∧ digit b) ∨
  (∃ a b, s = [49#u8, a, b] ∧ digit a ∧ digit b) ∨
  (∃ a b, s = [50#u8, a, b] ∧ 48 ≤ a.val ∧ a.val ≤ 52 ∧ digit b) ∨
  (∃ a, s = [50#u8, 53#u8, a] ∧ 48 ≤ a.val ∧ a.val ≤ 53)

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPv4address   = dec-octet "." dec-octet "." dec-octet "." dec-octet
-/
/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
def IPv4address (s : Bytes) : Prop :=
  ∃ a b c d, DecOctet a ∧ DecOctet b ∧ DecOctet c ∧ DecOctet d ∧
    s = a ++ [46#u8] ++ b ++ [46#u8] ++ c ++ [46#u8] ++ d

/- RFC text (verbatim):
RFC 3986 Appendix A:
     h16           = 1*4HEXDIG
-/
/-- `h16 = 1*4HEXDIG` -/
def H16 (s : Bytes) : Prop := 1 ≤ s.length ∧ s.length ≤ 4 ∧ ∀ b ∈ s, hexdig b

/- RFC text (verbatim):
RFC 3986 Appendix A:
     ls32          = ( h16 ":" h16 ) / IPv4address
-/
/-- `ls32 = ( h16 ":" h16 ) / IPv4address` -/
def Ls32 (s : Bytes) : Prop :=
  (∃ a b, H16 a ∧ H16 b ∧ s = a ++ [58#u8] ++ b) ∨ IPv4address s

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
/-- `count( h16 ":" )` -/
def Groups (count : Nat) (s : Bytes) : Prop :=
  ∃ groups : List Bytes, groups.length = count ∧ (∀ group ∈ groups, H16 group) ∧
    s = groups.flatMap (fun group => group ++ [58#u8])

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
/-- `[ *most( h16 ":" ) h16 ]` -/
def Leading (most : Nat) (s : Bytes) : Prop :=
  s = [] ∨ ∃ (groups : List Bytes) (final : Bytes), groups.length ≤ most ∧
    (∀ group ∈ groups, H16 group) ∧ H16 final ∧
    s = groups.flatMap (fun group => group ++ [58#u8]) ++ final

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
/-- The nine alternatives of `IPv6address` in RFC 3986 §3.2.2. The third
to seventh are `[ *k( h16 ":" ) h16 ] "::" (4-k)( h16 ":" ) ls32` for
`k` from 0 to 4. -/
def IPv6address (s : Bytes) : Prop :=
  (∃ groups low, Groups 6 groups ∧ Ls32 low ∧ s = groups ++ low) ∨
  (∃ groups low, Groups 5 groups ∧ Ls32 low ∧ s = [58#u8, 58#u8] ++ groups ++ low) ∨
  (∃ k leading groups low, k ≤ 4 ∧ Leading k leading ∧ Groups (4 - k) groups ∧ Ls32 low ∧
    s = leading ++ [58#u8, 58#u8] ++ groups ++ low) ∨
  (∃ leading final, Leading 5 leading ∧ H16 final ∧ s = leading ++ [58#u8, 58#u8] ++ final) ∨
  (∃ leading, Leading 6 leading ∧ s = leading ++ [58#u8, 58#u8])

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IPvFuture     = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )

RFC 5234 2.3:
        ABNF strings are case insensitive and the character set for these
        strings is US-ASCII.
-/
/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
def IPvFuture (s : Bytes) : Prop :=
  ∃ v version rest, (v.val = 118 ∨ v.val = 86) ∧ version ≠ [] ∧ (∀ b ∈ version, hexdig b) ∧
    rest ≠ [] ∧ (∀ b ∈ rest, unreserved b ∨ subDelim b ∨ b.val = 58) ∧
    s = [v] ++ version ++ [46#u8] ++ rest

/- RFC text (verbatim):
RFC 3986 Appendix A:
     IP-literal    = "[" ( IPv6address / IPvFuture  ) "]"
-/
/-- `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
def IPLiteral (s : Bytes) : Prop :=
  ∃ inner, (IPv6address inner ∨ IPvFuture inner) ∧ s = [91#u8] ++ inner ++ [93#u8]

/- RFC text (verbatim):
RFC 3986 Appendix A:
     reg-name      = *( unreserved / pct-encoded / sub-delims )
-/
/-- `reg-name = *( unreserved / pct-encoded / sub-delims )` -/
def RegName (s : Bytes) : Prop := Run (fun b => unreserved b ∨ subDelim b) s

/- RFC text (verbatim):
RFC 3986 Appendix A:
     host          = IP-literal / IPv4address / reg-name
-/
/-- `host = IP-literal / IPv4address / reg-name` -/
def Host (s : Bytes) : Prop := IPLiteral s ∨ IPv4address s ∨ RegName s

/- RFC text (verbatim):
RFC 3986 Appendix A:
     authority     = [ userinfo "@" ] host [ ":" port ]
     userinfo      = *( unreserved / pct-encoded / sub-delims / ":" )
     host          = IP-literal / IPv4address / reg-name
     port          = *DIGIT
-/
/-- `authority = [ userinfo "@" ] host [ ":" port ]` with `port = *DIGIT`. -/
def Authority (s : Bytes) : Prop :=
  ∃ user host port, s = user ++ host ++ port ∧
    (user = [] ∨ ∃ info, Userinfo info ∧ user = info ++ [64#u8]) ∧ Host host ∧
    (port = [] ∨ ∃ digits, (∀ b ∈ digits, digit b) ∧ port = 58#u8 :: digits)

/- RFC text (verbatim):
RFC 3986 Appendix A:
     segment       = *pchar
-/
/-- `segment = *pchar` -/
def Segment (s : Bytes) : Prop := Run pcharPlain s

/- RFC text (verbatim):
RFC 3986 Appendix A:
     segment-nz    = 1*pchar
-/
/-- `segment-nz = 1*pchar` -/
def SegmentNz (s : Bytes) : Prop := s ≠ [] ∧ Segment s

/- RFC text (verbatim):
RFC 3986 Appendix A:
     path-abempty  = *( "/" segment )
-/
/-- `*( "/" segment )`, which is also `path-abempty`. -/
def PathAbempty (s : Bytes) : Prop :=
  ∃ segments : List Bytes, (∀ segment ∈ segments, Segment segment) ∧
    s = segments.flatMap (fun segment => 47#u8 :: segment)

/- RFC text (verbatim):
RFC 3986 Appendix A:
     path-absolute = "/" [ segment-nz *( "/" segment ) ]
-/
/-- `path-absolute = "/" [ segment-nz *( "/" segment ) ]` -/
def PathAbsolute (s : Bytes) : Prop :=
  s = [47#u8] ∨ ∃ first rest, SegmentNz first ∧ PathAbempty rest ∧ s = 47#u8 :: first ++ rest

/- RFC text (verbatim):
RFC 3986 Appendix A:
     path-rootless = segment-nz *( "/" segment )
-/
/-- `path-rootless = segment-nz *( "/" segment )` -/
def PathRootless (s : Bytes) : Prop :=
  ∃ first rest, SegmentNz first ∧ PathAbempty rest ∧ s = first ++ rest

/- RFC text (verbatim):
RFC 3986 Appendix A:
     hier-part     = "//" authority path-abempty
                   / path-absolute
                   / path-rootless
                   / path-empty

RFC 3986 Appendix A:
     path-empty    = 0<pchar>
-/
/-- `hier-part = "//" authority path-abempty / path-absolute / path-rootless / path-empty` -/
def HierPart (s : Bytes) : Prop :=
  (∃ authority path, Authority authority ∧ PathAbempty path ∧
    s = [47#u8, 47#u8] ++ authority ++ path) ∨
  PathAbsolute s ∨ PathRootless s ∨ s = []

/- RFC text (verbatim):
RFC 3986 Appendix A:
     query         = *( pchar / "/" / "?" )

     fragment      = *( pchar / "/" / "?" )
-/
/-- `query = *( pchar / "/" / "?" )`, and `fragment` has the same form. -/
def Query (s : Bytes) : Prop := Run (fun b => pcharPlain b ∨ b.val = 47 ∨ b.val = 63) s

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
/-- `URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ]` -/
def Uri (s : Bytes) : Prop :=
  ∃ scheme hier query fragment, Scheme scheme ∧ HierPart hier ∧
    (query = [] ∨ ∃ body, Query body ∧ query = 63#u8 :: body) ∧
    (fragment = [] ∨ ∃ body, Query body ∧ fragment = 35#u8 :: body) ∧
    s = scheme ++ [58#u8] ++ hier ++ query ++ fragment

end Rfc3986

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
/-- The `URI` production of RFC 3986 §3, which RFC 7519 §2 names. -/
abbrev Uri3986 : Bytes → Prop := Rfc3986.Uri

/- RFC text (verbatim):
RFC 7519 2:
     StringOrURI
        A JSON string value, with the additional requirement that while
        arbitrary string values MAY be used, any value containing a ":"
        character MUST be a URI [RFC3986].  StringOrURI values are
        compared as case-sensitive strings with no transformations or
        canonicalizations applied.
-/
/-- RFC 7519 §2. The URI predicate is the URI grammar in RFC 3986 §3, `Uri3986`.
Strings and URIs are compared as their original, unescaped octets. -/
def StringOrURI (uri3986 : Bytes → Prop) (s : Bytes) : Prop :=
  (58#u8 : Wire.Byte) ∈ s → uri3986 s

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
/-- RFC 7519 §§4.1.1–4.1.7. Issuer, subject and identifier policy and
replay storage depend on the application. There is no default clock leeway. -/
def ClaimsValid (uri3986 : Bytes → Prop) (recipient : Bytes) (now : Rat) (claims : Claims) : Prop :=
  (∀ iss, claims.iss = some iss → StringOrURI uri3986 iss) ∧
  (∀ sub, claims.sub = some sub → StringOrURI uri3986 sub) ∧
  (∀ aud, claims.aud = some aud → recipient ∈ aud ∧ ∀ s ∈ aud, StringOrURI uri3986 s) ∧
  (∀ exp, claims.exp = some exp → now < exp) ∧
  (∀ nbf, claims.nbf = some nbf → nbf ≤ now)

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
/-- RFC 7519 §§4.1.4–4.1.5 permits a small allowance for clock skew.
The RFC gives guidance in minutes and leaves the amount to the recipient. -/
def DateValidWithLeeway (now expLeeway nbfLeeway : Rat) (claims : Claims) : Prop :=
  0 ≤ expLeeway ∧ 0 ≤ nbfLeeway ∧
  (∀ exp, claims.exp = some exp → now < exp + expLeeway) ∧
  (∀ nbf, claims.nbf = some nbf → nbf ≤ now + nbfLeeway)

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
/-- The StringOrURI and audience requirements also apply when a recipient
allows clock skew. Only the two time comparisons use the allowance. -/
def ClaimsValidWithLeeway (uri3986 : Bytes → Prop) (recipient : Bytes)
    (now expLeeway nbfLeeway : Rat) (claims : Claims) : Prop :=
  (∀ iss, claims.iss = some iss → StringOrURI uri3986 iss) ∧
  (∀ sub, claims.sub = some sub → StringOrURI uri3986 sub) ∧
  (∀ aud, claims.aud = some aud → recipient ∈ aud ∧ ∀ s ∈ aud, StringOrURI uri3986 s) ∧
  DateValidWithLeeway now expLeeway nbfLeeway claims

theorem claims_valid_zero_leeway (valid : ClaimsValid uri3986 recipient now claims) :
    ClaimsValidWithLeeway uri3986 recipient now 0 0 claims := by
  obtain ⟨issuer, subject, audience, expiration, notBefore⟩ := valid
  exact ⟨issuer, subject, audience, le_rfl, le_rfl, by simpa using expiration, by simpa using notBefore⟩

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
/-- RFC 7515 §§2, 5.1 and 7.1. The base64url function encodes raw octets
without padding. The protectedObject header holds the original UTF-8 bytes. -/
def signingInput (base64url : Bytes → Bytes) (header payload : Bytes) : Bytes :=
  base64url header ++ [dot] ++ base64url payload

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
def compact (base64url : Bytes → Bytes) (header payload signature : Bytes) : Bytes :=
  signingInput base64url header payload ++ [dot] ++ base64url signature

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
/-- RFC 7515 §§5.2 and 7.1 recipient validation for a compact JWS.
`decode64` is unpadded base64url decoding. Its unused-bit policy is the
recipient's choice under RFC 4648 §3.5. `protectedObject` recognizes a
complete UTF-8 JSON object and preserves member occurrences until
duplicate resolution. `validate` checks the required header values,
processes the listed critical extensions, and verifies the signature or
MAC with the algorithm identified by `alg` and an appropriate key. The
signing bytes retain the received spelling of both encoded segments. -/
def CompactValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject : Bytes → Object → Prop) (policy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (critical : CriticalChoice)
    (validate : Object → Bytes → Bytes → Prop)
    (wire payload : Bytes) : Prop :=
  ∃ encodedHeader encodedPayload encodedSignature header signature rawMembers members,
    dot ∉ encodedHeader ∧ dot ∉ encodedPayload ∧ dot ∉ encodedSignature ∧
    wire = encodedHeader ++ [dot] ++ encodedPayload ++ [dot] ++ encodedSignature ∧
    decode64 encodedHeader header ∧ protectedObject header rawMembers ∧
    resolveMembers policy rawMembers = some members ∧ CompactHeader algorithm supports members ∧
    critical.Holds members ∧ decode64 encodedPayload payload ∧ decode64 encodedSignature signature ∧
    validate members (encodedHeader ++ [dot] ++ encodedPayload) signature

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
/-- RFC 7515 §4.1.10 treats the media type name as case-insensitive and
expands the abbreviated spelling. RFC 7519 §10.3 registers `application/jwt`. -/
def jwtMediaType (contentType : Bytes) : Prop :=
  (mediaType contentType).map (fun (b : Wire.Byte) =>
    if 65 ≤ b.val ∧ b.val ≤ 90 then Wire.byte (b.val + 32) else b) = utf8 "application/jwt"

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
/-- RFC 7519 §§5.2 and 7.2 step 8. A `cty` identifying a nested JWT goes
through another JOSE validation step instead of the direct claims path. -/
def DirectJwtContent (members : Object) : Prop :=
  match lookup (utf8 "cty") members with
  | none => True
  | some (.text contentType) => ¬ jwtMediaType contentType
  | _ => False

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
/-- RFC 7797 §7: a JWT never uses `b64` with the value `false`. The value
of `b64` is a JSON boolean with default `true` (RFC 7797 §3), so a JWT
header has no `b64` member or has `b64` set to `true`. -/
def JwtEncodedPayload (members : Object) : Prop :=
  lookup (utf8 "b64") members = none ∨ lookup (utf8 "b64") members = some (.bool true)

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
/-- RFC 7519 §7.2 direct signed compact JWT validation, with steps 9 and 10
as erratum 8225 corrects them (owner, 2026-11-20: "follow erratum"). Step 7:
the Message is the base64url decoding of the JWS Payload (`message`, which
`CompactValidation` decodes). Corrected step 9: "Verify that the resulting
octet sequence is a UTF-8-encoded representation of a completely valid JSON
object conforming to RFC 7159 [RFC7159]; let the JWT Claims Set be this JSON
object." There is no second base64url decoding: the claims object is the
decoded JWS Payload. The printed step 9 is quoted above with the erratum;
`rfc7519_section_3_1_payload` shows RFC 7519's own example reads this way.
`claimsObject` recognizes a complete UTF-8 claims object with its original
name occurrences. The recipient chooses the two duplicate policies and clock
allowances. `uri3986` represents the URI grammar used by `StringOrURI`. -/
def DirectSignedJwtValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject claimsObject : Bytes → Object → Prop)
    (headerPolicy claimsPolicy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (critical : CriticalChoice)
    (validate : Object → Bytes → Bytes → Prop)
    (uri3986 : Bytes → Prop) (recipient : Bytes) (now expLeeway nbfLeeway : Rat)
    (wire : Bytes) (claims : Claims) : Prop :=
  ∃ message rawClaims members,
    CompactValidation decode64 protectedObject headerPolicy algorithm supports critical
      (fun header signingInput signature =>
        DirectJwtContent header ∧ JwtEncodedPayload header ∧
          validate header signingInput signature) wire message ∧
    claimsObject message rawClaims ∧ resolveMembers claimsPolicy rawClaims = some members ∧
    ClaimsGrammar members claims ∧ ClaimsValidWithLeeway uri3986 recipient now expLeeway nbfLeeway claims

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
/-- RFC 7519 §7.2 direct signed JWT validation with StringOrURI read
against the RFC 3986 `URI` production, as RFC 7519 §2 requires. -/
def SignedJwtValidation (decode64 : Bytes → Bytes → Prop)
    (protectedObject claimsObject : Bytes → Object → Prop)
    (headerPolicy claimsPolicy : DuplicatePolicy)
    (algorithm supports : Bytes → Prop) (critical : CriticalChoice)
    (validate : Object → Bytes → Bytes → Prop)
    (recipient : Bytes) (now expLeeway nbfLeeway : Rat) (wire : Bytes) (claims : Claims) : Prop :=
  DirectSignedJwtValidation decode64 protectedObject claimsObject headerPolicy claimsPolicy
    algorithm supports critical validate Uri3986 recipient now expLeeway nbfLeeway wire claims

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
/-- An admissible implementation of core's RFC 8032 §5.1.7 operation.
The verifier chooses one of the two equations allowed in that section. -/
inductive Equation where
  | cofactored
  | uncofactored

/- RFC text (verbatim):
RFC 8032 5.1.7:
     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.
-/
/-- The flag used by core's two verification equations. -/
def Equation.usesCofactor : Equation → Bool
  | .cofactored => true
  | .uncofactored => false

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
def VerifyContract (equation : Equation) (verify : Bytes → Bytes → Bytes → Bool) : Prop :=
  ∀ key message signature,
    verify key message signature = CryptoSpec.ed25519Verify equation.usesCofactor key message signature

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
/-- RFC 7517 §4.3 key operations for signatures and MACs. -/
def signatureOperations : List Bytes := [utf8 "sign", utf8 "verify"]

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
/-- RFC 7517 §4.3 key operations for encryption, key wrapping and key
derivation. Section 4.2 gives all of these the `enc` use. -/
def encryptionOperations : List Bytes :=
  [utf8 "encrypt", utf8 "decrypt", utf8 "wrapKey", utf8 "unwrapKey",
    utf8 "deriveKey", utf8 "deriveBits"]

/- RFC text (verbatim):
RFC 7517 4.3:
     The "use" and "key_ops" JWK members SHOULD NOT be used together;
     however, if both are used, the information they convey MUST be
     consistent.  Applications should specify which of these members they
     use, if either is to be used by the application.
-/
/-- RFC 7517 §4.3: "if both are used, the information they convey MUST be
consistent." A `sig` key lists no encryption operation and an `enc` key
lists no signature operation. The RFC assigns no meaning to other values. -/
def UseKeyOpsConsistent (members : Object) : Prop :=
  match lookup (utf8 "use") members, lookup (utf8 "key_ops") members with
  | none, _ => True
  | _, none => True
  | some (.text use), some (.texts operations) =>
    (use = utf8 "sig" → ∀ operation ∈ operations, operation ∉ encryptionOperations) ∧
    (use = utf8 "enc" → ∀ operation ∈ operations, operation ∉ signatureOperations)
  | _, _ => False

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
/-- RFC 7517 §§4.2–4.3 producer rules. `use` is a string. `key_ops` is an
array of strings without duplicates. The two members should not be used
together and agree when they are. -/
def KeyUseProducer (members : Object) : Prop :=
  (lookup (utf8 "use") members = none ∨ ∃ use, lookup (utf8 "use") members = some (.text use)) ∧
  (lookup (utf8 "key_ops") members = none ∨
    ∃ operations, lookup (utf8 "key_ops") members = some (.texts operations) ∧ operations.Nodup) ∧
  UseKeyOpsConsistent members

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
/-- RFC 8037 §2 OKP fields specialized to Ed25519 as sized in RFC 8032 §5.1.
The generic `alg` field of RFC 7517 §4.4 is optional. A key with both `use`
and `key_ops` has consistent values (RFC 7517 §4.3). -/
def Ed25519Okp (encode64 : Bytes → Bytes) (members : Object) (publicKey : Bytes)
    (seed : Option Bytes) : Prop :=
  NamesUnique members ∧
  lookup (utf8 "kty") members = some (.text (utf8 "OKP")) ∧
  lookup (utf8 "crv") members = some (.text (utf8 "Ed25519")) ∧
  (lookup (utf8 "alg") members = none ∨ ∃ alg, lookup (utf8 "alg") members = some (.text alg)) ∧
  publicKey.length = 32 ∧ lookup (utf8 "x") members = some (.text (encode64 publicKey)) ∧
  UseKeyOpsConsistent members ∧
  match seed with
  | none => lookup (utf8 "d") members = none
  | some d => d.length = 32 ∧ lookup (utf8 "d") members = some (.text (encode64 d))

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
/-- RFC 7517 §4: "JWK parsers MUST either reject JWKs with duplicate member
names or use a JSON parser that returns only the lexically last duplicate
member name". The key fields are read from the resolved members. -/
def JwkValidation (policy : DuplicatePolicy) (encode64 : Bytes → Bytes) (rawMembers : Object)
    (publicKey : Bytes) (seed : Option Bytes) : Prop :=
  ∃ members, resolveMembers policy rawMembers = some members ∧
    Ed25519Okp encode64 members publicKey seed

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
/-- RFC 7517 §5: "The JSON object MUST have a "keys" member, with its value
being an array of JWKs." JWK Set parsers reject duplicate member names or
keep the last one, and ignore members they do not understand. `keyArray`
recognizes an array of JSON objects and gives each element's member
occurrences in array order (§5.1). -/
def JwkSetValidation (policy : DuplicatePolicy) (keyArray : Value → List Object → Prop)
    (rawMembers : Object) (rawKeys : List Object) : Prop :=
  ∃ members value, resolveMembers policy rawMembers = some members ∧
    lookup (utf8 "keys") members = some value ∧ keyArray value rawKeys

/- RFC text (verbatim):
RFC 7517 5:
     Implementations SHOULD ignore JWKs within a JWK Set that use "kty"
     (key type) values that are not understood by them, that are missing
     required members, or for which values are out of the supported
     ranges.
-/
/-- RFC 7517 §5: "Implementations SHOULD ignore JWKs within a JWK Set that
use "kty" (key type) values that are not understood by them, that are
missing required members, or for which values are out of the supported
ranges." The Ed25519 keys a set offers are its elements that pass JWK
validation. The other elements do not make the set invalid. -/
def JwkSetEd25519Key (policy : DuplicatePolicy) (encode64 : Bytes → Bytes)
    (rawKeys : List Object) (publicKey : Bytes) : Prop :=
  ∃ rawKey ∈ rawKeys, JwkValidation policy encode64 rawKey publicKey none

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
/-- RFC 7638 §§3 and 3.2, RFC 8037 §2. Only the public required members
in Unicode code point order, with no whitespace. -/
def thumbprintInput (encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++ encode64 key ++ utf8 "\"}"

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
/-- RFC 7638 §§3 and 3.4 leave the hash function to the application.
The thumbprint with that function is the resulting digest. -/
def thumbprintDigest (hash encode64 : Bytes → Bytes) (key : Bytes) : Bytes :=
  hash (thumbprintInput encode64 key)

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
/-- Canonical hash input from the decoded required Ed25519 members. Their
values have the spellings specified by the OKP grammar. -/
def thumbprintInputFromMembers (members : Object) : Option Bytes :=
  match lookup (utf8 "crv") members, lookup (utf8 "kty") members, lookup (utf8 "x") members with
  | some (.text crv), some (.text kty), some (.text x) =>
    some (utf8 "{\"crv\":\"" ++ crv ++ utf8 "\",\"kty\":\"" ++ kty ++ utf8 "\",\"x\":\"" ++ x ++ utf8 "\"}")
  | _, _, _ => none

end JoseProtoSpec
