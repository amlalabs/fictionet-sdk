# Ed25519 JOSE

This crate implements the Ed25519 compact JWS profile with a caller-selected
protected JWT type. Supply the exact nonempty ASCII registration spelling of
the expected `typ`. Header and payload bytes are decoded into caller-provided
buffers. The JSON node capacity is a const generic and `JsonLimits` bounds
bytes, nesting, members per object, and string bytes. An application supplies a
trusted public key and an Ed25519 verifier. After verifying a JWT the codec
returns source spans for the registered claims, including the original spelling
of fractional and exponential NumericDates.

## RFC requirements

| Source | Requirement or profile choice | Specification |
| --- | --- | --- |
| [RFC 7515 §§2, 5.1, 5.2, 7.1](https://www.rfc-editor.org/rfc/rfc7515.html#section-7.1) | Compact serialization has three unpadded base64url segments. The signature covers the first two segments and their delimiter, using the received protected JSON bytes. | `signingInput`, `compact`, `CompactValidation`, `Framing`, `ValidJws` |
| [RFC 7515 §§4, 4.1.1, 4.1.11](https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1) | The protected header is a UTF-8 JSON object. Senders use unique parameter names. Recipients reject duplicates or keep the last occurrence and must understand the algorithm and critical extensions. | `NamesUnique`, `resolveMembers`, `CompactHeader`, `CriticalProducer`, `CriticalRecipient` |
| [RFC 7515 §4.1.9](https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.9), [RFC 7519 §5.1](https://www.rfc-editor.org/rfc/rfc7519.html#section-5.1), [RFC 8725 §§3.11–3.12](https://www.rfc-editor.org/rfc/rfc8725.html#section-3.11), [AAuth -11 §11.5.1](https://www.ietf.org/ietf-ftp/internet-drafts/draft-hardt-oauth-aauth-protocol-11.html#section-11.5.1) | The RFCs make `typ` optional. A consumer interpreting it as a media type prepends `application/` when there is no slash. AAuth requires an explicit type check. The codec checks the caller's exact registration spelling. | `mediaType`, `TypRecommendation`, `HeaderGrammar`, `translated_header_checks_typ` |
| [RFC 7797 §7](https://www.rfc-editor.org/rfc/rfc7797.html#section-7) | JWTs always use the encoded payload form. `b64` with the value `true` is legal and selects it. This profile accepts `b64` only with that value. | `EncodedPayload`, `HeaderGrammar`, `signingInput` |
| [RFC 7519 §§2, 4](https://www.rfc-editor.org/rfc/rfc7519.html#section-4) | Registered claims are optional. String values compare after JSON unescaping without URI normalization. A recipient rejects duplicate claim names or keeps the last occurrence. The codec selects rejection. | `NamesUnique`, `resolveMembers`, `ClaimsGrammar`, `StringOrURI` |
| [RFC 7519 §§4.1.1–4.1.3](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.1) | Issuer and subject are StringOrURIs. Audience is an array of StringOrURIs or a single StringOrURI. An applicable recipient must identify itself in a present audience claim. | `TextValue`, `AudienceValue`, `ClaimsValid`, `Uri3986` (RFC 3986 Appendix A) |
| [RFC 7519 §§4.1.4–4.1.6](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.4) | NumericDates are JSON numbers, including fractions. The current time must precede a present expiry and be at or after a present not-before time. The recipient may allow a small clock skew. | `NumberValue`, `ClaimsValid`, `DateValidWithLeeway` |
| [RFC 7519 §4.1.7](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.7) | The JWT identifier is a string. Issuance must make accidental reuse negligibly likely and prevent collisions across issuers when the application uses multiple issuers. | `TextValue`, `ClaimsGrammar` cover the wire shape. Issuance and replay are application policy. |
| [RFC 7519 §§5.2, 7.2](https://www.rfc-editor.org/rfc/rfc7519.html#section-7.2) | A nested JWT goes through another JOSE validation step. A direct signed JWT requires a validated JWS, a decoded claims object, and the recipient's claims checks. | `DirectJwtContent`, `DirectSignedJwtValidation`, `SignedJwtValidation`, `ValidJwt`, `validJwt_refines`, `shared_verified_jwt_wire_refines` |
| [RFC 7517 §§4, 4.1, 4.4](https://www.rfc-editor.org/rfc/rfc7517.html#section-4), [RFC 8037 §2](https://www.rfc-editor.org/rfc/rfc8037.html#section-2) | An Ed25519 key uses `kty=OKP`, `crv=Ed25519`, and a 32-byte base64url public value `x`. A private JWK also contains the 32-byte seed `d`. RFC 7517 makes `alg` optional. A parser rejects duplicate member names or keeps the last occurrence. The codec selects rejection. | `Ed25519Okp`, `JwkValidation`, `JwkGrammar`, `jwk_validation_refines` |
| [RFC 7517 §5](https://www.rfc-editor.org/rfc/rfc7517.html#section-5) | A JWK Set is an object with a `keys` array of JWKs. Parsers reject duplicate member names or keep the last, ignore members they do not understand, and should ignore keys they cannot use. The codec has no JWK Set reader yet. | `JwkSetValidation`, `JwkSetEd25519Key` |
| [RFC 7517 §§4.2–4.3](https://www.rfc-editor.org/rfc/rfc7517.html#section-4.3) | `use` is a string and `key_ops` is an array of distinct strings. The two members should not be used together and must agree when they are. The codec refuses a key that has both. | `KeyUseProducer`, `UseKeyOpsConsistent`, `SingleKeyUse`, `single_key_use_consistent`, `translated_key_use` |
| [RFC 9864 §2.2](https://www.rfc-editor.org/rfc/rfc9864.html#section-2.2), [AAuth -11 §11.3.1](https://www.ietf.org/ietf-ftp/internet-drafts/draft-hardt-oauth-aauth-protocol-11.html#section-11.3.1) | AAuth requires an explicit fully specified key algorithm. This profile accepts only `Ed25519` and rejects `none`, HMAC and `EdDSA`. | `HeaderGrammar`, `JwkGrammar`, `VerifyContract` |
| [RFC 7638 §§3–3.4](https://www.rfc-editor.org/rfc/rfc7638.html#section-3), [RFC 8037 §§2, A.3](https://www.rfc-editor.org/rfc/rfc8037.html#appendix-A.3) | Hash the UTF-8 JSON holding exactly `crv`, `kty`, and `x` in code point order with no whitespace. A private key has the thumbprint of its public part. The application selects the hash. The codec interface selects SHA-256 and outputs its base64url representation. | `thumbprintInput`, `thumbprintDigest`, `thumbprint` |

The verifier contract uses core's RFC 8032 verification equation. The two
equations allowed by §5.1.7 are named in Lean. The Rust API leaves their
implementation to the caller and the model assumes no unforgeability property.
The specification requires the codec itself to check the audience, the
expiry and not-before times, the StringOrURI form of `iss`, `sub` and `aud`,
and that the header does not announce a nested JWT. The application decides
which issuers and subjects it trusts, replay policy, and any use it makes of
JWK usage metadata before using authenticated data for authorization.

The bounds apply to the configured I-JSON profile of the shared JSON crate.
RFC 8259 §9 permits limits on input size, nesting, numbers and strings.
RFC 7493 §§2.1–2.2 give I-JSON Unicode rules and recommendations for
numeric interoperability. JWT NumericDates retain their original wire
spelling within the supported numeric range.
The [RFC model](verification/spec/JoseProtoSpec.lean) describes the header,
claim, OKP and thumbprint rules. It includes the two duplicate-name policies
allowed for recipients and the optional `typ` and JWK `alg` fields. The
[codec interface](verification/JoseInterface.lean) selects duplicate refusal,
the supported algorithm and explicit token type from AAuth, and refusal of
critical extensions the codec cannot process. Its header and key refinements
connect those choices to the RFC grammar.

`ValidJwt` refuses a header whose `cty` announces a nested JWT, since RFC
7519 §7.2 step 8 sends such a token through another validation step that
this codec does not have. `verify_jwt` does not yet make that check.
[RFC 7519 §§5.2, 7.2](https://www.rfc-editor.org/rfc/rfc7519.html#section-7.2)

The translated object reader preserves the shared JSON source and occupied
nodes. Every occupied string and number span retains the corresponding
lexer read. Each nonroot node has an earlier container parent, and each
object member name retains its quoted span and exact decoded UTF-8. The
translated parser supplies complete occupied sibling chains, orders
object names by decoded Unicode scalar values, and preserves the parse
order of array children. The protected-header, registered-claim and JWK
acceptance theorems derive their sibling and name witnesses from the
successful snapshot and agree with the shared parser's unique indexed
JSON value. The exact rational from the original decimal digits and
exponent agrees with the shared parser's normalized decimal on the
same source span.

The exact byte span of each indexed string and object member name decodes
as UTF-8 and tokenizes as a single string in the independent JSON lexer.
It yields the same unescaped UTF-8 used in JOSE field lookup and claims.
An independently read quoted prefix within the configured string profile
also produces that same translated span and leaves the same remaining bytes.
An independent general JSON number at a delimiter or slice end reaches
the same translated endpoint and exact NumericDate rational. For every
successful object snapshot, the original bytes satisfy the independent
UTF-8 lexer and give a unique source-order object derivation. The returned
index's semantic tree stays within the configured node, depth, string and
member bounds. The shared JSON proofs give soundness and completeness for
the configured wire grammar and relate the source-order and indexed values
recursively. Arrays retain their order, and object members may be permuted.

Member names occupy disjoint source spans. Translated root lookup uses
at most one visit or comparator entry per source byte plus its final
check. The string-array test uses at most the occupied node count plus
one check.

The general JSON parser and the JOSE object adapter return a Rust result
on every input. The structural parser takes at most one loop entry per
unread byte plus its terminal entry. A predecessor search takes at most
`(capacity + 1) * (string_bytes_max + 1)` scalar comparison rounds
after the member name is parsed. The member comparisons in a successful
object parse take at most `input_bytes * (min(capacity, object_members_max) + 1)
* (string_bytes_max + 1)` rounds in total.

The JSON parser also has a composed work trace for every input and
configuration, including terminal refusals. For `N` wire bytes and `C`
node slots, its work is at most `C + N + 755 + (N + 1) * (758 + B)`, where
`B = (min(C, object_members_max) + 1) * (string_bytes_max + 2)` bounds one
predecessor search. The trace counts initialized slots, structural loop
entries, string and number scanner entries, and comparison rounds. The
JOSE object snapshot adds at most `2 * C` slots and loop checks.

The translated compact decoder returns a Rust result for every wire input
and pair of destination buffers. For `input_bytes` wire bytes, delimiter
scanning uses at most `input_bytes + 1` loop checks. The invoked segment
decoders together use at most `input_bytes / 4 + 6` complete-group and tail
checks. The proof includes refusal paths that stop before all three segments
have been decoded.

The translated JWS entry point accepts exactly the typed compact envelope
with adequate output room, a protected object accepted by the configured
JSON layer, matching `alg` and `typ`, and a valid core Ed25519 verdict on
the original signing prefix. It returns the exact payload bytes and byte
count. The JWT entry point additionally requires a JSON object with the
registered claim shapes. Each returned span selects the value with the
decoded claim name in that payload. An absent claim returns no span.
`typed_compact_wire_refines` derives the protected object from the
independent JSON grammar for RFC 7515 recipient validation.
`shared_verified_jwt_wire_refines` derives both source objects and the
registered claim values from the verified token. The RFC 7519 direct
recipient result uses the application's dispatch decision and claims policy.

The translated JWS and JWT entry points return a Rust result for every
wire input under the verifier contract. Success and refusal both preserve
the caller's header and payload capacities and JSON limits. A successful
payload length selects an in-bounds prefix.

`shared_jws_wire_acceptance` and `shared_jwt_wire_acceptance` characterize
success directly in terms of the independent bounded wire grammar and the
core verdict. The two characterizations also give the exact payload length
and bytes. `wire_header_type_unambiguous` and `wire_claims_unambiguous`
give a unique decoded `typ` and registered claim projection for those bytes.
The OpenSSL fixture proves that the translated object reader and header
checker accept the escaped protected header with three JSON slots.

A successful key copy preserves the decoded ASCII spelling. The shared
base64url decoder relates that spelling to the 32 returned bytes of the
public key or optional seed. The translated JWK entry points accept exactly
the typed OKP grammar over the configured JSON object's semantic members.
`shared_decoded_jwk_wire_refines` proves RFC 7517 validation and the RFC 8037 grammar directly
over the source bytes with the same public key and optional seed.
`shared_jwk_wire_acceptance` and `shared_public_jwk_wire_acceptance`
characterize acceptance over the independent bounded wire grammar. The
public-only entry point requires the private member to be absent.
Both entry points return a Rust result for every input and JSON capacity,
including oversized and malformed key strings. Each key-string copy
uses at most 44 loop checks for its 43-byte output array.

With adequate JSON limits, the translated public JWK decoder recovers
every key from the writer's initialized 95-byte prefix. The proof uses
the actual general-mode JSON parser and the shared base64url codec.

For a successfully decoded public or private JWK,
`shared_decoded_jwk_thumbprint` relates the original object's required
public members to the exact 79 bytes sent to SHA-256 and the 43 encoded
digest bytes. Member order, optional metadata and the private seed
do not enter the canonical hash input.
