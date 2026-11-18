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
| [RFC 7515 §§2, 5.1, 5.2, 7.1](https://www.rfc-editor.org/rfc/rfc7515.html#section-7.1) | Compact serialization has three unpadded base64url segments. The signature covers the first two segments and their delimiter, using the received protected JSON bytes. | `signingInput`, `compact`, `Framing`, `ValidJws` |
| [RFC 7515 §§4, 4.1.1, 4.1.11](https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1) | The protected header is a UTF-8 JSON object. Senders use unique parameter names. Recipients reject duplicates or keep the last occurrence and must understand the algorithm and critical extensions. | `NamesUnique`, `resolveMembers`, `CompactHeader`, `CriticalProducer`, `CriticalRecipient` |
| [RFC 7515 §4.1.9](https://www.rfc-editor.org/rfc/rfc7515.html#section-4.1.9), [RFC 7519 §5.1](https://www.rfc-editor.org/rfc/rfc7519.html#section-5.1), [RFC 8725 §§3.11–3.12](https://www.rfc-editor.org/rfc/rfc8725.html#section-3.11), [AAuth -11 §11.5.1](https://www.ietf.org/ietf-ftp/internet-drafts/draft-hardt-oauth-aauth-protocol-11.html#section-11.5.1) | The RFCs make `typ` optional. A consumer interpreting it as a media type prepends `application/` when there is no slash. AAuth requires an explicit type check. The codec checks the caller's exact registration spelling. | `mediaType`, `TypRecommendation`, `HeaderGrammar`, `translated_header_checks_typ` |
| [RFC 7797 §7](https://www.rfc-editor.org/rfc/rfc7797.html#section-7) | JWTs always use the encoded payload form. This compact profile rejects the explicit `b64` extension. | `HeaderGrammar`, `signingInput` |
| [RFC 7519 §§2, 4](https://www.rfc-editor.org/rfc/rfc7519.html#section-4) | Registered claims are optional. String values compare after JSON unescaping without URI normalization. A recipient rejects duplicate claim names or keeps the last occurrence. The codec selects rejection. | `NamesUnique`, `resolveMembers`, `ClaimsGrammar`, `StringOrURI` |
| [RFC 7519 §§4.1.1–4.1.3](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.1) | Issuer and subject are StringOrURIs. Audience is an array of StringOrURIs or a single StringOrURI. An applicable recipient must identify itself in a present audience claim. | `TextValue`, `AudienceValue`, `ClaimsValid` |
| [RFC 7519 §§4.1.4–4.1.6](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.4) | NumericDates are JSON numbers, including fractions. The current time must precede a present expiry and be at or after a present not-before time. The recipient may allow a small clock skew. | `NumberValue`, `ClaimsValid`, `DateValidWithLeeway` |
| [RFC 7519 §4.1.7](https://www.rfc-editor.org/rfc/rfc7519.html#section-4.1.7) | The JWT identifier is a string. Issuance must make accidental reuse negligibly likely and prevent collisions across issuers when the application uses multiple issuers. | `TextValue`, `ClaimsGrammar` cover the wire shape. Issuance and replay are application policy. |
| [RFC 7517 §§4, 4.1, 4.4](https://www.rfc-editor.org/rfc/rfc7517.html#section-4), [RFC 8037 §2](https://www.rfc-editor.org/rfc/rfc8037.html#section-2) | An Ed25519 key uses `kty=OKP`, `crv=Ed25519`, and a 32-byte base64url public value `x`. A private JWK also contains the 32-byte seed `d`. RFC 7517 makes `alg` optional. | `Ed25519Okp`, `JwkGrammar` |
| [RFC 9864 §2.2](https://www.rfc-editor.org/rfc/rfc9864.html#section-2.2), [AAuth -11 §11.3.1](https://www.ietf.org/ietf-ftp/internet-drafts/draft-hardt-oauth-aauth-protocol-11.html#section-11.3.1) | AAuth requires an explicit fully specified key algorithm. This profile accepts only `Ed25519` and rejects `none`, HMAC and `EdDSA`. | `HeaderGrammar`, `JwkGrammar`, `VerifyContract` |
| [RFC 7638 §§3–3.2.2](https://www.rfc-editor.org/rfc/rfc7638.html#section-3), [RFC 8037 §§2, A.3](https://www.rfc-editor.org/rfc/rfc8037.html#appendix-A.3) | Hash the UTF-8 JSON holding exactly `crv`, `kty`, and `x` in code point order with no whitespace. A private key has the thumbprint of its public part. | `thumbprintInput`, `thumbprintFromMembers`, `thumbprint` |

The verifier contract uses core's RFC 8032 verification equation. The two
equations allowed by §5.1.7 are named in Lean. The Rust API leaves their
implementation to the caller and the model assumes no unforgeability property.
The application performs issuer and subject checks, audience and time policy,
URI syntax checks, replay policy, and optional JWK usage-metadata checks before
using authenticated data for authorization.

The bounds apply to the configured I-JSON profile of the shared JSON crate.
The [RFC model](verification/spec/JoseProtoSpec.lean) describes the header,
claim, OKP and thumbprint rules. It includes the two duplicate-name policies
allowed for recipients and the optional `typ` and JWK `alg` fields. The
[codec interface](verification/JoseInterface.lean) selects duplicate refusal,
the supported algorithm and explicit token type from AAuth, and refusal of
critical extensions the codec cannot process. Its header and key refinements
connect those choices to the RFC grammar. A successful claim parse preserves
a NumericDate's spelling for the application's exact comparison.

The translated object reader preserves the shared JSON source and occupied
nodes. Every occupied string and number span retains the corresponding
lexer read. Each nonroot node has an earlier container parent, and each
object member name retains its quoted span and exact decoded UTF-8. The
protected-header theorem derives these lexical facts from a successful
snapshot. It uses a complete root sibling chain and distinct decoded names
as premises. The registered-claim proof uses the same root premises and
complete array chains. Its NumericDate projection combines the original
decimal digits and exponent into an exact rational value.

Member names occupy disjoint source spans. Given a complete sibling chain,
its translated lookup visits and ASCII comparator entries together use at
most one check per source byte plus the final check. Each successful JSON
parse also has fewer outer structural steps than source bytes.

Given the occupied root chain, the translated JWK decoder accepts exactly
the interface grammar and returns its public key and optional seed. Each
successful key copy preserves the decoded ASCII spelling, and the shared
base64url decoder relates that spelling to the 32 returned bytes.
