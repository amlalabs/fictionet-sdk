module

public import JoseProofs.Effect.Uri

/-!
# The translated URI recognizer meets RFC 3986

Stated over the RFC spec alone (`rfc/jose`, `JoseProtoSpec.Rfc3986`):

* `is_uri_rfc`: every octet string the translated `is_uri` accepts is a
  `URI` of RFC 3986 §3 (`JoseProtoSpec.Uri3986`).
* `string_or_uri_rfc`: every octet string the translated `string_or_uri`
  accepts is an RFC 7519 §2 `StringOrURI`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseUriRfc

/-- RFC 3986 §3. Every octet string the translated `is_uri` accepts is a
`URI`: `scheme ":" hier-part [ "?" query ] [ "#" fragment ]`. -/
theorem is_uri_rfc (text : Slice U8) (accepted : uri.is_uri text = ok true) :
    JoseProtoSpec.Uri3986 text.val :=
  is_uri_effect text accepted

/-- RFC 7519 §2. Every octet string the translated `string_or_uri` accepts
is a `StringOrURI`: if it contains `:`, it is an RFC 3986 `URI`. -/
theorem string_or_uri_rfc (text : Slice U8) (accepted : uri.string_or_uri text = ok true) :
    JoseProtoSpec.StringOrURI JoseProtoSpec.Uri3986 text.val :=
  string_or_uri_effect text accepted

end JoseUriRfc
