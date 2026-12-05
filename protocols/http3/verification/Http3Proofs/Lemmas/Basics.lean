import Http3Proofs.Effect.Constants

set_option autoImplicit false

/-! # Values HTTP/3 names on the wire (RFC 9114 sections 7.2.8, 8.1 and 11.2)

The constants and predicates of `http3.rs` against `Http3ProtoSpec`:

* `is_reserved_rfc`: `is_reserved` is the reserved pattern `0x1f * N + 0x21`
  of sections 6.2.3, 7.2.8 and 8.1 (`isGrease`), on the values a
  variable-length integer holds.
* `allowed_kind_rfc`: the frame types the frame header reader refuses are
  exactly the HTTP/2 types of section 7.2.8 (`isReservedH2FrameType`).
* `known_kind_rfc`: the frame types `known_kind` names are the types of
  section 7.2 (`isDefinedFrameType`), the HTTP/2 types of section 7.2.8 and
  RFC 9218's two `PRIORITY_UPDATE` types.
* `error_codes_rfc`: each `error_code` constant is the wire value of its
  error in section 8.1 (`H3Error.code`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http3

namespace Http3Rfc

/-- Sections 6.2.3, 7.2.8 and 8.1: `is_reserved` holds of exactly the values
`0x1f * N + 0x21` that a variable-length integer can carry. -/
theorem is_reserved_rfc (v : U64) :
    http3.is_reserved v =
      ok (Http3Spec.isGrease v.val && decide (v.val ≤ Http3Spec.varintMax)) :=
  is_reserved_spec v

/-- Section 7.2.8: the frame header reader refuses a frame type exactly when
it is one of the HTTP/2 types without an HTTP/3 counterpart. -/
theorem allowed_kind_rfc (k : U64) :
    http3.allowed_kind k = ok (!Http3Spec.isReservedH2FrameType k.val) :=
  allowed_kind_spec k

/-- Sections 7.2 and 7.2.8: the frame types `known_kind` names are the types
section 7.2 defines (`isDefinedFrameType`), the HTTP/2 types of section
7.2.8 (`isReservedH2FrameType`), and RFC 9218's two `PRIORITY_UPDATE`
types, 0xf0700 and 0xf0701; every other type is unknown. -/
theorem known_kind_rfc (v : U64) :
    http3.known_kind v = ok (Http3Spec.isDefinedFrameType v.val ||
      Http3Spec.isReservedH2FrameType v.val || v.val == 984832 || v.val == 984833) :=
  known_kind_spec v

/-- Section 8.1: the wire value of each HTTP/3 error code. -/
theorem error_codes_rfc : ErrorCodesRfc :=
  error_codes_spec

end Http3Rfc
