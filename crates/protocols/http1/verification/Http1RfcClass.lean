import FictionetProtoHttp1
import Http1BridgeClass

/-! # The ABNF core rules DIGIT and HEXDIG (RFC 5234 B.1)

`digit_rfc` and `hexdig_rfc`: the translated byte classes `class::is_digit`
and `class::is_hex` accept exactly the octets that the RFC rules `DIGIT` and
`HEXDIG` (`rfc/http1`, `Http1ProtoSpec`) derive, for every octet a `u8`
holds. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

/-- A one-octet string is in `oneOf p` exactly when `p` holds of the octet. -/
theorem http1_oneOf_single (p : Http1Spec.Byte → Bool) (x : Http1Spec.Byte) :
    Http1Spec.oneOf p [x] ↔ p x = true := by
  unfold Http1Spec.oneOf
  constructor
  · rintro ⟨y, hy, hp⟩
    obtain rfl := (List.cons.inj hy).1
    exact hp
  · intro hp
    exact ⟨x, rfl, hp⟩

theorem digit_rfc (b : U8) :
    http1.class.is_digit b = ok true ↔ Http1Spec.DIGIT [UInt8.ofNat b.val] := by
  rw [Http1Bridge.is_digit_spec]
  simp only [ok.injEq]
  exact (http1_oneOf_single Http1Spec.isDigit (UInt8.ofNat b.val)).symm

theorem hexdig_rfc (b : U8) :
    http1.class.is_hex b = ok true ↔ Http1Spec.HEXDIG [UInt8.ofNat b.val] := by
  rw [Http1Bridge.is_hex_spec]
  simp only [ok.injEq]
  exact (http1_oneOf_single Http1Spec.isHexdig (UInt8.ofNat b.val)).symm
