import FictionetProtoHttp3
import Library
import Http3.Facts.ProtoSpec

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

/-- `MAX_VARINT` is `2^62 - 1`. -/
theorem max_varint : http3.MAX_VARINT = ok 4611686018427387903#u64 := by
  unfold http3.MAX_VARINT fictionet_proto_quic.quic.MAX_VARINT
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec
    (U64.ShiftLeft_IScalar_spec (1#u64) (62#i32) (by decide) (by decide))
  have hz62 : z.val = 4611686018427387904 := by
    rw [hzv]
    simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  obtain ⟨y, hy, hyv⟩ := Library.ok_of_spec (U64.sub_spec (x := z) (y := 1#u64) (by scalar_tac))
  rw [hz, bind_ok, hy]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hyv.1, hz62]
  rfl

/-- Sections 6.2.3, 7.2.8 and 8.1: `is_reserved` holds of exactly the values
`0x1f * N + 0x21` that a variable-length integer can carry. -/
theorem is_reserved_rfc (v : U64) :
    http3.is_reserved v =
      ok (Http3Spec.isGrease v.val && decide (v.val ≤ Http3Spec.varintMax)) := by
  unfold http3.is_reserved
  rw [max_varint]
  have hmax : Http3Spec.varintMax = 4611686018427387903 := rfl
  rw [hmax]
  by_cases h1 : 33 ≤ v.val
  · have h1' : v ≥ 33#u64 := by scalar_tac
    simp only [h1', ↓reduceIte, bind_ok]
    by_cases h2 : v.val ≤ 4611686018427387903
    · have h2' : v ≤ 4611686018427387903#u64 := by scalar_tac
      simp only [h2', ↓reduceIte]
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (U64.sub_spec (x := v) (y := 33#u64)
        (by scalar_tac))
      rw [hz, bind_ok]
      simp only [core.num.U64.is_multiple_of, UScalar.is_multiple_of, hzv, Http3Spec.isGrease]
      have : (33#u64).val = 33 := rfl
      have h31 : (31#u64).val = 31 := rfl
      rw [this, h31]
      simp [h1, h2]
    · have h2' : ¬ v ≤ 4611686018427387903#u64 := by scalar_tac
      simp only [h2', ↓reduceIte]
      simp [h2]
  · have h1' : ¬ v ≥ 33#u64 := by scalar_tac
    simp only [h1', ↓reduceIte]
    simp [Http3Spec.isGrease, h1]

/-- Section 7.2.8: the frame header reader refuses a frame type exactly when
it is one of the HTTP/2 types without an HTTP/3 counterpart. -/
theorem allowed_kind_rfc (k : U64) :
    http3.allowed_kind k = ok (!Http3Spec.isReservedH2FrameType k.val) := by
  unfold http3.allowed_kind
  split
  all_goals first
    | (simp only [bind_ok, ok.injEq]; decide)
    | (rename_i h2 h6 h8 h9
       have e2 : k.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
       have e6 : k.val ≠ 6 := fun e => h6 (UScalar.eq_of_val_eq (by rw [e]; rfl))
       have e8 : k.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq (by rw [e]; rfl))
       have e9 : k.val ≠ 9 := fun e => h9 (UScalar.eq_of_val_eq (by rw [e]; rfl))
       simp [Http3Spec.isReservedH2FrameType, e2, e6, e8, e9])

/-- Sections 7.2 and 7.2.8: the frame types `known_kind` names are the types
section 7.2 defines (`isDefinedFrameType`), the HTTP/2 types of section
7.2.8 (`isReservedH2FrameType`), and RFC 9218's two `PRIORITY_UPDATE`
types, 0xf0700 and 0xf0701; every other type is unknown. -/
theorem known_kind_rfc (v : U64) :
    http3.known_kind v = ok (Http3Spec.isDefinedFrameType v.val ||
      Http3Spec.isReservedH2FrameType v.val || v.val == 984832 || v.val == 984833) := by
  unfold http3.known_kind
  have h0 : 0#u64 ≤ v := by scalar_tac
  simp only [h0, ↓reduceIte]
  by_cases h9 : v ≤ 9#u64
  · simp only [h9, ↓reduceIte]
    have hv : v.val ≤ 9 := by scalar_tac
    have hc : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨
        v.val = 6 ∨ v.val = 7 ∨ v.val = 8 ∨ v.val = 9 := by omega
    rcases hc with h | h | h | h | h | h | h | h | h | h <;>
      simp [h, Http3Spec.isDefinedFrameType, Http3Spec.isReservedH2FrameType,
        Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
        Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.goaway,
        Http3Spec.FrameType.maxPushId]
  · simp only [h9, ↓reduceIte]
    have hv : 9 < v.val := by scalar_tac
    split
    all_goals first
      | (simp only [ok.injEq]; decide)
      | (rename_i a b c
         have e1 : v.val ≠ 13 := fun e => a (UScalar.eq_of_val_eq (by rw [e]; rfl))
         have e2 : v.val ≠ 984832 := fun e => b (UScalar.eq_of_val_eq (by rw [e]; rfl))
         have e3 : v.val ≠ 984833 := fun e => c (UScalar.eq_of_val_eq (by rw [e]; rfl))
         simp only [Http3Spec.isDefinedFrameType, Http3Spec.isReservedH2FrameType,
           Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
           Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise,
           Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId, ok.injEq]
         simp only [Bool.false_eq, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
         omega)

/-- Section 8.1: the wire value of each HTTP/3 error code. -/
theorem error_codes_rfc :
    http3.error_code.NO_ERROR.val = Http3Spec.H3Error.noError.code ∧
    http3.error_code.GENERAL_PROTOCOL_ERROR.val =
      Http3Spec.H3Error.generalProtocolError.code ∧
    http3.error_code.INTERNAL_ERROR.val = Http3Spec.H3Error.internalError.code ∧
    http3.error_code.STREAM_CREATION_ERROR.val = Http3Spec.H3Error.streamCreationError.code ∧
    http3.error_code.CLOSED_CRITICAL_STREAM.val = Http3Spec.H3Error.closedCriticalStream.code ∧
    http3.error_code.FRAME_UNEXPECTED.val = Http3Spec.H3Error.frameUnexpected.code ∧
    http3.error_code.FRAME_ERROR.val = Http3Spec.H3Error.frameError.code ∧
    http3.error_code.EXCESSIVE_LOAD.val = Http3Spec.H3Error.excessiveLoad.code ∧
    http3.error_code.ID_ERROR.val = Http3Spec.H3Error.idError.code ∧
    http3.error_code.SETTINGS_ERROR.val = Http3Spec.H3Error.settingsError.code ∧
    http3.error_code.MISSING_SETTINGS.val = Http3Spec.H3Error.missingSettings.code ∧
    http3.error_code.REQUEST_REJECTED.val = Http3Spec.H3Error.requestRejected.code ∧
    http3.error_code.REQUEST_CANCELLED.val = Http3Spec.H3Error.requestCancelled.code ∧
    http3.error_code.REQUEST_INCOMPLETE.val = Http3Spec.H3Error.requestIncomplete.code ∧
    http3.error_code.MESSAGE_ERROR.val = Http3Spec.H3Error.messageError.code ∧
    http3.error_code.CONNECT_ERROR.val = Http3Spec.H3Error.connectError.code ∧
    http3.error_code.VERSION_FALLBACK.val = Http3Spec.H3Error.versionFallback.code := by
  simp only [http3.error_code.NO_ERROR, http3.error_code.GENERAL_PROTOCOL_ERROR,
    http3.error_code.INTERNAL_ERROR, http3.error_code.STREAM_CREATION_ERROR,
    http3.error_code.CLOSED_CRITICAL_STREAM, http3.error_code.FRAME_UNEXPECTED,
    http3.error_code.FRAME_ERROR, http3.error_code.EXCESSIVE_LOAD, http3.error_code.ID_ERROR,
    http3.error_code.SETTINGS_ERROR, http3.error_code.MISSING_SETTINGS,
    http3.error_code.REQUEST_REJECTED, http3.error_code.REQUEST_CANCELLED,
    http3.error_code.REQUEST_INCOMPLETE, http3.error_code.MESSAGE_ERROR,
    http3.error_code.CONNECT_ERROR, http3.error_code.VERSION_FALLBACK, Http3Spec.H3Error.code]
  decide

end Http3Rfc
