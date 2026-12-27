import Http3Proofs.Effect.SettingPair
import Http3Proofs.Effect.Kinds

set_option autoImplicit false

/-! # Effect lemmas for `http3.Payload.fits`, `Payload.size`, `PushPromise.size`, and `PriorityUpdate.size`

Single owning `Effect` module for `http3.Payload.fits`, `http3.Payload.size`,
`http3.PushPromise.size`, and `http3.PriorityUpdate.size`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Kinds

namespace Http3Rfc.Frame

theorem payload_fits_data (sp : fictionet_codec.parse.Span) (k : U64) :
    http3.Payload.fits (.Data sp) k = ok (decide (k = 0#u64)) := rfl

theorem payload_fits_headers (sp : fictionet_codec.parse.Span) (k : U64) :
    http3.Payload.fits (.Headers sp) k = ok (decide (k = 1#u64)) := rfl

theorem payload_fits_cancelPush (v : quic.varint.VarInt) (k : U64) :
    http3.Payload.fits (.CancelPush v) k = ok (decide (k = 3#u64)) := rfl

theorem payload_fits_settings (st : http3.Settings) (k : U64) :
    http3.Payload.fits (.Settings st) k = ok (decide (k = 4#u64)) := rfl

theorem payload_fits_pushPromise (pp : http3.PushPromise) (k : U64) :
    http3.Payload.fits (.PushPromise pp) k = ok (decide (k = 5#u64)) := rfl

theorem payload_fits_goaway (v : quic.varint.VarInt) (k : U64) :
    http3.Payload.fits (.Goaway v) k = ok (decide (k = 7#u64)) := rfl

theorem payload_fits_maxPushId (v : quic.varint.VarInt) (k : U64) :
    http3.Payload.fits (.MaxPushId v) k = ok (decide (k = 13#u64)) := rfl

theorem payload_fits_priorityUpdateRequest (p : http3.PriorityUpdate) (k : U64) :
    http3.Payload.fits (.PriorityUpdateRequest p) k =
      if k = 984832#u64 then core.num.U64.is_multiple_of p.element.value 4#u64 else ok false := rfl

theorem payload_fits_priorityUpdatePush (p : http3.PriorityUpdate) (k : U64) :
    http3.Payload.fits (.PriorityUpdatePush p) k = ok (decide (k = 984833#u64)) := rfl

theorem payload_fits_unknown (sp : fictionet_codec.parse.Span) (k : U64) :
    http3.Payload.fits (.Unknown sp) k =
      ok (!(Http3Spec.isDefinedFrameType k.val || Http3Spec.isReservedH2FrameType k.val ||
        k.val == 984832 || k.val == 984833)) := by
  simp only [http3.Payload.fits, known_kind_spec, bind_ok]
  rfl

theorem payload_fits_unknown_true (sp : fictionet_codec.parse.Span) (k : U64) (h : Unknown k.val) :
    http3.Payload.fits (.Unknown sp) k = ok true := by
  rw [payload_fits_unknown]
  obtain ⟨h9, h13, h1, h2⟩ := h
  simp only [Http3Spec.isDefinedFrameType, Http3Spec.isReservedH2FrameType,
    Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush,
    Http3Spec.FrameType.settings, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.goaway,
    Http3Spec.FrameType.maxPushId, ok.injEq, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq]
  omega

theorem payload_size_data (sp : fictionet_codec.parse.Span) :
    http3.Payload.size (.Data sp) = fictionet_codec.parse.Span.len sp := rfl

theorem payload_size_headers (sp : fictionet_codec.parse.Span) :
    http3.Payload.size (.Headers sp) = fictionet_codec.parse.Span.len sp := rfl

theorem payload_size_unknown (sp : fictionet_codec.parse.Span) :
    http3.Payload.size (.Unknown sp) = fictionet_codec.parse.Span.len sp := rfl

theorem payload_size_cancelPush (v : quic.varint.VarInt) :
    http3.Payload.size (.CancelPush v) = quic.varint.VarInt.size v := rfl

theorem payload_size_goaway (v : quic.varint.VarInt) :
    http3.Payload.size (.Goaway v) = quic.varint.VarInt.size v := rfl

theorem payload_size_maxPushId (v : quic.varint.VarInt) :
    http3.Payload.size (.MaxPushId v) = quic.varint.VarInt.size v := rfl

theorem payload_size_settings (st : http3.Settings) :
    http3.Payload.size (.Settings st) = fictionet_codec.parse.Span.len st.entries.span := by
  unfold http3.Payload.size
  exact Settings.settings_size_eq st

theorem pushPromise_size_eq (pp : http3.PushPromise) (z : Usize)
    (hz : fictionet_codec.parse.Span.len pp.field_section = ok z) :
    http3.Payload.size (.PushPromise pp) =
      ok (core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize pp.push_id.width) z) := by
  unfold http3.Payload.size http3.PushPromise.size
  dsimp only
  rw [varint_size_spec]
  simp [hz]

theorem priorityUpdateRequest_size_eq (p : http3.PriorityUpdate) (z : Usize)
    (hz : fictionet_codec.parse.Span.len p.value = ok z) :
    http3.Payload.size (.PriorityUpdateRequest p) =
      ok (core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize p.element.width) z) := by
  unfold http3.Payload.size http3.PriorityUpdate.size
  dsimp only
  rw [varint_size_spec]
  simp [hz]

theorem priorityUpdatePush_size_eq (p : http3.PriorityUpdate) (z : Usize)
    (hz : fictionet_codec.parse.Span.len p.value = ok z) :
    http3.Payload.size (.PriorityUpdatePush p) =
      ok (core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize p.element.width) z) := by
  unfold http3.Payload.size http3.PriorityUpdate.size
  dsimp only
  rw [varint_size_spec]
  simp [hz]

end Http3Rfc.Frame
