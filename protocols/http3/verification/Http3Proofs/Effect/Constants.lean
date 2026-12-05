import FictionetProtoHttp3
import Library
import Http3.Facts.ProtoSpec

set_option autoImplicit false

/-! # Effect lemmas for HTTP/3 wire constants, predicates, and codec helpers

Single owning `Effect` module for:
- `http3.MAX_VARINT` (and `quic.MAX_VARINT`)
- `http3.is_reserved`, `http3.allowed_kind`, `http3.known_kind`
- `http3.error_code.*`
- `http3.found`, `fictionet_codec.parse.Fed.found`
- `http3.span_at`, `http3.Error.Insts.CoreConvertFromFlaw.from`
- `fictionet_codec.parse.Span.len`, `fictionet_codec.parse.Span.shifted`
- `fictionet_codec.emit.PutBytes.new`, `fictionet_codec.parse.Seq.new`
- `quic.varint.VarInt.size` -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http3 fictionet_proto_quic

namespace Http3Rfc

/-- Section 8.1: every HTTP/3 error code constant equals its RFC wire value. -/
structure ErrorCodesRfc : Prop where
  no_error : http3.error_code.NO_ERROR.val = Http3Spec.H3Error.noError.code
  general_protocol_error : http3.error_code.GENERAL_PROTOCOL_ERROR.val =
    Http3Spec.H3Error.generalProtocolError.code
  internal_error : http3.error_code.INTERNAL_ERROR.val = Http3Spec.H3Error.internalError.code
  stream_creation_error : http3.error_code.STREAM_CREATION_ERROR.val =
    Http3Spec.H3Error.streamCreationError.code
  closed_critical_stream : http3.error_code.CLOSED_CRITICAL_STREAM.val =
    Http3Spec.H3Error.closedCriticalStream.code
  frame_unexpected : http3.error_code.FRAME_UNEXPECTED.val = Http3Spec.H3Error.frameUnexpected.code
  frame_error : http3.error_code.FRAME_ERROR.val = Http3Spec.H3Error.frameError.code
  excessive_load : http3.error_code.EXCESSIVE_LOAD.val = Http3Spec.H3Error.excessiveLoad.code
  id_error : http3.error_code.ID_ERROR.val = Http3Spec.H3Error.idError.code
  settings_error : http3.error_code.SETTINGS_ERROR.val = Http3Spec.H3Error.settingsError.code
  missing_settings : http3.error_code.MISSING_SETTINGS.val = Http3Spec.H3Error.missingSettings.code
  request_rejected : http3.error_code.REQUEST_REJECTED.val = Http3Spec.H3Error.requestRejected.code
  request_cancelled : http3.error_code.REQUEST_CANCELLED.val =
    Http3Spec.H3Error.requestCancelled.code
  request_incomplete : http3.error_code.REQUEST_INCOMPLETE.val =
    Http3Spec.H3Error.requestIncomplete.code
  message_error : http3.error_code.MESSAGE_ERROR.val = Http3Spec.H3Error.messageError.code
  connect_error : http3.error_code.CONNECT_ERROR.val = Http3Spec.H3Error.connectError.code
  version_fallback : http3.error_code.VERSION_FALLBACK.val = Http3Spec.H3Error.versionFallback.code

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

/-- Effect lemma for `http3.is_reserved`. -/
theorem is_reserved_spec (v : U64) :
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

/-- Effect lemma for `http3.allowed_kind`. -/
theorem allowed_kind_spec (k : U64) :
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

/-- Effect lemma for `http3.known_kind`. -/
theorem known_kind_spec (v : U64) :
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

/-- Effect lemma for the `http3.error_code` constants. -/
theorem error_codes_spec : ErrorCodesRfc :=
  {
    no_error := by simp [http3.error_code.NO_ERROR, Http3Spec.H3Error.code]
    general_protocol_error := by
      simp [http3.error_code.GENERAL_PROTOCOL_ERROR, Http3Spec.H3Error.code]
    internal_error := by simp [http3.error_code.INTERNAL_ERROR, Http3Spec.H3Error.code]
    stream_creation_error := by
      simp [http3.error_code.STREAM_CREATION_ERROR, Http3Spec.H3Error.code]
    closed_critical_stream := by
      simp [http3.error_code.CLOSED_CRITICAL_STREAM, Http3Spec.H3Error.code]
    frame_unexpected := by simp [http3.error_code.FRAME_UNEXPECTED, Http3Spec.H3Error.code]
    frame_error := by simp [http3.error_code.FRAME_ERROR, Http3Spec.H3Error.code]
    excessive_load := by simp [http3.error_code.EXCESSIVE_LOAD, Http3Spec.H3Error.code]
    id_error := by simp [http3.error_code.ID_ERROR, Http3Spec.H3Error.code]
    settings_error := by simp [http3.error_code.SETTINGS_ERROR, Http3Spec.H3Error.code]
    missing_settings := by simp [http3.error_code.MISSING_SETTINGS, Http3Spec.H3Error.code]
    request_rejected := by simp [http3.error_code.REQUEST_REJECTED, Http3Spec.H3Error.code]
    request_cancelled := by simp [http3.error_code.REQUEST_CANCELLED, Http3Spec.H3Error.code]
    request_incomplete := by simp [http3.error_code.REQUEST_INCOMPLETE, Http3Spec.H3Error.code]
    message_error := by simp [http3.error_code.MESSAGE_ERROR, Http3Spec.H3Error.code]
    connect_error := by simp [http3.error_code.CONNECT_ERROR, Http3Spec.H3Error.code]
    version_fallback := by simp [http3.error_code.VERSION_FALLBACK, Http3Spec.H3Error.code]
  }

theorem found_none {T E : Type} : http3.found (T := T) (E := E) none = ok (.Ok none) := rfl

theorem found_last {T E : Type} (v : T) :
    http3.found (E := E) (some (.Ok (.Last v))) = ok (.Ok (some v)) := by
  simp [http3.found, fictionet_codec.parse.Fed.found]

theorem found_err {T E : Type} (e : E) :
    http3.found (T := T) (some (.Err e)) = ok (.Err e) := rfl

theorem fed_found_more {T : Type} (v : T) :
    fictionet_codec.parse.Fed.found (.More v) = ok v := rfl

theorem fed_found_last {T : Type} (v : T) :
    fictionet_codec.parse.Fed.found (.Last v) = ok v := rfl

theorem error_from_flaw (e : fictionet_codec.error.Flaw) :
    http3.Error.Insts.CoreConvertFromFlaw.from e = ok (.Shape e) := rfl

theorem residual_flaw {T : Type} (e : fictionet_codec.error.Flaw) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T http3.Error.Insts.CoreConvertFromFlaw (core.result.Result.Err e) =
      ok (core.result.Result.Err (http3.Error.Shape e)) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, error_from_flaw]

theorem varint_empty_value : quic.varint.VarInt.EMPTY.value = 0#u64 := by
  unfold quic.varint.VarInt.EMPTY; rfl

theorem varint_empty_width : quic.varint.VarInt.EMPTY.width = 1#u8 := by
  unfold quic.varint.VarInt.EMPTY; rfl

theorem streamHeader_empty_kind :
    http3.StreamHeader.EMPTY.kind = quic.varint.VarInt.EMPTY := by
  unfold http3.StreamHeader.EMPTY; rfl

theorem streamHeader_empty_push_id :
    http3.StreamHeader.EMPTY.push_id = none := by
  unfold http3.StreamHeader.EMPTY; rfl

theorem span_empty_start : fictionet_codec.parse.Span.EMPTY.start = 0#usize := by
  unfold fictionet_codec.parse.Span.EMPTY; rfl

theorem span_empty_end : fictionet_codec.parse.Span.EMPTY.end = 0#usize := by
  unfold fictionet_codec.parse.Span.EMPTY; rfl

theorem span_at_zero (n : Usize) :
    http3.span_at 0#usize n = ok { fictionet_codec.parse.Span.EMPTY with «end» := n } := by
  simp only [http3.span_at, lift, bind_ok]
  congr 1
  have heq : core.num.Usize.saturating_add 0#usize n = n := by
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have : (0#usize).val = 0 := rfl
    rw [this]
    have : n.val ≤ Usize.max := by scalar_tac
    simp only [zero_add]
    omega
  rw [heq]
  simp [span_empty_start]

theorem span_len_spec (sp : fictionet_codec.parse.Span) :
    ∃ z : Usize, fictionet_codec.parse.Span.len sp = ok z ∧ z.val = sp.end.val - sp.start.val := by
  refine ⟨core.num.Usize.saturating_sub sp.end sp.start, rfl, ?_⟩
  change (max 0 (sp.end.val - sp.start.val)) % 2 ^ UScalarTy.Usize.numBits = _
  rw [Nat.zero_max, Nat.mod_eq_of_lt]
  have := sp.end.hmax
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  scalar_tac

theorem span_shifted_spec (sp : fictionet_codec.parse.Span) (d a b : Usize)
    (ha : Usize.checked_add sp.start d = some a) (hb : Usize.checked_add sp.end d = some b) :
    fictionet_codec.parse.Span.shifted sp d =
      ok (some { fictionet_codec.parse.Span.EMPTY with start := a, «end» := b }) := by
  simp only [fictionet_codec.parse.Span.shifted, lift, ha, hb, bind_ok]

theorem putBytes_new_spec (sl : Slice U8) :
    ∃ pb : fictionet_codec.emit.PutBytes, fictionet_codec.emit.PutBytes.new sl = ok pb ∧
      pb.rest = sl := by
  unfold fictionet_codec.emit.PutBytes.new
  exact ⟨_, rfl, rfl⟩

theorem seq_new_spec {A B : Type} (a : A) (b : B) :
    ∃ s : fictionet_codec.parse.Seq A B, fictionet_codec.parse.Seq.new a b = ok s ∧
      s.first = a ∧ s.second = b := by
  unfold fictionet_codec.parse.Seq.new
  exact ⟨_, rfl, rfl, rfl⟩

theorem varint_size_spec (v : quic.varint.VarInt) :
    quic.varint.VarInt.size v = ok (UScalar.cast UScalarTy.Usize v.width) := rfl

end Http3Rfc
