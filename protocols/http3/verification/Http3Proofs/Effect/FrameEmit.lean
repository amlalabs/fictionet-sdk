import Http3Proofs.Effect.PayloadFits
import Http3Proofs.Effect.FrameHeader
import Http3Proofs.Effect.IdThenBytes
import Http3Proofs.Effect.SettingsEmit

set_option autoImplicit false

/-! # Effect lemmas for `http3.Frame.emitter`

Single owning `Effect` module for `http3.Frame.emitter` (both forward
construction lemmas and inversion lemmas for soundness). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Frame

namespace Http3Rfc.FrameEmit

theorem cast64 (z : Usize) : (UScalar.cast .U64 z).val = z.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  have : z.val ≤ Usize.max := by scalar_tac
  have : Usize.max ≤ 2 ^ 64 - 1 := by
    cases System.Platform.numBits_eq <;> simp [Usize.max, Usize.numBits, *]
  have h64 : (2 : Nat) ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
  rw [h64]
  omega

theorem u64_bne (x y : U64) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem size_check (H : http3.FrameHeader) (z : Usize) (h : H.length.value.val = z.val) :
    (H.length.value != UScalar.cast .U64 z) = false := by
  rw [u64_bne, cast64, h]; simp

/-- A frame payload whose wire form is a spanned octet slice. -/
inductive SpannedPayload (p : http3.Payload) (sp : fictionet_codec.parse.Span) : Prop where
  | data (h : p = .Data sp)
  | headers (h : p = .Headers sp)
  | unknown (h : p = .Unknown sp)

/-- A frame payload whose wire form is a single variable-length integer. -/
inductive OneIntPayload (p : http3.Payload) (v : quic.varint.VarInt) : Prop where
  | cancelPush (h : p = .CancelPush v)
  | goaway (h : p = .Goaway v)
  | maxPushId (h : p = .MaxPushId v)

/-- `Frame::emitter` on a frame whose payload is spanned octets. -/
theorem emit_spanned_eff (f : http3.Frame) (sp : fictionet_codec.parse.Span)
    (bytes sl : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter f.header = ok (.Ok s))
    (hpl : SpannedPayload f.payload sp)
    (hfits : http3.Payload.fits f.payload f.header.kind.value = ok true)
    (z : Usize) (hz : fictionet_codec.parse.Span.len sp = ok z)
    (hlen : f.header.length.value.val = z.val)
    (hsl : fictionet_codec.parse.Span.of sp bytes = ok (some sl))
    (pb : fictionet_codec.emit.PutBytes) (hpb : fictionet_codec.emit.PutBytes.new sl = ok pb)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s (.Bytes pb) = ok put) :
    http3.Frame.emitter f bytes = ok (.Ok put) := by
  have hb := size_check f.header z hlen
  rcases f with ⟨H, pl⟩
  simp only at hes hpl hfits hlen hb
  cases hpl with
  | data h | headers h | unknown h =>
    subst h
    simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte]
    first | rw [payload_size_data] | rw [payload_size_headers] | rw [payload_size_unknown]
    simp only [hz, lift, hb, Bool.false_eq_true, ↓reduceIte, hsl, core.option.Option.ok_or,
      Library.result_branch_ok, bind_ok, hpb, hput]

/-- `Frame::emitter` on a frame whose payload is one integer. -/
theorem emit_one_eff (f : http3.Frame) (v : quic.varint.VarInt) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter f.header = ok (.Ok s))
    (hpl : OneIntPayload f.payload v)
    (hfits : http3.Payload.fits f.payload f.header.kind.value = ok true)
    (hlen : f.header.length.value.val = (UScalar.cast UScalarTy.Usize v.width).val)
    (p : quic.varint.PutInteger) (hp : quic.varint.VarInt.emitter v = ok (.Ok p))
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s (.Id p) = ok put) :
    http3.Frame.emitter f bytes = ok (.Ok put) := by
  have hb := size_check f.header (UScalar.cast UScalarTy.Usize v.width) hlen
  rcases f with ⟨H, pl⟩
  simp only at hes hpl hfits hlen hb
  cases hpl with
  | cancelPush h | goaway h | maxPushId h =>
    subst h
    simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte]
    first | rw [payload_size_cancelPush] | rw [payload_size_goaway] | rw [payload_size_maxPushId]
    rw [varint_size_spec]
    simp only [bind_ok, lift, hb, Bool.false_eq_true, ↓reduceIte, hp, Library.result_branch_ok, hput]

/-- `Frame::emitter` on a SETTINGS frame. -/
theorem emit_settings_eff (f : http3.Frame) (st : http3.Settings) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter f.header = ok (.Ok s))
    (hpl : f.payload = .Settings st)
    (hfits : http3.Payload.fits f.payload f.header.kind.value = ok true)
    (z : Usize) (hz : fictionet_codec.parse.Span.len st.entries.span = ok z)
    (hlen : f.header.length.value.val = z.val)
    (pb : fictionet_codec.emit.PutBytes) (hse : http3.Settings.emitter st bytes = ok (.Ok pb))
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s (.Bytes pb) = ok put) :
    http3.Frame.emitter f bytes = ok (.Ok put) := by
  have hb := size_check f.header z hlen
  rcases f with ⟨H, pl⟩
  simp only at hes hpl hfits hlen hb
  subst hpl
  simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte]
  rw [payload_size_settings]
  simp only [hz, bind_ok, lift, hb, Bool.false_eq_true, ↓reduceIte, hse, Library.result_branch_ok, hput]

/-- `Frame::emitter` on a `PUSH_PROMISE` frame. -/
theorem emit_push_eff (f : http3.Frame) (pp : http3.PushPromise) (bytes : Slice U8)
    (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (hes : http3.FrameHeader.emitter f.header = ok (.Ok s))
    (hpl : f.payload = .PushPromise pp)
    (hfits : http3.Payload.fits f.payload f.header.kind.value = ok true)
    (z : Usize) (hz : fictionet_codec.parse.Span.len pp.field_section = ok z)
    (hlen : f.header.length.value.val =
      (core.num.Usize.saturating_add (UScalar.cast UScalarTy.Usize pp.push_id.width) z).val)
    (q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes)
    (hq : http3.id_then_bytes pp.push_id pp.field_section bytes = ok (.Ok q))
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (hput : fictionet_codec.parse.Seq.new s (.PushPromise q) = ok put) :
    http3.Frame.emitter f bytes = ok (.Ok put) := by
  have hb := size_check f.header _ hlen
  rcases f with ⟨H, pl⟩
  simp only at hes hpl hfits hlen hb
  subst hpl
  simp only [http3.Frame.emitter, hes, Library.result_branch_ok, bind_ok, hfits, ↓reduceIte,
    pushPromise_size_eq pp z hz, lift, hb, Bool.false_eq_true]
  rw [pushPromise_emitter_eq]
  simp only [hq, Library.result_branch_ok, bind_ok, hput]

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : x >>= f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  rw [bind_tc_eq] at h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- Common prelude inverted from `http3.Frame.emitter f bytes = ok (.Ok put)`. -/
structure EmitterPrelude (f : http3.Frame) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload) where
  s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger
  header_ok : http3.FrameHeader.emitter f.header = ok (.Ok s)
  fits_ok : http3.Payload.fits f.payload f.header.kind.value = ok true
  z : Usize
  size_eq : http3.Payload.size f.payload = ok z
  len_eq : f.header.length.value.val = z.val

theorem frame_emitter_prelude (f : http3.Frame) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    Nonempty (EmitterPrelude f bytes put) := by
  unfold http3.Frame.emitter at he
  obtain ⟨r, hr, he1⟩ := bind_ok_inv he
  rcases r with s | e
  · simp only [Library.result_branch_ok, bind_ok] at he1
    obtain ⟨b, hb, he2⟩ := bind_ok_inv he1
    cases b
    · simp at he2
    · simp only [↓reduceIte] at he2
      obtain ⟨z, hz, he3⟩ := bind_ok_inv he2
      simp only [lift, bind_ok] at he3
      split at he3
      · simp at he3
      · rename_i hne
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        exact ⟨{
          s := s, header_ok := hr, fits_ok := hb, z := z, size_eq := hz,
          len_eq := by rw [hne, cast64]
        }⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at he1

/-- Inversion of `http3.Frame.emitter` on a spanned payload. -/
structure EmitSpannedInv (s : fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger)
    (sp : fictionet_codec.parse.Span) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload) where
  sl : Slice U8
  pb : fictionet_codec.emit.PutBytes
  span_eq : fictionet_codec.parse.Span.of sp bytes = ok (some sl)
  put_eq : fictionet_codec.emit.PutBytes.new sl = ok pb
  seq_eq : fictionet_codec.parse.Seq.new s (.Bytes pb) = ok put

theorem frame_emitter_inv_spanned (f : http3.Frame) (sp : fictionet_codec.parse.Span)
    (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (pre : EmitterPrelude f bytes put)
    (hpl : SpannedPayload f.payload sp)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    Nonempty (EmitSpannedInv pre.s sp bytes put) := by
  have hbne := size_check f.header pre.z pre.len_eq
  unfold http3.Frame.emitter at he
  simp only [pre.header_ok, Library.result_branch_ok, bind_ok, pre.fits_ok, ↓reduceIte,
    pre.size_eq, lift, hbne, Bool.false_eq_true] at he
  obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc sp bytes)
  cases hpl with
  | data hpl | headers hpl | unknown hpl =>
    rw [hpl] at he
    rcases o with _ | sl
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        residual_flaw] at he
    obtain ⟨pb, hpb, -⟩ := putBytes_new_spec sl
    obtain ⟨q, hq, -, -⟩ := seq_new_spec pre.s (http3.PutPayload.Bytes pb)
    simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok, hpb, hq,
      ok.injEq, core.result.Result.Ok.injEq] at he
    subst he
    exact ⟨{ sl := sl, pb := pb, span_eq := ho, put_eq := hpb, seq_eq := hq }⟩

theorem frame_emitter_inv_one (f : http3.Frame) (v : quic.varint.VarInt) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (pre : EmitterPrelude f bytes put)
    (hpl : OneIntPayload f.payload v)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    ∃ p : quic.varint.PutInteger, quic.varint.VarInt.emitter v = ok (.Ok p) ∧
      fictionet_codec.parse.Seq.new pre.s (.Id p) = ok put := by
  have hbne := size_check f.header pre.z pre.len_eq
  unfold http3.Frame.emitter at he
  simp only [pre.header_ok, Library.result_branch_ok, bind_ok, pre.fits_ok, ↓reduceIte,
    pre.size_eq, lift, hbne, Bool.false_eq_true] at he
  cases hpl with
  | cancelPush hpl | goaway hpl | maxPushId hpl =>
    rw [hpl] at he
    obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
    rcases r1 with p | e
    · obtain ⟨q, hq, -, -⟩ := seq_new_spec pre.s (http3.PutPayload.Id p)
      simp only [Library.result_branch_ok, bind_ok, hq, ok.injEq, core.result.Result.Ok.injEq] at h1'
      subst h1'
      exact ⟨p, h1, hq⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch, residual_flaw] at h1'

theorem frame_emitter_inv_settings (f : http3.Frame) (st : http3.Settings) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (pre : EmitterPrelude f bytes put) (hpl : f.payload = .Settings st)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    ∃ pb : fictionet_codec.emit.PutBytes, http3.Settings.emitter st bytes = ok (.Ok pb) ∧
      fictionet_codec.parse.Seq.new pre.s (.Bytes pb) = ok put := by
  have hbne := size_check f.header pre.z pre.len_eq
  unfold http3.Frame.emitter at he
  simp only [pre.header_ok, Library.result_branch_ok, bind_ok, pre.fits_ok, ↓reduceIte,
    pre.size_eq, lift, hbne, Bool.false_eq_true] at he
  rw [hpl] at he
  obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
  rcases r1 with pb | e
  · obtain ⟨q, hq, -, -⟩ := seq_new_spec pre.s (http3.PutPayload.Bytes pb)
    simp only [Library.result_branch_ok, bind_ok, hq, ok.injEq, core.result.Result.Ok.injEq] at h1'
    subst h1'
    exact ⟨pb, h1, hq⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h1'

theorem frame_emitter_inv_push (f : http3.Frame) (pp : http3.PushPromise) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (pre : EmitterPrelude f bytes put) (hpl : f.payload = .PushPromise pp)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    ∃ q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes,
      http3.id_then_bytes pp.push_id pp.field_section bytes = ok (.Ok q) ∧
      fictionet_codec.parse.Seq.new pre.s (.PushPromise q) = ok put := by
  have hbne := size_check f.header pre.z pre.len_eq
  unfold http3.Frame.emitter at he
  simp only [pre.header_ok, Library.result_branch_ok, bind_ok, pre.fits_ok, ↓reduceIte,
    pre.size_eq, lift, hbne, Bool.false_eq_true] at he
  rw [hpl] at he
  dsimp only at he
  rw [pushPromise_emitter_eq] at he
  obtain ⟨r1, h1, h1'⟩ := bind_ok_inv he
  rcases r1 with q | e
  · obtain ⟨q', hq', -, -⟩ := seq_new_spec pre.s (http3.PutPayload.PushPromise q)
    simp only [Library.result_branch_ok, bind_ok, hq', ok.injEq, core.result.Result.Ok.injEq] at h1'
    subst h1'
    exact ⟨q, h1, hq'⟩
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at h1'

theorem frame_emitter_inv_priority (f : http3.Frame) (p : http3.PriorityUpdate) (bytes : Slice U8)
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq quic.varint.PutInteger quic.varint.PutInteger) http3.PutPayload)
    (pre : EmitterPrelude f bytes put)
    (hpl : f.payload = .PriorityUpdateRequest p ∨ f.payload = .PriorityUpdatePush p)
    (he : http3.Frame.emitter f bytes = ok (.Ok put)) :
    ∃ q : fictionet_codec.parse.Seq quic.varint.PutInteger fictionet_codec.emit.PutBytes,
      http3.id_then_bytes p.element p.value bytes = ok (.Ok q) ∧
      fictionet_codec.parse.Seq.new pre.s (.PriorityUpdate q) = ok put := by
  have hbne := size_check f.header pre.z pre.len_eq
  unfold http3.Frame.emitter at he
  simp only [pre.header_ok, Library.result_branch_ok, bind_ok, pre.fits_ok, ↓reduceIte,
    pre.size_eq, lift, hbne, Bool.false_eq_true] at he
  obtain ⟨o, ho, -, -⟩ := Library.ok_of_spec (CodecRfc.Span.span_of_rfc p.value bytes)
  rcases hpl with hpl | hpl <;>
  ( rw [hpl] at he
    rcases o with _ | sl1
    · simp [ho, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        residual_flaw] at he
    simp only [ho, core.option.Option.ok_or, Library.result_branch_ok, bind_ok] at he
    split at he
    · simp at he
    obtain ⟨iter, -, he⟩ := bind_ok_inv he
    obtain ⟨valid, -, he⟩ := bind_ok_inv he
    split at he
    · obtain ⟨r2, h2, h2'⟩ := bind_ok_inv he
      rcases r2 with q | e
      · obtain ⟨q', hq', -, -⟩ := seq_new_spec pre.s (http3.PutPayload.PriorityUpdate q)
        simp only [Library.result_branch_ok, bind_ok, hq', ok.injEq,
          core.result.Result.Ok.injEq] at h2'
        subst h2'
        rw [priorityUpdate_emitter_eq] at h2
        exact ⟨q, h2, hq'⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at h2'
    · simp at he )

end Http3Rfc.FrameEmit
