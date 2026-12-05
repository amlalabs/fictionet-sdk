import Http3Proofs.Lemmas.FrameHead

set_option autoImplicit false

/-! # The frame reader against RFC 9114 (sections 7.1, 7.2, 7.2.4, 8.1)

`frame_rfc`: after any octets, `Frame::parser()` given them one at a time
(`Bytewise::byte`) has the outcome the spec's reading of a stream
(`splitFrame`, then `checkPayload`) gives them:

* while the octets end inside the frame, it gives no frame, and at a clean
  end of the stream (`Parse::end`) it refuses the truncated frame (section
  7.1);
* once the frame is whole, it gives the frame `checkPayload` reads with no
  error required or permitted, its meaning `F` and the octets after it left
  unread, or it refuses the frame, and then the spec requires or permits an
  error for it, or the frame is a SETTINGS frame of more than the 2048
  octets or 128 parameters this reader keeps, or one with
  `SETTINGS_ENABLE_CONNECT_PROTOCOL` above 1, which RFC 9220 section 3
  forbids.

RFC 9218's `PRIORITY_UPDATE` frames (types 0xf0700 and 0xf0701), which the
reader reads by RFC 9218, are outside the HTTP/3 spec, which reads them as
unknown frames: the theorem claims nothing of them. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3

namespace Http3Rfc

/-- An octet as the specs read it. -/
local notation "OCTS" l => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) l

/-- The octets of `input` at a span. -/
local notation "SEG" input "," sp => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b))
  (List.take (UScalar.val (fictionet_codec.parse.Span.end sp) - UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) input))

theorem end_cut (s : http3.ReadFrame) (ha : s.at ≠ .Done) (hu : s.used.val ≠ 0) :
    ∃ e s', http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.end s = ok (.Err e, s') := by
  have hu' : ¬ s.used = 0#usize := fun e => hu (by rw [e]; rfl)
  refine ⟨.Shape .Cut, s, ?_⟩
  simp only [http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.end, Frame.at_eq, ha,
    decide_false, Bool.false_eq_true, ↓reduceIte, hu', core.convert.IntoFrom.into,
    http3.Error.Insts.CoreConvertFromFlaw.from, bind_ok]

/-- RFC 9114 sections 7.1, 7.2, 7.2.4 and 7.2.4.1. After any octets (fewer
than `usize::MAX`), the frame reader's output `o` is the outcome of the
spec's reading (`splitFrame`, `checkPayload`) of them: no frame while they
end inside one, and a refusal at the end of the stream; for a whole frame
of a type other than RFC 9218's, the frame the spec reads with no error,
with the octets after it left unread, or a refusal of one for which the
spec requires or permits an error, or one this reader keeps no room for, or
one RFC 9220 refuses. -/
theorem frame_rfc (input : List U8) (hlen : input.length < Usize.max) :
    ∃ s o s', (do
        let p ← http3.Frame.parser
        input.foldlM http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      match Http3Spec.splitFrame (OCTS input) with
      | none => (∀ v, o ≠ some (.Ok v)) ∧
          (input ≠ [] → o = none → ∃ e s'',
            http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.end s = ok (.Err e, s''))
      | some (r, rest) => r.type ≠ 984832 → r.type ≠ 984833 →
        match o with
        | some (.Ok (.Last f)) =>
          (OCTS (input.drop s.used.val)) = rest ∧
          (Http3Spec.checkPayload r).must = [] ∧ (Http3Spec.checkPayload r).may = [] ∧
          f.header.kind.value.val = r.type ∧ f.header.length.value.val = r.payload.length ∧
          ∃ F, (Http3Spec.checkPayload r).frame = some F ∧
            match f.payload, F with
            | .Data sp, .data d => d = SEG input, sp
            | .Headers sp, .headers d => d = SEG input, sp
            | .CancelPush v, .cancelPush n => n = v.value.val
            | .Settings st, .settings ps => (SEG input, st.entries.span) = r.payload ∧
                ps.length = st.entries.count.val
            | .PushPromise pp, .pushPromise n d => n = pp.push_id.value.val ∧
                d = SEG input, pp.field_section
            | .Goaway v, .goaway n => n = v.value.val
            | .MaxPushId v, .maxPushId n => n = v.value.val
            | .Unknown sp, .unknown _ d => d = SEG input, sp
            | _, _ => False
        | some (.Err _) =>
          (Http3Spec.checkPayload r).must ≠ [] ∨ (Http3Spec.checkPayload r).may ≠ [] ∨
          (r.type = Http3Spec.FrameType.settings ∧ (2048 < r.payload.length ∨
            128 < (Http3Spec.settingsParams r.payload).1.length ∨
            ∃ st ∈ (Http3Spec.settingsParams r.payload).1, st.id = 8 ∧ 1 < st.value))
        | _ => False := by
  obtain ⟨s0, hs0, hat⟩ := Frame.parser_at
  obtain ⟨s, hrun, hc⟩ := Frame.head_run input [] s0 hat (by simpa using hlen)
  refine ⟨s, s.out, { s with out := none }, by rw [hs0, bind_ok]; exact hrun, rfl, ?_⟩
  rw [List.nil_append] at hc
  unfold Frame.FrameClaim at hc
  split at hc
  · rename_i hsplit
    rw [hsplit]
    obtain ⟨hno, hend⟩ := hc
    exact ⟨hno, fun hne ho => by
      obtain ⟨ha, hu⟩ := hend hne ho
      exact end_cut s ha hu⟩
  · rename_i r rest hsplit
    rw [hsplit]
    intro h1 h2
    have hc := hc.1 h1 h2
    rcases ho : s.out with _ | ⟨fed | e⟩
    · simp only [ho] at hc
    · rcases fed with f | f
      · simp only [ho] at hc
      · simp only [ho] at hc
        obtain ⟨hrest, hacc⟩ := hc
        obtain ⟨hm, hy, hk, hl, F, hF, hM⟩ := hacc h1 h2
        refine ⟨hrest, hm, hy, hk, hl, F, hF, ?_⟩
        unfold Frame.Means Frame.seg at hM
        rcases f with ⟨hd, pl⟩
        cases pl <;> cases F <;> simp only at hM ⊢ <;> exact hM
    · simp only [ho] at hc
      exact hc h1 h2

#print axioms Http3Rfc.frame_rfc

end Http3Rfc
