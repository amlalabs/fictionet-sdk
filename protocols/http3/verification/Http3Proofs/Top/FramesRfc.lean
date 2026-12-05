import Http3Proofs.Top.FrameRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! # Reading a stream of frames (RFC 9114 section 7.1)

A stream's frame octets are read one frame at a time: the frame reader,
`ReadFrame::reset` after each frame, is given the octets the last frame
left unread. `frames_rfc`: after `reset`, from any reader state, the frame
reader reads the first frame of the spec's split of the octets
(`splitFrames`) as `frame_rfc` states. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc

namespace Frames

theorem split_nil : Http3Spec.splitFrame [] = none := by decide

/-- Any fuel at least the octets' count splits them the same way. -/
theorem aux_fuel : ∀ (n m : Nat) (bs : Http3Spec.Bytes), bs.length ≤ n → bs.length ≤ m →
    Http3Spec.splitFramesAux n bs = Http3Spec.splitFramesAux m bs := by
  intro n
  induction n with
  | zero =>
    intro m bs hn hm
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb
    cases m with
    | zero => rfl
    | succ m => simp [Http3Spec.splitFramesAux, split_nil]
  | succ n ih =>
    intro m bs hn hm
    cases m with
    | zero =>
      have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hb
      simp [Http3Spec.splitFramesAux, split_nil]
    | succ m =>
      simp only [Http3Spec.splitFramesAux]
      rcases h : Http3Spec.splitFrame bs with _ | ⟨f, rest⟩
      · rfl
      · have hr := Http3Spec.splitFrame_shorter h
        simp only
        rw [ih m rest (by omega) (by omega)]

theorem splitFrames_none (bs : Http3Spec.Bytes) (h : Http3Spec.splitFrame bs = none) :
    Http3Spec.splitFrames bs = ([], bs) := by
  unfold Http3Spec.splitFrames
  cases hl : bs.length with
  | zero => rfl
  | succ n => simp [Http3Spec.splitFramesAux, h]

theorem splitFrames_some (bs rest : Http3Spec.Bytes) (r : Http3Spec.RawFrame)
    (h : Http3Spec.splitFrame bs = some (r, rest)) :
    Http3Spec.splitFrames bs =
      (r :: (Http3Spec.splitFrames rest).1, (Http3Spec.splitFrames rest).2) := by
  have hr := Http3Spec.splitFrame_shorter h
  unfold Http3Spec.splitFrames
  obtain ⟨n, hn⟩ : ∃ n, bs.length = n + 1 := ⟨bs.length - 1, by omega⟩
  rw [hn]
  simp only [Http3Spec.splitFramesAux, h]
  rw [aux_fuel n rest.length rest (by omega) le_rfl]

end Frames

/-- An octet as the specs read it. -/
local notation "OCTS" l => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) l

/-- The octets of `input` at a span. -/
local notation "SEG" input "," sp => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b))
  (List.take (UScalar.val (fictionet_codec.parse.Span.end sp) - UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) input))

/-- RFC 9114 section 7.1. After `ReadFrame::reset`, from any reader state
`s0`, and then any octets (fewer than `usize::MAX`), the frame reader's
output `o` is the first frame of the spec's split of them (`splitFrames`). -/
theorem frames_rfc (s0 : http3.ReadFrame) (input : List U8) (hlen : input.length < Usize.max) :
    ∃ s o s', (do
        let p ← http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset s0
        input.foldlM http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      match Http3Spec.splitFrames (OCTS input) with
      | ([], _) => (∀ v, o ≠ some (.Ok v)) ∧
          (input ≠ [] → o = none → ∃ e s'',
            http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.end s = ok (.Err e, s''))
      | (r :: fs, left) => r.type ≠ 984832 → r.type ≠ 984833 →
        match o with
        | some (.Ok (.Last f)) =>
          Http3Spec.splitFrames (OCTS (input.drop s.used.val)) = (fs, left) ∧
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
  obtain ⟨p0, hp0, hat⟩ := Frame.reset_at s0
  obtain ⟨s, hrun, hc⟩ := Frame.head_run input [] p0 hat (by simpa using hlen)
  exists s, s.out, { s with out := none }
  refine ⟨by rw [hp0, bind_ok]; exact hrun, Frame.next_eq s, ?_⟩
  rw [List.nil_append] at hc
  unfold Frame.FrameClaim at hc
  split at hc
  · rename_i hsplit
    rw [Frames.splitFrames_none _ hsplit]
    obtain ⟨hno, hend⟩ := hc
    exact ⟨hno, fun hne ho => by
      obtain ⟨ha, hu⟩ := hend hne ho
      exact Frame.end_cut s ha hu⟩
  · rename_i r rest hsplit
    rw [Frames.splitFrames_some _ _ _ hsplit]
    intro h1 h2
    have hc := hc.1 h1 h2
    rcases ho : s.out with _ | ⟨fed | e⟩
    · simp only [ho] at hc
    · rcases fed with f | f
      · simp only [ho] at hc
      · simp only [ho] at hc
        obtain ⟨ad⟩ := hc.2 h1 h2
        refine ⟨by rw [show (OCTS (input.drop s.used.val)) = octs (input.drop s.used.val) from rfl,
          hc.1], ad.must_nil, ad.may_nil, ?_⟩
        refine ⟨ad.kind_eq, ad.len_eq, ?_⟩
        exists ad.spec_frame
        refine ⟨ad.frame_eq, ?_⟩
        have hM := ad.means
        unfold Frame.Means Frame.seg at hM
        rcases f with ⟨hd, pl⟩
        generalize ad.spec_frame = sf at hM ⊢
        cases pl <;> cases sf <;> exact hM
    · simp only [ho] at hc
      exact hc h1 h2

#print axioms Http3Rfc.frames_rfc

end Http3Rfc
