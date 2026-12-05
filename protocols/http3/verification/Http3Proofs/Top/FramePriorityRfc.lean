import Http3Proofs.Top.FramesRfc

set_option autoImplicit false

/-! # The frame reader on `PRIORITY_UPDATE` types (RFC 9114 sections 7.1, 7.2.8, 9)

This crate reads a frame of type 0xf0700 or 0xf0701 as RFC 9218's
`PRIORITY_UPDATE`. RFC 9114 reads it as an extension frame (section 9): an
`unknown` frame of its payload's octets, with no error (`checkPayload`).
`frame_rfc` and `frames_rfc` claim nothing of these two types; the
theorems here do.

`frame_priority_rfc`: after any octets whose first frame (`splitFrame`) is
of one of these types and whole, the frame reader has decided: it refuses
the frame, or it gives a frame of that type and length, leaves the octets
after the frame unread, and splits the payload into the element ID's
integer and the octets after it (`decodeVarint`). `frames_priority_rfc`
states the same after `ReadFrame::reset`, from any reader state, against
`splitFrames`: the octets left unread split as the rest of the frames.

A refusal is RFC 9218's (an element ID that is not a request stream's, a
priority field value of other than printable ASCII, or of more than 4096
octets), a rule set no spec in `rfc/` holds: the theorems claim nothing of
when the reader refuses. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3

namespace Http3Rfc

/-- An octet as the specs read it. -/
local notation "OCTS" l => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) l

/-- The octets of `input` at a span. -/
local notation "SEG" input "," sp => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b))
  (List.take (UScalar.val (fictionet_codec.parse.Span.end sp) - UScalar.val (fictionet_codec.parse.Span.start sp))
    (List.drop (UScalar.val (fictionet_codec.parse.Span.start sp)) input))

/-- What the frame claim says of a whole frame of a `PRIORITY_UPDATE` type. -/
theorem priority_claim (input : List U8) (s : http3.ReadFrame) (hc : Frame.FrameClaim input s)
    (r : Http3Spec.RawFrame) (rest : Http3Spec.Bytes)
    (hsplit : Http3Spec.splitFrame (octs input) = some (r, rest))
    (hpri : r.type = 984832 ∨ r.type = 984833) :
    (∃ e, s.out = some (.Err e)) ∨ ∃ f, s.out = some (.Ok (.Last f)) ∧
      octs (input.drop s.used.val) = rest ∧ Frame.PriMeans input r.type r.payload f := by
  unfold Frame.FrameClaim at hc
  rw [hsplit] at hc
  exact hc.2 hpri

/-- RFC 9114 sections 7.1, 7.2.8 and 9. After any octets (fewer than
`usize::MAX`) whose first frame is whole and of type 0xf0700 or 0xf0701,
the frame reader's output `o` is a refusal, or the frame: of that type and
length, the octets after it left unread, and the payload, which the spec
reads with no error as an `unknown` frame, split into the element ID's
integer and the octets of the value's span. -/
theorem frame_priority_rfc (input : List U8) (hlen : input.length < Usize.max) :
    ∃ s o s', (do
        let p ← http3.Frame.parser
        input.foldlM http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      ∀ (r : Http3Spec.RawFrame) (rest : Http3Spec.Bytes),
        Http3Spec.splitFrame (OCTS input) = some (r, rest) →
        r.type = 984832 ∨ r.type = 984833 →
        (∃ e, o = some (.Err e)) ∨
        ∃ f, o = some (.Ok (.Last f)) ∧
          (OCTS (input.drop s.used.val)) = rest ∧
          Http3Spec.checkPayload r = { frame := some (.unknown r.type r.payload) } ∧
          f.header.kind.value.val = r.type ∧ f.header.length.value.val = r.payload.length ∧
          ∃ p : http3.PriorityUpdate,
            (f.payload = .PriorityUpdateRequest p ∨ f.payload = .PriorityUpdatePush p) ∧
            Http3Spec.decodeVarint r.payload = some (p.element.value.val, SEG input, p.value) := by
  obtain ⟨s0, hs0, hat⟩ := Frame.parser_at
  obtain ⟨s, hrun, hc⟩ := Frame.head_run input [] s0 hat (by simpa using hlen)
  refine ⟨s, s.out, { s with out := none }, by rw [hs0, bind_ok]; exact hrun, rfl, ?_⟩
  intro r rest hsplit hpri
  rw [List.nil_append] at hc
  rcases priority_claim input s hc r rest hsplit hpri with he | ⟨f, hf, hrest, hk, hl, p, hp, -, hd⟩
  · exact Or.inl he
  · have hck := Frame.check_priority r.type r.payload hpri
    exact Or.inr ⟨f, hf, hrest, hck, hk, hl, p, hp, hd⟩

/-- RFC 9114 sections 7.1, 7.2.8 and 9. After `ReadFrame::reset`, from any
reader state `s0`, and then any octets (fewer than `usize::MAX`) whose
first frame in the spec's split (`splitFrames`) is of type 0xf0700 or
0xf0701, the frame reader's output `o` is a refusal, or the frame: of that
type and length, the octets after it left unread, whose split is the rest
of the frames and the same trailing octets, and the payload, which the spec
reads with no error as an `unknown` frame, split into the element ID's
integer and the octets of the value's span. -/
theorem frames_priority_rfc (s0 : http3.ReadFrame) (input : List U8)
    (hlen : input.length < Usize.max) :
    ∃ s o s', (do
        let p ← http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset s0
        input.foldlM http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      ∀ (r : Http3Spec.RawFrame) (fs : List Http3Spec.RawFrame) (left : Http3Spec.Bytes),
        Http3Spec.splitFrames (OCTS input) = (r :: fs, left) →
        r.type = 984832 ∨ r.type = 984833 →
        (∃ e, o = some (.Err e)) ∨
        ∃ f, o = some (.Ok (.Last f)) ∧
          Http3Spec.splitFrames (OCTS (input.drop s.used.val)) = (fs, left) ∧
          Http3Spec.checkPayload r = { frame := some (.unknown r.type r.payload) } ∧
          f.header.kind.value.val = r.type ∧ f.header.length.value.val = r.payload.length ∧
          ∃ p : http3.PriorityUpdate,
            (f.payload = .PriorityUpdateRequest p ∨ f.payload = .PriorityUpdatePush p) ∧
            Http3Spec.decodeVarint r.payload = some (p.element.value.val, SEG input, p.value) := by
  obtain ⟨p0, hp0, hat⟩ := Frame.reset_at s0
  obtain ⟨s, hrun, hc⟩ := Frame.head_run input [] p0 hat (by simpa using hlen)
  refine ⟨s, s.out, { s with out := none }, by rw [hp0, bind_ok]; exact hrun, rfl, ?_⟩
  intro r fs left hsplits hpri
  rw [List.nil_append] at hc
  rcases hsp : Http3Spec.splitFrame (octs input) with _ | ⟨r', rest⟩
  · have := Frames.splitFrames_none _ hsp
    rw [show (OCTS input) = octs input from rfl, this] at hsplits
    cases hsplits
  · have hsome := Frames.splitFrames_some _ _ _ hsp
    rw [show (OCTS input) = octs input from rfl, hsome] at hsplits
    simp only [Prod.mk.injEq, List.cons.injEq] at hsplits
    obtain ⟨⟨rfl, hfs⟩, hleft⟩ := hsplits
    rcases priority_claim input s hc r' rest hsp hpri with he | ⟨f, hf, hrest, hk, hl, p, hp, -, hd⟩
    · exact Or.inl he
    · have hck := Frame.check_priority r'.type r'.payload hpri
      refine Or.inr ⟨f, hf, ?_, hck, hk, hl, p, hp, hd⟩
      rw [show (OCTS (input.drop s.used.val)) = octs (input.drop s.used.val) from rfl, hrest,
        ← hfs, ← hleft]

#print axioms Http3Rfc.frame_priority_rfc
#print axioms Http3Rfc.frames_priority_rfc

end Http3Rfc
