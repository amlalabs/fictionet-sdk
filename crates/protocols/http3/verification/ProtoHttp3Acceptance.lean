import RfcAcceptance
import Http3Proofs.Lemmas.Basics
import Http3Proofs.Top.StreamHeader
import Http3Proofs.Top.FrameRfc
import Http3Proofs.Lemmas.StreamEmit
import Http3Proofs.Top.FrameEmitRfc
import Http3Proofs.Top.FramesRfc
import Http3Proofs.Top.FrameEmitSound
import Http3Proofs.Top.FramePriorityRfc

/-! # RFC acceptance of the HTTP/3 codec

The top theorems of `crates/protocols/http3` against the HTTP/3 RFC spec
(`rfc/http3`, `Http3ProtoSpec`, RFC 9114), each checked by
`#rfc_acceptance`, and the coverage of the spec's codec rules. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_proto_http3

namespace Http3Acceptance

/-! ## Values on the wire (Sections 7.2.8, 8.1) -/

#rfc_acceptance Http3Rfc.is_reserved_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant http3.is_reserved := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 33#u64
    simp only [ok.injEq] at h
    revert h
    decide)
  (pin := 13846227257721542859)

#rfc_acceptance Http3Rfc.allowed_kind_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant http3.allowed_kind := fun _ => ok true)
  (refutes := fun claim => by
    have h := claim 2#u64
    simp only [ok.injEq] at h
    revert h
    decide)
  (pin := 11879871618010033986)

#rfc_acceptance Http3Rfc.known_kind_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant http3.known_kind := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 0#u64
    simp only [ok.injEq] at h
    revert h
    decide)
  (pin := 3397301890719170785)

/-! ## The stream header (Sections 6.2 and 6.2.2)

The refutation is a reader that ignores every octet, on the control stream
type 0x00, which the spec reads as a whole header. -/

#rfc_acceptance Http3Rfc.stream_header_rfc
  (witness := ⟨[], trivial⟩)
  (mutant http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, _, hrest⟩ := claim [0#u8]
    have hrun := hrest.1
    have hnext := hrest.2.1
    have hm := hrest.2.2
    have hdec : Http3Spec.decodeVarint
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) [0#u8]) = some (0, []) := by
      decide
    rw [hdec] at hm
    have hs : s.out = none := by
      obtain ⟨s0, hs0, hat⟩ := Http3Rfc.StreamHeader.parser_at
      rw [hs0] at hrun
      simp [List.foldlM_cons] at hrun
      rw [← hrun]
      exact hat.out
    have ho : o = none := by
      rw [Http3Rfc.StreamHeader.sh_next_eq, hs] at hnext
      simp only [ok.injEq, Prod.mk.injEq] at hnext
      exact hnext.1.symm
    simp only [Http3Spec.StreamType.push, show ¬ (0 : Nat) = 1 by decide, ↓reduceIte] at hm
    obtain ⟨h, hoh, -⟩ := hm
    rw [ho] at hoh
    cases hoh)
  (pin := 5856010863369953013)

/-! ## The frame reader (Sections 7.1, 7.2, 7.2.4, 7.2.4.1)

The refutation is a reader that ignores every octet, on an empty DATA
frame (type 0x00, length 0), which the spec reads whole with no error: the
claim needs an output for it, and that reader gives none. -/

#rfc_acceptance Http3Rfc.frame_rfc
  (witness := ⟨[], by have := Http3Rfc.usize_big; simp; omega, trivial⟩)
  (mutant http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, _, hrest⟩ := claim [0#u8, 0#u8] (by have := Http3Rfc.usize_big; simp; omega)
    have hrun := hrest.1
    have hnext := hrest.2.1
    have hm := hrest.2.2
    have hsplit : Http3Spec.splitFrame
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) [0#u8, 0#u8]) =
        some (⟨0, []⟩, []) := by decide
    rw [hsplit] at hm
    have hs : s.out = none := by
      obtain ⟨s0, hs0, hat⟩ := Http3Rfc.Frame.parser_at
      rw [hs0] at hrun
      simp [List.foldlM_cons] at hrun
      rw [← hrun]
      exact hat.out
    have ho : o = none := by
      rw [Http3Rfc.Frame.next_eq, hs] at hnext
      simp only [ok.injEq, Prod.mk.injEq] at hnext
      exact hnext.1.symm
    rw [ho] at hm
    exact hm (by decide) (by decide))
  (pin := 13566017004416451682)

/-! ## A stream of frames (Section 7.1)

The reader is reset from the state `Frame::parser()` gives. The refutation
is again a reader that ignores every octet, on an empty DATA frame, the
whole of the stream's split. -/

#rfc_acceptance Http3Rfc.frames_rfc
  (witness := by
    obtain ⟨s0, -, -⟩ := Http3Rfc.Frame.parser_at
    exact ⟨s0, [], by have := Http3Rfc.usize_big; simp; omega, trivial⟩)
  (mutant http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s0, -, -⟩ := Http3Rfc.Frame.parser_at
    obtain ⟨s, o, _, hrest⟩ := claim s0 [0#u8, 0#u8] (by have := Http3Rfc.usize_big; simp; omega)
    have hrun := hrest.1
    have hnext := hrest.2.1
    have hm := hrest.2.2
    have hsplit : Http3Spec.splitFrames
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) [0#u8, 0#u8]) =
        ([⟨0, []⟩], []) := by decide
    rw [hsplit] at hm
    have hs : s.out = none := by
      obtain ⟨p0, hp0, hat⟩ := Http3Rfc.Frame.reset_at s0
      rw [hp0] at hrun
      simp [List.foldlM_cons] at hrun
      rw [← hrun]
      exact hat.out
    have ho : o = none := by
      rw [Http3Rfc.Frame.next_eq, hs] at hnext
      simp only [ok.injEq, Prod.mk.injEq] at hnext
      exact hnext.1.symm
    rw [ho] at hm
    exact hm (by decide) (by decide))
  (pin := 9335898091479939944)

/-! ## The frame reader on `PRIORITY_UPDATE` types (Sections 7.1, 7.2.8, 9)

The refutation is again a reader that ignores every octet, on a whole
frame of type 0xf0700 (in four octets), length 1, element ID 0: the claim
needs the reader to refuse it or give it, and that reader does neither. -/

/-- A `PRIORITY_UPDATE` frame for request stream 0 with an empty value. -/
def priorityFrame : List U8 := [0x80#u8, 0x0f#u8, 0x07#u8, 0x00#u8, 0x01#u8, 0x00#u8]

theorem priorityFrame_split : Http3Spec.splitFrame
    (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) priorityFrame) =
    some (⟨984832, [0]⟩, []) := by decide

#rfc_acceptance Http3Rfc.frame_priority_rfc
  (witness := ⟨[], by have := Http3Rfc.usize_big; simp; omega, trivial⟩)
  (mutant http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, _, hrest⟩ :=
      claim priorityFrame (by have := Http3Rfc.usize_big; simp [priorityFrame]; omega)
    have hrun := hrest.1
    have hnext := hrest.2.1
    have hm := hrest.2.2
    have hs : s.out = none := by
      obtain ⟨s0, hs0, hat⟩ := Http3Rfc.Frame.parser_at
      rw [hs0] at hrun
      simp [priorityFrame, List.foldlM_cons] at hrun
      rw [← hrun]
      exact hat.out
    have ho : o = none := by
      rw [Http3Rfc.Frame.next_eq, hs] at hnext
      simp only [ok.injEq, Prod.mk.injEq] at hnext
      exact hnext.1.symm
    rw [ho] at hm
    rcases hm _ _ priorityFrame_split (Or.inl rfl) with ⟨e, he⟩ | ⟨f, hf, -⟩
    · cases he
    · cases hf)
  (pin := 16359774128720595779)

#rfc_acceptance Http3Rfc.frames_priority_rfc
  (witness := by
    obtain ⟨s0, -, -⟩ := Http3Rfc.Frame.parser_at
    exact ⟨s0, [], by have := Http3Rfc.usize_big; simp; omega, trivial⟩)
  (mutant http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s0, -, -⟩ := Http3Rfc.Frame.parser_at
    obtain ⟨s, o, _, hrest⟩ :=
      claim s0 priorityFrame (by have := Http3Rfc.usize_big; simp [priorityFrame]; omega)
    have hrun := hrest.1
    have hnext := hrest.2.1
    have hm := hrest.2.2
    have hsplit : Http3Spec.splitFrames
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) priorityFrame) =
        ([⟨984832, [0]⟩], []) := by decide
    have hs : s.out = none := by
      obtain ⟨p0, hp0, hat⟩ := Http3Rfc.Frame.reset_at s0
      rw [hp0] at hrun
      simp [priorityFrame, List.foldlM_cons] at hrun
      rw [← hrun]
      exact hat.out
    have ho : o = none := by
      rw [Http3Rfc.Frame.next_eq, hs] at hnext
      simp only [ok.injEq, Prod.mk.injEq] at hnext
      exact hnext.1.symm
    rw [ho] at hm
    rcases hm _ _ _ hsplit (Or.inl rfl) with ⟨e, he⟩ | ⟨f, hf, -⟩
    · cases he
    · cases hf)
  (pin := 13560526138184051536)

/-! ## Writing a stream header (Sections 6.2, 6.2.2, 6.2.3)

The witness is the control stream header, type 0x00 in one octet. The
first refutation is an emitter that refuses every header; the second one
that accepts every header, on the push type without a push ID. -/

/-- The control stream header, type 0 in one octet. -/
def control : http3.StreamHeader :=
  http3.StreamHeader.mk (fictionet_proto_quic.quic.varint.VarInt.mk 0#u64 1#u8) none

#rfc_acceptance Http3Rfc.stream_header_emit_rfc
  (witness := by
    exists control, ⟨0, by decide, by decide⟩, (fun _ h => nomatch h),
      (by simp [control, Http3Spec.StreamType.push]))
  (mutant http3.StreamHeader.emitter := fun _ => ok (.Err .Size))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim control ⟨0, by decide, by decide⟩ (fun _ h => nomatch h)
      (by simp [control, Http3Spec.StreamType.push])
    simp at hput)
  (pin := 3300919824090400262)

/-- The push stream type, 0x01, with no push ID. -/
def pushBare : http3.StreamHeader :=
  http3.StreamHeader.mk (fictionet_proto_quic.quic.varint.VarInt.mk 1#u64 1#u8) none

#rfc_acceptance Http3Rfc.stream_header_emit_refuses
  (witness := ⟨pushBare, by simp [pushBare, Http3Spec.StreamType.push], trivial⟩)
  (mutant http3.StreamHeader.emitter := fun _ => do
    let r ← fictionet_proto_quic.quic.varint.VarInt.emitter
      (fictionet_proto_quic.quic.varint.VarInt.mk 0#u64 1#u8)
    match r with
    | .Ok p => ok (.Ok (.Kind p))
    | .Err _ => ok (.Err .Size))
  (refutes := fun claim => by
    have h := claim pushBare (by simp [pushBare, Http3Spec.StreamType.push])
    obtain ⟨p, hp, -⟩ := Http3Rfc.PutInt.emitter_ok
      (fictionet_proto_quic.quic.varint.VarInt.mk 0#u64 1#u8) 0 (by decide) (by decide)
    rw [hp] at h
    simp at h)
  (pin := 7326659936967281189)

/-! ## Writing a frame (Sections 7.1, 7.2, 7.2.4, 7.2.8)

The witness is an empty DATA frame, type 0x00 and length 0 in one octet
each, over no octets. The refutation is an emitter that refuses every
frame, on that frame. -/

/-- An empty DATA frame: type 0 and length 0 in one octet each. -/
def emptyData : http3.Frame :=
  http3.Frame.mk
    (http3.FrameHeader.mk
      (fictionet_proto_quic.quic.varint.VarInt.mk 0#u64 1#u8)
      (fictionet_proto_quic.quic.varint.VarInt.mk 0#u64 1#u8))
    (.Data (fictionet_codec.parse.Span.mk 0#usize 0#usize))

/-- No octets. -/
def noBytes : Slice U8 := Slice.new U8

theorem emptyData_send : Http3Spec.SendableFrame (.data []) := by
  refine ⟨?_, trivial⟩
  exists [0, 0], [0], [0], []

theorem emptyData_type : emptyData.header.kind.value.val = (Http3Spec.Frame.data []).type := rfl

theorem emptyData_pri : (Http3Spec.Frame.data []).type ≠ 984832 ∧
    (Http3Spec.Frame.data []).type ≠ 984833 := by decide

theorem emptyData_max : emptyData.header.length.value.val ≤ Usize.max := by
  have := Http3Rfc.usize_big
  show (0 : Nat) ≤ Usize.max
  omega

#rfc_acceptance Http3Rfc.frame_emit_rfc
  (witness := by
    exists emptyData, noBytes, .data [], emptyData_send, emptyData_type, emptyData_pri,
      ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩, emptyData_max,
      ⟨by decide, by decide, rfl, rfl⟩)
  (mutant http3.Frame.emitter := fun _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim emptyData noBytes (.data []) emptyData_send emptyData_type
      emptyData_pri ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩ emptyData_max
      ⟨by decide, by decide, rfl, rfl⟩
    simp at hput)
  (pin := 17521670027794259001)

/-! ## Everything the frame writer writes (Sections 7.1, 7.2, 7.2.4, 7.2.4.1, 7.2.8, 10.8)

The witness is the empty DATA frame above, which the writer takes. The
refutation is a writer that writes the header and skips the payload and
the check of the length against it: on a DATA header of length 1 it
writes two octets, where the claim needs the three of a whole frame. -/

theorem noBytes_len : (noBytes.val.length : Int) ≤ Isize.max := by
  have h := Isize.cMax_bound_concrete.1
  have h0 : noBytes.val.length = 0 := rfl
  omega

/-- A DATA header that says one octet follows. -/
def dataOne : http3.FrameHeader :=
  http3.FrameHeader.mk
    (fictionet_proto_quic.quic.varint.VarInt.mk 0#u64 1#u8)
    (fictionet_proto_quic.quic.varint.VarInt.mk 1#u64 1#u8)

/-- Named unpack of a single frame-emit call from `frame_emit_sound`. -/
private structure EmitCallOut
    (put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq fictionet_proto_quic.quic.varint.PutInteger
        fictionet_proto_quic.quic.varint.PutInteger) http3.PutPayload)
    (out : Slice U8) (len : Nat) where
  n : Usize
  put' : fictionet_codec.parse.Seq
    (fictionet_codec.parse.Seq fictionet_proto_quic.quic.varint.PutInteger
      fictionet_proto_quic.quic.varint.PutInteger) http3.PutPayload
  out' : Slice U8
  emitted : Http3Rfc.FrameEmit.FI.emit put out = ok ((n, true), put', out')
  len_eq : n.val = len

private theorem emit_call_of
    {put : fictionet_codec.parse.Seq
      (fictionet_codec.parse.Seq fictionet_proto_quic.quic.varint.PutInteger
        fictionet_proto_quic.quic.varint.PutInteger) http3.PutPayload}
    {out : Slice U8} {len : Nat} {P : Usize → Slice U8 → Prop}
    (h : ∃ (n : Usize) (put' : fictionet_codec.parse.Seq
        (fictionet_codec.parse.Seq fictionet_proto_quic.quic.varint.PutInteger
          fictionet_proto_quic.quic.varint.PutInteger) http3.PutPayload)
      (out' : Slice U8),
      Http3Rfc.FrameEmit.FI.emit put out = ok ((n, true), put', out') ∧
      n.val = len ∧ P n out') :
    Nonempty (EmitCallOut put out len) := by
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    n := _
    put' := _
    out' := _
    emitted := by assumption
    len_eq := by assumption
  }⟩

#rfc_acceptance Http3Rfc.FrameEmitSound.frame_emit_sound
  (witness := by
    obtain ⟨put, hput, -⟩ := Http3Rfc.frame_emit_rfc emptyData noBytes (.data []) emptyData_send
      emptyData_type emptyData_pri ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩
      emptyData_max ⟨by decide, by decide, rfl, rfl⟩
    exists emptyData, noBytes, put, noBytes_len, hput)
  (mutant http3.Frame.emitter := fun f _ => do
    let r ← http3.FrameHeader.emitter f.header
    match r with
    | .Ok s => do
      let pb ← fictionet_codec.emit.PutBytes.new noBytes
      let q ← fictionet_codec.parse.Seq.new s (.Bytes pb)
      ok (.Ok q)
    | .Err e => ok (.Err e))
  (refutes := fun claim => by
    obtain ⟨he⟩ := Http3Rfc.FrameEmit.header_emit dataOne
      (by decide) (by intro h; simp [Http3Rfc.Kinds.OneInt, dataOne] at h)
      ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩
    obtain ⟨pb, hpb, -⟩ := Http3Rfc.putBytes_new_spec noBytes
    obtain ⟨q, hq, -, -⟩ := Http3Rfc.seq_new_spec he.s (http3.PutPayload.Bytes pb)
    obtain ⟨F, -, -, hrun⟩ := claim
      (http3.Frame.mk dataOne (.Data (fictionet_codec.parse.Span.mk 0#usize 0#usize)))
      noBytes q noBytes_len (by simp [he.emitted, hpb, hq])
    let out : Slice U8 := Slice.from [0#u8, 0#u8, 0#u8] (by have := Http3Rfc.usize_big; simp; omega)
    obtain ⟨ec⟩ := emit_call_of (hrun out (by simp [dataOne, out, Slice.from_val]))
    obtain ⟨w0⟩ := Http3Rfc.FrameEmit.frame_whole he.s (.Bytes pb) (he.Wk ++ he.Wl) noBytes.val
      he.writes (Http3Rfc.FrameEmit.bytes_put noBytes pb hpb) q hq out
      (by simp [he.kind_len, he.len_len, dataOne, out, Slice.from_val,
        show noBytes.val = [] from rfl])
    have hemit := ec.emitted
    rw [w0.emitted] at hemit
    simp only [ok.injEq, Prod.mk.injEq] at hemit
    have hn := ec.len_eq
    have hn0 := w0.len_eq
    rw [← hemit.1.1] at hn
    simp [he.kind_len, he.len_len, dataOne, show noBytes.val = [] from rfl] at hn hn0
    omega)
  (pin := 3995315053921722804)

/-! ## Coverage -/

#rfc_coverage (spec := Http3.Spec.ProtoSpec)
  Http3Spec.decodeVarint => Http3Rfc.stream_header_rfc
  Http3Spec.isGrease => Http3Rfc.is_reserved_rfc
  Http3Spec.isReservedH2FrameType => Http3Rfc.allowed_kind_rfc
  Http3Spec.isDefinedFrameType => Http3Rfc.known_kind_rfc
  Http3Spec.splitFrame => Http3Rfc.frame_rfc
  Http3Spec.splitFrames => Http3Rfc.frames_rfc
  Http3Spec.exactlyOneVarint => Http3Rfc.frame_rfc
  Http3Spec.settingsParams => Http3Rfc.frame_rfc
  Http3Spec.hasDup => Http3Rfc.frame_rfc
  Http3Spec.isReservedH2Setting => Http3Rfc.frame_rfc
  Http3Spec.checkPayload => Http3Rfc.frame_rfc
  Http3Spec.VarintEncoding => Http3Rfc.stream_header_emit_rfc
  Http3Spec.SettingsEncoding => Http3Rfc.FrameEmitSound.frame_emit_sound
  Http3Spec.PayloadEncoding => Http3Rfc.FrameEmitSound.frame_emit_sound
  Http3Spec.EncodesFrame => Http3Rfc.FrameEmitSound.frame_emit_sound
  Http3Spec.EncodesUniHeader => Http3Rfc.stream_header_emit_rfc
  Http3Spec.SendableFrame => Http3Rfc.FrameEmitSound.frame_emit_sound
  Http3Spec.H3Error.code => not covered
  Http3Spec.CanSendCode => not covered
  Http3Spec.NoErrorCodeChoice => not covered

end Http3Acceptance
