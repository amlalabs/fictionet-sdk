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

The top theorems of `protocols/http3` against the HTTP/3 RFC spec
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
  (pin := 15346280047805902495)

#rfc_acceptance Http3Rfc.allowed_kind_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant http3.allowed_kind := fun _ => ok true)
  (refutes := fun claim => by
    have h := claim 2#u64
    simp only [ok.injEq] at h
    revert h
    decide)
  (pin := 5231550001895240728)

#rfc_acceptance Http3Rfc.known_kind_rfc
  (witness := ⟨0#u64, trivial⟩)
  (mutant http3.known_kind := fun _ => ok false)
  (refutes := fun claim => by
    have h := claim 0#u64
    simp only [ok.injEq] at h
    revert h
    decide)
  (pin := 4284177983831995446)

/-! ## The stream header (Sections 6.2 and 6.2.2)

The refutation is a reader that ignores every octet, on the control stream
type 0x00, which the spec reads as a whole header. -/

#rfc_acceptance Http3Rfc.stream_header_rfc
  (witness := ⟨[], trivial⟩)
  (mutant http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, s', hrun, hnext, hm⟩ := claim [0#u8]
    have hdec : Http3Spec.decodeVarint
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) [0#u8]) = some (0, []) := by
      decide
    rw [hdec] at hm
    have hs : s.out = none := by
      unfold http3.StreamHeader.parser http3.ReadStreamHeader.EMPTY at hrun
      simp [Http3Rfc.parser_eq, List.foldlM_cons] at hrun
      subst hrun
      rfl
    have ho : o = none := by
      simp [http3.ReadStreamHeader.Insts.Fictionet_codecMachineSourceResultFedStreamHeaderFlaw.next,
        hs] at hnext
      exact hnext.1.symm
    simp only [Http3Spec.StreamType.push, show ¬ (0 : Nat) = 1 by decide, ↓reduceIte] at hm
    obtain ⟨h, hoh, -⟩ := hm
    rw [ho] at hoh
    cases hoh)
  (pin := 15313207626893525742)

/-! ## The frame reader (Sections 7.1, 7.2, 7.2.4, 7.2.4.1)

The refutation is a reader that ignores every octet, on an empty DATA
frame (type 0x00, length 0), which the spec reads whole with no error: the
claim needs an output for it, and that reader gives none. -/

#rfc_acceptance Http3Rfc.frame_rfc
  (witness := ⟨[], by have := Http3Rfc.usize_big; simp; omega, trivial⟩)
  (mutant http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s, o, s', hrun, hnext, hm⟩ :=
      claim [0#u8, 0#u8] (by have := Http3Rfc.usize_big; simp; omega)
    have hsplit : Http3Spec.splitFrame
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) [0#u8, 0#u8]) =
        some (⟨0, []⟩, []) := by decide
    rw [hsplit] at hm
    have hs : s.out = none := by
      obtain ⟨s0, hs0, hat⟩ := Http3Rfc.Frame.parser_at
      rw [hs0] at hrun
      simp [List.foldlM_cons] at hrun
      subst hrun
      exact hat.out
    have ho : o = none := by
      simp [http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next, hs] at hnext
      exact hnext.1.symm
    subst ho
    exact hm (by decide) (by decide))
  (pin := 2972585102159426242)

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
    obtain ⟨s, o, s', hrun, hnext, hm⟩ :=
      claim s0 [0#u8, 0#u8] (by have := Http3Rfc.usize_big; simp; omega)
    have hsplit : Http3Spec.splitFrames
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) [0#u8, 0#u8]) =
        ([⟨0, []⟩], []) := by decide
    rw [hsplit] at hm
    have hs : s.out = none := by
      obtain ⟨p0, hp0, hat⟩ := Http3Rfc.Frame.reset_at s0
      rw [hp0] at hrun
      simp [List.foldlM_cons] at hrun
      subst hrun
      exact hat.out
    have ho : o = none := by
      simp [http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next, hs] at hnext
      exact hnext.1.symm
    subst ho
    exact hm (by decide) (by decide))
  (pin := 3505891582321125977)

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
    obtain ⟨s, o, s', hrun, hnext, hm⟩ :=
      claim priorityFrame (by have := Http3Rfc.usize_big; simp [priorityFrame]; omega)
    have hs : s.out = none := by
      obtain ⟨s0, hs0, hat⟩ := Http3Rfc.Frame.parser_at
      rw [hs0] at hrun
      simp [priorityFrame, List.foldlM_cons] at hrun
      subst hrun
      exact hat.out
    have ho : o = none := by
      simp [http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next, hs] at hnext
      exact hnext.1.symm
    subst ho
    rcases hm _ _ priorityFrame_split (Or.inl rfl) with ⟨e, he⟩ | ⟨f, hf, -⟩
    · cases he
    · cases hf)
  (pin := 15866084753399002110)

#rfc_acceptance Http3Rfc.frames_priority_rfc
  (witness := by
    obtain ⟨s0, -, -⟩ := Http3Rfc.Frame.parser_at
    exact ⟨s0, [], by have := Http3Rfc.usize_big; simp; omega, trivial⟩)
  (mutant http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte := fun s _ => ok s)
  (refutes := fun claim => by
    obtain ⟨s0, -, -⟩ := Http3Rfc.Frame.parser_at
    obtain ⟨s, o, s', hrun, hnext, hm⟩ :=
      claim s0 priorityFrame (by have := Http3Rfc.usize_big; simp [priorityFrame]; omega)
    have hsplit : Http3Spec.splitFrames
        (List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) priorityFrame) =
        ([⟨984832, [0]⟩], []) := by decide
    have hs : s.out = none := by
      obtain ⟨p0, hp0, hat⟩ := Http3Rfc.Frame.reset_at s0
      rw [hp0] at hrun
      simp [priorityFrame, List.foldlM_cons] at hrun
      subst hrun
      exact hat.out
    have ho : o = none := by
      simp [http3.ReadFrame.Insts.Fictionet_codecMachineSourceResultFedFrameError.next, hs] at hnext
      exact hnext.1.symm
    subst ho
    rcases hm _ _ _ hsplit (Or.inl rfl) with ⟨e, he⟩ | ⟨f, hf, -⟩
    · cases he
    · cases hf)
  (pin := 14125753953931526785)

/-! ## Writing a stream header (Sections 6.2, 6.2.2, 6.2.3)

The witness is the control stream header, type 0x00 in one octet. The
first refutation is an emitter that refuses every header; the second one
that accepts every header, on the push type without a push ID. -/

/-- The control stream header, type 0 in one octet. -/
def control : http3.StreamHeader := ⟨⟨0#u64, 1#u8⟩, none⟩

#rfc_acceptance Http3Rfc.stream_header_emit_rfc
  (witness := ⟨control, ⟨0, by decide, by decide⟩, (fun _ h => nomatch h),
    (by simp [control, Http3Spec.StreamType.push]), trivial⟩)
  (mutant http3.StreamHeader.emitter := fun _ => ok (.Err .Size))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim control ⟨0, by decide, by decide⟩ (fun _ h => nomatch h)
      (by simp [control, Http3Spec.StreamType.push])
    simp at hput)
  (pin := 14416307932495644992)

/-- The push stream type, 0x01, with no push ID. -/
def pushBare : http3.StreamHeader := ⟨⟨1#u64, 1#u8⟩, none⟩

#rfc_acceptance Http3Rfc.stream_header_emit_refuses
  (witness := ⟨pushBare, by simp [pushBare, Http3Spec.StreamType.push], trivial⟩)
  (mutant http3.StreamHeader.emitter := fun _ => ok (.Ok (.Kind ⟨0#u64, 0#u8⟩)))
  (refutes := fun claim => by
    have := claim pushBare (by simp [pushBare, Http3Spec.StreamType.push])
    simp at this)
  (pin := 3746525188991235129)

/-! ## Writing a frame (Sections 7.1, 7.2, 7.2.4, 7.2.8)

The witness is an empty DATA frame, type 0x00 and length 0 in one octet
each, over no octets. The refutation is an emitter that refuses every
frame, on that frame. -/

/-- An empty DATA frame: type 0 and length 0 in one octet each. -/
def emptyData : http3.Frame := ⟨⟨⟨0#u64, 1#u8⟩, ⟨0#u64, 1#u8⟩⟩, .Data ⟨0#usize, 0#usize⟩⟩

/-- No octets. -/
def noBytes : Slice U8 := Slice.new U8

theorem emptyData_send : Http3Spec.SendableFrame (.data []) :=
  ⟨⟨[0, 0], [0], [0], [], by decide, rfl, by decide, rfl⟩, trivial⟩

theorem emptyData_type : emptyData.header.kind.value.val = (Http3Spec.Frame.data []).type := rfl

theorem emptyData_pri : (Http3Spec.Frame.data []).type ≠ 984832 ∧
    (Http3Spec.Frame.data []).type ≠ 984833 := by decide


#rfc_acceptance Http3Rfc.frame_emit_rfc
  (witness := ⟨emptyData, noBytes, .data [], emptyData_send, emptyData_type, emptyData_pri,
    ⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩, by simp [emptyData],
    ⟨by decide, by decide, rfl, rfl⟩, trivial⟩)
  (mutant http3.Frame.emitter := fun _ _ => ok (.Err .Length))
  (refutes := fun claim => by
    obtain ⟨put, hput, -⟩ := claim emptyData noBytes (.data []) emptyData_send emptyData_type
      emptyData_pri ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩ (by simp [emptyData])
      ⟨by decide, by decide, rfl, rfl⟩
    simp at hput)
  (pin := 6047125491596601403)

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
def dataOne : http3.FrameHeader := ⟨⟨0#u64, 1#u8⟩, ⟨1#u64, 1#u8⟩⟩

#rfc_acceptance Http3Rfc.FrameEmitSound.frame_emit_sound
  (witness := by
    obtain ⟨put, hput, -⟩ := Http3Rfc.frame_emit_rfc emptyData noBytes (.data []) emptyData_send
      emptyData_type emptyData_pri ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩
      (by simp [emptyData]) ⟨by decide, by decide, rfl, rfl⟩
    exact ⟨emptyData, noBytes, put, noBytes_len, hput, trivial⟩)
  (mutant http3.Frame.emitter := fun f _ => do
    let r ← http3.FrameHeader.emitter f.header
    match r with
    | .Ok s => ok (.Ok ⟨s, .Bytes ⟨noBytes⟩, false, false, false⟩)
    | .Err e => ok (.Err e))
  (refutes := fun claim => by
    obtain ⟨s, Wk, Wl, hes, hh, hlk, hll, -, -⟩ := Http3Rfc.FrameEmit.header_emit dataOne
      (by decide) (by intro h; simp [Http3Rfc.Frame.OneInt, dataOne] at h)
      ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩
    obtain ⟨F, -, -, hrun⟩ := claim ⟨dataOne, .Data ⟨0#usize, 0#usize⟩⟩ noBytes
      ⟨s, .Bytes ⟨noBytes⟩, false, false, false⟩ noBytes_len (by simp [hes])
    let out : Slice U8 := Slice.from [0#u8, 0#u8, 0#u8] (by have := Http3Rfc.usize_big; simp; omega)
    obtain ⟨n, put', out', hemit, hn, -, -⟩ := hrun out (by simp [dataOne, out, Slice.from_val])
    obtain ⟨n0, put0, out0, hemit0, hn0, -, -⟩ := Http3Rfc.FrameEmit.frame_whole s
      (.Bytes ⟨noBytes⟩) (Wk ++ Wl) noBytes.val hh (Http3Rfc.FrameEmit.bytes_put noBytes) out
      (by simp [hlk, hll, dataOne, out, Slice.from_val, show noBytes.val = [] from rfl])
    rw [hemit0] at hemit
    simp only [ok.injEq, Prod.mk.injEq] at hemit
    rw [← hemit.1.1] at hn
    simp [hlk, hll, dataOne, show noBytes.val = [] from rfl] at hn hn0
    omega)
  (pin := 3206128546546009410)

/-! ## Coverage

The writer: `frame_emit_sound` covers every frame `Frame::emitter` takes,
RFC 9218's `PRIORITY_UPDATE` (0xf0700, 0xf0701) included, which RFC 9114
reads as an extension frame (`unknown`, section 9); `frame_emit_rfc`, the
converse, claims nothing of those two types.

The reader: `frame_rfc` and `frames_rfc` cover `splitFrame`, `splitFrames`
and `checkPayload` for every type but 0xf0700 and 0xf0701, which this crate
reads by RFC 9218. For those two, `frame_priority_rfc` and
`frames_priority_rfc` cover the same rules: the frame is consumed exactly
as `splitFrame` and `splitFrames` cut it, and when the reader gives it, it
is the `unknown` frame `checkPayload` reads, its payload split at the
element ID's integer (`decodeVarint`). When the reader refuses one is
RFC 9218's rule (element ID, printable ASCII, 4096 octets), which no spec
in `rfc/` holds, so no theorem claims it.

Rules still not covered, and why:

* `H3Error.code`: the crate holds the codes only as the constants of
  `error_code`, and no function of it maps an outcome to a code.
  `error_codes_rfc` proves each constant is its `H3Error.code`, but the
  test counts only statements about a translated function.
* `CanSendCode`, `NoErrorCodeChoice`: which error code an endpoint sends is
  the endpoint's choice; the crate has no code that chooses one. -/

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
