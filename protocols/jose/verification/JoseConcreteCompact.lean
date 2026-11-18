module

public import JoseSharedBase64Encode
public import JoseSharedBase64Decode
public import JoseDecodeSound

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

abbrev sharedBase64 := indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url

/-- The concrete compact decoder accepts exactly the canonical envelope
with an Ed25519-sized signature and enough destination space. -/
theorem shared_compact_acceptance (wire header payload : Slice U8) :
    (∃ result header' payload',
      compact.decode_jws sharedBase64 wire header payload = ok (.Ok result, header', payload')) ↔
    ∃ h p s, wire.val = JoseProtoSpec.compact JoseProtoSpec.base64url h p s ∧
      s.length = 64 ∧ h.length ≤ header.val.length ∧ p.length ≤ payload.val.length :=
  translated_compact_acceptance sharedBase64 JoseProtoSpec.base64url shared_decodes64
    shared_decodesOnly64 JoseProtoSpec.base64url_no_dot wire header payload

/-- The initialized prefix of the concrete compact encoder decodes back
to the original header, payload and signature. -/
theorem shared_compact_roundtrip (inputHeader inputPayload output header payload : Slice U8)
    (signature : Array U8 64#usize)
    (cap : (JoseProtoSpec.compact JoseProtoSpec.base64url
      inputHeader.val inputPayload.val signature.val).length ≤ output.val.length)
    (headerFits : inputHeader.val.length ≤ header.val.length)
    (payloadFits : inputPayload.val.length ≤ payload.val.length) :
    ∃ stop wire received decoded header' payload',
      compact.encode_jws sharedBase64 inputHeader inputPayload signature output = ok (.Ok stop, wire) ∧
      received.val = wire.val.take stop.val ∧
      compact.decode_jws sharedBase64 received header payload = ok (.Ok decoded, header', payload') ∧
      header'.val.take decoded.header_bytes.val = inputHeader.val ∧
      payload'.val.take decoded.payload_bytes.val = inputPayload.val ∧
      decoded.signature.val = signature.val :=
  translated_compact_roundtrip sharedBase64 JoseProtoSpec.base64url json_base64_encodes
    shared_decodes64 JoseProtoSpec.base64url_no_dot inputHeader inputPayload output header payload
    signature cap headerFits payloadFits

/-- Work charged for one invoked segment decoder, with the exact input
and output slices and a witness from the shared base64url translation. -/
structure SegmentDecodeWork where
  input : Slice U8
  output : Slice U8
  checks : Nat
  ran : DecodeWork input output checks
  bounded : checks ≤ input.val.length / 4 + 2

private theorem compact_refusal (error : fictionet_proto_jose.Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual compact.DecodedJws
      (core.convert.FromSame fictionet_proto_jose.Error) (.Err error) = ok (.Err error) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Every compact decode returns an ordinary Rust result. The delimiter
scans visit each byte at most once. The shared base64url decoder is
invoked in signature, header, payload order, stopping at the first
refusal or a signature of the wrong size. Its total group and tail
checks are bounded by the number of complete quartets plus six. -/
theorem shared_compact_decode_work (wire header payload : Slice U8) :
    compact.decode_jws sharedBase64 wire header payload ⦃ result =>
      result.2.1.val.length = header.val.length ∧ result.2.2.val.length = payload.val.length ∧
      ∃ (framingChecks : Nat) (calls : List SegmentDecodeWork), FramingWork wire framingChecks ∧
        framingChecks ≤ wire.val.length + 1 ∧ calls.length ≤ 3 ∧
        (calls.map fun call : SegmentDecodeWork => call.input.val.length).sum ≤ wire.val.length ∧
        (calls.map SegmentDecodeWork.checks).sum ≤ wire.val.length / 4 + 6 ⦄ := by
  obtain ⟨outcome, frameRun, checks, frameTrace, frameBound⟩ := ok_of_spec (translated_split_work wire)
  cases outcome with
  | Err error =>
    rw [show compact.decode_jws sharedBase64 wire header payload = ok (.Err error, header, payload) by
      simp [compact.decode_jws, frameRun, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual], WP.spec_ok]
    exact ⟨rfl, rfl, checks, [], frameTrace, frameBound, by simp⟩
  | Ok layout =>
    obtain ⟨first, second⟩ := layout
    have framing := (translated_split_iff wire first second).mp frameRun
    have firstBefore : first.val + 1 ≤ second.val := framing.2.1.1
    have secondInside : second.val < wire.val.length := framing.2.2.1
    obtain ⟨sigStart, sigAdvance, sigStartVal⟩ := ok_of_spec
      (Usize.add_spec (x := second) (y := 1#usize) (by
        have := wire.length_ineq
        scalar_tac))
    obtain ⟨payloadStart, payloadAdvance, payloadStartVal⟩ := ok_of_spec
      (Usize.add_spec (x := first) (y := 1#usize) (by
        have := wire.length_ineq
        scalar_tac))
    change sigStart.val = second.val + 1 at sigStartVal
    change payloadStart.val = first.val + 1 at payloadStartVal
    obtain ⟨sigText, sigRead, sigView, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨sigStart⟩ wire (by
        change sigStart.val ≤ wire.val.length
        omega))
    obtain ⟨headerText, headerRead, headerView, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨first⟩ wire (by
        change first.val ≤ wire.val.length
        omega))
    obtain ⟨payloadText, payloadRead, payloadView, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨payloadStart, second⟩ wire (by
        change payloadStart.val ≤ second.val
        omega) (by
        change second.val ≤ wire.val.length
        omega))
    change sigText.val = wire.val.drop sigStart.val at sigView
    change headerText.val = wire.val.slice 0 first.val at headerView
    change payloadText.val = wire.val.slice payloadStart.val second.val at payloadView
    have sigSize : sigText.val.length = wire.val.length - (second.val + 1) := by
      simp [sigView, sigStartVal]
    have headerSize : headerText.val.length = first.val := by
      simp [headerView, List.slice, Nat.min_eq_left (by omega : first.val ≤ wire.val.length)]
    have payloadSize : payloadText.val.length = second.val - (first.val + 1) := by
      simp [payloadView, payloadStartVal, List.slice, Nat.min_eq_left (by omega :
        second.val - (first.val + 1) ≤ wire.val.length - (first.val + 1))]
    let signature : Array U8 64#usize := Array.repeat 64#usize 0#u8
    obtain ⟨⟨sigResult, outSig⟩, sigRun, _, sigChecks, sigTrace, sigBound⟩ :=
      ok_of_spec (shared_jose_decode_work sigText (Array.to_slice signature))
    let sigCall : SegmentDecodeWork := ⟨_, _, sigChecks, sigTrace, sigBound⟩
    have stopAtSignature : sigCall.input.val.length ≤ wire.val.length ∧
        sigCall.checks ≤ wire.val.length / 4 + 6 := by
      change sigText.val.length ≤ wire.val.length ∧ sigChecks ≤ wire.val.length / 4 + 6
      omega
    simp only [compact.decode_jws, frameRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      Slice.index_SliceIndexRangeFromUsizeSliceInst, Slice.index_SliceIndexRangeToUsizeSliceInst,
      Slice.index_SliceIndexRangeUsizeSliceInst, sigAdvance, sigRead, lift, Array.to_slice_mut,
      uncurry_apply_pair]
    change Std.bind (sharedBase64.decode sigText (Array.to_slice signature)) _ ⦃ _ => _ ⦄
    simp only [sigRun, bind_ok, uncurry_apply_pair]
    cases sigResult with
    | Err error =>
      simp only [bind_ok, compact_refusal, WP.spec_ok]
      exact ⟨True.intro, True.intro, checks, [sigCall], frameTrace, frameBound, by simpa using stopAtSignature⟩
    | Ok n =>
      simp only [bind_ok]
      by_cases correct : n = compact.SIGNATURE_BYTES
      swap
      · have wrong : (n != compact.SIGNATURE_BYTES) = true := by simpa using correct
        simp only [wrong, ↓reduceIte, WP.spec_ok]
        exact ⟨True.intro, True.intro, checks, [sigCall], frameTrace, frameBound, by simpa using stopAtSignature⟩
      obtain ⟨⟨headerResult, outHeader⟩, headerRun, headerLength, headerChecks, headerTrace, headerBound⟩ :=
        ok_of_spec (shared_jose_decode_work headerText header)
      let headerCall : SegmentDecodeWork := ⟨_, _, headerChecks, headerTrace, headerBound⟩
      simp only [correct, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, headerRead, bind_ok]
      change Std.bind (sharedBase64.decode headerText header) _ ⦃ _ => _ ⦄
      simp only [headerRun, bind_ok, uncurry_apply_pair]
      cases headerResult with
      | Err error =>
        simp only [bind_ok, compact_refusal, WP.spec_ok]
        refine ⟨headerLength, True.intro, checks, [sigCall, headerCall], frameTrace, frameBound, by simp, ?_, ?_⟩ <;>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            sigCall, headerCall] <;> omega
      | Ok headerWritten =>
        obtain ⟨⟨payloadResult, outPayload⟩, payloadRun, payloadLength, payloadChecks, payloadTrace, payloadBound⟩ :=
          ok_of_spec (shared_jose_decode_work payloadText payload)
        let payloadCall : SegmentDecodeWork := ⟨_, _, payloadChecks, payloadTrace, payloadBound⟩
        simp only [bind_ok, payloadAdvance, payloadRead]
        change Std.bind (sharedBase64.decode payloadText payload) _ ⦃ _ => _ ⦄
        simp only [payloadRun, bind_ok, uncurry_apply_pair]
        cases payloadResult <;>
          simp only [bind_ok, compact_refusal, WP.spec_ok] <;>
          refine ⟨headerLength, payloadLength, checks, [sigCall, headerCall, payloadCall], frameTrace, frameBound, by simp, ?_, ?_⟩ <;>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            sigCall, headerCall, payloadCall] <;> omega

end JoseCodec
