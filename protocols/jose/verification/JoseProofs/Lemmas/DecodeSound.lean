module

public import JoseProofs.Lemmas.CompactDecode

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseCodec

/-- The base64url buffer decoder always returns a result. Its success
case consumes the whole segment and recovers its unique canonical bytes. -/
structure DecodesOnly64 {B : Type} (impl : compact.Base64Url B) (encode64 : Bytes → Bytes) : Prop where
  progress : ∀ text output : Slice U8, ∃ outcome final, impl.decode text output = ok (outcome, final)
  sound : ∀ text output final : Slice U8, ∀ n : Usize,
    impl.decode text output = ok (.Ok n, final) →
    ∃ raw, text.val = encode64 raw ∧ n.val = raw.length ∧ raw.length ≤ output.val.length ∧
      final.val = raw ++ output.val.drop n.val

private theorem splice_segments {wire : Bytes} {first second : Nat}
    (valid : Framing wire first second) :
    wire = wire.take first ++ [dot] ++ wire.slice (first + 1) second ++ [dot] ++ wire.drop (second + 1) := by
  have firstFits : first + 1 ≤ second := valid.2.1.1
  have secondIn : second < wire.length := valid.2.2.1
  have firstIn : first < wire.length := by omega
  have firstDot := valid.1.2.2.2 firstIn
  have secondDot := valid.2.1.2.2.2 secondIn
  rw [List.getElem?_eq_getElem firstIn, Option.some.injEq] at firstDot
  rw [List.getElem?_eq_getElem secondIn, Option.some.injEq] at secondDot
  have cutFirst : wire.drop first = dot :: wire.drop (first + 1) := by
    rw [List.drop_eq_getElem_cons firstIn, firstDot]
  have cutSecond : wire.drop second = dot :: wire.drop (second + 1) := by
    rw [List.drop_eq_getElem_cons secondIn, secondDot]
  have endOfPayload : (wire.drop (first + 1)).drop (second - (first + 1)) = wire.drop second := by
    rw [List.drop_drop, show first + 1 + (second - (first + 1)) = second by omega]
  calc
    wire = wire.take first ++ wire.drop first := (List.take_append_drop _ _).symm
    _ = wire.take first ++ [dot] ++ (wire.drop (first + 1)) := by
      rw [cutFirst]
      simp [List.append_assoc]
    _ = _ := by
      conv => lhs; arg 2; rw [← List.take_append_drop (second - (first + 1)) (wire.drop (first + 1))]
      rw [endOfPayload, cutSecond]
      simp [List.slice, List.append_assoc]

/-- Every successful translated envelope decode has exactly the
three-segment grammar and recovers the initialized raw prefixes. -/
theorem translated_decode_sound {B : Type} (impl : compact.Base64Url B) (encode64 : Bytes → Bytes)
    (reads : DecodesOnly64 impl encode64) (wire header payload : Slice U8)
    (decoded : compact.DecodedJws) (header' payload' : Slice U8)
    (accepted : compact.decode_jws impl wire header payload = ok (.Ok decoded, header', payload')) :
    ∃ h p s, wire.val = compact encode64 h p s ∧
      decoded.header_bytes.val = h.length ∧ h.length ≤ header.val.length ∧
      decoded.payload_bytes.val = p.length ∧ p.length ≤ payload.val.length ∧
      decoded.signature.val = s ∧ s.length = 64 ∧
      header'.val = h ++ header.val.drop decoded.header_bytes.val ∧
      payload'.val = p ++ payload.val.drop decoded.payload_bytes.val := by
  obtain ⟨framed, frameRun, exactFraming⟩ := translated_split wire
  cases framed with
  | Err error =>
    simp [compact.decode_jws, frameRun, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok position =>
    have framed : Framing wire.val position.first.val position.second.val :=
      (exactFraming position.first position.second).mp (by cases position; rfl)
    have firstIn : position.first.val < wire.val.length := by
      have f := framed.2.1.1
      have s : position.second.val < wire.val.length := framed.2.2.1
      omega
    have secondIn : position.second.val < wire.val.length := framed.2.2.1
    obtain ⟨payloadStart, payloadAdvance, payloadStartVal⟩ := ok_of_spec
      (Usize.add_spec (x := position.first) (y := 1#usize) (by
        have := Slice.length_ineq wire
        scalar_tac))
    obtain ⟨signatureStart, signatureAdvance, signatureStartVal⟩ := ok_of_spec
      (Usize.add_spec (x := position.second) (y := 1#usize) (by
        have := Slice.length_ineq wire
        scalar_tac))
    change payloadStart.val = position.first.val + 1 at payloadStartVal
    change signatureStart.val = position.second.val + 1 at signatureStartVal
    obtain ⟨signatureText, signatureRead, signatureView, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨signatureStart⟩ wire (by
        change signatureStart.val ≤ wire.val.length
        omega))
    obtain ⟨headerText, headerRead, headerView, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨position.first⟩ wire (by
        change position.first.val ≤ wire.val.length
        omega))
    obtain ⟨payloadText, payloadRead, payloadView, _⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨payloadStart, position.second⟩ wire (by
        have f := framed.2.1.1
        change payloadStart ≤ position.second
        rw [UScalar.le_equiv]
        omega) (by
        change position.second.val ≤ wire.val.length
        omega))
    let startSignature : Array U8 64#usize := Array.repeat 64#usize 0#u8
    obtain ⟨sigResult, outSig, sigRun⟩ := reads.progress signatureText (Array.to_slice startSignature)
    obtain ⟨headerResult, outHeader, headerRun⟩ := reads.progress headerText header
    obtain ⟨payloadResult, outPayload, payloadRun⟩ := reads.progress payloadText payload
    simp only [compact.decode_jws, frameRun, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      Slice.index_SliceIndexRangeFromUsizeSliceInst, Slice.index_SliceIndexRangeToUsizeSliceInst,
      Slice.index_SliceIndexRangeUsizeSliceInst, signatureAdvance, signatureRead, lift, Array.to_slice_mut,
      uncurry_apply_pair] at accepted
    change Std.bind (impl.decode signatureText (Array.to_slice startSignature)) _ = _ at accepted
    simp only [sigRun, bind_ok, uncurry_apply_pair] at accepted
    cases sigResult with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok ns =>
      by_cases nsEq : ns = compact.SIGNATURE_BYTES
      · simp only [bind_ok, nsEq, bne_self_eq_false,
          Bool.false_eq_true, ↓reduceIte, headerRead, headerRun, uncurry_apply_pair] at accepted
        cases headerResult with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
        | Ok nh =>
          simp only [bind_ok, payloadAdvance, payloadRead,
            payloadRun, uncurry_apply_pair] at accepted
          cases payloadResult with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
          | Ok np =>
            simp only [bind_ok] at accepted
            have fields := Result.ok_injective accepted
            cases fields
            obtain ⟨h, hs, nhVal, hFits, hp⟩ := reads.sound headerText header header' nh headerRun
            obtain ⟨p, ps, npVal, pFits, pp⟩ := reads.sound payloadText payload payload' np payloadRun
            obtain ⟨s, ss, nsVal, _, sp⟩ :=
              reads.sound signatureText (Array.to_slice startSignature) outSig compact.SIGNATURE_BYTES
                (nsEq ▸ sigRun)
            have sLen : s.length = 64 := by simpa [compact.SIGNATURE_BYTES] using nsVal.symm
            have outSignature : outSig.val = s := by
              simp [sp, compact.SIGNATURE_BYTES, Array.to_slice, startSignature]
            have restored := Array.from_slice_val startSignature outSig (by rw [outSignature, sLen]; rfl)
            refine ⟨h, p, s, ?_, nhVal, hFits, npVal, pFits, restored.trans outSignature, sLen, hp, pp⟩
            change headerText.val = wire.val.slice 0 position.first.val at headerView
            change payloadText.val = wire.val.slice payloadStart.val position.second.val at payloadView
            change signatureText.val = wire.val.drop signatureStart.val at signatureView
            rw [List.slice, Nat.sub_zero, List.drop_zero] at headerView
            rw [payloadStartVal] at payloadView
            rw [signatureStartVal] at signatureView
            unfold JoseProtoSpec.compact JoseProtoSpec.signingInput
            rw [← hs, ← ps, ← ss, headerView, payloadView, signatureView]
            exact splice_segments framed
      · have valNe : ns.val ≠ compact.SIGNATURE_BYTES.val := fun h => nsEq (UScalar.eq_of_val_eq h)
        simp [valNe] at accepted

theorem translated_compact_acceptance {B : Type} (impl : compact.Base64Url B)
    (encode64 : Bytes → Bytes) (complete : Decodes64 impl encode64) (sound : DecodesOnly64 impl encode64)
    (noDot : ∀ raw, dot ∉ encode64 raw) (wire header payload : Slice U8) :
    (∃ result header' payload', compact.decode_jws impl wire header payload = ok (.Ok result, header', payload')) ↔
      ∃ h p s, wire.val = compact encode64 h p s ∧ s.length = 64 ∧
        h.length ≤ header.val.length ∧ p.length ≤ payload.val.length := by
  constructor
  · rintro ⟨result, header', payload', runs⟩
    obtain ⟨h, p, s, spelling, _, hFits, _, pFits, _, sLen, _, _⟩ :=
      translated_decode_sound impl encode64 sound wire header payload result header' payload' runs
    exact ⟨h, p, s, spelling, sLen, hFits, pFits⟩
  · rintro ⟨h, p, s, spelling, sLen, hFits, pFits⟩
    obtain ⟨result, header', payload', runs, _⟩ :=
      translated_decode_compact impl encode64 complete noDot h p s wire header payload spelling sLen hFits pFits
    exact ⟨result, header', payload', runs⟩

end JoseCodec
