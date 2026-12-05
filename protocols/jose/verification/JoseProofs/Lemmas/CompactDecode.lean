module

public import FictionetProtoJose.Groups.compact_DecodedJws
public import JoseProofs.Lemmas.Buffers
public import JoseProofs.Lemmas.Codec

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

/-- A complete canonically encoded segment decodes into the provided
capacity, preserves the unused suffix, and returns the raw octet count. -/
def Decodes64 {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes) : Prop :=
  ∀ text raw (output : Slice U8), text.val = base64url raw → raw.length ≤ output.val.length →
    ∃ n final, impl.decode text output = ok (.Ok n, final) ∧
      n.val = raw.length ∧ final.val = raw ++ output.val.drop n.val

/-- Sufficient capacity and a canonically serialized envelope give a finite
decode. The decoder returns precisely the original header, payload and
signature and retains the received signing boundary. -/
theorem translated_decode_compact {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (reads : Decodes64 impl base64url) (noDot : ∀ raw, JoseProtoSpec.dot ∉ base64url raw)
    (rawHeader rawPayload rawSignature : Bytes) (wire header payload : Slice U8)
    (onWire : wire.val = JoseProtoSpec.compact base64url rawHeader rawPayload rawSignature)
    (signatureSize : rawSignature.length = 64)
    (headerFits : rawHeader.length ≤ header.val.length)
    (payloadFits : rawPayload.length ≤ payload.val.length) :
    ∃ decoded header' payload', compact.decode_jws impl wire header payload =
        ok (.Ok decoded, header', payload') ∧
      decoded.header_bytes.val = rawHeader.length ∧ decoded.payload_bytes.val = rawPayload.length ∧
      decoded.signature.val = rawSignature ∧
      wire.val.take decoded.signing_end.val = JoseProtoSpec.signingInput base64url rawHeader rawPayload ∧
      header'.val = rawHeader ++ header.val.drop decoded.header_bytes.val ∧
      payload'.val = rawPayload ++ payload.val.drop decoded.payload_bytes.val ∧
      header'.val.length = header.val.length ∧ payload'.val.length = payload.val.length := by
  obtain ⟨layout, splitRuns, signing⟩ :=
    translated_signing_input base64url noDot rawHeader rawPayload rawSignature wire onWire
  have selected : Framing wire.val layout.first.val layout.second.val :=
    (translated_split_iff wire layout.first layout.second).mp (by cases layout; exact splitRuns)
  have canonical := compact_framing base64url noDot rawHeader rawPayload rawSignature
  rw [← onWire] at canonical
  obtain ⟨firstVal, secondVal⟩ := framing_unique selected canonical
  have firstIn : layout.first.val < wire.val.length := by
    have next := selected.2.1.1
    have last : layout.second.val < wire.val.length := selected.2.2.1
    omega
  have secondIn : layout.second.val < wire.val.length := selected.2.2.1
  obtain ⟨payloadStart, payloadAdvance, payloadStartVal⟩ := ok_of_spec
    (Usize.add_spec (x := layout.first) (y := 1#usize) (by
      have := Slice.length_ineq wire
      scalar_tac))
  obtain ⟨signatureStart, signatureAdvance, signatureStartVal⟩ := ok_of_spec
    (Usize.add_spec (x := layout.second) (y := 1#usize) (by
      have := Slice.length_ineq wire
      scalar_tac))
  change payloadStart.val = layout.first.val + 1 at payloadStartVal
  change signatureStart.val = layout.second.val + 1 at signatureStartVal
  let signatureRange : core.ops.range.RangeFrom Usize := ⟨signatureStart⟩
  let headerRange : core.ops.range.RangeTo Usize := ⟨layout.first⟩
  let payloadRange : core.ops.range.Range Usize := ⟨payloadStart, layout.second⟩
  obtain ⟨signatureText, signatureRead, signatureView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec signatureRange wire (by
      change signatureStart.val ≤ wire.val.length
      omega))
  obtain ⟨headerText, headerRead, headerView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec headerRange wire (by
      change layout.first.val ≤ wire.val.length
      omega))
  obtain ⟨payloadText, payloadRead, payloadView, _⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec payloadRange wire (by
      have next := selected.2.1.1
      change payloadStart ≤ layout.second
      rw [UScalar.le_equiv]
      omega) (by
      change layout.second.val ≤ wire.val.length
      omega))
  let h := base64url rawHeader
  let p := base64url rawPayload
  let s := base64url rawSignature
  let middle := h ++ [JoseProtoSpec.dot]
  let stem := JoseProtoSpec.signingInput base64url rawHeader rawPayload
  have spelling : wire.val = (stem ++ [JoseProtoSpec.dot]) ++ s := onWire
  have spelling' : wire.val = middle ++ (p ++ ([JoseProtoSpec.dot] ++ s)) := by
    rw [spelling]
    simp [middle, stem, JoseProtoSpec.signingInput, h, p, List.append_assoc]
  have signatureBytes : signatureText.val = s := by
    change signatureText.val = wire.val.drop signatureStart.val at signatureView
    rw [signatureView, spelling, signatureStartVal, secondVal]
    have hlen : (stem ++ [JoseProtoSpec.dot]).length = stem.length + 1 := by simp
    change ((stem ++ [JoseProtoSpec.dot]) ++ s).drop (stem.length + 1) = s
    rw [← hlen, List.drop_append_length]
  have headerBytes : headerText.val = h := by
    change headerText.val = wire.val.slice 0 layout.first.val at headerView
    rw [headerView, List.slice, Nat.sub_zero, List.drop_zero, firstVal, spelling']
    change (h ++ [JoseProtoSpec.dot] ++ (p ++ ([JoseProtoSpec.dot] ++ s))).take h.length = h
    rw [List.append_assoc, List.take_left]
  have payloadBytes : payloadText.val = p := by
    change payloadText.val = wire.val.slice payloadStart.val layout.second.val at payloadView
    rw [payloadView, List.slice, spelling']
    have pStart : payloadStart.val = middle.length := by simp [middle, h, payloadStartVal, firstVal]
    have pLength : layout.second.val - payloadStart.val = p.length := by
      rw [pStart, secondVal]
      change (middle ++ p).length - middle.length = p.length
      simp
    rw [pLength, pStart, List.drop_append_length, List.take_left]
  let initialSignature : Array U8 64#usize := Array.repeat 64#usize 0#u8
  obtain ⟨ns, gotSignature, signatureRuns, nsVal, resultSig⟩ :=
    reads signatureText rawSignature (Array.to_slice initialSignature) signatureBytes
      (by simp [Array.to_slice, signatureSize])
  obtain ⟨nh, gotHeader, headerRuns, nhVal, resultHeader⟩ :=
    reads headerText rawHeader header headerBytes headerFits
  obtain ⟨np, gotPayload, payloadRuns, npVal, resultPayload⟩ :=
    reads payloadText rawPayload payload payloadBytes payloadFits
  have nsEq : ns = compact.SIGNATURE_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [compact.SIGNATURE_BYTES, signatureSize] using nsVal
  have gotSig : gotSignature.val = rawSignature := by
    rw [resultSig, nsVal, signatureSize]
    simp [Array.to_slice, initialSignature]
  have restored := Array.from_slice_val initialSignature gotSignature (by rw [gotSig, signatureSize]; rfl)
  let decoded : compact.DecodedJws :=
    ⟨nh, np, layout.second, Array.from_slice initialSignature gotSignature⟩
  refine ⟨decoded, gotHeader, gotPayload, ?_, nhVal, npVal, restored.trans gotSig, signing,
    resultHeader, resultPayload, ?_, ?_⟩
  · dsimp only [signatureRange] at signatureRead
    dsimp only [headerRange] at headerRead
    dsimp only [payloadRange] at payloadRead
    simp [compact.decode_jws, splitRuns, payloadAdvance, signatureAdvance, signatureRead,
      headerRead, payloadRead, lift, Array.to_slice_mut, initialSignature, decoded, signatureRuns,
      headerRuns, payloadRuns, nsEq, core.result.Result.Insts.CoreOpsTry.branch]
  · rw [resultHeader, List.length_append, List.length_drop]; omega
  · rw [resultPayload, List.length_append, List.length_drop]; omega

/-- The actual encoder's initialized prefix is accepted by the actual
decoder and decodes back to the header, payload and fixed-size signature,
under the shared base64url interface laws. -/
theorem translated_compact_roundtrip {B : Type} (impl : compact.Base64Url B)
    (base64url : Bytes → Bytes) (encodes : Encodes64 impl base64url) (decodes : Decodes64 impl base64url)
    (noDot : ∀ raw, JoseProtoSpec.dot ∉ base64url raw)
    (inputHeader inputPayload output header payload : Slice U8) (signature : Array U8 64#usize)
    (cap : (JoseProtoSpec.compact base64url inputHeader.val inputPayload.val signature.val).length ≤ output.val.length)
    (headerFits : inputHeader.val.length ≤ header.val.length) (payloadFits : inputPayload.val.length ≤ payload.val.length) :
    ∃ stop wire received decoded header' payload',
      compact.encode_jws impl inputHeader inputPayload signature output = ok (.Ok stop, wire) ∧
      received.val = wire.val.take stop.val ∧
      compact.decode_jws impl received header payload = ok (.Ok decoded, header', payload') ∧
      header'.val.take decoded.header_bytes.val = inputHeader.val ∧
      payload'.val.take decoded.payload_bytes.val = inputPayload.val ∧
      decoded.signature.val = signature.val := by
  obtain ⟨stop, wire, written, stopVal, wireVal, _⟩ :=
    translated_encode_compact impl base64url encodes inputHeader inputPayload output signature cap
  let received : Slice U8 := Slice.from (wire.val.take stop.val) (by
    have h := Slice.length_ineq wire
    simp only [List.length_take]
    omega)
  have onWire : received.val = JoseProtoSpec.compact base64url inputHeader.val inputPayload.val signature.val := by
    simp only [received, Slice.from_val]
    rw [wireVal, stopVal, List.take_left]
  obtain ⟨decoded, header', payload', decodedRun, headerVal, payloadVal, sigVal, _, headerOut, payloadOut, _, _⟩ :=
    translated_decode_compact impl base64url decodes noDot inputHeader.val inputPayload.val signature.val
      received header payload onWire (by simp) headerFits payloadFits
  refine ⟨stop, wire, received, decoded, header', payload', written, ?_, decodedRun, ?_, ?_, sigVal⟩
  · simp [received]
  · rw [headerOut, headerVal, List.take_left]
  · rw [payloadOut, payloadVal, List.take_left]

end JoseCodec
