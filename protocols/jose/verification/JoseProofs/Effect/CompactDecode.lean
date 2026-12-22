module

public import FictionetProtoJose.Groups.compact_DecodedJws
public import JoseProofs.Effect.Buffers
public import JoseProofs.Effect.Codec
public import FictionetProtoJose.Groups.compact_decode_jws
import all FictionetProtoJose.Groups.compact_SIGNATURE_BYTES
import all FictionetProtoJose.Groups.compact_decode_jws

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose JoseProtoSpec

namespace JoseCodec

/-- A complete canonically encoded segment decodes into the provided
capacity, preserves the unused suffix, and returns the raw octet count. -/
def Decodes64 {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes) : Prop :=
  ∀ text raw (output : Slice U8), text.val = base64url raw → raw.length ≤ output.val.length →
    ∃ n final, impl.decode text output = ok (.Ok n, final) ∧
      n.val = raw.length ∧ final.val = raw ++ output.val.drop n.val

/-- Named result of `Decodes64`. -/
structure Decode64Out {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (text : Slice U8) (raw : Bytes) (output : Slice U8) where
  n : Usize
  final : Slice U8
  run : impl.decode text output = ok (.Ok n, final)
  lenEq : n.val = raw.length
  outEq : final.val = raw ++ output.val.drop n.val

theorem Decodes64.out {B : Type} {impl : compact.Base64Url B} {base64url : Bytes → Bytes}
    (reads : Decodes64 impl base64url) (text : Slice U8) (raw : Bytes) (output : Slice U8)
    (enc : text.val = base64url raw) (fit : raw.length ≤ output.val.length) :
    Nonempty (Decode64Out impl base64url text raw output) := by
  have h := reads text raw output enc fit
  clear reads enc fit
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{ n := _, final := _, run := by assumption, lenEq := by assumption, outEq := by assumption }⟩

/-- The base64url buffer decoder always returns a result. Its success
case consumes the whole segment and recovers its unique canonical bytes. -/
structure DecodesOnly64 {B : Type} (impl : compact.Base64Url B) (encode64 : Bytes → Bytes) : Prop where
  progress : ∀ text output : Slice U8, ∃ outcome final, impl.decode text output = ok (outcome, final)
  sound : ∀ text output final : Slice U8, ∀ n : Usize,
    impl.decode text output = ok (.Ok n, final) →
    ∃ raw, text.val = encode64 raw ∧ n.val = raw.length ∧ raw.length ≤ output.val.length ∧
      final.val = raw ++ output.val.drop n.val

/-- Named result of `DecodesOnly64.sound`. -/
structure SoundDecodeOut (encode64 : Bytes → Bytes) (text output final : Slice U8) (n : Usize) where
  raw : Bytes
  encEq : text.val = encode64 raw
  lenEq : n.val = raw.length
  fits : raw.length ≤ output.val.length
  outEq : final.val = raw ++ output.val.drop n.val

theorem DecodesOnly64.soundOut {B : Type} {impl : compact.Base64Url B} {encode64 : Bytes → Bytes}
    (reads : DecodesOnly64 impl encode64) (text output final : Slice U8) (n : Usize)
    (run : impl.decode text output = ok (.Ok n, final)) :
    Nonempty (SoundDecodeOut encode64 text output final n) := by
  have h := reads.sound text output final n run
  clear reads run
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{
    raw := _, encEq := by assumption, lenEq := by assumption,
    fits := by assumption, outEq := by assumption }⟩

/-- Result of decoding a canonically serialized compact JWS. -/
structure DecodeCompactResult {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (rawHeader rawPayload rawSignature : Bytes) (wire header payload : Slice U8) where
  decoded : compact.DecodedJws
  header' : Slice U8
  payload' : Slice U8
  run : compact.decode_jws impl wire header payload = ok (.Ok decoded, header', payload')
  headerLen : decoded.header_bytes.val = rawHeader.length
  payloadLen : decoded.payload_bytes.val = rawPayload.length
  sigVal : decoded.signature.val = rawSignature
  signing : wire.val.take decoded.signing_end.val = JoseProtoSpec.signingInput base64url rawHeader rawPayload
  headerOut : header'.val = rawHeader ++ header.val.drop decoded.header_bytes.val
  payloadOut : payload'.val = rawPayload ++ payload.val.drop decoded.payload_bytes.val
  headerMem : header'.val.length = header.val.length
  payloadMem : payload'.val.length = payload.val.length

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
    Nonempty (DecodeCompactResult impl base64url rawHeader rawPayload rawSignature wire header payload) := by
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
  obtain ⟨ds⟩ :=
    reads.out signatureText rawSignature (Array.to_slice initialSignature) signatureBytes
      (by simp [Array.to_slice, signatureSize])
  obtain ⟨dh⟩ :=
    reads.out headerText rawHeader header headerBytes headerFits
  obtain ⟨dp⟩ :=
    reads.out payloadText rawPayload payload payloadBytes payloadFits
  have nsEq : ds.n = compact.SIGNATURE_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [compact.SIGNATURE_BYTES, signatureSize] using ds.lenEq
  have gotSig : ds.final.val = rawSignature := by
    rw [ds.outEq, ds.lenEq, signatureSize]
    simp [Array.to_slice, initialSignature]
  have restored := Array.from_slice_val initialSignature ds.final (by rw [gotSig, signatureSize]; rfl)
  let decoded : compact.DecodedJws :=
    compact.DecodedJws.mk dh.n dp.n layout.second (Array.from_slice initialSignature ds.final)
  refine ⟨{
    decoded := decoded, header' := dh.final, payload' := dp.final,
    run := ?_, headerLen := dh.lenEq, payloadLen := dp.lenEq, sigVal := restored.trans gotSig,
    signing := signing, headerOut := dh.outEq, payloadOut := dp.outEq,
    headerMem := by rw [dh.outEq, List.length_append, List.length_drop]; have := dh.lenEq; omega,
    payloadMem := by rw [dp.outEq, List.length_append, List.length_drop]; have := dp.lenEq; omega }⟩
  dsimp only [signatureRange] at signatureRead
  dsimp only [headerRange] at headerRead
  dsimp only [payloadRange] at payloadRead
  simp [compact.decode_jws, splitRuns, payloadAdvance, signatureAdvance, signatureRead,
    headerRead, payloadRead, lift, Array.to_slice_mut, initialSignature, decoded, ds.run,
    dh.run, dp.run, nsEq, core.result.Result.Insts.CoreOpsTry.branch]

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
  obtain ⟨ec⟩ :=
    translated_encode_compact impl base64url encodes inputHeader inputPayload output signature cap
  let stop := ec.stop
  let wire := ec.final
  have written := ec.run
  have stopVal := ec.stopEq
  have wireVal := ec.finalEq
  let received : Slice U8 := Slice.from (wire.val.take stop.val) (by
    have h := Slice.length_ineq wire
    simp only [List.length_take]
    omega)
  have onWire : received.val = JoseProtoSpec.compact base64url inputHeader.val inputPayload.val signature.val := by
    simp only [received, Slice.from_val]
    rw [wireVal, stopVal, List.take_left]
  obtain ⟨res⟩ :=
    translated_decode_compact impl base64url decodes noDot inputHeader.val inputPayload.val signature.val
      received header payload onWire (by simp) headerFits payloadFits
  exists stop, wire, received, res.decoded, res.header', res.payload'
  refine ⟨written, by simp [received], res.run, ?_⟩
  refine ⟨by rw [res.headerOut, res.headerLen, List.take_left],
    by rw [res.payloadOut, res.payloadLen, List.take_left], res.sigVal⟩

private theorem splice_segments {wire : Bytes} {first second : Nat}
    (valid : Framing wire first second) :
    wire = wire.take first ++ [dot] ++ wire.slice (first + 1) second ++ [dot] ++ wire.drop (second + 1) := by
  obtain ⟨hfirst, hsecond, hthird⟩ := valid
  have firstFits : first + 1 ≤ second := hsecond.1
  have secondIn : second < wire.length := hthird.1
  have firstIn : first < wire.length := by omega
  have firstDot := hfirst.2.2.2 firstIn
  have secondDot := hsecond.2.2.2 secondIn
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

/-- Recovered segments of a successful `compact.decode_jws` call. -/
structure DecodeSoundResult (encode64 : Bytes → Bytes) (wire header payload : Slice U8)
    (decoded : compact.DecodedJws) (header' payload' : Slice U8) where
  h : Bytes
  p : Bytes
  s : Bytes
  spelling : wire.val = compact encode64 h p s
  headerLen : decoded.header_bytes.val = h.length
  headerFits : h.length ≤ header.val.length
  payloadLen : decoded.payload_bytes.val = p.length
  payloadFits : p.length ≤ payload.val.length
  sigVal : decoded.signature.val = s
  sigLen : s.length = 64
  headerOut : header'.val = h ++ header.val.drop decoded.header_bytes.val
  payloadOut : payload'.val = p ++ payload.val.drop decoded.payload_bytes.val

/-- Every successful translated envelope decode has exactly the
three-segment grammar and recovers the initialized raw prefixes. -/
theorem translated_decode_sound {B : Type} (impl : compact.Base64Url B) (encode64 : Bytes → Bytes)
    (reads : DecodesOnly64 impl encode64) (wire header payload : Slice U8)
    (decoded : compact.DecodedJws) (header' payload' : Slice U8)
    (accepted : compact.decode_jws impl wire header payload = ok (.Ok decoded, header', payload')) :
    Nonempty (DecodeSoundResult encode64 wire header payload decoded header' payload') := by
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
            obtain ⟨hd⟩ := reads.soundOut headerText header header' nh headerRun
            obtain ⟨pd⟩ := reads.soundOut payloadText payload payload' np payloadRun
            obtain ⟨sd⟩ :=
              reads.soundOut signatureText (Array.to_slice startSignature) outSig compact.SIGNATURE_BYTES
                (nsEq ▸ sigRun)
            have sLen : sd.raw.length = 64 := by simpa [compact.SIGNATURE_BYTES] using sd.lenEq.symm
            have outSignature : outSig.val = sd.raw := by
              simp [sd.outEq, compact.SIGNATURE_BYTES, Array.to_slice, startSignature]
            have restored := Array.from_slice_val startSignature outSig (by rw [outSignature, sLen]; rfl)
            refine ⟨{
              h := hd.raw, p := pd.raw, s := sd.raw, spelling := ?_, headerLen := hd.lenEq, headerFits := hd.fits,
              payloadLen := pd.lenEq, payloadFits := pd.fits, sigVal := restored.trans outSignature,
              sigLen := sLen, headerOut := hd.outEq, payloadOut := pd.outEq }⟩
            change headerText.val = wire.val.slice 0 position.first.val at headerView
            change payloadText.val = wire.val.slice payloadStart.val position.second.val at payloadView
            change signatureText.val = wire.val.drop signatureStart.val at signatureView
            rw [List.slice, Nat.sub_zero, List.drop_zero] at headerView
            rw [payloadStartVal] at payloadView
            rw [signatureStartVal] at signatureView
            unfold JoseProtoSpec.compact JoseProtoSpec.signingInput
            rw [← hd.encEq, ← pd.encEq, ← sd.encEq, headerView, payloadView, signatureView]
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
    obtain ⟨res⟩ := translated_decode_sound impl encode64 sound wire header payload result header' payload' runs
    exists res.h, res.p, res.s
    exact ⟨res.spelling, res.sigLen, res.headerFits, res.payloadFits⟩
  · rintro ⟨h, p, s, hcond⟩
    obtain ⟨res⟩ :=
      translated_decode_compact impl encode64 complete noDot h p s wire header payload
        hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    exact ⟨res.decoded, res.header', res.payload', res.run⟩

end JoseCodec
