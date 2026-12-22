module

public import FictionetProtoJose.Groups.jwk_write_key_members
public import FictionetProtoJose.Groups.compact_add_delimiter
public import JoseProofs.Lemmas.ProtoFacts
import all FictionetProtoJose.Groups.jwk_PREFIX
public import FictionetProtoJose.Groups.jwk_thumbprint_input
public import FictionetProtoJose.Groups.compact_append_segment
public import FictionetProtoJose.Groups.compact_encode_jws
public import FictionetProtoJose.Groups.compact_encode_signing_input
import all FictionetProtoJose.Groups.compact_add_delimiter
import all FictionetProtoJose.Groups.compact_append_segment
import all FictionetProtoJose.Groups.compact_encode_jws
import all FictionetProtoJose.Groups.compact_encode_signing_input
import all FictionetProtoJose.Groups.jwk_ENCODED_KEY_BYTES
import all FictionetProtoJose.Groups.jwk_thumbprint_input
import all FictionetProtoJose.Groups.jwk_write_key_members

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

theorem encoded_key_bytes_eq : jwk.ENCODED_KEY_BYTES = 43#usize := by
  unfold jwk.ENCODED_KEY_BYTES
  rfl

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The encoder writes exactly its encoding and leaves the remaining
capacity alone. This is the interface used at the base64url boundary. -/
def Encodes64 {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes) : Prop :=
  ∀ raw output : Slice U8, (base64url raw.val).length ≤ output.length →
    ∃ n output', impl.encode raw output = ok (.Ok n, output') ∧
      n.val = (base64url raw.val).length ∧
      output'.val = base64url raw.val ++ output.val.drop n.val

/-- Named result of `Encodes64`. -/
structure Encode64Out {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (raw output : Slice U8) where
  n : Usize
  encoded : Slice U8
  run : impl.encode raw output = ok (.Ok n, encoded)
  lenEq : n.val = (base64url raw.val).length
  outEq : encoded.val = base64url raw.val ++ output.val.drop n.val

theorem Encodes64.out {B : Type} {impl : compact.Base64Url B} {base64url : Bytes → Bytes}
    (agree : Encodes64 impl base64url) (raw output : Slice U8)
    (fit : (base64url raw.val).length ≤ output.val.length) :
    Nonempty (Encode64Out impl base64url raw output) := by
  have h := agree raw output fit
  clear agree fit
  casesm* ∃ _, _
  casesm* _ ∧ _
  exact ⟨{ n := _, encoded := _, run := by assumption, lenEq := by assumption, outEq := by assumption }⟩

private theorem set_key_tail (body tail : Bytes) (n : body.length = 77) (t : tail.length = 2) :
    ((body ++ tail).set 77 34#u8).set 78 125#u8 = body ++ [34#u8, 125#u8] := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : U8, tail = [a, b] := by
    exact ⟨_, _, List.eq_getElem_of_length_eq_two tail t⟩
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega)]
  simp [n]

/-- The unchanged suffix starts at byte 77. The preceding bytes are the
fixed crv/kty JSON strings and the base64url of the public key. -/
theorem translated_key_members {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (agree : Encodes64 impl base64url) (key : jwk.PublicJwk) (output : Slice U8)
    (cap : 77 ≤ output.length) (size : (base64url key.x.val).length = 43) :
    ∃ final, jwk.write_key_members impl key output = ok (.Ok (), final) ∧
      final.val = JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++
        base64url key.x.val ++ output.val.drop 77 := by
  let firstRange : core.ops.range.RangeTo Usize := ⟨34#usize⟩
  obtain ⟨⟨front, putFront⟩, readFront, hFront⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec firstRange output (by
      change (34 : Nat) ≤ output.length
      omega))
  simp only [Std.WP.uncurry'] at hFront
  let prefixBytes := Array.to_slice jwk.PREFIX
  have plen : prefixBytes.val.length = 34 := by simp [prefixBytes, Array.to_slice]
  have pbytes : prefixBytes.val =
      JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" := by
    unfold prefixBytes Array.to_slice jwk.PREFIX
    decide +kernel
  obtain ⟨front', copyFront, wroteFront⟩ := ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 front prefixBytes (by
      have f := hFront.2.1
      change front.length = 34 at f
      exact f.trans plen.symm))
  let mid := putFront front'
  have frontVal : front'.val = prefixBytes.val := by simpa using congrArg Slice.val wroteFront
  have midVal : mid.val = prefixBytes.val ++ output.val.drop 34 := by
    change (putFront front').val = _
    rw [hFront.2.2, frontVal]
    have cap34 : 34 ≤ output.val.length := by
      change 77 ≤ output.val.length at cap
      omega
    simp [List.setSlice!, plen, Nat.min_eq_left cap34]
  have midCap : 77 ≤ mid.length := by
    change 77 ≤ mid.val.length
    rw [midVal, List.length_append, plen, List.length_drop]
    change 77 ≤ output.val.length at cap
    omega
  let keyRange : core.ops.range.Range Usize := ⟨34#usize, 77#usize⟩
  obtain ⟨⟨middle, putMiddle⟩, readMiddle, hMiddle⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec keyRange mid
      (by decide) (by exact midCap))
  simp only [Std.WP.uncurry'] at hMiddle
  obtain ⟨enc⟩ := agree.out (Array.to_slice key.x) middle (by
    have hl := hMiddle.2.1
    change middle.length = 43 at hl
    simp [Array.to_slice, size, hl])
  have runs64 := enc.run
  have nLen := enc.lenEq
  have encodedVal := enc.outEq
  have nEq : enc.n = jwk.ENCODED_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [Array.to_slice, size, encoded_key_bytes_eq] using nLen
  have exactEncoding : enc.encoded.val = base64url key.x.val := by
    have hl := hMiddle.2.1
    change middle.val.length = 43 at hl
    have nn : enc.n.val = 43 := by simpa [Array.to_slice, size] using nLen
    rw [encodedVal, nn, ← hl, List.drop_length, List.append_nil]
    simp [Array.to_slice]
  refine ⟨putMiddle enc.encoded, ?_, ?_⟩
  · dsimp only [firstRange] at readFront
    dsimp only [prefixBytes] at copyFront
    dsimp only [keyRange, mid] at readMiddle
    simp [jwk.write_key_members, lift, readFront, copyFront, readMiddle, runs64, nEq,
      core.result.Result.Insts.CoreOpsTry.branch]
  · rw [hMiddle.2.2, Slice.setSlice!_val, exactEncoding]
    have md : mid.val.drop 77 = output.val.drop 77 := by
      rw [midVal, List.drop_append, plen]
      simp [List.drop_drop, plen]
    have mt : mid.val.take 34 = prefixBytes.val := by
      rw [midVal, ← plen, List.take_left]
    suffices mid.val.setSlice! 34 (base64url key.x.val) =
        prefixBytes.val ++ base64url key.x.val ++ output.val.drop 77 by
      change mid.val.setSlice! 34 (base64url key.x.val) = _
      rw [this, pbytes]
    have hm : mid.val.length ≥ 77 := midCap
    have hcap : 43 ≤ mid.val.length - 34 := by omega
    simp only [List.setSlice!]
    simp [mt, md, size, Nat.min_eq_left hcap, List.append_assoc]

/-- The translated canonicalizer emits exactly the three RFC 7638 public
members in sequence and never hashes the received JSON spelling. -/
theorem translated_thumbprint_input {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (agree : Encodes64 impl base64url) (key : jwk.PublicJwk)
    (output : Array U8 79#usize) (size : (base64url key.x.val).length = 43) :
    ∃ final, jwk.thumbprint_input impl key output = ok (.Ok (), final) ∧
      final.val = JoseProtoSpec.thumbprintInput base64url key.x.val := by
  let destination := Array.to_slice output
  obtain ⟨middle, wrote, fields⟩ :=
    translated_key_members impl base64url agree key destination (by simp [destination, Array.to_slice]) size
  let body := JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"" ++ base64url key.x.val
  let tail := destination.val.drop 77
  have bodyLen : body.length = 77 := by
    have p : (JoseProtoSpec.utf8 "{\"crv\":\"Ed25519\",\"kty\":\"OKP\",\"x\":\"").length = 34 := by decide
    simp [body, p, size]
  have tailLen : tail.length = 2 := by simp [tail, destination, Array.to_slice]
  have fields': middle.val = body ++ tail := fields
  have midLen : middle.val.length = (79#usize : Usize).val := by rw [fields']; simp [bodyLen, tailLen]
  let restored := Array.from_slice output middle
  obtain ⟨withQuote, quoteRun, quoteEq⟩ := ok_of_spec
    (Array.update_spec restored 77#usize 34#u8 (by simp))
  obtain ⟨final, braceRun, braceEq⟩ := ok_of_spec
    (Array.update_spec withQuote 78#usize 125#u8 (by simp))
  refine ⟨final, ?_, ?_⟩
  · unfold jwk.thumbprint_input
    simp [lift, Array.to_slice_mut, destination, restored, wrote, quoteRun, braceRun,
      core.result.Result.Insts.CoreOpsTry.branch]
  · rw [braceEq, Array.set_val_eq, quoteEq, Array.set_val_eq]
    rw [Array.from_slice_val output middle midLen, fields']
    exact set_key_tail body tail bodyLen tailLen

/-- Named result of `compact.append_segment`. -/
structure AppendSegmentOut {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (input output : Slice U8) (delimiter : Usize) where
  stop : Usize
  final : Slice U8
  run : compact.append_segment impl input output delimiter = ok (.Ok stop, final)
  stopEq : stop.val = delimiter.val + 1 + (base64url input.val).length
  finalEq : final.val = output.val.take delimiter.val ++ [JoseProtoSpec.dot] ++ base64url input.val ++
    output.val.drop stop.val
  finalLen : final.val.length = output.val.length

/-- Named result of `compact.encode_signing_input`. -/
structure EncodeSigningOut {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (header payload output : Slice U8) where
  stop : Usize
  final : Slice U8
  run : compact.encode_signing_input impl header payload output = ok (.Ok stop, final)
  stopEq : stop.val = (JoseProtoSpec.signingInput base64url header.val payload.val).length
  finalEq : final.val = JoseProtoSpec.signingInput base64url header.val payload.val ++
    output.val.drop stop.val
  finalLen : final.val.length = output.val.length

/-- Named result of `compact.encode_jws`. -/
structure EncodeCompactOut {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (header payload output : Slice U8) (signature : Array U8 64#usize) where
  stop : Usize
  final : Slice U8
  run : compact.encode_jws impl header payload signature output = ok (.Ok stop, final)
  stopEq : stop.val = (JoseProtoSpec.compact base64url header.val payload.val signature.val).length
  finalEq : final.val = JoseProtoSpec.compact base64url header.val payload.val signature.val ++
    output.val.drop stop.val
  finalLen : final.val.length = output.val.length

/-- Appending a segment preserves the already written bytes and the unused
suffix of the caller's buffer. The returned position fits that buffer. -/
theorem translated_append_segment {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (agree : Encodes64 impl base64url) (input output : Slice U8) (delimiter : Usize)
    (cap : delimiter.val + 1 + (base64url input.val).length ≤ output.val.length) :
    Nonempty (AppendSegmentOut impl base64url input output delimiter) := by
  have cursorFits : delimiter.val < output.val.length := by omega
  obtain ⟨start, plusOne, atStart⟩ := ok_of_spec
    (Usize.add_spec (x := delimiter) (y := 1#usize) (by
      have := Slice.length_ineq output
      simp only [UScalar.ofNatCore_val_eq] at *
      scalar_tac))
  change start.val = delimiter.val + 1 at atStart
  obtain ⟨placed, writes, placedEq⟩ :=
    ok_of_spec (Slice.update_spec output delimiter 46#u8 cursorFits)
  have placedVal : placed.val = output.val.set delimiter.val JoseProtoSpec.dot := by
    rw [placedEq, Slice.set_val_eq]
    rfl
  have placedLen : placed.val.length = output.val.length := by rw [placedVal, List.length_set]
  have guard : ¬ delimiter ≥ Slice.len output := by scalar_tac
  have addRuns : compact.add_delimiter output delimiter = ok (.Ok start, placed) := by
    simp [compact.add_delimiter, guard, writes, plusOne]
  let suffixRange : core.ops.range.RangeFrom Usize := ⟨start⟩
  obtain ⟨⟨suffix, putSuffix⟩, suffixRun, suffixPost⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec suffixRange placed (by
      change start.val ≤ placed.val.length
      omega))
  simp only [Std.WP.uncurry'] at suffixPost
  have suffixLen : suffix.val.length = output.val.length - start.val := by
    have h := suffixPost.2.1
    change suffix.val.length = placed.val.length - start.val at h
    omega
  obtain ⟨enc⟩ := agree.out input suffix (by omega)
  have runs64 := enc.run
  have encodingLen := enc.lenEq
  have encodedVal := enc.outEq
  obtain ⟨stop, addsLen, stopLen⟩ := ok_of_spec
    (Usize.add_spec (x := start) (y := enc.n) (by
      have := Slice.length_ineq output
      omega))
  have stopEq : stop.val = delimiter.val + 1 + (base64url input.val).length := by omega
  refine ⟨{
    stop := stop, final := putSuffix enc.encoded
    run := by simp [compact.append_segment, addRuns, suffixRun, suffixRange, runs64, addsLen,
      core.result.Result.Insts.CoreOpsTry.branch]
    stopEq := stopEq
    finalEq := by
      rw [suffixPost.2.2, List.setSlice!]
      change placed.val.take start.val ++
        enc.encoded.val.take (min enc.encoded.val.length (placed.val.length - start.val)) ++
        placed.val.drop (start.val + min enc.encoded.val.length (placed.val.length - start.val)) = _
      have filled : enc.encoded.val.length = placed.val.length - start.val := by
        rw [encodedVal, List.length_append, List.length_drop, suffixLen, placedLen]
        omega
      rw [← filled, Nat.min_self, List.take_length, filled]
      have suffixOrig : suffix.val = output.val.drop start.val := by
        have hs : suffix.val = placed.val.drop start.val := suffixPost.1
        rw [hs, placedVal, List.drop_set_of_lt (by omega)]
      have takePrefix : placed.val.take start.val =
          output.val.take delimiter.val ++ [JoseProtoSpec.dot] := by
        have prefixLen : (output.val.take delimiter.val ++ [JoseProtoSpec.dot]).length = start.val := by
          simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt cursorFits), atStart]
        rw [placedVal, List.set_eq_take_append_cons_drop]
        simp only [cursorFits, ↓reduceIte]
        have shape : output.val.take delimiter.val ++ JoseProtoSpec.dot :: output.val.drop (delimiter.val + 1) =
            (output.val.take delimiter.val ++ [JoseProtoSpec.dot]) ++ output.val.drop (delimiter.val + 1) := by
          simp [List.append_assoc]
        rw [shape, ← prefixLen, List.take_left]
      have noTail : placed.val.drop (start.val + (placed.val.length - start.val)) = [] := by
        rw [show start.val + (placed.val.length - start.val) = placed.val.length by omega, List.drop_length]
      rw [takePrefix, noTail, encodedVal, suffixOrig, List.drop_drop]
      simp [List.append_assoc, ← stopLen]
    finalLen := by rw [suffixPost.2.2, List.length_setSlice!, placedLen]
  }⟩

theorem translated_encode_signing_input {B : Type} (impl : compact.Base64Url B)
    (base64url : Bytes → Bytes) (agree : Encodes64 impl base64url)
    (header payload output : Slice U8)
    (cap : (JoseProtoSpec.signingInput base64url header.val payload.val).length ≤ output.val.length) :
    Nonempty (EncodeSigningOut impl base64url header payload output) := by
  simp only [JoseProtoSpec.signingInput, List.length_append, List.length_singleton] at cap
  obtain ⟨enc⟩ := agree.out header output (by omega)
  have frontLen : enc.encoded.val.length = output.val.length := by
    rw [enc.outEq, List.length_append, List.length_drop]
    have := enc.lenEq
    omega
  obtain ⟨app⟩ :=
    translated_append_segment impl base64url agree payload enc.encoded enc.n (by
      have := enc.lenEq; omega)
  exact ⟨{
    stop := app.stop, final := app.final
    run := by simp [compact.encode_signing_input, enc.run, app.run, core.result.Result.Insts.CoreOpsTry.branch]
    stopEq := by simpa [JoseProtoSpec.signingInput, enc.lenEq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using app.stopEq
    finalEq := by
      have before : enc.encoded.val.take enc.n.val = base64url header.val := by
        rw [enc.outEq, enc.lenEq, List.take_left]
      have after : enc.encoded.val.drop app.stop.val = output.val.drop app.stop.val := by
        rw [enc.outEq, List.drop_append]
        have h1 := enc.lenEq; have h2 := app.stopEq
        have h : (base64url header.val).length ≤ app.stop.val := by omega
        have sum : enc.n.val + (app.stop.val - (base64url header.val).length) = app.stop.val := by omega
        simp [h, List.drop_drop, sum]
      rw [app.finalEq, before, after]
      rfl
    finalLen := app.finalLen.trans frontLen
  }⟩

theorem translated_encode_compact {B : Type} (impl : compact.Base64Url B)
    (base64url : Bytes → Bytes) (agree : Encodes64 impl base64url)
    (header payload output : Slice U8) (signature : Array U8 64#usize)
    (cap : (JoseProtoSpec.compact base64url header.val payload.val signature.val).length ≤ output.val.length) :
    Nonempty (EncodeCompactOut impl base64url header payload output signature) := by
  simp only [JoseProtoSpec.compact, List.length_append, List.length_singleton] at cap
  obtain ⟨first⟩ :=
    translated_encode_signing_input impl base64url agree header payload output (by omega)
  have signatureVal : (Array.to_slice signature).val = signature.val := by simp [Array.to_slice]
  obtain ⟨app⟩ :=
    translated_append_segment impl base64url agree (Array.to_slice signature) first.final first.stop (by
      rw [signatureVal, first.stopEq, first.finalLen]
      exact cap)
  exact ⟨{
    stop := app.stop, final := app.final
    run := by simp [compact.encode_jws, first.run, lift, app.run, core.result.Result.Insts.CoreOpsTry.branch]
    stopEq := by simpa only [signatureVal, first.stopEq, JoseProtoSpec.compact, List.length_append, List.length_singleton] using app.stopEq
    finalEq := by
      have stopLen := app.stopEq
      have finalVal := app.finalEq
      rw [signatureVal] at stopLen finalVal
      have before : first.final.val.take first.stop.val = JoseProtoSpec.signingInput base64url header.val payload.val := by
        rw [first.finalEq, first.stopEq, List.take_left]
      have after : first.final.val.drop app.stop.val = output.val.drop app.stop.val := by
        rw [first.finalEq, List.drop_append]
        have h1 := first.stopEq
        have h : (JoseProtoSpec.signingInput base64url header.val payload.val).length ≤ app.stop.val := by omega
        have sum : first.stop.val + (app.stop.val - (JoseProtoSpec.signingInput base64url header.val payload.val).length) =
            app.stop.val := by omega
        simp [h, List.drop_drop, sum]
      rw [finalVal, before, after]
      rfl
    finalLen := app.finalLen.trans first.finalLen
  }⟩

end JoseCodec
