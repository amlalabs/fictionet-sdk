module

public import FictionetProtoJose.Groups.jwk_write_key_members
public import FictionetProtoJose.Groups.compact_add_delimiter
public import JoseProofs.Lemmas.ProtoFacts
import all FictionetProtoJose.Groups.jwk_PREFIX

@[expose] public section

open Aeneas Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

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
  obtain ⟨n, encoded, runs64, nLen, encodedVal⟩ := agree (Array.to_slice key.x) middle (by
    have hl := hMiddle.2.1
    change middle.length = 43 at hl
    simp [Array.to_slice, size, hl])
  have nEq : n = jwk.ENCODED_KEY_BYTES := by
    apply UScalar.eq_of_val_eq
    simpa [Array.to_slice, size, jwk.ENCODED_KEY_BYTES] using nLen
  have exactEncoding : encoded.val = base64url key.x.val := by
    have hl := hMiddle.2.1
    change middle.val.length = 43 at hl
    have nn : n.val = 43 := by simpa [Array.to_slice, size] using nLen
    rw [encodedVal, nn, ← hl, List.drop_length, List.append_nil]
    simp [Array.to_slice]
  refine ⟨putMiddle encoded, ?_, ?_⟩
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

/-- Appending a segment preserves the already written bytes and the unused
suffix of the caller's buffer. The returned position fits that buffer. -/
theorem translated_append_segment {B : Type} (impl : compact.Base64Url B) (base64url : Bytes → Bytes)
    (agree : Encodes64 impl base64url) (input output : Slice U8) (delimiter : Usize)
    (cap : delimiter.val + 1 + (base64url input.val).length ≤ output.val.length) :
    ∃ stop final, compact.append_segment impl input output delimiter = ok (.Ok stop, final) ∧
      stop.val = delimiter.val + 1 + (base64url input.val).length ∧
      final.val = output.val.take delimiter.val ++ [JoseProtoSpec.dot] ++ base64url input.val ++
        output.val.drop stop.val ∧ final.val.length = output.val.length := by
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
  obtain ⟨n, encoded, runs64, encodingLen, encodedVal⟩ := agree input suffix (by
    change (base64url input.val).length ≤ suffix.val.length
    omega)
  obtain ⟨stop, addsLen, stopLen⟩ := ok_of_spec
    (Usize.add_spec (x := start) (y := n) (by
      have := Slice.length_ineq output
      omega))
  have stopEq : stop.val = delimiter.val + 1 + (base64url input.val).length := by omega
  refine ⟨stop, putSuffix encoded, ?_, stopEq, ?_, ?_⟩
  · simp [compact.append_segment, addRuns, suffixRun, suffixRange, runs64, addsLen,
      core.result.Result.Insts.CoreOpsTry.branch]
  · rw [suffixPost.2.2, List.setSlice!]
    change placed.val.take start.val ++
      encoded.val.take (min encoded.val.length (placed.val.length - start.val)) ++
      placed.val.drop (start.val + min encoded.val.length (placed.val.length - start.val)) = _
    have filled : encoded.val.length = placed.val.length - start.val := by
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
  · rw [suffixPost.2.2, List.length_setSlice!, placedLen]

theorem translated_encode_signing_input {B : Type} (impl : compact.Base64Url B)
    (base64url : Bytes → Bytes) (agree : Encodes64 impl base64url)
    (header payload output : Slice U8)
    (cap : (JoseProtoSpec.signingInput base64url header.val payload.val).length ≤ output.val.length) :
    ∃ stop final,
      compact.encode_signing_input impl header payload output = ok (.Ok stop, final) ∧
      stop.val = (JoseProtoSpec.signingInput base64url header.val payload.val).length ∧
      final.val = JoseProtoSpec.signingInput base64url header.val payload.val ++ output.val.drop stop.val ∧
      final.val.length = output.val.length := by
  simp only [JoseProtoSpec.signingInput, List.length_append, List.length_singleton] at cap
  obtain ⟨d, front, firstRun, dLen, frontVal⟩ := agree header output (by
    change (base64url header.val).length ≤ output.val.length
    omega)
  have frontLen : front.val.length = output.val.length := by
    rw [frontVal, List.length_append, List.length_drop]
    omega
  obtain ⟨stop, final, appendRun, stopLen, finalVal, finalLen⟩ :=
    translated_append_segment impl base64url agree payload front d (by omega)
  refine ⟨stop, final, ?_, ?_, ?_, finalLen.trans frontLen⟩
  · simp [compact.encode_signing_input, firstRun, appendRun, core.result.Result.Insts.CoreOpsTry.branch]
  · simpa [JoseProtoSpec.signingInput, dLen, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using stopLen
  · have before : front.val.take d.val = base64url header.val := by
      rw [frontVal, dLen, List.take_left]
    have after : front.val.drop stop.val = output.val.drop stop.val := by
      rw [frontVal, List.drop_append]
      have h : (base64url header.val).length ≤ stop.val := by omega
      have sum : d.val + (stop.val - (base64url header.val).length) = stop.val := by omega
      simp [h, List.drop_drop, sum]
    rw [finalVal, before, after]
    rfl

theorem translated_encode_compact {B : Type} (impl : compact.Base64Url B)
    (base64url : Bytes → Bytes) (agree : Encodes64 impl base64url)
    (header payload output : Slice U8) (signature : Array U8 64#usize)
    (cap : (JoseProtoSpec.compact base64url header.val payload.val signature.val).length ≤ output.val.length) :
    ∃ stop final, compact.encode_jws impl header payload signature output = ok (.Ok stop, final) ∧
      stop.val = (JoseProtoSpec.compact base64url header.val payload.val signature.val).length ∧
      final.val = JoseProtoSpec.compact base64url header.val payload.val signature.val ++ output.val.drop stop.val ∧
      final.val.length = output.val.length := by
  simp only [JoseProtoSpec.compact, List.length_append, List.length_singleton] at cap
  obtain ⟨d, first, firstRun, dLen, firstVal, firstLength⟩ :=
    translated_encode_signing_input impl base64url agree header payload output (by omega)
  have signatureVal : (Array.to_slice signature).val = signature.val := by simp [Array.to_slice]
  obtain ⟨stop, final, appendRun, stopLen, finalVal, finalLen⟩ :=
    translated_append_segment impl base64url agree (Array.to_slice signature) first d (by
      rw [signatureVal, dLen, firstLength]
      exact cap)
  refine ⟨stop, final, ?_, ?_, ?_, finalLen.trans firstLength⟩
  · simp [compact.encode_jws, firstRun, lift, appendRun, core.result.Result.Insts.CoreOpsTry.branch]
  · simpa only [signatureVal, dLen, JoseProtoSpec.compact, List.length_append, List.length_singleton] using stopLen
  · rw [signatureVal] at stopLen finalVal
    have before : first.val.take d.val = JoseProtoSpec.signingInput base64url header.val payload.val := by
      rw [firstVal, dLen, List.take_left]
    have after : first.val.drop stop.val = output.val.drop stop.val := by
      rw [firstVal, List.drop_append]
      have h : (JoseProtoSpec.signingInput base64url header.val payload.val).length ≤ stop.val := by omega
      have sum : d.val + (stop.val - (JoseProtoSpec.signingInput base64url header.val payload.val).length) =
          stop.val := by omega
      simp [h, List.drop_drop, sum]
    rw [finalVal, before, after]
    rfl

end JoseCodec
