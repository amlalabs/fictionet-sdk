module

public import JsonProofs.Lemmas.Base64EncodeEntry
import all JsonProtoSpec.Base64
import all JsonProofs.Lemmas.Base64Refines
import all JsonProofs.Lemmas.Base64EncodeEntry

/-! # The translated base64url codec meets RFC 4648 §5 and RFC 7515 §2

Each statement names only the translated functions and `rfc/json`'s
`JsonProtoSpec.Base64.encode` and `decodeWith .reject`, the decoder that
refuses nonzero pad bits (RFC 4648 §3.5 lets a decoder choose this). -/

public section

namespace JsonBase64Rfc

open Aeneas Aeneas.Std Result fictionet_proto_json JsonProtoSpec.Base64

private theorem returned {α : Type} {call : Result α} {p : α → Prop}
    (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
  cases call <;> simp_all

private theorem octets (input : Slice U8) : ∀ n ∈ input.val.map UScalar.val, n < 256 := by
  intro n member
  obtain ⟨byte, _, rfl⟩ := List.mem_map.mp member
  scalar_tac

private theorem splice_parts (output : List Nat) (bytes : List Nat)
    (room : bytes.length ≤ output.length) :
    (writeOctets output 0 bytes).take bytes.length = bytes ∧
      (writeOctets output 0 bytes).drop bytes.length = output.drop bytes.length := by
  rw [writeOctets_splice output 0 bytes (by omega)]
  simp

/-- RFC 4648 §§4, 5 and RFC 7515 §2: when the caller's buffer holds the
unpadded base64url encoding of the input, the translated encoder returns its
length, writes exactly that encoding at the start of the buffer and leaves the
rest of the buffer as it was. Otherwise it refuses, leaving the buffer as it
was. -/
theorem encode_rfc (input output : Slice U8) :
    ∃ status result, base64.encode input output = ok (status, result) ∧
      match status with
      | .Ok written =>
          written.val = (encode (input.val.map UScalar.val)).length ∧
          (result.val.map UScalar.val).take written.val = encode (input.val.map UScalar.val) ∧
          (result.val.map UScalar.val).drop written.val =
            (output.val.map UScalar.val).drop written.val
      | .Err _ =>
          output.val.length < (encode (input.val.map UScalar.val)).length ∧ result = output := by
  have size : (encode (input.val.map UScalar.val)).length = (input.val.length * 4 + 2) / 3 := by
    rw [encode_length, List.length_map]
  by_cases capacity : output.length < (input.length * 4 + 2) / 3
  · obtain ⟨outcome, run, same⟩ := returned (encode_output_too_small input output capacity)
    subst same
    have tooSmall : output.val.length < (encode (input.val.map UScalar.val)).length ∧
        output = output := by
      refine ⟨?_, rfl⟩
      rw [size]
      simpa [Slice.length] using capacity
    exact ⟨_, _, run, tooSmall⟩
  · obtain ⟨⟨status, result⟩, run, checked⟩ :=
      returned (encode_payload_refines input output (by omega))
    refine ⟨status, result, run, ?_⟩
    have resultStatus := congrArg Prod.fst checked
    have resultBytes := congrArg Prod.snd checked
    simp only at resultStatus resultBytes
    cases status with
    | Err error => simp [decodeCount] at resultStatus
    | Ok written =>
      have writtenLength : written.val = (encode (input.val.map UScalar.val)).length := by
        simpa [decodeCount] using resultStatus
      have room : (encode (input.val.map UScalar.val)).length ≤
          (output.val.map UScalar.val).length := by
        rw [size, List.length_map]
        simp only [Slice.length] at capacity
        omega
      obtain ⟨front, back⟩ := splice_parts _ _ room
      refine ⟨writtenLength, ?_, ?_⟩
      · rw [resultBytes, writtenLength, front]
      · rw [resultBytes, writtenLength, back]

private theorem decode_none_of_framing {text : List Nat} (framing : text.length % 4 = 1) :
    decode text = none := by
  cases h : decode text with
  | none => rfl
  | some raw =>
    have spelled := (decode_sound h).2
    have size := encode_length raw
    rw [spelled] at size
    omega

private theorem decode_length_of_some {text raw : List Nat} (h : decode text = some raw) :
    raw.length = text.length * 3 / 4 := decode_length h

private theorem decodeBuffer_count (input : List U8) (output : List Nat) (n : Nat)
    (h : (decodeBuffer input output).1 = .Ok n) : n = input.length * 3 / 4 := by
  unfold decodeBuffer at h
  dsimp only at h
  split_ifs at h
  all_goals try simp_all
  generalize decodeTailBytes _ _ _ _ = tail at h
  obtain ⟨st, r⟩ := tail
  cases st <;> simp_all

/-- RFC 4648 §§3.3, 3.5, 5 and RFC 7515 §2: the translated decoder succeeds
exactly on the unpadded base64url spellings the RFC decoder accepts (with
nonzero pad bits refused) whose octets fit the caller's buffer. It then
returns the number of octets, writes exactly the RFC's octets at the start of
the buffer and leaves the rest of the buffer as it was. For an accepted
spelling whose octets do not fit, it refuses with `OutputTooSmall` and leaves
the buffer as it was. Everything the RFC decoder refuses is refused. -/
theorem decode_rfc (input output : Slice U8) :
    ∃ status result, base64.decode input output = ok (status, result) ∧
      match decodeWith .reject (input.val.map UScalar.val), status with
      | some raw, .Ok written =>
          written.val = raw.length ∧ (result.val.map UScalar.val).take written.val = raw ∧
          (result.val.map UScalar.val).drop written.val =
            (output.val.map UScalar.val).drop written.val
      | some raw, .Err error =>
          error = .OutputTooSmall ∧ output.val.length < raw.length ∧ result = output
      | none, .Ok _ => False
      | none, .Err _ => True := by
  simp only [decodeWith]
  by_cases framed : input.length % 4 = 1
  · obtain ⟨outcome, run, same⟩ := returned (decode_invalid_length input output framed)
    subst same
    have none : decode (input.val.map UScalar.val) = none :=
      decode_none_of_framing (by simpa [Slice.length] using framed)
    exact ⟨_, _, run, by simp [none]⟩
  · by_cases capacity : output.length < input.length * 3 / 4
    · obtain ⟨outcome, run, same⟩ := returned (decode_output_too_small input output framed capacity)
      subst same
      refine ⟨_, _, run, ?_⟩
      cases h : decode (input.val.map UScalar.val) with
      | none => trivial
      | some raw =>
        have size := decode_length_of_some h
        simp only [List.length_map] at size
        simp only [Slice.length] at capacity
        exact ⟨rfl, by omega, rfl⟩
    · obtain ⟨⟨status, result⟩, run, checked⟩ :=
        returned (decode_payload_refines input output framed (by omega))
      refine ⟨status, result, run, ?_⟩
      change successfulOutput (decodeCount status, result.val.map UScalar.val) =
        (decode (input.val.map UScalar.val)).map (writeOctets (output.val.map UScalar.val) 0)
        at checked
      cases h : decode (input.val.map UScalar.val) with
      | none =>
        rw [h] at checked
        cases status with
        | Ok _ => simp [successfulOutput, decodeCount] at checked
        | Err _ => trivial
      | some raw =>
        rw [h] at checked
        have size := decode_length_of_some h
        simp only [List.length_map] at size
        cases status with
        | Err _ => simp [successfulOutput, decodeCount] at checked
        | Ok written =>
          have bytes : result.val.map UScalar.val =
              writeOctets (output.val.map UScalar.val) 0 raw := by
            simpa [successfulOutput, decodeCount] using checked
          have room : raw.length ≤ (output.val.map UScalar.val).length := by
            rw [size, List.length_map]
            simp only [Slice.length] at capacity
            omega
          obtain ⟨front, back⟩ := splice_parts _ _ room
          -- The count is the decoder's: the buffer-level theorem fixes it.
          have counted := decode_buffer_refines input output
          obtain ⟨⟨status', result'⟩, run', exact⟩ := returned counted
          rw [run] at run'
          simp only [ok.injEq, Prod.mk.injEq] at run'
          obtain ⟨rfl, rfl⟩ := run'
          have countEq : decodeCount (.Ok written) =
              (decodeBuffer input.val (output.val.map UScalar.val)).1 := congrArg Prod.fst exact
          have written' : written.val = raw.length := by
            rw [decodeBuffer_count _ _ _ countEq.symm, size]
          refine ⟨written', ?_, ?_⟩
          · rw [bytes, written', front]
          · rw [bytes, written', back]

private theorem roundtrip_decode_witness (input text recovered : Slice U8)
    (back : input.val.length ≤ recovered.val.length)
    (spelled : text.val.map UScalar.val = encode (input.val.map UScalar.val)) :
    ∃ count out, base64.decode text recovered = ok (.Ok count, out) ∧
      count.val = input.val.length ∧ out.val.take count.val = input.val := by
  obtain ⟨status', out, run', checked'⟩ := decode_rfc text recovered
  have accepted : decodeWith .reject (encode (input.val.map UScalar.val)) =
      some (input.val.map UScalar.val) :=
    decode_encode _ (octets input)
  rw [spelled, accepted] at checked'
  cases status' with
  | Err _ =>
    obtain ⟨_, small, _⟩ := checked'
    simp only [List.length_map] at small
    omega
  | Ok count =>
    obtain ⟨counted, bytes, _⟩ := checked'
    simp only [List.length_map] at counted
    have restored : count.val = input.val.length ∧ out.val.take count.val = input.val := by
      refine ⟨counted, ?_⟩
      apply List.map_injective_iff.mpr (fun _ _ equal => UScalar.eq_of_val_eq equal)
      rw [List.map_take, bytes]
    exact ⟨count, out, run', restored⟩

private theorem roundtrip_slice_witness (input result recovered : Slice U8) (written : Usize)
    (back : input.val.length ≤ recovered.val.length)
    (front : (result.val.map UScalar.val).take written.val = encode (input.val.map UScalar.val)) :
    ∃ text : Slice U8, text.val = result.val.take written.val ∧
      ∃ count out, base64.decode text recovered = ok (.Ok count, out) ∧
        count.val = input.val.length ∧ out.val.take count.val = input.val := by
  let text : Slice U8 := Slice.from (result.val.take written.val) (by
    have := result.length_ineq
    simp only [List.length_take]
    omega)
  have spelled : text.val.map UScalar.val = encode (input.val.map UScalar.val) := by
    rw [Slice.from_val, List.map_take, front]
  exact ⟨text, Slice.from_val _ _, roundtrip_decode_witness input text recovered back spelled⟩

/-- RFC 4648 §§4, 5 and RFC 7515 §2: decoding what the translated encoder
wrote, when both buffers have room, succeeds and restores every input octet. -/
theorem roundtrip_rfc (input encoded recovered : Slice U8)
    (room : (encode (input.val.map UScalar.val)).length ≤ encoded.val.length)
    (back : input.val.length ≤ recovered.val.length) :
    ∃ written result, base64.encode input encoded = ok (.Ok written, result) ∧
      ∃ text : Slice U8, text.val = result.val.take written.val ∧
        ∃ count out, base64.decode text recovered = ok (.Ok count, out) ∧
          count.val = input.val.length ∧ out.val.take count.val = input.val := by
  obtain ⟨status, result, run, checked⟩ := encode_rfc input encoded
  cases status with
  | Err _ => exact absurd checked.1 (by omega)
  | Ok written =>
    obtain ⟨_, front, _⟩ := checked
    exact ⟨written, result, run, roundtrip_slice_witness input result recovered written back front⟩

/-- RFC 4648 §10's vector "f" is "Zg": the encoding, as octet values. -/
theorem encode_f : encode [102] = [90, 103] := by decide

/-- RFC 4648 §10's vector "Zg" decodes to "f". -/
theorem decode_zg : decodeWith .reject [90, 103] = some [102] := by decide

/-- The empty octet string encodes to the empty string (RFC 7515 §2). -/
theorem encode_nil : encode [] = [] := by simp [encode]

end JsonBase64Rfc
