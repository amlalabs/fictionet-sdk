module

public import JsonProofs.Record.Base64.Model
public import JsonProofs.Effect.Base64.Alphabet
public import JsonProofs.Effect.Base64.Encode
public import JsonProofs.Effect.Base64.Decode
public import JsonProofs.Lemmas.Base64SimdRefines
import all JsonProtoSpec.Base64

public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

/-- The vector start leaves the buffer the scalar loop would leave after
the same complete blocks. Resuming the scalar loop where the vector start
stopped therefore returns exactly what the scalar loop returns from the
first group, including the first refusal and the bytes written before it. -/
theorem decode_start_continues (input output : Slice U8) (groups : Usize)
    (groupsVal : groups.val = input.val.length / 4)
    (outputRoom : groups.val * 3 ≤ output.val.length) :
    base64.decode_start input output groups ⦃ (next : Usize) (initial : Slice U8) =>
      next.val ≤ groups.val ∧ next.val % 4 = 0 ∧
        base64.decode_groups input initial groups next =
          base64.decode_groups input output groups 0#usize ⦄ :=
  decode_start_continues_with (decodeBlockBytes_of_refines decode_block_refines) input output groups groupsVal outputRoom

/-- The translated strict decoder terminates, returns the exact length or
refusal, and makes the buffer changes prescribed by the full groups and tail. -/
theorem decode_buffer_refines (input output : Slice U8) :
    WP.spec (base64.decode input output) (fun (status, result) =>
      (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
        decodeBuffer input.val (output.val.map (fun (b : U8) => b.val))) :=
  decode_buffer_refines_with (decodeBlockBytes_of_refines decode_block_refines) input output

private def decodedTail (input : List U8) (output : List Nat) (read write : Nat) :
    Option (List Nat) :=
  if read = input.length then some output
  else
    match decodeTailBytes input output read write with
    | (.Ok _, result) => some result
    | (.Err _, _) => none

private theorem decodedTail_spec (input : List U8) (output : List Nat) (read write : Nat)
    (length : read = input.length ∨ read + 2 = input.length ∨ read + 3 = input.length) :
    decodedTail input output read write =
      (decode ((input.drop read).map (fun (b : U8) => b.val))).map (writeOctets output write) := by
  rcases length with empty | two | three
  · simp [decodedTail, empty, decode, unpack, writeOctets]
  · have first : read < input.length := by omega
    have second : read + 1 < input.length := by omega
    have tail : input.drop read = [input[read], input[read + 1]] := by
      rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second]
      simp [show read + 1 + 1 = input.length by omega]
    have nonempty : read ≠ input.length := by omega
    simp only [decodedTail, nonempty, ↓reduceIte, decodeTailBytes, b64Digit_eq, tail, List.map_cons,
      List.map_nil, decode, List.mapM_cons, List.mapM_nil, List.getElem?_eq_getElem first,
      List.getElem?_eq_getElem second, two, Option.bind_some]
    cases digit input[read].val <;> simp
    cases digit input[read + 1].val with
    | none => rfl
    | some q =>
      by_cases canonical : q % 16 = 0 <;> simp [canonical, unpack, writeOctets]
  · have first : read < input.length := by omega
    have second : read + 1 < input.length := by omega
    have third : read + 2 < input.length := by omega
    have tail : input.drop read = [input[read], input[read + 1], input[read + 2]] := by
      rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second,
        List.drop_eq_getElem_cons third]
      simp [show read + 2 + 1 = input.length by omega]
    have nonempty : read ≠ input.length := by omega
    have notTwo : read + 2 ≠ input.length := by omega
    simp only [decodedTail, nonempty, ↓reduceIte, decodeTailBytes, b64Digit_eq, tail, List.map_cons,
      List.map_nil, decode, List.mapM_cons, List.mapM_nil, List.getElem?_eq_getElem first,
      List.getElem?_eq_getElem second, List.getElem?_eq_getElem third, notTwo, Option.bind_some]
    cases digit input[read].val <;> simp
    cases digit input[read + 1].val <;> simp
    cases digit input[read + 2].val with
    | none => rfl
    | some r =>
      by_cases canonical : r % 4 = 0 <;> simp [canonical, unpack, writeOctets]

private def decodedPayload (input : List U8) (output : List Nat) (group count : Nat) :
    Option (List Nat) :=
  let expected := decodeFullGroups input output group count
  if expected.1 then
    decodedTail input expected.2 ((group + count) * 4) ((group + count) * 3)
  else none

private theorem decodedPayload_spec (input : List U8) (output : List Nat) (group count : Nat)
    (length : (group + count) * 4 = input.length ∨
      (group + count) * 4 + 2 = input.length ∨ (group + count) * 4 + 3 = input.length) :
    decodedPayload input output group count =
      (decode ((input.drop (group * 4)).map (fun (b : U8) => b.val))).map
        (writeOctets output (group * 3)) := by
  induction count generalizing group output with
  | zero =>
    simpa [decodedPayload, decodeFullGroups] using
      decodedTail_spec input output (group * 4) (group * 3) (by simpa using length)
  | succ count ih =>
    rw [decode_drop_group input (group * 4) (by omega)]
    cases digits : groupDigits input (group * 4) with
    | none =>
      simp [decodedPayload, decodeFullGroups, digits]
    | some quad =>
      obtain ⟨p, q, r, s⟩ := quad
      have finalGroup : group + (count + 1) = group + 1 + count := by omega
      simp only [decodedPayload, decodeFullGroups, digits, Option.bind_some, finalGroup]
      rw [← decodedPayload]
      rw [ih _ _ (by simpa only [← finalGroup] using length)]
      have nextRead : group * 4 + 4 = (group + 1) * 4 := by omega
      rw [nextRead]
      cases suffix : decode ((input.drop ((group + 1) * 4)).map (fun (b : U8) => b.val))
      · rfl
      · simp only [Option.map_some, writeOctets_append]
        have nextWrite : group * 3 + 3 = (group + 1) * 3 := by omega
        simp [writeOctets, decodeGroupBytes, nextWrite, Nat.add_assoc]

private theorem decodeBuffer_payload (input : List U8) (output : List Nat)
    (framed : input.length % 4 ≠ 1) (capacity : input.length * 3 / 4 ≤ output.length) :
    successfulOutput (decodeBuffer input output) =
      (decode (input.map (fun (b : U8) => b.val))).map (writeOctets output 0) := by
  have length : input.length / 4 * 4 = input.length ∨
      input.length / 4 * 4 + 2 = input.length ∨ input.length / 4 * 4 + 3 = input.length := by omega
  have math := decodedPayload_spec input output 0 (input.length / 4) (by simpa using length)
  simp only [Nat.zero_mul, List.drop_zero] at math
  rw [← math]
  simp only [decodeBuffer, framed, not_lt.mpr capacity, ↓reduceIte,
    decodedPayload, Nat.zero_add]
  let expected := decodeFullGroups input output 0 (input.length / 4)
  change successfulOutput
      (if !expected.1 then (.Err .InvalidCharacter, expected.2)
        else if input.length % 4 = 0 then (.Ok (input.length * 3 / 4), expected.2)
        else
          let (status, result) := decodeTailBytes input expected.2
            (input.length / 4 * 4) (input.length / 4 * 3)
          match status with
          | .Ok _ => (.Ok (input.length * 3 / 4), result)
          | .Err error => (.Err error, result)) =
    if expected.1 then decodedTail input expected.2
      (input.length / 4 * 4) (input.length / 4 * 3) else none
  cases valid : expected.1
  · simp [successfulOutput]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decodedTail]
    by_cases empty : input.length % 4 = 0
    · have atEnd : input.length / 4 * 4 = input.length := by omega
      simp [empty, atEnd, successfulOutput]
    · have remaining : input.length / 4 * 4 ≠ input.length := by omega
      simp only [empty, remaining, ↓reduceIte]
      generalize decodeTailBytes input expected.2 (input.length / 4 * 4)
        (input.length / 4 * 3) = outcome
      obtain ⟨status, result⟩ := outcome
      cases status <;> rfl

/-- With valid framing and enough space, the translated decoder succeeds
exactly when the independent RFC decoder succeeds. Its output contains
the decoded octets at the start of the caller's original buffer. -/
theorem decode_payload_refines (input output : Slice U8)
    (framed : input.length % 4 ≠ 1) (capacity : input.length * 3 / 4 ≤ output.length) :
    WP.spec (base64.decode input output) (fun (status, result) =>
      successfulOutput (decodeCount status, result.val.map (fun (b : U8) => b.val)) =
        (decode (input.val.map (fun (b : U8) => b.val))).map
          (writeOctets (output.val.map (fun (b : U8) => b.val)) 0)) := by
  apply WP.spec_mono (decode_buffer_refines input output)
  intro outcome outcomeSpec
  obtain ⟨status, result⟩ := outcome
  change (decodeCount status, result.val.map (fun (b : U8) => b.val)) = _ at outcomeSpec
  change successfulOutput (decodeCount status, result.val.map (fun (b : U8) => b.val)) = _
  rw [outcomeSpec]
  exact decodeBuffer_payload input.val _ framed (by simpa using capacity)

end JsonProtoSpec.Base64
