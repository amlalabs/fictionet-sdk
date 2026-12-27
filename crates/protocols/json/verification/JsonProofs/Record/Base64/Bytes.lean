module

public import JsonProofs.Record.Base64.SimdStore
public import FictionetProtoJson.Groups.base64_repeated_word
public import FictionetProtoJson.Groups.base64_sextet
public import FictionetProtoJson.Groups.base64_decode_block
public import FictionetProtoJson.Groups.base64_encode_block

@[expose] public section

open Aeneas Aeneas.Std Result fictionet_proto_json

namespace JsonProtoSpec.Base64

/-- URL-safe base64 sextet-to-ASCII mapping. -/
def b64Symbol (digit : Nat) : Nat :=
  if digit < 26 then 65 + digit
  else if digit < 52 then 97 + (digit - 26)
  else if digit < 62 then 48 + (digit - 52)
  else if digit = 62 then 45 else 95

/-- URL-safe base64 ASCII-to-sextet reverse mapping. -/
def b64Digit (byte : Nat) : Option Nat :=
  if 65 ≤ byte ∧ byte ≤ 90 then some (byte - 65)
  else if 97 ≤ byte ∧ byte ≤ 122 then some (byte - 97 + 26)
  else if 48 ≤ byte ∧ byte ≤ 57 then some (byte - 48 + 52)
  else if byte = 45 then some 62
  else if byte = 95 then some 63
  else none

theorem b64Digit_symbol {d : Nat} (hd : d < 64) : b64Digit (b64Symbol d) = some d := by
  unfold b64Symbol
  split <;> try split <;> try split <;> try split
  all_goals unfold b64Digit
  all_goals repeat' first | omega | (congr 1; omega) | split

theorem b64Symbol_of_digit {byte d : Nat} (h : b64Digit byte = some d) :
    d < 64 ∧ b64Symbol d = byte := by
  unfold b64Digit at h
  repeat' first
    | split at h
    | injection h with h
    | contradiction
  all_goals subst d
  all_goals unfold b64Symbol
  all_goals repeat' first | split | omega

/-- Unpadded base64url encoding over octet values. -/
def b64Encode : List Nat → List Nat
  | [] => []
  | [a] => [b64Symbol (a / 4), b64Symbol (a % 4 * 16)]
  | [a, b] => [b64Symbol (a / 4), b64Symbol (a % 4 * 16 + b / 16), b64Symbol (b % 16 * 4)]
  | a :: b :: c :: tail =>
      b64Symbol (a / 4) :: b64Symbol (a % 4 * 16 + b / 16) ::
      b64Symbol (b % 16 * 4 + c / 64) :: b64Symbol (c % 64) :: b64Encode tail

/-- Unpack sextet values in groups of four, rejecting nonzero unused tail bits. -/
def b64Unpack : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | [p, q] => if q % 16 = 0 then some [p * 4 + q / 16] else none
  | [p, q, r] =>
      if r % 4 = 0 then some [p * 4 + q / 16, q % 16 * 16 + r / 4] else none
  | p :: q :: r :: s :: tail => do
      let rest ← b64Unpack tail
      some ((p * 4 + q / 16) :: (q % 16 * 16 + r / 4) :: (r % 4 * 64 + s) :: rest)

/-- Unpadded base64url decoding over octet values. -/
def b64Decode (text : List Nat) : Option (List Nat) := do
  let digits ← text.mapM b64Digit
  b64Unpack digits

/-- A block produces sixteen symbols from its first twelve bytes. -/
def EncodeBlockBytes : Prop :=
  ∀ block : fictionet_simd.plain.Bytes 16#usize,
    base64.encode_block block ⦃ result =>
      result.val.map UScalar.val = b64Encode ((block.val.take 12).map UScalar.val) ⦄

/-- A block produces twelve bytes for a valid alphabet block. An invalid block
is left to the scalar decoder. -/
def DecodeBlockBytes : Prop :=
  ∀ block : fictionet_simd.plain.Bytes 16#usize,
    base64.decode_block block ⦃ result =>
      result.map (fun bytes => bytes.val.map UScalar.val) = b64Decode (block.val.map UScalar.val) ⦄

/-- Project a translated sextet lookup outcome to the RFC optional b64Digit. -/
def digitOutcome (outcome : core.result.Result U8 base64.Error) : Option (Option Nat) :=
  match outcome with
  | .Ok byte => some (some byte.val)
  | .Err .InvalidCharacter => some none
  | _ => none

/-- Extract a numeric count from a translated base64 length result. -/
def decodeCount : core.result.Result Usize base64.Error → core.result.Result Nat base64.Error
  | .Ok count => .Ok count.val
  | .Err error => .Err error

/-- Extract the output bytes from a successful base64 buffer outcome. -/
def successfulOutput (outcome : core.result.Result Nat base64.Error × List Nat) :
    Option (List Nat) :=
  match outcome with
  | (.Ok _, output) => some output
  | (.Err _, _) => none

/-- Write the four RFC symbols for three octets into an existing buffer. -/
def encodeGroup (output : List Nat) (write first second third : Nat) : List Nat :=
  (((output.set write (b64Symbol (first / 4))).set (write + 1)
      (b64Symbol (first % 4 * 16 + second / 16))).set (write + 2)
      (b64Symbol (second % 16 * 4 + third / 64))).set (write + 3) (b64Symbol (third % 64))

/-- The RFC full-group encoder writes four symbols at consecutive positions
for each group and keeps the rest of the output buffer. -/
def encodeFullGroups (input : List U8) (output : List Nat) (group : Nat) : Nat → List Nat
  | 0 => output
  | count + 1 =>
      let read := group * 3
      let updated := encodeGroup output (group * 4)
        input[read]!.val input[read + 1]!.val input[read + 2]!.val
      encodeFullGroups input updated (group + 1) count

/-- A full-group prefix can be written before the remaining groups. -/
theorem encodeFullGroups_append (input : List U8) (output : List Nat)
    (group first rest : Nat) :
    encodeFullGroups input output group (first + rest) =
      encodeFullGroups input (encodeFullGroups input output group first) (group + first) rest := by
  induction first generalizing output group with
  | zero => simp [encodeFullGroups]
  | succ first ih =>
    simp only [Nat.succ_add, encodeFullGroups]
    rw [ih]
    congr 1
    omega

/-- Full-group encoding preserves buffer length. -/
theorem encodeFullGroups_length (input : List U8) (output : List Nat)
    (group count : Nat) :
    (encodeFullGroups input output group count).length = output.length := by
  induction count generalizing group output with
  | zero => rfl
  | succ count ih =>
    simp [encodeFullGroups, ih, encodeGroup]

/-- The full-group buffer model writes the independent encoder's output for
the selected source octets at the group's destination offset. -/
theorem encode_full_groups_b64 (input : List U8) (output : List Nat) (group count : Nat)
    (room : (group + count) * 3 ≤ input.length) :
    encodeFullGroups input output group count = writeOctets output (group * 4)
      (b64Encode (((input.drop (group * 3)).take (count * 3)).map (fun (b : U8) => b.val))) := by
  induction count generalizing group output with
  | zero => simp [encodeFullGroups, b64Encode, writeOctets]
  | succ count ih =>
    let read := group * 3
    let write := group * 4
    have first : read < input.length := by dsimp [read]; omega
    have second : read + 1 < input.length := by dsimp [read]; omega
    have third : read + 2 < input.length := by dsimp [read]; omega
    have sourceNext : read + 2 + 1 = (group + 1) * 3 := by dsimp [read]; omega
    have takeCount : (count + 1) * 3 = count * 3 + 1 + 1 + 1 := by omega
    have chunk : (input.drop read).take ((count + 1) * 3) =
        input[read] :: input[read + 1] :: input[read + 2] ::
          (input.drop ((group + 1) * 3)).take (count * 3) := by
      rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second,
        List.drop_eq_getElem_cons third, takeCount, sourceNext]
      rfl
    change encodeFullGroups input output group (count + 1) =
      writeOctets output write (b64Encode (((input.drop read).take ((count + 1) * 3)).map
        (fun (b : U8) => b.val)))
    rw [chunk]
    simp only [List.map_cons, b64Encode, encodeFullGroups,
      getElem!_pos input (group * 3) first, getElem!_pos input (group * 3 + 1) second,
      getElem!_pos input (group * 3 + 2) third, writeOctets]
    have nextWrite : write + 1 + 1 + 1 + 1 = (group + 1) * 4 := by dsimp [write]; omega
    have more := ih (output := encodeGroup output write input[read].val
      input[read + 1].val input[read + 2].val) (group := group + 1) (by omega)
    rw [nextWrite]
    simpa only [encodeGroup, show write + 1 + 1 = write + 2 by omega,
      show write + 1 + 1 + 1 = write + 3 by omega] using more

/-- Write the two RFC symbols for a single trailing octet. -/
def encodeOne (output : List Nat) (write first : Nat) : List Nat :=
  (output.set write (b64Symbol (first / 4))).set (write + 1) (b64Symbol (first % 4 * 16))

/-- Write the three RFC symbols for two trailing octets. -/
def encodeTwo (output : List Nat) (write first second : Nat) : List Nat :=
  ((output.set write (b64Symbol (first / 4))).set (write + 1)
    (b64Symbol (first % 4 * 16 + second / 16))).set (write + 2) (b64Symbol (second % 16 * 4))

/-- Write the trailing base64url symbols after the full groups. -/
def encodeTail (input : List U8) (output : List Nat) (read write remainder : Nat) :
    List Nat :=
  if remainder = 1 then encodeOne output write input[read]!.val
  else if remainder = 2 then encodeTwo output write input[read]!.val input[read + 1]!.val
  else output

/-- The expected caller buffer after encoding, together with its written length.
The capacity refusal preserves the original buffer. -/
def encodeBuffer (input : List U8) (output : List Nat) :
    core.result.Result Nat base64.Error × List Nat :=
  let size := (input.length * 4 + 2) / 3
  let groups := input.length / 3
  if output.length < size then (.Err .OutputTooSmall, output)
  else
    let current := encodeFullGroups input output 0 groups
    (.Ok size, encodeTail input current (groups * 3) (groups * 4) (input.length % 3))

/-- The vector encoder writes a whole number of four-group blocks and leaves
the buffer equal to what the scalar loop writes for the same groups. -/
structure EncodePrefix (input output : Slice U8) (groups group next : Usize)
    (result : Slice U8) : Prop where
  from_group : group.val ≤ next.val
  within_groups : next.val ≤ groups.val
  block_aligned : (next.val - group.val) % 4 = 0
  length_eq : result.val.length = output.val.length
  bytes_eq : result.val.map UScalar.val =
    encodeFullGroups input.val (output.val.map UScalar.val) group.val (next.val - group.val)

/-- Zero vector blocks leave the buffer and group index unchanged. -/
theorem encodePrefix_empty (input output : Slice U8) (groups group : Usize)
    (bound : group.val ≤ groups.val) :
    EncodePrefix input output groups group group output :=
  { from_group := Nat.le_refl _
    within_groups := bound
    block_aligned := by simp
    length_eq := rfl
    bytes_eq := by simp [encodeFullGroups] }

/-- Look up four consecutive base64url digits for a full group. -/
def groupDigits (input : List U8) (read : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let p ← input[read]?.bind (fun byte => b64Digit byte.val)
  let q ← input[read + 1]?.bind (fun byte => b64Digit byte.val)
  let r ← input[read + 2]?.bind (fun byte => b64Digit byte.val)
  let s ← input[read + 3]?.bind (fun byte => b64Digit byte.val)
  pure (p, q, r, s)

/-- Write the three decoded octets for four valid sextets. -/
def decodeGroupBytes (output : List Nat) (write p q r s : Nat) : List Nat :=
  List.set (List.set (output.set write (p * 4 + q / 16)) (write + 1) (q % 16 * 16 + r / 4))
    (write + 2) (r % 4 * 64 + s)

/-- Decode a sequence of full four-b64Symbol groups, stopping at the first invalid group. -/
def decodeFullGroups (input : List U8) (output : List Nat) (group : Nat) :
    Nat → Bool × List Nat
  | 0 => (true, output)
  | count + 1 =>
    match groupDigits input (group * 4) with
    | none => (false, output)
    | some (p, q, r, s) =>
      decodeFullGroups input (decodeGroupBytes output (group * 3) p q r s) (group + 1) count

/-- A prefix ending at a group boundary composes with the remaining groups.
Any refusal in the prefix is final and preserves the preceding writes. -/
theorem decodeFullGroups_append (input : List U8) (output : List Nat)
    (group first rest : Nat) :
    decodeFullGroups input output group (first + rest) =
      let initial := decodeFullGroups input output group first
      if initial.1 then decodeFullGroups input initial.2 (group + first) rest else initial := by
  induction first generalizing output group with
  | zero => simp [decodeFullGroups]
  | succ first ih =>
    cases digits : groupDigits input (group * 4) with
    | none => simp [Nat.succ_add, decodeFullGroups, digits]
    | some q =>
      simp only [Nat.succ_add, decodeFullGroups, digits]
      rw [show group + (first + 1) = (group + 1) + first by omega, ih]

/-- Full-group decoding preserves buffer length. -/
theorem decodeFullGroups_length (input : List U8) (output : List Nat) (group count : Nat) :
    (decodeFullGroups input output group count).2.length = output.length := by
  induction count generalizing group output with
  | zero => rfl
  | succ count ih =>
    simp only [decodeFullGroups]
    split
    · rfl
    · rw [ih]
      simp [decodeGroupBytes]

/-- Split one four-b64Symbol group from the front of a suffix being decoded. -/
theorem decode_drop_group_b64 (input : List U8) (read : Nat)
    (room : read + 4 ≤ input.length) :
    b64Decode ((input.drop read).map (fun (b : U8) => b.val)) =
      (groupDigits input read).bind fun (p, q, r, s) =>
        (b64Decode ((input.drop (read + 4)).map (fun (b : U8) => b.val))).map fun rest =>
          [p * 4 + q / 16, q % 16 * 16 + r / 4, r % 4 * 64 + s] ++ rest := by
  have first : read < input.length := by omega
  have second : read + 1 < input.length := by omega
  have third : read + 2 < input.length := by omega
  have fourth : read + 3 < input.length := by omega
  conv_lhs =>
    rw [List.drop_eq_getElem_cons first, List.drop_eq_getElem_cons second,
      List.drop_eq_getElem_cons third, List.drop_eq_getElem_cons fourth]
  simp only [List.map_cons, b64Decode, List.mapM_cons, groupDigits,
    List.getElem?_eq_getElem first, List.getElem?_eq_getElem second,
    List.getElem?_eq_getElem third, List.getElem?_eq_getElem fourth, Option.bind_some]
  cases b64Digit input[read].val <;> simp
  cases b64Digit input[read + 1].val <;> simp
  cases b64Digit input[read + 2].val <;> simp
  cases b64Digit input[read + 3].val <;> simp
  rw [show read + 3 + 1 = read + 4 by omega]
  cases ((input.map (fun (b : U8) => b.val)).drop (read + 4)).mapM b64Digit with
  | none => rfl
  | some digits =>
    simp only [Option.bind_some, b64Unpack]
    cases b64Unpack digits <;> rfl

/-- Split one four-b64Symbol group from the front of a fixed-length window being decoded. -/
theorem decode_take_group_b64 (input : List U8) (read count : Nat)
    (room : read + (count + 1) * 4 ≤ input.length) :
    b64Decode (((input.drop read).take ((count + 1) * 4)).map UScalar.val) =
      (groupDigits input read).bind fun (p, q, r, s) =>
        (b64Decode (((input.drop (read + 4)).take (count * 4)).map UScalar.val)).map fun rest =>
          [p * 4 + q / 16, q % 16 * 16 + r / 4, r % 4 * 64 + s] ++ rest := by
  let stop := read + (count + 1) * 4
  have cutBound : read + 4 ≤ (input.take stop).length := by
    simp [List.length_take, Nat.min_eq_left room, stop]
  have digits : groupDigits (input.take stop) read = groupDigits input read := by
    simp [groupDigits, List.getElem?_take_of_lt (by dsimp [stop]; omega : read < stop),
      List.getElem?_take_of_lt (by dsimp [stop]; omega : read + 1 < stop),
      List.getElem?_take_of_lt (by dsimp [stop]; omega : read + 2 < stop),
      List.getElem?_take_of_lt (by dsimp [stop]; omega : read + 3 < stop)]
  have first : stop - read = (count + 1) * 4 := by dsimp [stop]; omega
  have rest : stop - (read + 4) = count * 4 := by dsimp [stop]; omega
  simpa only [List.drop_take, first, rest, digits] using
    decode_drop_group_b64 (input.take stop) read cutBound

/-- When the RFC decoder accepts a sequence of full groups, `decodeFullGroups`
succeeds and writes the same decoded octets. -/
theorem decodeFullGroups_success_b64 (input : List U8) (output : List Nat)
    (group count : Nat) (octets : List Nat)
    (room : (group + count) * 4 ≤ input.length)
    (decoded : b64Decode (((input.drop (group * 4)).take (count * 4)).map UScalar.val) = some octets) :
    decodeFullGroups input output group count = (true, writeOctets output (group * 3) octets) := by
  induction count generalizing group output octets with
  | zero =>
    have empty : [] = octets := by simpa [b64Decode, b64Unpack] using decoded
    simp [decodeFullGroups, ← empty, writeOctets]
  | succ count ih =>
    rw [decode_take_group_b64 _ _ _ (by omega)] at decoded
    cases hd : groupDigits input (group * 4) with
    | none => simp [hd] at decoded
    | some digits =>
      obtain ⟨p, q, r, s⟩ := digits
      have readNext : group * 4 + 4 = (group + 1) * 4 := by omega
      simp only [hd, Option.bind_some, readNext] at decoded
      cases next : b64Decode (((input.drop ((group + 1) * 4)).take (count * 4)).map UScalar.val) with
      | none =>
        simp only [next, Option.map_none] at decoded
        cases decoded
      | some rest =>
        simp only [next, Option.map_some, Option.some.injEq] at decoded
        subst octets
        simp only [decodeFullGroups, hd, writeOctets_append]
        rw [ih _ _ _ (by omega) next]
        simp [writeOctets, decodeGroupBytes, Nat.add_assoc,
          show group * 3 + 3 = (group + 1) * 3 by omega]

/-- The vector decoder writes a whole number of four-group blocks and leaves
the buffer equal to what the scalar loop writes for the same groups. -/
structure DecodePrefix (input output : Slice U8) (groups group next : Usize)
    (result : Slice U8) : Prop where
  from_group : group.val ≤ next.val
  within_groups : next.val ≤ groups.val
  block_aligned : (next.val - group.val) % 4 = 0
  length_eq : result.val.length = output.val.length
  groups_eq : decodeFullGroups input.val (output.val.map UScalar.val) group.val (next.val - group.val) =
    (true, result.val.map UScalar.val)

/-- Zero vector blocks leave the buffer and group index unchanged. -/
theorem decodePrefix_empty (input output : Slice U8) (groups group : Usize)
    (bound : group.val ≤ groups.val) :
    DecodePrefix input output groups group group output :=
  { from_group := Nat.le_refl _
    within_groups := bound
    block_aligned := by simp
    length_eq := rfl
    groups_eq := by simp [decodeFullGroups] }

/-- Pure buffer model for a two- or three-b64Symbol base64url tail. -/
def decodeTailBytes (input : List U8) (output : List Nat) (read write : Nat) :
    core.result.Result Unit base64.Error × List Nat :=
  let d := fun i => input[i]?.bind (fun byte => b64Digit byte.val)
  match d read with
  | none => (.Err .InvalidCharacter, output)
  | some p =>
    match d (read + 1) with
    | none => (.Err .InvalidCharacter, output)
    | some q =>
      if read + 2 = input.length then
        if q % 16 = 0 then (.Ok (), output.set write (p * 4 + q / 16))
        else (.Err .NonCanonicalTail, output)
      else
        match d (read + 2) with
        | none => (.Err .InvalidCharacter, output)
        | some r =>
          if r % 4 = 0 then
            (.Ok (), (output.set write (p * 4 + q / 16)).set (write + 1) (q % 16 * 16 + r / 4))
          else (.Err .NonCanonicalTail, output)

/-- The expected caller buffer after decoding, together with its status and length. -/
def decodeBuffer (input : List U8) (output : List Nat) :
    core.result.Result Nat base64.Error × List Nat :=
  let groups := input.length / 4
  let remainder := input.length % 4
  let written := input.length * 3 / 4
  if remainder = 1 then (.Err .InvalidLength, output)
  else if output.length < written then (.Err .OutputTooSmall, output)
  else
    let expected := decodeFullGroups input output 0 groups
    if !expected.1 then (.Err .InvalidCharacter, expected.2)
    else if remainder = 0 then (.Ok written, expected.2)
    else
      let (status, result) := decodeTailBytes input expected.2 (groups * 4) (groups * 3)
      match status with
      | .Ok _ => (.Ok written, result)
      | .Err error => (.Err error, result)

end JsonProtoSpec.Base64
