module

public import WirePrelude

@[expose] public section

set_option autoImplicit false

/-! # QUIC variable-length integers (RFC 9000 section 16)

One definition of the QUIC variable-length integer, for every spec that
carries one: QUIC itself (RFC 9000) and HTTP/3 (RFC 9114 sections 6.2, 7.1
and 7.2). The Rust crates already share one implementation
(`fictionet_proto_quic::quic::varint`); this is its meaning.

* `Encodes v bs`: `bs` is an encoding of `v` that section 16 permits. The
  two most significant bits of the first octet are the base-2 logarithm `k`
  of the length `2^k` (1, 2, 4 or 8 octets); the value is the remaining
  `8 * 2^k - 2` bits in network byte order. Any length that holds the value
  is allowed: "Values do not need to be encoded on the minimum number of
  bytes necessary to represent them" (section 16). Values of `2^62` and
  above have no encoding.
* `minTag` and `minWidth`: the shortest length (Table 4). Requiring it is a
  rule of the field that carries the integer, not of the integer: QUIC
  requires it for the Frame Type (section 12.4) and says so where frames
  are defined.
* `decode`: the reader. It takes the length from the first octet, so every
  complete octet string reads, including wider-than-needed encodings.
* `write` and `writeChecked`: the writer, which picks the shortest length
  and refuses exactly the values without an encoding.
* `Partial`: the incremental reader. It retains at most seven octets of a
  partial integer and decodes it once, when complete.

The definitions are stated over any octet type (`Wire.Octet`): the
prelude's `Wire.Byte`, which the Aeneas translation reads, and Lean's
`UInt8`, which the QUIC and HTTP/3 specs use. -/

namespace Wire

/-- An octet type: the octet it stands for, and back. -/
class Octet (α : Type) where
  toByte : α → Byte
  ofByte : Byte → α
  toByte_ofByte : ∀ b, toByte (ofByte b) = b

instance : Octet Byte := ⟨id, id, fun _ => rfl⟩

instance : Octet UInt8 := ⟨fun b => ⟨b.toBitVec⟩, fun b => UInt8.ofBitVec b.bv, fun _ => rfl⟩

namespace Varint

variable {α : Type} [Octet α]

/-- The largest value a varint carries, `2^62 - 1` (section 16, Table 4). -/
def max : Nat := 2 ^ 62 - 1

/-- The value of octets in network byte order (section 16; RFC 9000
section 17: "All numeric values are encoded in network byte order"). -/
def value (bs : List α) : Nat := beNat (bs.map Octet.toByte)

/-- The length, in octets, that the two most significant bits of the first
octet select: 00 -> 1, 01 -> 2, 10 -> 4, 11 -> 8 (section 16, Table 4). -/
def width (first : α) : Nat := 2 ^ ((Octet.toByte first).val / 64)

/-- Section 16: `bs` is an encoding of `v`, in any length that holds it. -/
def Encodes (v : Nat) (bs : List α) : Prop :=
  ∃ k : Fin 4,
    bs.length = 2 ^ k.val ∧
    v < 2 ^ (8 * 2 ^ k.val - 2) ∧
    value bs = k.val * 2 ^ (8 * 2 ^ k.val - 2) + v

instance (v : Nat) (bs : List α) : Decidable (Encodes v bs) := by
  unfold Encodes; infer_instance

/-- Section 16, Table 4: the base-2 logarithm of the shortest length that
holds `v`. -/
def minTag (v : Nat) : Nat :=
  if v < 2 ^ 6 then 0 else if v < 2 ^ 14 then 1
  else if v < 2 ^ 30 then 2 else 3

/-- Section 16, Table 4: the shortest length that holds `v`. -/
def minWidth (v : Nat) : Nat := 2 ^ minTag v

/-- Reading a varint at the front of `bs` (section 16): the length comes
from the two most significant bits, the value is the remaining bits in
network byte order. `none` means the octets end before the integer does.
Returns the value and the octets after it. -/
def decode (bs : List α) : Option (Nat × List α) :=
  match bs with
  | [] => none
  | b :: _ =>
    let n := width b
    if bs.length < n then none
    else some (value (bs.take n) % 2 ^ (8 * n - 2), bs.drop n)

/-- The shortest encoding of `v` (meaningful below `2^62`). -/
def write (v : Nat) : List α :=
  let tag := minTag v
  (beBytes (2 ^ tag) (tag * 2 ^ (8 * 2 ^ tag - 2) + v)).map Octet.ofByte

/-- The writer that refuses exactly the values without an encoding. -/
def writeChecked (v : Nat) : Option (List α) :=
  if v < 2 ^ 62 then some (write v) else none

/-! ## Octet values -/

theorem value_nil : value ([] : List α) = 0 := rfl

theorem value_cons (b : α) (l : List α) :
    value (b :: l) = (Octet.toByte b).val * 256 ^ l.length + value l := by
  simp only [value, List.map_cons, beNat_cons, List.length_map]

theorem value_lt (l : List α) : value l < 256 ^ l.length := by
  simpa [value] using beNat_lt (l.map Octet.toByte)

theorem toByte_lt (b : α) : (Octet.toByte b).val < 256 := val_lt _

theorem value_write_bytes (w n : Nat) :
    value ((beBytes w n).map (Octet.ofByte : Byte → α)) = n % 256 ^ w := by
  simp only [value, List.map_map, Function.comp_def, Octet.toByte_ofByte, List.map_id']
  exact beNat_beBytes w n

/-! ## The range -/

theorem width_bounds (first : α) : 1 ≤ width first ∧ width first ≤ 8 := by
  have bits := toByte_lt first
  have high : (Octet.toByte first).val / 64 ≤ 3 := by omega
  exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) high⟩

/-- Section 16: choosing a wider encoding never admits a value outside the
sixty-two-bit domain. -/
theorem encodes_bound {v : Nat} {bs : List α} (h : Encodes v bs) : v < 2 ^ 62 := by
  obtain ⟨⟨k, hk⟩, _, hv, _⟩ := h
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at hv ⊢ <;> omega

theorem encodes_refuses {v : Nat} (large : 2 ^ 62 ≤ v) (bs : List α) : ¬ Encodes v bs := by
  intro h
  have := encodes_bound h
  omega

theorem decode_bound {input rest : List α} {v : Nat}
    (decoded : decode input = some (v, rest)) : v < 2 ^ 62 := by
  cases input with
  | nil => cases decoded
  | cons byte bytes =>
    simp only [decode] at decoded
    split at decoded
    · cases decoded
    · have w := (width_bounds byte).2
      have modulus : 2 ^ (8 * width byte - 2) ≤ 2 ^ 62 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have bound := Nat.mod_lt (value ((byte :: bytes).take (width byte)))
        (show 0 < 2 ^ (8 * width byte - 2) from Nat.two_pow_pos _)
      simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      omega

/-! ## The reader -/

/-- A read leaves the octets after the integer untouched. -/
theorem decode_append {bytes rest : List α} {v : Nat}
    (decoded : decode bytes = some (v, rest)) (future : List α) :
    decode (bytes ++ future) = some (v, rest ++ future) := by
  cases bytes with
  | nil => cases decoded
  | cons first stored =>
      simp only [decode] at decoded
      split at decoded
      · cases decoded
      · rename_i enough
        have room : width first ≤ (first :: stored).length := by omega
        simp only [Option.some.injEq, Prod.mk.injEq] at decoded
        rcases decoded with ⟨rfl, rfl⟩
        have large : ¬ ((first :: stored) ++ future).length < width first := by
          simp only [List.length_append]
          omega
        change (if ((first :: stored) ++ future).length < width first then none else _) = _
        rw [ite_eq_right large, List.take_append_of_le_length room,
          List.drop_append_of_le_length room]

/-- A read consumes at least one octet. -/
theorem decode_shorter {input rest : List α} {v : Nat}
    (decoded : decode input = some (v, rest)) : rest.length < input.length := by
  cases input with
  | nil => cases decoded
  | cons first tail =>
    simp only [decode] at decoded
    split at decoded
    · cases decoded
    · rename_i enough
      simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      rw [← decoded.2, List.length_drop]
      have := (width_bounds first).1
      omega

/-- A read that leaves exactly `rest` read the same value from the octets
before it. -/
theorem decode_prefix {accepted rest : List α} {v : Nat}
    (decoded : decode (accepted ++ rest) = some (v, rest)) :
    decode accepted = some (v, []) := by
  cases accepted with
  | nil =>
    cases rest with
    | nil => cases decoded
    | cons byte bytes =>
      simp only [List.nil_append, decode] at decoded
      split at decoded
      · cases decoded
      · have w := (width_bounds byte).1
        have lengths := congrArg (fun p : Nat × List α => p.2.length) (Option.some.inj decoded)
        simp only [List.length_drop, List.length_cons] at lengths
        omega
  | cons byte bytes =>
    change (if (byte :: bytes ++ rest).length < width byte then none else
      some (value ((byte :: bytes ++ rest).take (width byte)) %
        2 ^ (8 * width byte - 2), (byte :: bytes ++ rest).drop (width byte))) = _ at decoded
    split at decoded
    · cases decoded
    · rename_i enough
      have parts := Option.some.inj decoded
      have lengths := congrArg (fun p : Nat × List α => p.2.length) parts
      simp only [List.length_drop, List.length_append, List.length_cons] at lengths enough
      have w : width byte = (byte :: bytes).length := by
        simp only [List.length_cons]
        omega
      have valueEq := congrArg Prod.fst parts
      simp only [w, List.take_left] at valueEq
      simp only [decode, w, Nat.lt_irrefl, ite_false, List.take_length, List.drop_length]
      exact congrArg (fun n => some (n, [])) valueEq

/-- Every permitted encoding, of any width, reads back with exactly its
suffix. -/
theorem encodes_decode {v : Nat} {bytes : List α} (encoded : Encodes v bytes)
    (rest : List α) : decode (bytes ++ rest) = some (v, rest) := by
  obtain ⟨⟨tag, tagBound⟩, length, fits, meaning⟩ := encoded
  simp only at length fits meaning
  cases bytes with
  | nil => simp at length
  | cons first tail =>
    have tailBound := value_lt tail
    rw [value_cons] at meaning
    have w : width first = (first :: tail).length := by
      have tailLength : tail.length = 2 ^ tag - 1 := by
        simp only [List.length_cons] at length
        omega
      suffices high : (Octet.toByte first).val / 64 = tag by simp only [width, high, length]
      rw [tailLength] at tailBound meaning
      have tags : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
      rcases tags with rfl | rfl | rfl | rfl
      all_goals norm_num at fits meaning tailBound
      all_goals omega
    have whole : decode (first :: tail) = some (v, []) := by
      simp only [decode, w, Nat.lt_irrefl, ite_false, List.take_length, List.drop_length]
      rw [length]
      have original : value (first :: tail) = tag * 2 ^ (8 * 2 ^ tag - 2) + v := by
        rw [value_cons]
        exact meaning
      simp [original, Nat.add_mod, Nat.mod_eq_of_lt fits]
    simpa using decode_append whole rest

/-- Every read is of a permitted encoding, followed by the octets it left. -/
theorem decode_encodes {input rest : List α} {v : Nat}
    (decoded : decode input = some (v, rest)) :
    ∃ consumed, input = consumed ++ rest ∧ Encodes v consumed := by
  cases input with
  | nil => cases decoded
  | cons first tail =>
    simp only [decode] at decoded
    split at decoded
    · cases decoded
    · rename_i enough
      simp only [Option.some.injEq, Prod.mk.injEq] at decoded
      rcases decoded with ⟨rfl, rfl⟩
      refine ⟨(first :: tail).take (width first), (List.take_append_drop _ _).symm, ?_⟩
      have bits := toByte_lt first
      have tagBound : (Octet.toByte first).val / 64 < 4 := by omega
      refine ⟨⟨(Octet.toByte first).val / 64, tagBound⟩, ?_, ?_, ?_⟩
      · simp only [List.length_take]
        simp only [width] at enough ⊢
        omega
      · simp only [width]
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · simp only [width]
        have w1 := (width_bounds first).1
        have taken : (first :: tail).take (width first) =
            first :: tail.take (width first - 1) := by
          obtain ⟨m, hm⟩ : ∃ m, width first = m + 1 := ⟨width first - 1, by omega⟩
          rw [hm]
          simp
        have tailLength : (tail.take (width first - 1)).length = width first - 1 := by
          simp only [List.length_take, List.length_cons] at enough ⊢
          omega
        simp only [width] at taken tailLength
        rw [taken, value_cons, tailLength]
        have tailBound := value_lt (tail.take (2 ^ ((Octet.toByte first).val / 64) - 1))
        rw [tailLength] at tailBound
        generalize value (tail.take (2 ^ ((Octet.toByte first).val / 64) - 1)) = t at tailBound ⊢
        generalize hc : (Octet.toByte first).val = c at bits tagBound tailBound ⊢
        have tags : c / 64 = 0 ∨ c / 64 = 1 ∨ c / 64 = 2 ∨ c / 64 = 3 := by omega
        rcases tags with h | h | h | h <;> rw [h] at tailBound ⊢ <;> norm_num at tailBound ⊢ <;> omega

/-! ## The writer -/

theorem minTag_lt (v : Nat) : minTag v < 4 := by
  unfold minTag
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem minWidth_eq (v : Nat) :
    minWidth v = if v < 2 ^ 6 then 1 else if v < 2 ^ 14 then 2 else if v < 2 ^ 30 then 4 else 8 := by
  unfold minWidth minTag
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem write_length (v : Nat) : (write v : List α).length = 2 ^ minTag v := by
  simp [write]

theorem write_fits (v : Nat) (bound : v < 2 ^ 62) : v < 2 ^ (8 * 2 ^ minTag v - 2) := by
  unfold minTag
  split <;> try assumption
  split <;> try assumption
  split <;> assumption

/-- Every value below `2^62` has an encoding: the one the writer picks. -/
theorem write_encodes (v : Nat) (bound : v < 2 ^ 62) : Encodes v (write v : List α) := by
  have tag := minTag_lt v
  have fits := write_fits v bound
  refine ⟨⟨minTag v, tag⟩, write_length v, fits, ?_⟩
  simp only [write]
  rw [value_write_bytes]
  apply Nat.mod_eq_of_lt
  have cases : minTag v = 0 ∨ minTag v = 1 ∨ minTag v = 2 ∨ minTag v = 3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at fits ⊢ <;> norm_num at fits ⊢ <;> omega

/-- The writer's encoding is the shortest. -/
theorem write_shortest {v : Nat} {bytes : List α} (encoded : Encodes v bytes) :
    (write v : List α).length ≤ bytes.length := by
  obtain ⟨⟨tag, tagBound⟩, length, fits, _⟩ := encoded
  simp only at length fits
  rw [write_length, length]
  unfold minTag
  have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at fits ⊢
  all_goals repeat' split
  all_goals norm_num at *

/-- The shortest length is the writer's length. -/
theorem write_minWidth (v : Nat) : (write v : List α).length = minWidth v := write_length v

theorem writeChecked_sound {v : Nat} {bytes : List α}
    (written : writeChecked v = some bytes) : Encodes v bytes := by
  unfold writeChecked at written
  split at written
  · cases written
    exact write_encodes _ (by assumption)
  · cases written

theorem writeChecked_complete {v : Nat} {bytes : List α} (encoded : Encodes v bytes) :
    writeChecked v = some (write v : List α) :=
  ite_eq_left (encodes_bound encoded)

theorem writeChecked_refuses (v : Nat) :
    (writeChecked v : Option (List α)) = none ↔ ¬∃ bytes : List α, Encodes v bytes := by
  constructor
  · intro refused ⟨bytes, encoded⟩
    rw [writeChecked_complete encoded] at refused
    cases refused
  · intro impossible
    unfold writeChecked
    split
    · exact False.elim (impossible ⟨write v, write_encodes _ (by assumption)⟩)
    · rfl

/-! ## The incremental reader

A partial integer needs at most seven retained octets. It is decoded once,
when complete; the octets after it stay with the caller. -/

/-- The reader's state: nothing read yet, or the first octet and the
octets after it so far. -/
inductive Partial (α : Type) where
  | first
  | tail (first : α) (bytes : List α)
  deriving DecidableEq, Repr

/-- The octets a state holds. -/
def Partial.prefix : Partial α → List α
  | .first => []
  | .tail byte bytes => byte :: bytes

/-- A state holds fewer octets than its integer needs. -/
def Partial.Valid : Partial α → Prop
  | .first => True
  | .tail byte bytes => bytes.length + 1 < width byte

instance (state : Partial α) : Decidable state.Valid := by
  cases state <;> unfold Partial.Valid <;> infer_instance

/-- What one step of the reader yields: a new state, or the value and the
octets after it. -/
inductive Result (α : Type) where
  | more (state : Partial α)
  | value (value : Nat) (rest : List α)
  deriving DecidableEq, Repr

/-- Copy at most the missing octets. A large source suffix stays with the
caller. The completed integer is decoded exactly once. -/
def resume (first : α) (stored input : List α) : Result α :=
  let n := width first
  let needed := n - (stored.length + 1)
  if input.length < needed then .more (.tail first (stored ++ input))
  else
    let header := first :: (stored ++ input.take needed)
    .value (value header % 2 ^ (8 * n - 2)) (input.drop needed)

/-- One step of the reader. -/
def Partial.feed : Partial α → List α → Result α
  | .first, [] => .more .first
  | .first, byte :: rest => resume byte [] rest
  | .tail byte stored, input => resume byte stored input

private theorem decode_with_prefix (first : α) (stored input : List α)
    (room : stored.length + 1 ≤ width first) :
    decode ((first :: stored) ++ input) =
      if input.length < width first - (stored.length + 1) then none
      else some (value (first :: (stored ++ input.take (width first - (stored.length + 1)))) %
        2 ^ (8 * width first - 2), input.drop (width first - (stored.length + 1))) := by
  have takeEq : ((first :: stored) ++ input).take (width first) =
      (first :: stored) ++ input.take (width first - (stored.length + 1)) := by
    rw [List.take_append, List.take_of_length_le (by simpa using room)]
    rfl
  have dropEq : ((first :: stored) ++ input).drop (width first) =
      input.drop (width first - (stored.length + 1)) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by simpa using room)]
    rfl
  change (if ((first :: stored) ++ input).length < width first then none
    else some (value (((first :: stored) ++ input).take (width first)) %
      2 ^ (8 * width first - 2), ((first :: stored) ++ input).drop (width first))) = _
  rw [takeEq, dropEq]
  have same : ((first :: stored) ++ input).length < width first ↔
      input.length < width first - (stored.length + 1) := by
    simp only [List.length_append, List.length_cons]
    omega
  by_cases short : input.length < width first - (stored.length + 1)
  · rw [ite_eq_left (same.mpr short), ite_eq_left short]
  · rw [ite_eq_right (fun h => short (same.mp h)), ite_eq_right short]
    rfl

/-- The whole-input meaning of a step. On incomplete input, every accepted
octet is in the bounded state; on completion, the source suffix is
untouched. -/
def Result.Meaning (before : Partial α) (input : List α) : Result α → Prop
  | .more state => state.Valid ∧ state.prefix = before.prefix ++ input ∧
      decode (before.prefix ++ input) = none
  | .value number rest => decode (before.prefix ++ input) = some (number, rest)

private theorem resume_meaning (first : α) (stored input : List α)
    (room : stored.length + 1 ≤ width first) :
    Result.Meaning (.tail first stored) input (resume first stored input) := by
  simp only [resume]
  split
  · rename_i short
    refine ⟨?_, rfl, ?_⟩
    · simp only [Partial.Valid, List.length_append]
      omega
    · exact (decode_with_prefix first stored input room).trans (ite_eq_left short)
  · rename_i enough
    exact (decode_with_prefix first stored input room).trans (ite_eq_right enough)

/-- The incremental reader is the whole-input reader. -/
theorem Partial.feed_meaning (state : Partial α) (input : List α) (valid : state.Valid) :
    Result.Meaning state input (state.feed input) := by
  cases state with
  | first =>
      cases input with
      | nil => exact ⟨trivial, rfl, rfl⟩
      | cons first rest =>
          have meaning := resume_meaning first [] rest (width_bounds first).1
          cases h : resume first [] rest <;>
            simpa [Partial.feed, h, Result.Meaning, Partial.prefix] using meaning
  | tail first stored => exact resume_meaning _ _ _ (Nat.le_of_lt valid)

/-- At most seven octets of a partial integer are retained. -/
theorem Partial.retained (state : Partial α) (valid : state.Valid) : state.prefix.length ≤ 7 := by
  cases state with
  | first => simp [Partial.prefix]
  | tail first stored =>
      have w := (width_bounds first).2
      simp only [Partial.Valid] at valid
      simp only [Partial.prefix, List.length_cons]
      omega

/-- The partial state is a residual meaning for every future suffix, and
completing an integer preserves every following octet. -/
theorem Partial.feed_future (state : Partial α) (input future : List α) (valid : state.Valid) :
    match state.feed input with
    | .more next => decode (state.prefix ++ input ++ future) = decode (next.prefix ++ future)
    | .value v rest => decode (state.prefix ++ input ++ future) = some (v, rest ++ future) := by
  have meaning := state.feed_meaning input valid
  cases fed : state.feed input with
  | more next =>
      simp only [fed, Result.Meaning] at meaning ⊢
      rw [meaning.2.1]
  | value v rest =>
      simp only [fed, Result.Meaning] at meaning ⊢
      exact decode_append meaning future

theorem Partial.feed_bound {header : Partial α} {input rest : List α} {v : Nat}
    (valid : header.Valid) (fed : header.feed input = .value v rest) : v < 2 ^ 62 := by
  have meaning := header.feed_meaning input valid
  rw [fed] at meaning
  exact decode_bound meaning

theorem Partial.feed_valid {header next : Partial α} {input : List α}
    (valid : header.Valid) (fed : header.feed input = .more next) : next.Valid := by
  have meaning := header.feed_meaning input valid
  rw [fed] at meaning
  exact meaning.1

/-- A valid partial integer cannot complete without consuming a single
offered octet. -/
theorem Partial.single_rest {header : Partial α} {byte : α} {v : Nat} {rest : List α}
    (valid : header.Valid) (fed : header.feed [byte] = .value v rest) : rest = [] := by
  cases header with
  | first =>
    simp only [Partial.feed, resume] at fed
    split at fed
    · cases fed
    · simp only [List.drop_nil, Result.value.injEq] at fed
      exact fed.2.symm
  | tail first stored =>
    have needed : 0 < width first - (stored.length + 1) := by
      change stored.length + 1 < width first at valid
      omega
    simp only [Partial.feed, resume] at fed
    split at fed
    · cases fed
    · rename_i enough
      have one : width first - (stored.length + 1) = 1 := by
        simp only [List.length_cons, List.length_nil] at enough
        omega
      simp only [one, List.drop_succ_cons, List.drop_zero, Result.value.injEq] at fed
      exact fed.2.symm

/-- A completed step leaves a suffix of its input. -/
def Result.Suffix (input : List α) : Result α → Prop
  | .more _ => True
  | .value _ rest => ∃ consumed, input = consumed ++ rest

theorem Partial.feed_suffix (header : Partial α) (input : List α) :
    Result.Suffix input (header.feed input) := by
  cases header with
  | first =>
    cases input with
    | nil => trivial
    | cons byte bytes =>
      simp only [Partial.feed, resume]
      split
      · trivial
      · exact ⟨byte :: bytes.take _, congrArg (List.cons byte) (List.take_append_drop _ bytes).symm⟩
  | tail byte bytes =>
    simp only [Partial.feed, resume]
    split
    · trivial
    · exact ⟨input.take _, (List.take_append_drop _ input).symm⟩

/-! ## RFC 9000 Appendix A.1 samples -/

example : Encodes 151288809941952652 ([0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] : List UInt8) := by
  decide
example : Encodes 494878333 ([0x9d, 0x7f, 0x3e, 0x7d] : List UInt8) := by decide
example : Encodes 15293 ([0x7b, 0xbd] : List UInt8) := by decide
example : Encodes 37 ([0x25] : List UInt8) := by decide
example : Encodes 37 ([0x40, 0x25] : List UInt8) := by decide
example : ¬ Encodes 37 ([0x40] : List UInt8) := by decide
example : decode ([0x40, 0x25, 0xff] : List UInt8) = some (37, [0xff]) := by decide
example : (Partial.first.feed [0x40] : Result UInt8) = .more (.tail 0x40 []) := by decide
example : writeChecked 15293 = some ([0x7b, 0xbd] : List UInt8) := by decide +kernel
example : (writeChecked (2 ^ 62) : Option (List UInt8)) = none := by decide +kernel

end Varint

end Wire
