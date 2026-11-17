import Http3ProtoSpec

/-!
Constructive HTTP/3 wire writing. RFC 9000 section 16 permits any fitting
integer width. The reference chooses the smallest width. Its finite header
uses the shared wire byte meaning. It refuses exactly the values without an
encoding; refusal is distinct from output backpressure.
-/

namespace Http3Spec.Writing

def widthTag (value : Nat) : Nat :=
  if value < 2 ^ 6 then 0 else if value < 2 ^ 14 then 1
  else if value < 2 ^ 30 then 2 else 3

def integer (value : Nat) : Bytes :=
  let tag := widthTag value
  protocolBytes (Wire.beBytes (2 ^ tag) (tag * 2 ^ (8 * 2 ^ tag - 2) + value))

theorem widthTag_bound (value : Nat) : widthTag value < 4 := by
  unfold widthTag
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem integer_length (value : Nat) : (integer value).length = 2 ^ widthTag value := by
  simp [integer, protocolBytes]

theorem integer_fits (value : Nat) (bound : value < 2 ^ 62) :
    value < 2 ^ (8 * 2 ^ widthTag value - 2) := by
  unfold widthTag
  split <;> try assumption
  split <;> try assumption
  split <;> assumption

private theorem beValue_protocolBytes (bytes : Wire.Bytes) :
    beValue (protocolBytes bytes) = Wire.beNat bytes := by
  change Wire.beNat (semanticsBytes (protocolBytes bytes)) = Wire.beNat bytes
  rw [semantics_protocol_bytes]

/-- Every admitted value has an actual finite encoding. This derives the
encoding from the shared integer writer, rather than assuming its existence. -/
theorem integer_encoding (value : Nat) (bound : value < 2 ^ 62) :
    VarintEncoding value (integer value) := by
  have tag := widthTag_bound value
  have fits := integer_fits value bound
  refine ⟨widthTag value, tag, integer_length value, fits, ?_⟩
  rw [integer, beValue_protocolBytes, Wire.beNat_beBytes]
  apply Nat.mod_eq_of_lt
  have cases : widthTag value = 0 ∨ widthTag value = 1 ∨
      widthTag value = 2 ∨ widthTag value = 3 := by omega
  rcases cases with h | h | h | h <;> rw [h] at fits ⊢ <;> norm_num at fits ⊢ <;> omega

/-- Minimal width is needed for exact frame refusal: a wider chosen integer
must not make a representable payload appear too long. -/
theorem integer_shortest {value : Nat} {bytes : Bytes} (encoded : VarintEncoding value bytes) :
    (integer value).length ≤ bytes.length := by
  obtain ⟨tag, tagBound, length, fits, _⟩ := encoded
  rw [integer_length, length]
  unfold widthTag
  have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at fits ⊢
  all_goals repeat' split
  all_goals norm_num at *

def writeInteger (value : Nat) : Option Bytes :=
  if value < 2 ^ 62 then some (integer value) else none

theorem writeInteger_sound {value : Nat} {bytes : Bytes}
    (written : writeInteger value = some bytes) : VarintEncoding value bytes := by
  unfold writeInteger at written
  split at written
  · cases written
    exact integer_encoding _ (by assumption)
  · cases written

theorem writeInteger_complete {value : Nat} {bytes : Bytes} (encoded : VarintEncoding value bytes) :
    writeInteger value = some (integer value) := by
  exact ite_eq_left (varintEncoding_bound encoded)

theorem writeInteger_refuses (value : Nat) :
    writeInteger value = none ↔ ¬∃ bytes, VarintEncoding value bytes := by
  constructor
  · intro refused ⟨bytes, encoded⟩
    rw [writeInteger_complete encoded] at refused
    cases refused
  · intro impossible
    unfold writeInteger
    split
    · exact False.elim (impossible ⟨integer value, integer_encoding _ (by assumption)⟩)
    · rfl

example : writeInteger 37 = some [0x25] ∧
    writeInteger 15293 = some [0x7b, 0xbd] ∧
    writeInteger 494878333 = some [0x9d, 0x7f, 0x3e, 0x7d] ∧
    writeInteger 151288809941952652 = some [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c] := by
  decide +kernel

example : writeInteger (2 ^ 62 - 1) = some [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] ∧
    writeInteger (2 ^ 62) = none := by decide +kernel

example : ¬VarintEncoding 64 [0x40] := by
  intro ⟨tag, bound, length, fits, _⟩
  have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> norm_num at *

#print axioms integer_encoding
#print axioms integer_shortest
#print axioms writeInteger_refuses

end Http3Spec.Writing
