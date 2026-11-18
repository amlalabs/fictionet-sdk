import HpackProtoSpec

set_option autoImplicit false

/-! The block driver's work in calls to the representation decoder. The
wire relation forces each successful call to consume at least one octet, so
caller-supplied fuel cannot create additional calls on the same prefix.
This is the driver bound only: `Codec.readRep` is an abstract function and
its semantic obligations alone do not bound the work inside one call.
-/

namespace Hpack.Interface.Work

theorem integer_nonempty {width high value : Nat} {bytes : Bytes}
    (wire : IntWire width high value bytes) : 0 < bytes.length := by
  cases bytes with
  | nil => exact absurd wire intWire_nil
  | cons byte rest => simp

theorem representation_nonempty {policy : IntPolicy} {rep : Rep} {bytes : Bytes}
    (wire : RepWire policy rep bytes) : 0 < bytes.length := by
  cases rep with
  | indexed index => exact integer_nonempty wire.2.1
  | sizeUpdate size => exact integer_nonempty wire.1
  | literal kind name value =>
      cases name with
      | index index =>
          obtain ⟨_, first, second, rfl, integer, _⟩ := wire
          have := integer_nonempty integer.1
          simp only [List.length_append]
          omega
      | literal name =>
          obtain ⟨first, second, third, rfl, integer, _, _⟩ := wire
          have := integer_nonempty integer
          simp only [List.length_append]
          omega

def calls (codec : Codec) (limits : Limits) : Nat → Bool → Bytes → Nat
  | _, _, [] => 0
  | 0, _, _ :: _ => 0
  | fuel + 1, started, byte :: rest =>
      1 + match codec.readRep limits started (byte :: rest) with
        | .rep rep suffix => calls codec limits fuel (started || !rep.isSizeUpdate) suffix
        | _ => 0

/-- Includes a final incomplete or failed call, and nonminimal integers.
Every call is charged to a distinct input octet. -/
theorem calls_bound (codec : Codec) (correct : Obligations codec) (limits : Limits)
    (fuel : Nat) (started : Bool) (input : Bytes) : calls codec limits fuel started input ≤ input.length := by
  induction fuel generalizing started input with
  | zero => cases input <;> simp [calls]
  | succ fuel ih =>
      cases input with
      | nil => simp [calls]
      | cons byte rest =>
          simp only [calls]
          cases result : codec.readRep limits started (byte :: rest) with
          | more => simp
          | error error => simp
          | rep rep suffix =>
              have allowed := correct.read limits started (byte :: rest)
              rw [result] at allowed
              obtain ⟨encoded, source, wire⟩ := allowed
              have nonempty := representation_nonempty wire
              have length := congrArg List.length source
              simp only [List.length_cons, List.length_append] at length
              have tail := ih (started || !rep.isSizeUpdate) suffix
              simp only [List.length_cons]
              omega

end Hpack.Interface.Work
