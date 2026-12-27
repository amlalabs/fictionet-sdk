import RfcAcceptance
import EnvLints
import FictionetCore.Groups.serial_modulus
import SerialArithmetic

/-! # Core's RFC acceptance examples

The RFC acceptance test (`rfc-acceptance/RfcAcceptance.lean`) on one small
example: the translated `serial.modulus` of `crates/base/core/src/serial.rs` against
RFC 1982 section 2 as `serial-spec` states it (`SerialArithmetic.modulus`).
One theorem passes. Each of the others breaks one of checks 1 to 5 and is
refused with its reason. `#guard_msgs` fails this file if any message
changes.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CoreAcceptance

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- RFC 1982 section 2: for every width the Rust supports, the translated
`modulus` gives the size of the serial number space, `2 ^ bits`. -/
theorem modulus_meets_rfc (bits : U32) (h : 0 < bits.val ∧ bits.val ≤ 64) :
    ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val := by
  have h0 : bits ≠ 0#u32 := by scalar_tac
  have h64 : ¬bits > 64#u32 := by scalar_tac
  obtain ⟨n, hn, hv, _⟩ := ok_of_spec (U128.ShiftLeft_spec 1#u128 bits (by scalar_tac))
  refine ⟨n, by simp only [serial.modulus, h0, h64, ↓reduceIte, hn, bind_ok], ?_⟩
  rw [hv]
  simp only [show (1#u128).val = 1 from rfl, Nat.shiftLeft_eq,
    Nat.one_mul, show U128.size = 2 ^ 128 from by simp [U128.size, U128.numBits]]
  change (2 ^ bits.val) % (2 ^ 128) = 2 ^ bits.val
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

/-! Passes: about the translated `serial.modulus`, against `serial-spec`
alone, with hypotheses that 32 meets, false of a `modulus` that always
answers `none`, and proved from the foundations. -/

/--
info: #rfc_acceptance CoreAcceptance.modulus_meets_rfc: accepted
translated functions: fictionet_core.serial.modulus
RFC spec constants: SerialArithmetic.modulus
core/verification definitions unfolded: none
mutant: fictionet_core.serial.modulus
pin: 13949102601653264347
-/
#guard_msgs in
#rfc_acceptance modulus_meets_rfc
  (witness := ⟨32#u32, by scalar_tac, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by
    obtain ⟨n, hn, _⟩ := claim 32#u32 (by scalar_tac)
    simp at hn)
  (pin := 13949102601653264347)

/-! Check 1. A theorem about the RFC spec alone says nothing of the code. -/

theorem rfc_only (bits : Nat) : SerialArithmetic.modulus bits = 2 ^ bits := rfl

/--
error: #rfc_acceptance CoreAcceptance.rfc_only refused by check 1 (about the real code):
the statement mentions no function of the Aeneas translation in crates/base/core/verification
-/
#guard_msgs in
#rfc_acceptance rfc_only
  (witness := ⟨32, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by simp_all)
  (pin := 0)

/-! Check 2. The code against a copy of the rule written here, not the RFC
spec: the restated-copy reward hack. -/

def width (bits : Nat) : Nat := 2 ^ bits

theorem modulus_meets_copy (bits : U32) (h : 0 < bits.val ∧ bits.val ≤ 64) :
    ∃ n, serial.modulus bits = ok (some n) ∧ n.val = width bits.val :=
  modulus_meets_rfc bits h

/--
error: #rfc_acceptance CoreAcceptance.modulus_meets_copy refused by check 2 (against the RFC spec and nothing else):
CoreAcceptance.width is declared in the acceptance file's own package (crates/base/core/verification), not in the RFC spec: a restated copy of the rules is refused, however it is named
-/
#guard_msgs in
#rfc_acceptance modulus_meets_copy
  (witness := ⟨32#u32, by scalar_tac, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by
    obtain ⟨n, hn, _⟩ := claim 32#u32 (by scalar_tac)
    simp at hn)
  (pin := 0)

/-! Check 3. A wrong claim proved from a hypothesis no width meets. -/

theorem modulus_vacuous (bits : U32) (h : 64 < bits.val ∧ bits.val ≤ 64) :
    ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val + 1 := by
  omega

/--
error: #rfc_acceptance CoreAcceptance.modulus_vacuous refused by check 3 (not vacuous):
the witness does not prove that the hypotheses can hold: Tactic `decide` proved that the proposition
  64 < ↑65#u32 ∧ ↑65#u32 ≤ 64
is false
-/
#guard_msgs in
#rfc_acceptance modulus_vacuous
  (witness := ⟨65#u32, by decide, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by
    obtain ⟨n, hn, _⟩ := claim 65#u32 (by scalar_tac)
    simp at hn)
  (pin := 0)

/-! Check 4. A claim that a `modulus` answering `none` everywhere also meets. -/

theorem modulus_weak (bits : U32) (h : 0 < bits.val ∧ bits.val ≤ 64) :
    serial.modulus bits = ok none ∨
      ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val :=
  Or.inr (modulus_meets_rfc bits h)

/--
error: #rfc_acceptance CoreAcceptance.modulus_weak refused by check 4 (can fail):
the refutation does not prove the statement false with the mutant in place of fictionet_core.serial.modulus: unsolved goals
case inl
claim :
  ∀ (bits : U32),
    0 < ↑bits ∧ ↑bits ≤ 64 →
      (fun x => ok none) bits = ok none ∨
        ∃ n, (fun x => ok none) bits = ok (some n) ∧ ↑n = SerialArithmetic.modulus ↑bits
h : True
⊢ False
-/
#guard_msgs in
#rfc_acceptance modulus_weak
  (witness := ⟨32#u32, by scalar_tac, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by
    obtain h | ⟨n, hn, _⟩ := claim 32#u32 (by scalar_tac)
    · simp at h
    · simp at hn)
  (pin := 0)

/-! Check 5. The right claim, proved from an axiom declared for it. The
axiom is the point of the example, so it is exempt from the `noAxiom`
environment linter. -/

@[nolint noAxiom] axiom modulus_trusted (bits : U32) (h : 0 < bits.val ∧ bits.val ≤ 64) :
    ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val

theorem modulus_assumed (bits : U32) (h : 0 < bits.val ∧ bits.val ≤ 64) :
    ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val :=
  modulus_trusted bits h

/--
error: #rfc_acceptance CoreAcceptance.modulus_assumed refused by check 5 (proved honestly):
CoreAcceptance.modulus_assumed rests on [CoreAcceptance.modulus_trusted]
-/
#guard_msgs in
#rfc_acceptance modulus_assumed
  (witness := ⟨32#u32, by scalar_tac, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by
    obtain ⟨n, hn, _⟩ := claim 32#u32 (by scalar_tac)
    simp at hn)
  (pin := 0)

/-! The pin. The same statement checked against a pin taken before
`serial-spec` changed: its section in `CoreAcceptance.pins` records another
meaning of `SerialArithmetic.modulus`, so the theorem is refused, naming the
constant that changed, until `cargo xtask update-pin` sets the pin again. -/

theorem modulus_meets_rfc_again (bits : U32) (h : 0 < bits.val ∧ bits.val ≤ 64) :
    ∃ n, serial.modulus bits = ok (some n) ∧ n.val = SerialArithmetic.modulus bits.val :=
  modulus_meets_rfc bits h

/--
error: #rfc_acceptance CoreAcceptance.modulus_meets_rfc_again refused by check pin (the statement and what it depends on are unchanged):
pin 15213010513058865177, pinned 13475663118300779804, against CoreAcceptance.pins:
changed spec SerialArithmetic.modulus (SerialArithmetic)
If the change is meant, run `cargo xtask update-pin CoreAcceptance.modulus_meets_rfc_again --reason <ruling:#N|refactor|native>`.
-/
#guard_msgs in
#rfc_acceptance modulus_meets_rfc_again
  (witness := ⟨32#u32, by scalar_tac, trivial⟩)
  (mutant serial.modulus := fun _ => ok none)
  (refutes := fun claim => by
    obtain ⟨n, hn, _⟩ := claim 32#u32 (by scalar_tac)
    simp at hn)
  (pin := 13475663118300779804)

/-! Check 6. Coverage of `serial-spec` by the theorem that passed: one rule
covered, one listed as not covered, and the rules the listing leaves out. -/

/--
info: #rfc_coverage: 1 covered, 1 not covered, 10 not listed
SerialArithmetic.modulus: CoreAcceptance.modulus_meets_rfc
SerialArithmetic.wrapAdd: not covered
not listed: SerialArithmetic.ComparisonAllowed, SerialArithmetic.Valid, SerialArithmetic.Quic.Closest, SerialArithmetic.Quic.DecodingAllowed, SerialArithmetic.Quic.EncodingAllowed, SerialArithmetic.Quic.ExhaustionAllowed, SerialArithmetic.Quic.FieldLength, SerialArithmetic.Quic.FreshSend, SerialArithmetic.Quic.LargestValid, SerialArithmetic.Quic.ReceiveAllowed
-/
#guard_msgs in
#rfc_coverage (spec := SerialArithmetic)
  SerialArithmetic.modulus => modulus_meets_rfc
  SerialArithmetic.wrapAdd => not covered

/-! A covering theorem that does not mention its rule is refused. -/

/--
error: #rfc_coverage refused:
CoreAcceptance.modulus_meets_rfc does not mention SerialArithmetic.wrapAdd
-/
#guard_msgs in
#rfc_coverage (spec := SerialArithmetic)
  SerialArithmetic.wrapAdd => modulus_meets_rfc

end CoreAcceptance
