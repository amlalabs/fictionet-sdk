import MptcpEngineSpec

/-!
# MPTCP data sequence arithmetic against the shared serial arithmetic

Nothing here replaces an MPTCP definition. `promote` (RFC 8684 section 3.3.1,
implicit promotion of a 32-bit DSN, and resolution of a 64-bit one against an
unbounded connection offset) stays MPTCP's own, as does `resolve`; the theorems
below say exactly where they agree with the shared serial arithmetic
(core/verification/serial-spec) and where they do not.

* Off the antipode `promote` is the reference moved by the shared unambiguous
  displacement (`SerialArithmetic.signedDistance`), floored at zero
  (`promote_shared`; the floor is the saturating natural subtraction a
  reference within half a cycle of zero can reach).
* At the antipode, which the shared displacement leaves undefined (RFC 1982
  section 3.2), `promote` keeps the candidate in the reference's own epoch
  (`promote_antipode`). That is above the reference when the received low
  bits are at or above the reference's, and below it otherwise. TCP's
  `liftSeq` always chooses below, and QUIC's Appendix A.3 sample always above,
  so no shared tie rule fits all three. RFC 8684 section 3.3.1 requires only
  that wraps are taken at the expected time and not triggered by reordering;
  it fixes no tie. The choice is MPTCP's, so `promote` stays separate.
* `wire_shared` is the bridge where the 64-bit wire DSN meets the unbounded
  offset: the `UInt64` sum `idsn + offset` is the shared modular sum at the
  MPTCP width (RFC 8684 section 3.3.1).

The promotion argument widths are the admitted ones: the engine calls
`promote` with the `toNat` of a `UInt32` at width 32 and of a `UInt64` at
width 64.
-/

namespace MptcpEngine.SerialEquivalence

open MptcpEngine
open MptcpSpec

/-- The shared displacement at width 32 or 64, with validity discharged. -/
private theorem signed_form (bits reference raw : Nat) (hbits : bits = 32 ∨ bits = 64)
    (hraw : raw < 2 ^ bits) :
    SerialArithmetic.signedDistance bits (reference % 2 ^ bits) raw =
      let d := (raw + 2 ^ bits - reference % 2 ^ bits) % 2 ^ bits
      if d < 2 ^ bits / 2 then some (d : Int)
      else if 2 ^ bits / 2 < d then some ((d : Int) - ((2 ^ bits : Nat) : Int)) else none := by
  have pos : 0 < bits := by omega
  have low : reference % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
  unfold SerialArithmetic.signedDistance SerialArithmetic.distance
  rw [ite_eq_left ⟨⟨pos, low⟩, ⟨pos, hraw⟩⟩]
  rfl

/-- Bridge: off the antipode, `promote` is the reference moved by the shared
    unambiguous displacement, floored at zero. -/
theorem promote_shared (reference raw bits : Nat) (k : Int)
    (hbits : bits = 32 ∨ bits = 64) (hraw : raw < 2 ^ bits)
    (h : SerialArithmetic.signedDistance bits (reference % 2 ^ bits) raw = some k) :
    promote reference raw bits = ((reference : Int) + k).toNat := by
  rw [signed_form bits reference raw hbits hraw] at h
  unfold promote
  rcases hbits with rfl | rfl
  · simp only [Nat.reducePow, Nat.reduceDiv] at h hraw ⊢
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h <;>
      subst h <;> split_ifs <;> omega
  · simp only [Nat.reducePow, Nat.reduceDiv] at h hraw ⊢
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h <;>
      subst h <;> split_ifs <;> omega

/-- At the antipode, where the shared displacement is undefined, `promote`
    keeps the candidate in the reference's own epoch. -/
theorem promote_antipode (reference raw bits : Nat)
    (hbits : bits = 32 ∨ bits = 64) (hraw : raw < 2 ^ bits)
    (h : SerialArithmetic.signedDistance bits (reference % 2 ^ bits) raw = none) :
    promote reference raw bits = reference / 2 ^ bits * 2 ^ bits + raw := by
  rw [signed_form bits reference raw hbits hraw] at h
  unfold promote
  rcases hbits with rfl | rfl
  · simp only [Nat.reducePow, Nat.reduceDiv] at h hraw ⊢
    split_ifs at h with h1 h2
    split_ifs <;> omega
  · simp only [Nat.reducePow, Nat.reduceDiv] at h hraw ⊢
    split_ifs at h with h1 h2
    split_ifs <;> omega

/-- Bridge: the 64-bit wire residue of a connection offset is the shared
    modular sum of the IDSN and the offset. -/
theorem wire_shared (key : UInt64) (offset : Nat) :
    SerialArithmetic.wrapAdd SerialArithmetic.mptcpBits (idsn key).toNat offset =
      some (wire key offset).toNat := by
  have hk := (idsn key).toNat_lt
  unfold SerialArithmetic.wrapAdd
  rw [ite_eq_left ⟨by decide, hk⟩]
  unfold wire
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  simp only [SerialArithmetic.modulus, SerialArithmetic.mptcpBits]
  congr 1
  omega

#print axioms promote_shared
#print axioms promote_antipode
#print axioms wire_shared

end MptcpEngine.SerialEquivalence
