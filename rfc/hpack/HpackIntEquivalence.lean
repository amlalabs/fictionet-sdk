import HpackProtoSpec

/-!
# The HPACK integer definitions before they used the prefix-int spec

`Hpack.ContShape` is now the prefix-int continuation list
(`PrefixInt.isContList`) and `Hpack.IntWire` is the prefix-int encoder rule
for a numbered prefix size (`PrefixInt.EncoderMayAt`). The definitions they
had before are kept here, unchanged, under `Hpack.Before`, with a proof that
each is equivalent to its replacement. Nothing else imports this file.

`IntWire` is equivalent on its stated domain, prefix sizes `1 ≤ n ≤ 8`
(RFC 7541 Section 5.1: "The prefix size, N, is always between 1 and 8
bits"). Outside it the old definition still held for some octets (for
`n = 0` the "prefix" was empty and every octet string of the right shape
counted); the shared one holds for none. Every use in the HPACK and HTTP/2
specs names a prefix size 4, 5, 6, 7 or 8.

The integer uses, their per-use limits (`IntUse`, `Limits`, `IntPolicy`) and
the representation layouts stay in the HPACK spec: they are rules of the
representations that carry an integer (RFC 7541 Sections 5.1, 6 and 7.4),
not of the integer encoding.

The equivalences live beside the user rather than beside the shared
definitions, because they mention HPACK's own definitions and the prefix-int
spec cannot import the HPACK spec.
-/

namespace Hpack.Before

open Hpack

/-- `ContShape` as it was. -/
def ContShape : Bytes → Prop
  | [] => False
  | [c] => c.toNat < 128
  | c :: d :: cs => 128 ≤ c.toNat ∧ ContShape (d :: cs)

/-- `IntWire` as it was. -/
def IntWire (n hi v : Nat) : Bytes → Prop
  | [] => False
  | b :: rest =>
    b.toNat / 2 ^ n = hi ∧
    if v < 2 ^ n - 1 then b.toNat % 2 ^ n = v ∧ rest = []
    else b.toNat % 2 ^ n = 2 ^ n - 1 ∧ ContShape rest ∧
      contValue rest = v - (2 ^ n - 1)

end Hpack.Before

namespace Hpack.IntEquivalence

open Hpack

theorem contShape_iff : ∀ bs : Bytes, Before.ContShape bs ↔ ContShape bs
  | [] => by simp [Before.ContShape, ContShape, PrefixInt.isContList]
  | [c] => by simp [Before.ContShape, ContShape, PrefixInt.isContList, PrefixInt.contFlag]
  | c :: d :: cs => by
    simp only [Before.ContShape, ContShape, PrefixInt.isContList, Bool.and_eq_true,
      PrefixInt.contFlag, decide_eq_true_eq]
    exact and_congr_right fun _ => contShape_iff (d :: cs)

/-- On every prefix size the RFC defines, the old and the shared integer
representation agree. -/
theorem intWire_iff {n : Nat} (hn : 1 ≤ n ∧ n ≤ 8) (hi v : Nat) :
    ∀ bs : Bytes, Before.IntWire n hi v bs ↔ IntWire n hi v bs
  | [] => ⟨False.elim, fun h => absurd h intWire_nil⟩
  | b :: rest => by
    rw [intWire_cons_iff hn hi v b rest]
    simp only [Before.IntWire]
    apply and_congr_right
    intro _
    split
    · exact Iff.rfl
    · rw [contShape_iff]

/-- Outside that domain they differ: with a zero-bit prefix the old
definition accepted `0x00 0x00` as the value 0 (an empty prefix, which is
all ones, then one continuation octet); the shared one accepts nothing. -/
theorem intWire_differs_outside :
    Before.IntWire 0 0 0 [0x00, 0x00] ∧ ¬ IntWire 0 0 0 [0x00, 0x00] := by
  refine ⟨?_, fun h => absurd (intWire_valid h).1 (by decide)⟩
  simp [Before.IntWire, Before.ContShape, contValue, PrefixInt.contValue, PrefixInt.contBits]

#print axioms contShape_iff
#print axioms intWire_iff
#print axioms intWire_differs_outside

end Hpack.IntEquivalence
