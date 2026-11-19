import QuicProtoSpec

/-!
# The QUIC varint definitions before they used the shared one

`QuicSpec.varintMax`, `QuicSpec.VarintEnc` and `QuicSpec.varintMinLen` are
now the shared `Wire.Varint.max`, `Wire.Varint.Encodes` and
`Wire.Varint.minWidth` (codec/verification/prelude, `WireVarint`), which
HTTP/3 uses too. The definitions they had before are kept here, unchanged,
under `QuicSpec.Before`, with a proof that each equals its replacement on
every input. Nothing else imports this file.

`VarintMinEnc` (the shortest encoding, required for the Frame Type field by
RFC 9000 section 12.4) and `VarintsEnc` (a run of varints) stay in the QUIC
spec: minimality is a rule of the field that carries the integer, and the
general integer accepts wider encodings (RFC 9000 section 16).

The equivalences live beside the user rather than beside the shared
definitions, because they mention QUIC's own byte type and `beNat`, and the
prelude cannot import the QUIC spec.
-/

namespace QuicSpec.Before

open QuicSpec

/-- `varintMax` as it was. -/
def varintMax : Nat := 2 ^ 62 - 1

/-- `VarintEnc` as it was. -/
def VarintEnc (v : Nat) (bs : Bytes) : Prop :=
  ∃ k : Fin 4,
    bs.length = 2 ^ k.val ∧
    v < 2 ^ (8 * 2 ^ k.val - 2) ∧
    beNat bs = k.val * 2 ^ (8 * 2 ^ k.val - 2) + v

/-- `varintMinLen` as it was. -/
def varintMinLen (v : Nat) : Nat :=
  if v < 2 ^ 6 then 1
  else if v < 2 ^ 14 then 2
  else if v < 2 ^ 30 then 4
  else 8

end QuicSpec.Before

namespace QuicSpec.VarintEquivalence

open QuicSpec

theorem varintMax_eq : Before.varintMax = varintMax := rfl

/-- The relation is the same proposition on every value and octet string:
QUIC's `beNat` is the prelude's `beNat` of the same octets, which is the
shared `Wire.Varint.value`. -/
theorem varintEnc_eq : Before.VarintEnc = VarintEnc := rfl

theorem varintEnc_iff (v : Nat) (bs : Bytes) : Before.VarintEnc v bs ↔ VarintEnc v bs :=
  Iff.of_eq (congrFun (congrFun varintEnc_eq v) bs)

theorem varintMinLen_eq (v : Nat) : Before.varintMinLen v = varintMinLen v := by
  rw [varintMinLen, Wire.Varint.minWidth_eq]
  rfl

#print axioms varintEnc_eq
#print axioms varintMinLen_eq

end QuicSpec.VarintEquivalence
