import Quic.Facts.Core
import Quic.Spec.VarintEquivalence

section

namespace QuicSpec.Before
open QuicSpec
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

end QuicSpec.VarintEquivalence

end
