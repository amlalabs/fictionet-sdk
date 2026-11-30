import Quic.Facts.Core
import Quic.Spec.PnEquivalence

section

namespace QuicSpec.Before
end QuicSpec.Before
namespace QuicSpec.PnEquivalence

theorem pnDecode_eq : Before.PnDecode = PnDecode := rfl

theorem pnDecode_iff (expected pnLen truncated full : Nat) :
    Before.PnDecode expected pnLen truncated full ↔ PnDecode expected pnLen truncated full :=
  Iff.of_eq (by rw [pnDecode_eq])

end QuicSpec.PnEquivalence

end
