import Quic.Facts.VarintEquivalence
import Quic.Witnesses.Fixtures

section

namespace QuicSpec.Before
open QuicSpec
end QuicSpec.Before
namespace QuicSpec.VarintEquivalence
open QuicSpec
#print axioms varintEnc_eq
#print axioms varintMinLen_eq

end QuicSpec.VarintEquivalence

end
