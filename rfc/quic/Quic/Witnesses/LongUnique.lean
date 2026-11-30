import Quic.Facts.LongUnique
import Quic.Witnesses.Fixtures

section

namespace QuicSpec.LongUnique
open QuicSpec QuicSpec.HeaderProtection QuicSpec.PacketWire QuicSpec.PacketRoundTrip QuicSpec.LongRoundTrip
#print axioms pnOffset_long_unique
#print axioms long_decoded_unique

end QuicSpec.LongUnique

end
