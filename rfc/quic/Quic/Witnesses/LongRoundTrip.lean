import Quic.Facts.LongRoundTrip
import Quic.Witnesses.Fixtures

section

namespace QuicSpec.LongRoundTrip
open QuicSpec QuicSpec.HeaderProtection QuicSpec.PacketWire QuicSpec.PacketRoundTrip
#print axioms pnOffset_long
#print axioms long_decoded

end QuicSpec.LongRoundTrip

end
