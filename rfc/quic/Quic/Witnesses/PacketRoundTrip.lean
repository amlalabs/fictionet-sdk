import Quic.Facts.PacketRoundTrip
import Quic.Witnesses.Fixtures

section

namespace QuicSpec.PacketRoundTrip
open QuicSpec QuicSpec.HeaderProtection QuicSpec.PacketWire
#print axioms oneRtt_decoded
#print axioms short_decoded_unique

end QuicSpec.PacketRoundTrip

end
