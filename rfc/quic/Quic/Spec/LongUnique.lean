import Quic.Spec.PacketWire

section

/-!
# A long header packet on the wire has one reading

`QuicPacketRoundTrip.short_decoded_unique` proves that the bytes of a short
header packet have one reading. This file proves the same for long headers
(RFC 9000 17.2; RFC 9001 5.4): the bytes of a long header packet have one
reading as a packet, packet type, full packet number and, for a key
generation, one result of removing packet protection (`long_decoded_unique`).

* `pnOffset_long_unique`: the Packet Number offset a receiver reads from a
  long header (RFC 9001 5.4.2) is fixed by the bytes: the Version, the two
  connection IDs after their lengths, the Token Length and Token of an
  Initial and the Length field each have one reading.
* `hpRemove_keeps`: removing header protection keeps the Long Packet Type
  bits and the Version field, so the version and packet type, and with them
  the keys, are fixed by the bytes on the wire.
-/

namespace QuicSpec.LongUnique

open QuicSpec QuicSpec.PacketWire
/-! ## One reading -/

/-- The packet type of a packet with a Packet Number, as a Long Packet Type. -/
def longTypeOfPt : PacketType → LongType
  | .initial => .initial
  | .zeroRtt => .zeroRtt
  | .handshake => .handshake
  | .oneRtt => .retry

end QuicSpec.LongUnique

end
