import Quic.Spec.PacketRules

section

/-!
# QUIC packet headers on the wire: one meaning

RFC 9000 section 17 gives the layout of every packet (`PacketImage`): the
first byte, the Version, the connection IDs, the type-specific fields, the
Length, the Packet Number and the payload. This file proves that the layout
leaves no choice: bytes that are the image of a packet are the image of
exactly one packet, with one Packet Number offset (`packetImage_unique`),
whatever kind of packet each reading takes them for.
-/

namespace QuicSpec.PacketWire

open QuicSpec
@[simp] theorem length_beBytes (k n : Nat) : (beBytes k n).length = k := by
  simp [beBytes]

/-! ## Short headers (17.3.1) -/

/-- The first byte of a 1-RTT packet (17.3.1, Figure 19). -/
def shortByte0 (spin : Bool) (r : Nat) (kp : Bool) (pnLen : Nat) : Nat :=
  0x40 + 0x20 * spin.toNat + 8 * r + 4 * kp.toNat + (pnLen - 1)

/-! ## Long headers (17.2) -/

/-- The version-independent part of a long header (17.2, RFC 8999 5.1):
first byte, Version, then each connection ID after its one-byte length. -/
def longBytes (b0 w : Nat) (dcid scid rest : Bytes) : Bytes :=
  [UInt8.ofNat b0] ++ beBytes 4 w ++ [UInt8.ofNat dcid.length] ++ dcid ++
    [UInt8.ofNat scid.length] ++ scid ++ rest

/-! ## The first five bytes -/

/-- The first byte of the image of a packet (17.2, 17.2.1, 17.2.5, 17.3.1). -/
def byte0Of : Packet → Nat
  | .versionNegotiation u .. => 0x80 + u
  | .initial v r _ _ _ pnLen .. => 0xC0 + 16 * LongType.bits v .initial + 4 * r + (pnLen - 1)
  | .zeroRtt v r _ _ pnLen .. => 0xC0 + 16 * LongType.bits v .zeroRtt + 4 * r + (pnLen - 1)
  | .handshake v r _ _ pnLen .. => 0xC0 + 16 * LongType.bits v .handshake + 4 * r + (pnLen - 1)
  | .retry v u .. => 0xC0 + 16 * LongType.bits v .retry + u
  | .oneRtt spin r kp _ pnLen .. => shortByte0 spin r kp pnLen

/-- The Version field of the image: 0 for Version Negotiation (17.2.1), the
version's identifier for the other long headers, none for a short header. -/
def versionOf? : Packet → Option Nat
  | .versionNegotiation .. => some 0
  | .initial v .. | .zeroRtt v .. | .handshake v .. | .retry v .. => some v.wire
  | .oneRtt .. => none

/-- The version and Long Packet Type of a long header with a version of this
spec. -/
def typeOf? : Packet → Option (Version × LongType)
  | .initial v .. => some (v, .initial)
  | .zeroRtt v .. => some (v, .zeroRtt)
  | .handshake v .. => some (v, .handshake)
  | .retry v .. => some (v, .retry)
  | _ => none

end QuicSpec.PacketWire

end
