import UdpTrace.Traces.Cloudflare1

/-!
# Corrupted UDP datagrams are rejected

Each theorem takes a captured datagram both relations accept (dig's query to
1.1.1.1, `ucf001`) and changes it the way a broken stack would: one data
octet changed, the wrong IP address, an octet lost, an octet added after
Length. A zero Checksum field over IPv4 is the RFC 768 "no checksum" case:
allowed. The kernel decides each relation on the result.
-/

namespace UdpTrace.Negative
open Udp UdpTrace UdpTrace.Traces.Cloudflare1

/-- Replace the octet at `i`. -/
def poke (b : Bytes) (i : Nat) (v : UInt8) : Bytes := b.set i v

/-- The untouched capture conforms on both sides. -/
theorem original_sent : SentConforms ucf001Addrs ucf001 := by decide +kernel
theorem original_received : ReceivedConforms ucf001Addrs ucf001 := by decide +kernel

/-- One data octet changed: the checksum no longer matches (RFC 768;
RFC 1122 4.1.3.4, silent discard). -/
theorem data_changed_sent : ¬ SentConforms ucf001Addrs (poke ucf001 20 0x07) := by decide +kernel
theorem data_changed_received : ¬ ReceivedConforms ucf001Addrs (poke ucf001 20 0x07) := by
  decide +kernel
theorem data_changed_reasons : recvReasons ucf001Addrs (poke ucf001 20 0x07) = [.checksumMismatch] := by
  decide +kernel

/-- The same octets to another destination address: the pseudo-header
differs, so the checksum does not match (RFC 768). -/
def otherDst : IpAddrs := .v4 [0xac, 0x1f, 0x1f, 0x88] [0x01, 0x00, 0x00, 0x01] rfl rfl
theorem other_dst_sent : ¬ SentConforms otherDst ucf001 := by decide +kernel
theorem other_dst_received : ¬ ReceivedConforms otherDst ucf001 := by decide +kernel

/-- The last octet lost: Length exceeds the octets present (RFC 768). -/
theorem short_received : ¬ ReceivedConforms ucf001Addrs ucf001.dropLast := by decide +kernel
theorem short_reasons : recvReasons ucf001Addrs ucf001.dropLast = [.lengthExceedsPayload] := by
  decide +kernel
theorem short_sent : ¬ SentConforms ucf001Addrs ucf001.dropLast := by decide +kernel

/-- An octet after Length: no sender writes it (RFC 768, `Encodes` is the
header and data and nothing after), and a receiver ignores it. -/
theorem long_sent : ¬ SentConforms ucf001Addrs (ucf001 ++ [0]) := by decide +kernel
theorem long_sent_clauses : sendFailures ucf001Addrs (ucf001 ++ [0]) = [.lengthField 59 60] := by
  decide +kernel
theorem long_received : ReceivedConforms ucf001Addrs (ucf001 ++ [0]) := by decide +kernel

/-- A zero Checksum field over IPv4 means no checksum was generated
(RFC 768), allowed when the application turned checksums off (RFC 1122
4.1.3.4), and the receiver passes the datagram up by default. -/
theorem zero_sent : SentConforms ucf001Addrs (poke (poke ucf001 6 0) 7 0) := by decide +kernel
theorem zero_received : ReceivedConforms ucf001Addrs (poke (poke ucf001 6 0) 7 0) := by
  decide +kernel

end UdpTrace.Negative
