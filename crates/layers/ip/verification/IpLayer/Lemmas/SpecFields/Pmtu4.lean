import RfcFormIpHost

/-! # A named view of when the IPv4 path MTU cache learns

The condition under which `Pmtu4Cache.observeIcmp` learns from an ICMP Fragmentation Needed
(RFC 1191 4). The view is a structure with one named field per conjunct of the condition, in its order
and with its text, and a theorem from the condition to it; proofs read the facts by name. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- The condition of `Pmtu4Cache.observeIcmp`: `packet`, taken on `link`, is a Fragmentation Needed for
this host whose quoted datagram names a remote unicast address, by name. -/
structure Pmtu4Learns (cfg : HostConfig) (packet : List UInt8) (link : StackBoundary.LinkCast) : Prop where
  local_recipient : cfg.local4 (destination4 packet) = true
  not_broadcast : link ≠ .broadcast
  checksum_ok : Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535
  icmp_type : FictionetSpec.Ip.icmpType (payload4 packet) = 3
  icmp_code : FictionetSpec.Ip.icmpCode (payload4 packet) = 4
  quoted_protocol : (quotedProtocol4 ((payload4 packet).drop 8)).isSome = true
  quoted_source : source4 ((payload4 packet).drop 8) = destination4 packet
  remote_not_zero : (addr4 (destination4 ((payload4 packet).drop 8))).toNat / 2 ^ 24 ≠ 0
  remote_not_loopback : (addr4 (destination4 ((payload4 packet).drop 8))).toNat / 2 ^ 24 ≠ 127
  remote_unicast : (addr4 (destination4 ((payload4 packet).drop 8))).toNat / 2 ^ 28 < 14

/-- The condition of `Pmtu4Cache.observeIcmp`, read by name. -/
theorem Pmtu4Learns.of_cond {cfg : HostConfig} {packet : List UInt8} {link : StackBoundary.LinkCast}
    (hview : cfg.local4 (destination4 packet) = true ∧ link ≠ .broadcast ∧
      Wire.onesSum (FictionetSpec.Ip.toWire (payload4 packet)) = 65535 ∧
      FictionetSpec.Ip.icmpType (payload4 packet) = 3 ∧ FictionetSpec.Ip.icmpCode (payload4 packet) = 4 ∧
      (quotedProtocol4 ((payload4 packet).drop 8)).isSome = true ∧
      source4 ((payload4 packet).drop 8) = destination4 packet ∧
      (addr4 (destination4 ((payload4 packet).drop 8))).toNat / 2 ^ 24 ≠ 0 ∧
      (addr4 (destination4 ((payload4 packet).drop 8))).toNat / 2 ^ 24 ≠ 127 ∧
      (addr4 (destination4 ((payload4 packet).drop 8))).toNat / 2 ^ 28 < 14) :
    Pmtu4Learns cfg packet link := by
  obtain ⟨x_local_recipient, x_not_broadcast, x_checksum_ok, x_icmp_type, x_icmp_code, x_quoted_protocol,
      x_quoted_source, x_remote_not_zero, x_remote_not_loopback, x_remote_unicast⟩ := hview
  exact ⟨x_local_recipient, x_not_broadcast, x_checksum_ok, x_icmp_type, x_icmp_code, x_quoted_protocol,
      x_quoted_source, x_remote_not_zero, x_remote_not_loopback, x_remote_unicast⟩

end FictionetSpec.Ip.Host.Whole
