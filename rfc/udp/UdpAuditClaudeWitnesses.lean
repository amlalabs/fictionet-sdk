import UdpHostSpec
import UdpHostProofs

/-!
# Cross-Model RFC Audit Positive & Negative Witnesses (`audit-claude-udp-ip`, `rfc/udp`)

Turns finding `m-UDP-1` from the independent cross-model audit
(`audit-claude-udp-ip`, 2026-11-23) into permanent machine-checked **negative**
and **positive** witnesses:

* `m-UDP-1`: An ICMPv6 error quoting 4–7 UDP header octets for an ordinary
  (non-tunnel) port can identify the originating socket from the 4 port octets
  (RFC 4443 2.4 (a); RFC 1122 4.1.3.3), and that port never sends zero
  checksums (RFC 6936 section 4, item 10 does not authorize discarding it).
  Conversely, an ICMPv6 error quoting an 8-octet UDP header with a zero
  Checksum field (`0x0000`) on an ordinary port MUST still be discarded.
-/

set_option autoImplicit false

namespace Udp.Host.AuditClaude

open Udp Udp.Host

private def host6 : Address :=
  .v6 [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] rfl

private def peer6 : Address :=
  .v6 [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] rfl

private def port53 : ReceivePort :=
  { address := none, port := 53, remote := none }

/-- 40-octet IPv6 header: `host6 -> peer6`, Next Header = 17 (UDP). -/
private def origHdr6 : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 17, 64] ++ host6.octets ++ peer6.octets

/-- ICMPv6 Destination Unreachable (Port Unreachable, type 1, code 4) quoting
only the first 4 UDP octets (src port 53, dst port 4000 = 0x0fa0). -/
private def icmp6Quote4 : IcmpError Unit :=
  { control :=
      { ipv6 := true, source := peer6.octets, destination := host6.octets,
        hopLimit := 64, fragmentHeader := false, header := [],
        specDest := some host6.octets, bytes := [1, 4, 0, 0, 0, 0, 0, 0] },
    protocol := 17,
    originalHeader := origHdr6,
    quoted := [0, 53, 0x0f, 0xa0],
    message := () }

/-- Same ICMPv6 error quoting 8 UDP octets with an explicit zero Checksum (`0x0000`). -/
private def icmp6Quote8Zero : IcmpError Unit :=
  { icmp6Quote4 with quoted := [0, 53, 0x0f, 0xa0, 0, 8, 0, 0] }

/-- Positive witness 1 (m-UDP-1): a 4-octet ICMPv6 UDP quote for ordinary
non-tunnel `port53` is allowed to pass up to `port53` (RFC 4443 2.4 (a),
RFC 1122 4.1.3.3). -/
theorem m_udp_1_pos_4byte_ipv6_quote_passed_up :
    IcmpAllowed [port53] [host6] noTunnelPorts icmp6Quote4 (.passedUp port53 icmp6Quote4) := by
  have horig : icmp6Quote4.original = some (IpAddrs.v6 host6.octets peer6.octets rfl rfl) := rfl
  have hports : icmp6Quote4.ports = some (53, 4000) := rfl
  refine ⟨rfl, rfl, by simp, ?_, ?_⟩
  · exact ⟨rfl, 53, 4000, IpAddrs.v6 host6.octets peer6.octets rfl rfl,
      hports, rfl, horig, by simp [IpAddrs.src], Or.inl rfl, trivial⟩
  · unfold IcmpActOk
    rw [horig, hports]
    intro _ hz
    simp [IcmpError.zeroChecksum, icmp6Quote4] at hz

/-- Negative witness 1 (m-UDP-1): discarding the 4-octet ICMPv6 UDP quote on
ordinary non-tunnel `port53` is REJECTED by `IcmpAllowed`. -/
theorem m_udp_1_neg_4byte_ipv6_quote_discard_rejected (logged : Bool) :
    ¬ IcmpAllowed [port53] [host6] noTunnelPorts icmp6Quote4 (.discarded logged) := by
  rintro (hsq | hnosent | hnoact)
  · revert hsq; unfold sourceQuench IcmpError.isV4 icmp6Quote4; decide
  · exact hnosent port53 (by simp) m_udp_1_pos_4byte_ipv6_quote_passed_up.2.2.2.1
  · exact hnoact m_udp_1_pos_4byte_ipv6_quote_passed_up.2.2.2.2

/-- Negative witness 2 (m-UDP-1): passing up an 8-octet ICMPv6 quote with an
explicit zero Checksum (`0x0000`) on ordinary non-tunnel `port53` is STILL
REJECTED by `IcmpAllowed` (RFC 6936 section 4, item 10). -/
theorem m_udp_1_neg_8byte_zero_checksum_passup_rejected :
    ¬ IcmpAllowed [port53] [host6] noTunnelPorts icmp6Quote8Zero
        (.passedUp port53 icmp6Quote8Zero) := by
  rintro ⟨-, -, -, -, hact⟩
  unfold IcmpActOk at hact
  have horig : icmp6Quote8Zero.original = some (IpAddrs.v6 host6.octets peer6.octets rfl rfl) := rfl
  have hports : icmp6Quote8Zero.ports = some (53, 4000) := rfl
  rw [horig, hports] at hact
  obtain ⟨-, -, -, -, -, htun⟩ := hact rfl (by decide) rfl
  rcases htun with h | h <;> cases h

/-- Positive witness 2 (m-UDP-1): discarding the 8-octet zero-checksum ICMPv6
quote on ordinary non-tunnel `port53` IS allowed by `IcmpAllowed`. -/
theorem m_udp_1_pos_8byte_zero_checksum_discarded :
    IcmpAllowed [port53] [host6] noTunnelPorts icmp6Quote8Zero (.discarded false) := by
  have horig : icmp6Quote8Zero.original = some (IpAddrs.v6 host6.octets peer6.octets rfl rfl) := rfl
  have hports : icmp6Quote8Zero.ports = some (53, 4000) := rfl
  refine Or.inr (Or.inr fun hact => m_udp_1_neg_8byte_zero_checksum_passup_rejected ?_)
  refine ⟨rfl, rfl, by simp, ?_, hact⟩
  exact ⟨rfl, 53, 4000, IpAddrs.v6 host6.octets peer6.octets rfl rfl,
    hports, rfl, horig, by simp [IpAddrs.src], Or.inl rfl, trivial⟩

end Udp.Host.AuditClaude
