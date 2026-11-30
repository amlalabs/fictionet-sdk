import StackBoundary
import Udp.Facts.Host
import WirePrelude

section

namespace Udp
/-! ## Worked example

An IPv4 datagram from 192.0.2.1 port 1234 to 198.51.100.2 port 53 with
the three data octets "abc". The checksum is computed by hand here,
following RFC 768 word by word:

pseudo-header words: C000 0201 C633 6402 0011 000B
header words (checksum zero): 04D2 0035 000B 0000
data words (padded): 6162 6300

Sum: C000+0201 = C201; +C633 = 18834 -> 8835; +6402 = EC37;
+0011 = EC48; +000B = EC53; +04D2 = F125; +0035 = F15A; +000B = F165;
+6162 = 152C7 -> 52C8; +6300 = B5C8. Complement: 4A37 = 18999. -/

def exSrc : Bytes := [192, 0, 2, 1]
def exDst : Bytes := [198, 51, 100, 2]
def exAddrs : IpAddrs := .v4 exSrc exDst rfl rfl
/-- The receiver's context for the example: valid source and the given
`refuseNoChecksum` setting. -/
def exRecvCtx (refuse : Bool) : RecvCtx :=
  { addrs := exAddrs, sourceInvalid := false, refuseNoChecksum := refuse }
def exDatagram : Datagram := { srcPort := 1234, dstPort := 53, data := [97, 98, 99] }

/-- One port enabled for a tunnel mode: the single-port range of RFC 6936
section 5, item 1. -/
def exEnable (mode : TunnelMode) (port : Nat) (h : port < 65535 := by decide) :
    TunnelEnable :=
  ⟨mode, port, port, Nat.le_refl _, by omega, by omega⟩

/-- A `TunnelPorts` configuration enabling a single port `port` (leaving 65535
unconfigured). -/
def exSingleTunnel (mode : TunnelMode) (port : Nat) (h : port < 65535 := by decide) :
    TunnelPorts :=
  ⟨[exEnable mode port h], ⟨65535, by decide, by decide, by
    have hf : decide ((exEnable mode port h).low ≤ 65535 ∧ 65535 ≤ (exEnable mode port h).high) =
        false := decide_eq_false (by show ¬ (port ≤ 65535 ∧ 65535 ≤ port); omega)
    simp only [List.find?, hf]⟩⟩

/-- The tunnel application contract is a fixed assumption for these
examples, not an assertion of safety for a deployed tunnel. Only local
port 53 is enabled (RFC 6936 section 4, item 6). -/
def exTunnelCtx (mode : TunnelMode) : RecvCtx :=
  { addrs := exAddrs6ProtoSpecEx, sourceInvalid := false, refuseNoChecksum := true,
    tunnelPorts := exSingleTunnel mode 53 }

/-- Multicast uses the group in the checksum, but a local interface
address for specific-destination delivery (RFC 1122 3.2.1.3, 4.1.3.5). -/
def exMulticastAddrs : IpAddrs := .v4 exSrc [224, 0, 0, 1] rfl rfl

def exMulticastCtx : RecvCtx :=
  { addrs := exMulticastAddrs, sourceInvalid := false,
    specificDestination := some exSrc, interfaceAddresses := [exSrc] }

end Udp

end

section

namespace Udp.Host
section Icmp
variable {Message : Type}
end Icmp
/-- Send facts with no host address yet, from a binding with the bootstrap
permission or without it. -/
def exFactsHostSpecEx (boot : Bool) : SendFacts where
  hostAddresses := []
  bootstrap := boot
  ownsSourcePort := true
  chosenSource := none
  mmsS := 0

def exBcast : Address := .v4 [255, 255, 255, 255] rfl

end Udp.Host

end

section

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

def host6 : Address :=
  .v6 [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] rfl

def peer6 : Address :=
  .v6 [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] rfl

def port53 : ReceivePort :=
  { address := none, port := 53, remote := none }

/-- 40-octet IPv6 header: `host6 -> peer6`, Next Header = 17 (UDP). -/
private def origHdr6 : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 17, 64] ++ host6.octets ++ peer6.octets

/-- ICMPv6 Destination Unreachable (Port Unreachable, type 1, code 4) quoting
only the first 4 UDP octets (src port 53, dst port 4000 = 0x0fa0). -/
def icmp6Quote4 : IcmpError Unit :=
  { control :=
      { ipv6 := true, source := peer6.octets, destination := host6.octets,
        hopLimit := 64, fragmentHeader := false, header := [],
        specDest := some host6.octets, bytes := [1, 4, 0, 0, 0, 0, 0, 0] },
    protocol := 17,
    originalHeader := origHdr6,
    quoted := [0, 53, 0x0f, 0xa0],
    message := () }

/-- Same ICMPv6 error quoting 8 UDP octets with an explicit zero Checksum (`0x0000`). -/
def icmp6Quote8Zero : IcmpError Unit :=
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

end Udp.Host.AuditClaude

end

section

/-!
# Round-3 RFC Audit Positive and Negative Witnesses (`rfc/udp`)

Concrete positive (valid RFC scenario accepted, proving zero deadlock /
unsatisfiability) and negative (auditor counterexample rejected, proving zero
vacuity) witnesses for the Round-3 UDP audit findings in `rfc/udp/`:
* `R3-C2`, as changed on 2026-11-26: UDP keeps no PMTU of its own. A Packet
  Too Big or Fragmentation Needed about a receive port's datagram reaches that
  port as an ICMP error, and is never discarded; a send is bounded by IP's
  MMS_S, which follows the PMTU, and `GET_MAXSIZES` gives IP's answer (RFC
  1122 3.3.3, 4.1.3.3, 4.1.4; RFC 1191 6.2; RFC 8201 5.2).
* `R3-C3`: per-datagram `SendRequest.requireChecksum` override on IPv6
  zero-checksum tunnels (RFC 6936 section 4, item 4).
* `R3-M2`: `SendFits` IPv4 32-bit option padding (RFC 791 3.1) and IPv6
  Routing header overhead (RFC 8200 4; RFC 8085 3.2).
* `R3-M3`: `NotSingleHost` forbidding ICMP errors to IPv4 `{0, <Host-number>}`
  (`0.x.y.z`, RFC 1122 3.2.1.3 (b), 3.2.2).
* `R3-m1`: `QueryAllowed` giving IP's `GET_MAXSIZES` answer.
* `R3-m2`: `ReceivePort.Overlaps` treating cross-family dual-stack sockets as
  disjoint.

(`R3-C1`, `R3-C4`, `R3-M1`, and `R3-m3` host-level `Facts.Coherent` / `RunStep`
witnesses live in `RfcFormUdpAuditR3Witnesses.lean` in `core/verification/rfc-form/`.)
-/

namespace Udp.Host.AuditR3

open Udp Udp.Host

/-! ## R3-C2: a decreased PMTU reaches the sender; sends and sizes follow IP -/

/-- IP's answers after it lowered the PMTU to 198.51.100.2 to 576 octets:
MMS_S = 576 - 20 = 556 (RFC 1122 3.4; RFC 1191 6.1). -/
private def ip556 : HostView :=
  { addresses := [exHost],
    services := { getSrcAddr := fun _ _ => some exHost, getMaxSizes := fun _ _ _ => (576, 556) } }

private def facts556 : SendFacts :=
  { hostAddresses := [exHost], ownsSourcePort := true, chosenSource := some exHost,
    mmsS := 556, localFragmentation := false }

private def req548 : SendRequest :=
  { srcPort := 1234, source := some exHost, destination := exPeer, dstPort := 53,
    data := List.replicate 548 0, dontFragment := true }

private def req1400 : SendRequest :=
  { srcPort := 1234, source := some exHost, destination := exPeer, dstPort := 53,
    data := List.replicate 1400 0, dontFragment := true }

/-- The receive port that sent 192.0.2.1:1234 -> 198.51.100.2:53. -/
private def port1234 : ReceivePort := { address := none, port := 1234, remote := none }

/-- The 20-octet IPv4 header of the datagram it sent: 192.0.2.1 ->
198.51.100.2, protocol 17. -/
private def origHdr4 : Bytes :=
  [0x45, 0, 5, 0x94, 0, 0, 0x40, 0, 64, 17, 0, 0] ++ exHost.octets ++ exPeer.octets

/-- ICMPv4 Destination Unreachable, code 4, "fragmentation needed and DF set",
Next-Hop MTU 576 (RFC 792; RFC 1191 4), from a router, quoting that header
and the first 8 octets of the datagram (ports 1234 -> 53, checksum 0x1234). -/
private def fragNeeded : IcmpError Unit :=
  { control :=
      { ipv6 := false, source := [203, 0, 113, 1], destination := exHost.octets,
        hopLimit := 64, fragmentHeader := false, header := [],
        specDest := some exHost.octets, bytes := [3, 4, 0, 0, 0, 0, 2, 64] },
    protocol := 17,
    originalHeader := origHdr4,
    quoted := [4, 210, 0, 53, 5, 0x80, 0x12, 0x34],
    message := () }

theorem fragNeeded_sent : port1234.Sent [exHost] fragNeeded :=
  ⟨rfl, 1234, 53, .v4 exHost.octets exPeer.octets rfl rfl, rfl, rfl, rfl, by simp [IpAddrs.src],
    Or.inl rfl, trivial⟩

theorem fragNeeded_act : IcmpActOk [port1234] [exHost] noTunnelPorts fragNeeded := by
  unfold IcmpActOk
  have horig : fragNeeded.original = some (.v4 exHost.octets exPeer.octets rfl rfl) := rfl
  have hports : fragNeeded.ports = some (1234, 53) := rfl
  rw [horig, hports]
  intro h6
  exact absurd h6 (by decide)

/-- R3-C2 (Positive): a Fragmentation Needed about a datagram port 1234 sent
goes up to port 1234, whole. -/
theorem r3_c2_pos_too_big_passed_up :
    PathTooBig fragNeeded ∧
    Step (Message := Unit) { ports := [port1234] } (.icmp [exHost] noTunnelPorts fragNeeded)
      (.icmp (.passedUp port1234 fragNeeded)) { ports := [port1234] } := by
  have hptb : PathTooBig fragNeeded := by unfold PathTooBig; decide
  exact ⟨hptb, (too_big_reaches_sender [port1234] [exHost] noTunnelPorts fragNeeded hptb port1234
    (by simp) fragNeeded_sent fragNeeded_act).1, rfl⟩

/-- R3-C2 (Negative): UDP may not drop that Fragmentation Needed: a host that
does not pass it up to port 1234 is rejected. -/
theorem r3_c2_neg_too_big_not_passed_up_rejected :
    (∀ logged st', ¬ Step (Message := Unit) { ports := [port1234] }
      (.icmp [exHost] noTunnelPorts fragNeeded) (.icmp (.discarded logged)) st') ∧
    (∀ p e' st', (p, e') ≠ (port1234, fragNeeded) → ¬ Step (Message := Unit)
      { ports := [port1234] } (.icmp [exHost] noTunnelPorts fragNeeded) (.icmp (.passedUp p e')) st') := by
  refine ⟨fun logged st' hs => ?_, fun p e' st' hne hs => ?_⟩
  · exact (too_big_reaches_sender [port1234] [exHost] noTunnelPorts fragNeeded
      (by unfold PathTooBig; decide) port1234 (by simp) fragNeeded_sent fragNeeded_act).2 logged hs.1
  · obtain ⟨⟨he, -, hp, -⟩, -⟩ := hs
    simp only [List.mem_singleton] at hp
    exact hne (by rw [hp, he])

/-- R3-C2 (Positive): with IP's MMS_S at 556 after the decrease, a 548-octet
payload (556 octets with the header) fits. -/
theorem r3_c2_pos_send_fits_ip_mmsS : SendFits facts556 req548 := by
  simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
    routingHeaderLen, req548, facts556, exPeer, Address.isV4, headerLen, maxLength,
    List.length_replicate, List.length_nil, List.isEmpty_nil, ↓reduceIte, Bool.true_or]
  omega

/-- R3-C2 (Negative): a 1400-octet datagram over IP's MMS_S of 556, without
local fragmentation, does not fit, so it is not sent (RFC 1122 3.3.3). -/
theorem r3_c2_neg_send_over_ip_mmsS :
    ¬ SendFits facts556 req1400 ∧
    ∀ o rep, ¬ SendAllowed facts556 req1400 (.sent o rep) := by
  have hnf : ¬ SendFits facts556 req1400 := by
    rintro ⟨-, -, -, h⟩
    have hle := h (Or.inl rfl)
    simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, req1400, facts556, exPeer,
      Address.isV4, headerLen, List.length_replicate, List.length_nil, List.isEmpty_nil,
      ↓reduceIte, Bool.true_or] at hle
    omega
  refine ⟨hnf, fun o rep hallow => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfits, _⟩ := hallow
  exact hnf hfits

/-! ## R3-C3: RFC 6936 section 4, item 4 per-datagram `requireChecksum` -/

private def vxlanTunnels (mode : TunnelMode) : TunnelPorts :=
  ⟨[⟨mode, 4789, 4789, by decide, by decide, by decide⟩],
    ⟨65535, by decide, by decide, by simp [List.find?]⟩⟩

private def tunnelFacts6 (mode : TunnelMode) : SendFacts :=
  { hostAddresses := [exHost6], ownsSourcePort := true, chosenSource := some exHost6,
    tunnelPorts := vxlanTunnels mode, receiverTunnelPorts := vxlanTunnels mode, mmsS := 1240 }

private def exAddrs6CoreEx : IpAddrs :=
  .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [2]) rfl rfl

private def reqZeroTunnel : SendRequest :=
  { srcPort := 50000, source := some exHost6, destination := exPeer6, dstPort := 4789,
    data := [1, 2, 3], requireChecksum := false }

private def reqKeepalive : SendRequest :=
  { reqZeroTunnel with requireChecksum := true }

/-- R3-C3 (Positive): Over an IPv6 zero-checksum tunnel (port 4789), a normal
datagram (`requireChecksum := false`) may omit the checksum, and a keepalive
datagram (`requireChecksum := true`) is validly sent with a computed checksum. -/
theorem r3_c3_pos_keepalive_computed_checksum (mode : TunnelMode) :
    MayOmitChecksum (sendCtx (tunnelFacts6 mode) reqZeroTunnel exAddrs6CoreEx) 50000 4789 ∧
    ∃ o rep, SendAllowed (tunnelFacts6 mode) reqKeepalive (.sent o rep) := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, Or.inr ⟨rfl, mode, mode, Or.inr ?_, ?_, rfl⟩⟩
    · simp [sendCtx, tunnelFacts6, TunnelPorts.modeAt, vxlanTunnels]
    · simp [sendCtx, tunnelFacts6, TunnelPorts.modeAt, vxlanTunnels]
  · have hfit : SendFits (tunnelFacts6 mode) reqKeepalive := by
      simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
        routingHeaderLen, tunnelFacts6, reqKeepalive, reqZeroTunnel, exPeer6, Address.isV4,
        headerLen, maxLength, List.length_cons, List.length_nil, List.isEmpty_nil,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
      omega
    have hok : SourceOk (tunnelFacts6 mode) exHost6 reqKeepalive.destination :=
      Or.inl ⟨List.mem_cons_self, by decide, by decide⟩
    have hsent := sendVia_allowed (tunnelFacts6 mode) reqKeepalive exHost6 hfit rfl hok rfl
    simp only [sendVia, ipAddrs, reqKeepalive, reqZeroTunnel, exHost6, exPeer6] at hsent
    exact ⟨_, some exHost6, hsent⟩

/-- R3-C3 (Negative — Auditor Counterexample): Over an IPv6 zero-checksum
tunnel (port 4789), when the application sets `req.requireChecksum := true`,
`MayOmitChecksum` is `False` and `SendAllowed` rejects transmitting a zero
UDP checksum. -/
theorem r3_c3_neg_keepalive_zero_checksum_rejected (mode : TunnelMode) :
    ¬ MayOmitChecksum (sendCtx (tunnelFacts6 mode) reqKeepalive exAddrs6CoreEx) 50000 4789 ∧
    ∀ o rep, o.payload = layout ⟨50000, 4789, [1, 2, 3]⟩ noChecksum →
      ¬ SendAllowed (tunnelFacts6 mode) reqKeepalive (.sent o rep) := by
  refine ⟨(fun h => by cases h.1), ?_⟩
  intro o rep hpay hallow
  obtain ⟨src, _, _, _, _, _, _, _, _, hss, _, _, _, _, addrs, hia, henc⟩ := hallow
  simp only [sendSource, reqKeepalive, reqZeroTunnel] at hss
  cases hss
  simp only [ipAddrs, reqKeepalive, reqZeroTunnel, exHost6, exPeer6] at hia
  cases hia
  obtain ⟨_, _, _, x, hx, hchk⟩ := henc
  rw [hpay] at hx
  rcases hchk with rfl | ⟨_, hmay⟩
  · have hdiff : layout ⟨50000, 4789, [1, 2, 3]⟩ noChecksum ≠
        layout ⟨50000, 4789, [1, 2, 3]⟩
          (transmittedChecksum (computedChecksum exAddrs6CoreEx (layout ⟨50000, 4789, [1, 2, 3]⟩ 0))) := by
      decide +kernel
    exact hdiff hx
  · cases hmay.1

/-! ## R3-M2: `SendFits` IPv4 32-bit option padding and IPv6 Routing header overhead -/

private def hop1 : Ipv6Address := ⟨List.replicate 15 0 ++ [3], rfl⟩
private def hop2 : Ipv6Address := ⟨List.replicate 15 0 ++ [4], rfl⟩

/-- R3-M2 (Positive): IPv4 sends that fit after 32-bit option padding and IPv6
sends that fit after subtracting the 40-byte Routing header satisfy `SendFits`. -/
theorem r3_m2_pos_padded_v4_and_routed_v6_fit :
    SendFits { exFacts with localFragmentation := true }
      { exSend with options := List.replicate 37 0, data := List.replicate 65467 0 } ∧
    SendFits facts556
      { exSend with options := List.replicate 5 0, data := List.replicate 540 0 } ∧
    SendFits { exFacts6 with route := [hop1, hop2], mmsS := 1240 }
      { exSend6 with options := [], data := List.replicate 1192 0 } := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, exSend, exPeer, exFacts, Address.isV4, headerLen, maxLength,
      List.length_replicate, List.isEmpty_nil, ↓reduceIte, Bool.true_or,
      Bool.true_eq_false, Bool.false_eq_true, or_self, false_implies, and_true]
    omega
  · simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, exSend, exPeer, facts556, Address.isV4, headerLen, maxLength,
      List.length_replicate, List.isEmpty_nil, ↓reduceIte, Bool.true_or]
    omega
  · simp only [SendFits, Datagram.Fits, lengthLimit, effectiveOptionLen, paddedOptionLen,
      routingHeaderLen, exSend6, exPeer6, exFacts6, Address.isV4, headerLen, maxLength,
      List.length_replicate, List.length_nil, List.isEmpty_cons, List.length_cons,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    omega

/-- R3-M2 (Negative — Auditor Counterexamples 1, 2, 3):
1. IPv4 `options.length = 37` (padded to 40) with `data.length = 65470`
   exceeds 16-bit IPv4 Total Length (`60 + 65478 = 65538 > 65535`).
2. IPv4 `localFragmentation = false`, `mmsS = 556`, `options.length = 5`
   (padded to 8), `data.length = 543` exceeds `mmsS` (`8 + 543 + 8 = 559 > 556`).
3. IPv6 `options = []`, 2-address Routing header (40 octets), `data.length = 65527`
   exceeds IPv6 Payload Length (`65535 + 40 = 65575 > 65535`), and
   `data.length = 1232` exceeds `mmsS = 1240` (`8 + 1232 + 40 = 1280 > 1240`). -/
theorem r3_m2_neg_padding_and_routing_header_overflows :
    ¬ SendFits { exFacts with localFragmentation := true }
        { exSend with options := List.replicate 37 0, data := List.replicate 65470 0 } ∧
    ¬ SendFits facts556
        { exSend with options := List.replicate 5 0, data := List.replicate 543 0 } ∧
    ¬ SendFits { exFacts6 with route := [hop1, hop2], localFragmentation := true }
        { exSend6 with options := [], data := List.replicate 65527 0 } ∧
    ¬ SendFits { exFacts6 with route := [hop1, hop2], mmsS := 1240 }
        { exSend6 with options := [], data := List.replicate 1232 0 } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨-, -, hlen, -⟩
    simp only [lengthLimit, effectiveOptionLen, paddedOptionLen, routingHeaderLen,
      exSend, exPeer, exFacts, Address.isV4, headerLen, List.length_replicate,
      List.isEmpty_nil, ↓reduceIte, Bool.true_or] at hlen
    omega
  · rintro ⟨-, -, -, hmms⟩
    have hle := hmms (Or.inl rfl)
    simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, exSend, exPeer,
      facts556, Address.isV4, headerLen, List.length_replicate, List.isEmpty_nil,
      ↓reduceIte, Bool.true_or] at hle
    omega
  · rintro ⟨-, -, hlen, -⟩
    simp only [lengthLimit, effectiveOptionLen, paddedOptionLen, routingHeaderLen,
      exSend6, exPeer6, Address.isV4, headerLen, List.length_replicate,
      List.length_nil, List.isEmpty_cons, List.length_cons, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte] at hlen
    omega
  · rintro ⟨-, -, -, hmms⟩
    have hle := hmms (Or.inl rfl)
    simp only [effectiveOptionLen, paddedOptionLen, routingHeaderLen, exSend6, exPeer6,
      Address.isV4, headerLen, List.length_replicate, List.length_nil,
      List.isEmpty_cons, List.length_cons, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte] at hle
    omega

/-! ## R3-M3: `NotSingleHost` forbids ICMP errors to IPv4 `{0, <Host-number>}` -/

private def net0Addr : Address := .v4 [0, 0, 0, 5] rfl

private def net0Arrival : Arrival :=
  let dg : Datagram := ⟨1234, 53, [97, 98, 99]⟩
  let addrs : IpAddrs := .v4 [0, 0, 0, 5] [192, 0, 2, 1] rfl rfl
  let ck := transmittedChecksum (computedChecksum addrs (layout dg 0))
  { source := [0, 0, 0, 5], destination := [192, 0, 2, 1],
    specificDestination := some [192, 0, 2, 1], bytes := layout dg ck, options := [],
    tos := 0, replyAllowed := true, directedBroadcast := false, interfaceAddresses := [],
    link := .unicast, sourceDirectedBroadcast := false, fromOutside := true,
    sourceAnycast := false }

/-- R3-M3 (Positive): A datagram from unicast `198.51.100.2` to an unbound
port is allowed (and recommended) to elicit ICMP Port Unreachable. -/
theorem r3_m3_pos_unicast_icmp_allowed :
    ArrivalAllowed { ports := [] } {} exArrival (.unclaimed true) := by
  refine ⟨exCtx, exArrival_ctx, ⟨exDelivered, exArrival_accept, fun _ hp => by cases hp⟩, ?_⟩
  intro _
  decide

/-- R3-M3 (Negative — Auditor Counterexample): A datagram from `0.0.0.5`
(`{0, <Host-number>}`) satisfies `NotSingleHost`, and `ArrivalAllowed` rejects
sending ICMP Port Unreachable (`unclaimed true`) to it. -/
theorem r3_m3_neg_net0_icmp_forbidden :
    NotSingleHost {} net0Addr ∧
    ¬ ArrivalAllowed { ports := [] } {} net0Arrival (.unclaimed true) := by
  refine ⟨Or.inr (Or.inl rfl), ?_⟩
  rintro ⟨ctx, hctx, -, hpu⟩
  have hctx' : ctx = net0Arrival.ctxAt {} (.v4 [0, 0, 0, 5] [192, 0, 2, 1] rfl rfl) := by
    simp only [Arrival.ctx, Arrival.addrs, ipAddrsOf, net0Arrival] at hctx
    exact (Option.some.inj hctx).symm
  subst hctx'
  exact hpu rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

/-! ## R3-m1 & R3-m2: `QueryAllowed` PMTU consistency and cross-family `Overlaps` -/

/-- R3-m1 (Positive + Negative): `GET_MAXSIZES` gives IP's answer, which
follows the decreased PMTU: 556, never the link's 1480. -/
theorem r3_m1_query_follows_ip :
    QueryAllowed ip556 (.maxSizes exHost exPeer 0) (.maxSizes 576 556) ∧
    ¬ QueryAllowed ip556 (.maxSizes exHost exPeer 0) (.maxSizes 576 1480) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨-, h⟩
  simp at h

/-- R3-m2 (Positive + Negative): Same-family overlapping sockets overlap,
while cross-family dual-stack sockets `(some v4, 5000, none)` and
`(none, 5000, some (v6, 53))` do not overlap. -/
theorem r3_m2_overlaps_family :
    (⟨some exHost, 5000, none⟩ : ReceivePort).Overlaps ⟨none, 5000, some (exPeer, 53)⟩ ∧
    ¬ (⟨some exHost, 5000, none⟩ : ReceivePort).Overlaps ⟨none, 5000, some (exPeer6, 53)⟩ := by
  refine ⟨by decide, by decide⟩

end Udp.Host.AuditR3

end
