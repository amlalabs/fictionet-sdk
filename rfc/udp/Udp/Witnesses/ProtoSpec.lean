import Udp.Witnesses.Fixtures
import WirePrelude

section

namespace Udp
example : computedChecksum exAddrs (layout exDatagram 0) = 0x4A37 := by decide +kernel

example : Encodes { addrs := exAddrs, checksumOff := false }
    exDatagram (layout exDatagram 0x4A37) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, 0x4A37, rfl, Or.inl (by decide +kernel)⟩

/-- The receiver accepts the example datagram with its data, and the
same octets with one data octet changed are a checksum mismatch. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0x4A37)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs true exDst)) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inl ⟨by decide +kernel, by decide +kernel, rfl⟩, rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

example : Receive (exRecvCtx false)
    (layout { exDatagram with data := [97, 98, 100] } 0x4A37) (.reject .checksumMismatch false false) :=
  rejectWithoutLogs
    ⟨⟨1234, 53, 11, 0x4A37⟩, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- Over IPv4 with the default setting, the same datagram sent without a
checksum is accepted, unchecked, and discarding it for its missing
checksum is not allowed; with `refuseNoChecksum` set it may be. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs false exDst)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl, rfl⟩

example : ¬ Receive (exRecvCtx false)
    (layout exDatagram 0) (.reject .noChecksumRefused false false) := by
  rintro ⟨⟨_, _, _, _, h⟩, _⟩
  exact Bool.false_ne_true h

example : Receive (exRecvCtx true)
    (layout exDatagram 0) (.reject .noChecksumRefused false false) :=
  rejectWithoutLogs ⟨⟨1234, 53, 11, 0⟩, by decide, rfl, Or.inl rfl, rfl⟩

/-- A zero Source Port is delivered as no reply port, never as port 0. -/
example : Receive (exRecvCtx false)
    (layout { exDatagram with srcPort := 0 } 0)
    (.accept (Delivered.mk none 53 [97, 98, 99] exAddrs false exDst)) :=
  ⟨⟨0, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, by decide, rfl, by decide, rfl, rfl, rfl⟩

example : ¬ Receive (exRecvCtx false)
    (layout { exDatagram with srcPort := 0 } 0)
    (.accept (Delivered.mk (some 0) 53 [97, 98, 99] exAddrs false exDst)) := by
  rintro ⟨h, hp, _, _, _, hs, _⟩
  have e : parseHeader (layout { exDatagram with srcPort := 0 } 0) = some ⟨0, 53, 11, 0⟩ := by
    decide
  rw [e] at hp
  cases hp
  simp [replyPort] at hs

/-- Octets after Length are ignored: the example datagram followed by
two extra octets is accepted with the same data, and no rejection
reason applies to it. -/
example : Receive (exRecvCtx false)
    (layout exDatagram 0x4A37 ++ [1, 2])
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs true exDst)) :=
  ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inl ⟨by decide +kernel, by decide +kernel, rfl⟩, rfl, rfl, by decide +kernel, rfl, rfl, rfl⟩

example (e : RecvError) : ¬ RejectAllowed (exRecvCtx false) (layout exDatagram 0x4A37 ++ [1, 2]) e := by
  have hp : parseHeader (layout exDatagram 0x4A37 ++ [1, 2]) = some ⟨1234, 53, 11, 0x4A37⟩ := by
    decide
  cases e
  · simp [RejectAllowed, hp]
  · simp [RejectAllowed, hp, headerLen]
  · simp [RejectAllowed, hp]; decide
  · rintro ⟨h, hh, _, _, hm⟩
    rw [hp] at hh; cases hh; exact hm (by decide +kernel)
  · rintro ⟨_, _, _, h6⟩; exact h6 (Or.inl rfl)
  · rintro ⟨_, _, _, _, hv⟩; exact hv (Or.inl rfl)
  · rintro ⟨_, _, _, _, hr⟩; cases hr
  · intro h; cases h

/-- With the default IPv6 port configuration a zero checksum is never
accepted or sent, whatever the ordinary checksum option says
(RFC 8200 8.1; RFC 6936 section 4, items 2 and 5). -/
example (d : Delivered) (refuse : Bool) :
    ¬ Receive ({ addrs := exAddrs6ProtoSpecEx, sourceInvalid := false, refuseNoChecksum := refuse }) (layout exDatagram 0) (.accept d) := by
  rintro ⟨h, hp, _, _, (⟨hz, _⟩ | ⟨_, h6, _⟩), _⟩
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp; exact hz rfl
  · rcases h6 with h6 | ht
    · cases h6
    · exact Bool.false_ne_true ht

/-! ## Boundary examples from the RFC rules -/

/-- An actual zero result is transmitted as all ones, and that received
field verifies (RFC 768, Fields; RFC 8200 8.1). -/
example : computedChecksum exAddrs
    (layout { exDatagram with data := [14, 156] } 0) = 0 := by decide +kernel

example : ChecksumMatches (exRecvCtx false)
    (layout { exDatagram with data := [14, 156] } 65535)
    ⟨1234, 53, 10, 65535⟩ := by decide +kernel

/-- A two-address route with nonzero Segments Left uses its last address, not
its first hop or the IPv6 header destination (RFC 8200 4.4, 8.1); with
Segments Left zero, the IPv6 header destination is already final. -/
example : routingAddrs exAddrs6ProtoSpecEx
    [⟨List.replicate 15 0 ++ [3], rfl⟩, ⟨List.replicate 15 0 ++ [4], rfl⟩] =
    .v6 (List.replicate 15 0 ++ [1]) (List.replicate 15 0 ++ [4]) rfl rfl := rfl

example : routingAddrs exAddrs6ProtoSpecEx
    [⟨List.replicate 15 0 ++ [3], rfl⟩, ⟨List.replicate 15 0 ++ [4], rfl⟩] 0 =
    exAddrs6ProtoSpecEx := rfl

/-- An enabled IPv6 port accepts zero checksums from addresses its tunnel
application finds valid, irrespective of the IPv4 refusal option (RFC 6936
section 4, items 5 through 8; RFC 8085 3.4.1). -/
example (mode : TunnelMode) (valid : mode.addressesValid exAddrs6ProtoSpecEx = true) :
    Receive (exTunnelCtx mode) (layout exDatagram 0)
      (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs6ProtoSpecEx false exAddrs6ProtoSpecEx.dst)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inr rfl, Or.inr valid, rfl, rfl⟩,
    rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- The same datagram from or to an address the tunnel application's check
refuses is discarded and never accepted (RFC 8085 3.4.1: "MUST discard any
packet for which this check fails"). -/
example (mode : TunnelMode) (invalid : mode.addressesValid exAddrs6ProtoSpecEx = false) :
    Receive (exTunnelCtx mode) (layout exDatagram 0)
      (.reject .zeroChecksumAddresses false false) := by
  apply rejectWithoutLogs
  refine ⟨⟨1234, 53, 11, 0⟩, by decide, rfl, Or.inr rfl, ?_⟩
  rintro (h | h)
  · cases h
  · exact Bool.false_ne_true (invalid ▸ h)

example (mode : TunnelMode) (invalid : mode.addressesValid exAddrs6ProtoSpecEx = false) (d : Delivered) :
    ¬ Receive (exTunnelCtx mode) (layout exDatagram 0) (.accept d) := by
  rintro ⟨h, hp, _, _, (⟨hz, _⟩ | ⟨_, _, hv, _⟩), _⟩
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp; exact hz rfl
  · have e : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [e] at hp; cases hp
    rcases hv with h6 | hv
    · cases h6
    · exact Bool.false_ne_true (invalid ▸ hv)

/-- An adjacent, unconfigured port still rejects zero checksums
(RFC 8200 8.1; RFC 6936 section 4, item 6). -/
example (mode : TunnelMode) : Receive (exTunnelCtx mode)
    (layout { exDatagram with dstPort := 54 } 0) (.reject .zeroChecksumIPv6 false false) := by
  apply rejectWithoutLogs
  refine ⟨⟨1234, 54, 11, 0⟩, by decide, rfl, ?_⟩
  rintro (h | h)
  · cases h
  · exact Bool.false_ne_true h

/-- Tunnel mode never bypasses verification of a nonzero checksum
(RFC 6936 section 4, item 7). -/
example (mode : TunnelMode) : Receive (exTunnelCtx mode)
    (layout exDatagram 1) (.reject .checksumMismatch false false) :=
  rejectWithoutLogs ⟨⟨1234, 53, 11, 1⟩, by decide, ⟨by decide, by decide⟩, by decide,
    by unfold ChecksumMatches exTunnelCtx; dsimp; decide +kernel⟩

example (mode : TunnelMode) : Receive (exTunnelCtx mode)
    (layout exDatagram (transmittedChecksum (computedChecksum exAddrs6ProtoSpecEx (layout exDatagram 0))))
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exAddrs6ProtoSpecEx true exAddrs6ProtoSpecEx.dst)) :=
  ⟨⟨1234, 53, 11, transmittedChecksum (computedChecksum exAddrs6ProtoSpecEx (layout exDatagram 0))⟩,
    by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, rfl,
    Or.inl ⟨by decide +kernel, by unfold ChecksumMatches exTunnelCtx; dsimp; decide +kernel, rfl⟩,
    rfl, rfl, by decide, rfl, rfl, rfl⟩

/-- A sending tunnel port permits omission toward a port the receiving
endpoint has enabled for the same tunnel protocol, but a per-datagram request
always prevents it (RFC 6936 section 4, items 3 and 4; section 5, item 1). -/
example (mode : TunnelMode) : MayOmitChecksum
    { addrs := exAddrs6ProtoSpecEx, tunnelPorts := exSingleTunnel mode 1234,
      receiverTunnelPorts := exSingleTunnel mode 53 } 1234 53 :=
  ⟨rfl, Or.inr ⟨rfl, mode, mode, Or.inl rfl, rfl, rfl⟩⟩

/-- Enabled at the sending endpoint only, the flow keeps its checksums
(RFC 6936 section 5, item 1: "at the sending and receiving endpoints"). -/
example (mode : TunnelMode) : ¬ MayOmitChecksum
    { addrs := exAddrs6ProtoSpecEx, tunnelPorts := exSingleTunnel mode 1234 } 1234 53 := by
  rintro ⟨_, (⟨h, _⟩ | ⟨_, _, _, _, h, _⟩)⟩
  · cases h
  · cases h

/-- Enabled for different tunnel protocols at sender and receiver, the flow
keeps its checksums (RFC 6936 section 5, item 1). -/
example (m1 m2 : TunnelMode) (hne : m1.assessment.protocol ≠ m2.assessment.protocol) :
    ¬ MayOmitChecksum
      { addrs := exAddrs6ProtoSpecEx, tunnelPorts := exSingleTunnel m1 1234,
        receiverTunnelPorts := exSingleTunnel m2 53 } 1234 53 := by
  rintro ⟨_, (⟨h, _⟩ | ⟨_, ms, mr, (hs | hs), hr, hp⟩)⟩
  · cases h
  · simp [exSingleTunnel, exEnable, TunnelPorts.modeAt] at hs hr
    subst hs; subst hr; exact hne hp
  · simp [exSingleTunnel, exEnable, TunnelPorts.modeAt] at hs

example (ctx : SendCtx) (port peer : Nat) (h : ctx.requireChecksum = true) :
    ¬ MayOmitChecksum ctx port peer := by
  rintro ⟨hfalse, _⟩
  rw [h] at hfalse
  cases hfalse

/-- No tunnel configuration covers every usable nonzero 16-bit port (RFC 6936
section 3.5; "only for a specific port or port range", RFC 6936 section 5,
item 1; RFC 8085 5.1: "A UDP receiver SHOULD NOT bind to port zero."). -/
example (ports : TunnelPorts) : ∃ port, 1 ≤ port ∧ port < 65536 ∧ ¬ TunnelEnabled ports port := by
  obtain ⟨port, hge, hlt, hnone⟩ := ports.notGlobal
  exact ⟨port, hge, hlt, fun h => by rw [TunnelEnabled, TunnelPorts.modeAt, hnone] at h; cases h⟩

/-- RFC 8085 5.1: the worked datagram has a source port, so its encoding is
the recommended one; the same datagram from port zero is an encoding RFC 768
allows and RFC 8085 recommends against. -/
example : EncodesRecommended { addrs := exAddrs } exDatagram (layout exDatagram 0x4A37) :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, 0x4A37, rfl,
    Or.inl (by decide +kernel)⟩, by decide⟩

example (out : Bytes) :
    ¬ EncodesRecommended { addrs := exAddrs } { exDatagram with srcPort := 0 } out :=
  fun h => h.2 rfl

/-- An enabled tunnel port cannot log a checksum-zero error, whatever
other rejection reason it selects (RFC 6936 section 4, item 8). -/
example (mode : TunnelMode) (e : RecvError) (logged : Bool) :
    ¬ Receive (exTunnelCtx mode) (layout exDatagram 0) (.reject e logged true) := by
  rintro ⟨_, (h | ⟨header, hp, _, _, hn⟩)⟩
  · cases h
  · have hp' : parseHeader (layout exDatagram 0) = some ⟨1234, 53, 11, 0⟩ := by decide
    rw [hp'] at hp
    cases hp
    exact hn rfl

example : Receive exMulticastCtx (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99] exMulticastAddrs false (some exSrc))) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    Or.inl ⟨exSrc, rfl, rfl, by simp [exMulticastCtx]⟩⟩

example : ¬ SpecificDestinationValid
    { exMulticastCtx with specificDestination := some [224, 0, 0, 1] } := by
  rintro (⟨sd, hsd, _, hm⟩ | ⟨h, _⟩)
  · cases hsd
    simp [exMulticastCtx, exSrc] at hm
  · cases h

/-- A broadcast to a host whose arrival interface has no address yet has no
specific destination, and it is still acceptable (RFC 1122 3.2.1.3; RFC 2131
2). -/
example : Receive
    { addrs := .v4 exSrc [255, 255, 255, 255] rfl rfl, sourceInvalid := false,
      specificDestination := none }
    (layout exDatagram 0)
    (.accept (Delivered.mk (some 1234) 53 [97, 98, 99]
      (.v4 exSrc [255, 255, 255, 255] rfl rfl) false none)) :=
  ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
    Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl,
    Or.inr ⟨rfl, fun _ h => by cases h⟩⟩

/-! ## RFC 8200 8.1 figure, RFC 768 Length, RFC 1122 4.1.3.6 -/

/-- The IPv6 pseudo-header of the figure in RFC 8200 8.1: Source Address,
Destination Address, the 32-bit Upper-Layer Packet Length (the UDP Length,
11), three zero octets and Next Header 17. -/
example : pseudoHeader exAddrs6ProtoSpecEx 11 =
    (List.replicate 15 0 ++ [1]) ++ (List.replicate 15 0 ++ [2]) ++ [0, 0, 0, 11] ++
      [0, 0, 0, 17] := by decide

/-- The IPv4 pseudo-header of RFC 768: source, destination, zero, protocol
17, UDP Length. -/
example : pseudoHeader exAddrs 11 = exSrc ++ exDst ++ [0, 17, 0, 11] := by decide

/-- RFC 768 Fields: a Length past the octets IP delivered is rejected, and
no acceptance is allowed. -/
example : Receive (exRecvCtx false) ((layout exDatagram 0x4A37).take 10)
    (.reject .lengthExceedsPayload false false) :=
  rejectWithoutLogs ⟨⟨1234, 53, 11, 0x4A37⟩, by decide, by decide⟩

example (d : Delivered) :
    ¬ Receive (exRecvCtx false) ((layout exDatagram 0x4A37).take 10) (.accept d) := by
  rintro ⟨h, hp, hl, _⟩
  have e : parseHeader ((layout exDatagram 0x4A37).take 10) = some ⟨1234, 53, 11, 0x4A37⟩ := by
    decide
  rw [e] at hp
  cases hp
  exact absurd hl.2 (by decide)

/-- RFC 1122 4.1.3.6: the example datagram from an invalid source (as IP
classifies it) is never accepted, whatever its checksum. -/
example (d : Delivered) :
    ¬ Receive { addrs := exAddrs, sourceInvalid := true } (layout exDatagram 0x4A37) (.accept d) := by
  rintro ⟨_, _, _, hs, _⟩
  cases hs

example : Receive { addrs := exAddrs, sourceInvalid := true } (layout exDatagram 0x4A37)
    (.reject .invalidSource false false) :=
  rejectWithoutLogs rfl

set_option maxRecDepth 4096 in
/-- The worked datagram's header reads back, and a
Length of seven is refused as RFC 768 Fields requires. -/
example : decodeHeader (layout exDatagram 0x4A37) = .ok ⟨1234, 53, 11, 0x4A37⟩ := by rfl

set_option maxRecDepth 4096 in
example : decodeHeader [0x04, 0xD2, 0x00, 0x35, 0x00, 0x07, 0, 0] = .error .lengthBelowMinimum := by
  rfl

set_option maxRecDepth 4096 in
example : decodeHeader [0x04, 0xD2, 0x00, 0x35, 0x00, 0x0B, 0x4A] = .error .truncatedHeader := by
  rfl

end Udp

end
