import UdpTrace.Decide

/-!
# What a captured UDP datagram must satisfy

A packet capture gives, for each UDP datagram, the octets of the IP payload
(exactly as the IP Total Length delimits them) and the IP header's source
and destination addresses. These relations say, with the spec's own
definitions, when those octets conform:

* `SentConforms`: the sender wrote an allowed encoding (`Encodes`) of the
  datagram the octets carry, read with the spec's parser (`parseHeader`,
  `datagramData`), for the addresses in the IP header. The sending
  application may have turned checksums off (RFC 1122 4.1.3.4 "MAY"), so
  either setting is allowed; over IPv6 the setting has no effect and no
  tunnel port is enabled (RFC 8200 8.1, RFC 6936 4).
* `ReceivedConforms`: a receiver with those IP facts accepts the octets
  (`Receive` with an `.accept` outcome), with no application asking to
  discard datagrams without a checksum and no tunnel port enabled.

The capture point matters for the addresses: a capture behind a 1:1 NAT
shows the addresses and the checksum as they are on its side of the NAT,
which is the pair the checksum must agree with there.

The theorems at the end connect the relations to the spec's existential
statements in both directions.
-/

namespace UdpTrace
open Udp

/-- The IP layer's classification of an IPv4 source address as invalid for
UDP (RFC 1122 4.1.3.6, "e.g., a broadcast or multicast address"): limited
broadcast and multicast (224.0.0.0/4, RFC 1122 3.2.1.3). The spec takes the
classification as an input (`RecvCtx.sourceInvalid`). -/
def sourceInvalid : IpAddrs → Bool
  | .v4 s _ _ _ =>
    decide (s = [255, 255, 255, 255]) || decide (224 ≤ (s.headD 0).toNat ∧ (s.headD 0).toNat < 240)
  | .v6 s _ _ _ => decide (s.headD 0 = 0xff)

/-- The sender's context: the IP header's addresses, the application's
checksum setting `off`, no Routing header and no tunnel port. -/
def sendCtx (addrs : IpAddrs) (off : Bool) : SendCtx := { addrs := addrs, checksumOff := off }

/-- The receiver's context: the IP header's addresses, the IP layer's
source classification, default application settings. -/
def recvCtx (addrs : IpAddrs) : RecvCtx := { addrs := addrs, sourceInvalid := sourceInvalid addrs }

/-- The datagram the octets carry, as the spec reads it. -/
def datagramOf (b : Bytes) (h : Header) : Datagram := ⟨h.srcPort, h.dstPort, datagramData b h⟩

/-- The sender's octets `b`: they carry a header, and `b` is an encoding of
the datagram they carry under some application checksum setting. -/
def SentConforms (addrs : IpAddrs) (b : Bytes) : Prop :=
  ∃ h, parseHeader b = some h ∧ ∃ off, Encodes (sendCtx addrs off) (datagramOf b h) b

instance (addrs : IpAddrs) (b : Bytes) : Decidable (SentConforms addrs b) :=
  inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧
    ∃ off, Encodes (sendCtx addrs off) (datagramOf b h) b))

/-- What a receiver delivers for the header `h` of `b`: the only delivery
`AcceptAllowed` can allow for it. -/
def deliveredOf (ctx : RecvCtx) (b : Bytes) (h : Header) : Delivered :=
  { srcPort := replyPort h.srcPort, dstPort := h.dstPort, data := datagramData b h,
    addrs := ctx.addrs, checksummed := decide (h.checksum ≠ noChecksum),
    specificDestination := ctx.specificDestination }

/-- The receiver accepts `b`, delivering what the header and data say. -/
def AcceptsAsRead (ctx : RecvCtx) (b : Bytes) : Prop :=
  ∃ h, parseHeader b = some h ∧ AcceptAllowed ctx b (deliveredOf ctx b h)

instance (ctx : RecvCtx) (b : Bytes) : Decidable (AcceptsAsRead ctx b) :=
  inferInstanceAs (Decidable (∃ h, parseHeader b = some h ∧ AcceptAllowed ctx b (deliveredOf ctx b h)))

theorem accepts_iff (ctx : RecvCtx) (b : Bytes) :
    (∃ d, Receive ctx b (.accept d)) ↔ AcceptsAsRead ctx b := by
  constructor
  · rintro ⟨d, hd⟩
    have ha : AcceptAllowed ctx b d := hd
    obtain ⟨h, hp, hl, hs, hc, -, -, -, -, -, hv⟩ := ha
    refine ⟨h, hp, h, hp, hl, hs, ?_, rfl, rfl, rfl, rfl, rfl, hv⟩
    rcases hc with ⟨hz, hm, -⟩ | ⟨hz, hperm, hav, hr, -⟩
    · exact Or.inl ⟨hz, hm, by simp [deliveredOf, hz]⟩
    · exact Or.inr ⟨hz, hperm, hav, hr, by simp [deliveredOf, hz]⟩
  · rintro ⟨h, -, ha⟩
    exact ⟨deliveredOf ctx b h, ha⟩

/-- A receiver with the captured IP facts accepts the octets `b`. -/
def ReceivedConforms (addrs : IpAddrs) (b : Bytes) : Prop :=
  ∃ d, Receive (recvCtx addrs) b (.accept d)

instance (addrs : IpAddrs) (b : Bytes) : Decidable (ReceivedConforms addrs b) :=
  decidable_of_iff _ (accepts_iff (recvCtx addrs) b).symm

/-! ## Agreement with the spec's existential statements -/

/-- A conforming sent datagram is an encoding of some datagram. -/
theorem SentConforms.sound {addrs : IpAddrs} {b : Bytes} (h : SentConforms addrs b) :
    ∃ d off, Encodes (sendCtx addrs off) d b := by
  obtain ⟨_, _, off, he⟩ := h
  exact ⟨_, off, he⟩

/-- If any datagram encodes to `b`, the relation holds: it is the datagram
the octets carry. So a rejection means no datagram and no checksum setting
gives these octets. -/
theorem SentConforms.complete {addrs : IpAddrs} {b : Bytes}
    (h : ∃ d off, Encodes (sendCtx addrs off) d b) : SentConforms addrs b := by
  obtain ⟨d, off, he⟩ := h
  obtain ⟨x, -, hdec, -, hdata⟩ := encodes_decodes _ d b he
  obtain ⟨hp, -⟩ := (decodeHeader_ok _ _).mp hdec
  refine ⟨_, hp, off, ?_⟩
  unfold datagramOf
  rw [hdata]
  exact he

end UdpTrace
