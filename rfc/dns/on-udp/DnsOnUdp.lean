import DnsProtoSpec
import UdpProtoSpec
import UdpWireProofs

/-!
# DNS on UDP: what DNS takes from UDP against what UDP gives

DNS over UDP (RFC 1035 4.2.1) takes from below a message's octets with the
endpoints it came from and went to (`Endpoint`: a 4- or 16-octet address
and a nonzero port, `Endpoint.Valid`), and hands down octets for one
datagram, within `udpResponseLimit` or `UdpRequestFits`. This file proves
each against the UDP rules of `rfc/udp`, with their own definitions
(`Udp.AcceptAllowed`, `Udp.Delivered`, `Udp.Encodes`, `Udp.maxLength`).

* Up. A datagram UDP accepts for port 53, with a source port, gives DNS a
  valid query source and destination of one address family, addressed to
  port 53 (`delivered_endpoints`); the octets DNS reads are the datagram's
  data (`Udp.Delivered.data`). Two deliveries give DNS less than its
  `Endpoint` needs: a datagram with source port zero has no port to reply
  to (`zero_source_no_reply`, RFC 2181 4.2 needs that port), and a
  broadcast to a host with no address yet has no specific destination
  (`broadcast_without_destination`, RFC 2181 4.1 needs it to answer from).
* Down. Every response DNS may send over UDP, and every request, fits one
  datagram (`response_fits_udp`, `request_fits_udp`), and the receiver gets
  back exactly those octets (`response_received`).
* `udpMaxPayload` is UDP's own limit (`udpMaxPayload_eq`). Without it the
  limit was the advertised payload size alone, which goes past what UDP
  carries (`payloadSize_exceeds_udp`); this is the disagreement that the
  RFC 768 cap in `udpResponseLimit` and `UdpRequestFits` removes.
-/

namespace Dns.OnUdp

/-- DNS's UDP payload limit is UDP's Length limit less the header. -/
theorem udpMaxPayload_eq : udpMaxPayload = Udp.maxLength - Udp.headerLen := rfl

theorem udpResponseLimit_le (q : Message) : udpResponseLimit q ≤ udpMaxPayload := by
  unfold udpResponseLimit
  split
  · exact Nat.min_le_right _ _
  · decide

/-- Down: a UDP response DNS may send fits one UDP datagram between its
endpoints (RFC 768 Format). -/
theorem response_fits_udp (ctx : Udp.SendCtx) (src dst : Endpoint) (q : Message) (rb : Bytes)
    (h : UdpResponseFits q rb) :
    ∃ out, Udp.Encodes ctx ⟨src.port.val, dst.port.val, rb⟩ out := by
  rw [Udp.encodes_iff_fits]
  refine ⟨src.port.isLt, dst.port.isLt, ?_⟩
  have := Nat.le_trans h (udpResponseLimit_le q)
  simp only [udpMaxPayload, Udp.headerLen, Udp.maxLength] at *
  omega

/-- Down: a UDP request DNS may send fits one UDP datagram. -/
theorem request_fits_udp (ctx : Udp.SendCtx) (src dst : Endpoint) (known : Option Nat) (b : Bytes)
    (h : UdpRequestFits known b) :
    ∃ out, Udp.Encodes ctx ⟨src.port.val, dst.port.val, b⟩ out := by
  rw [Udp.encodes_iff_fits]
  refine ⟨src.port.isLt, dst.port.isLt, ?_⟩
  rcases h with h | ⟨n, -, h⟩
  · simp only [Udp.headerLen, Udp.maxLength]
    omega
  · have := Nat.le_trans h (Nat.min_le_right _ _)
    simp only [udpMaxPayload, Udp.headerLen, Udp.maxLength] at *
    omega

/-- What DNS hands down is what the receiving UDP reads as the datagram's
data (RFC 768). -/
theorem response_received (ctx : Udp.SendCtx) (src dst : Endpoint) (rb out : Bytes)
    (he : Udp.Encodes ctx ⟨src.port.val, dst.port.val, rb⟩ out) :
    ∃ h, Udp.decodeHeader out = .ok h ∧ Udp.datagramData out h = rb := by
  obtain ⟨_, _, hd, -, hdata⟩ := Udp.encodes_decodes ctx _ out he
  exact ⟨_, hd, hdata⟩

theorem src_length (a : Udp.IpAddrs) : a.src.length = 4 ∨ a.src.length = 16 := by
  cases a with
  | v4 s d hs hd => exact Or.inl hs
  | v6 s d hs hd => exact Or.inr hs

/-- The specific destination UDP passes up, when it gives one, has the family
of the source. -/
theorem specificDestination_length {ctx : Udp.RecvCtx} (h : Udp.SpecificDestinationValid ctx)
    {sd : Bytes} (hs : ctx.specificDestination = some sd) : sd.length = ctx.addrs.src.length := by
  unfold Udp.SpecificDestinationValid at h
  cases hc : ctx.addrs with
  | v4 s d hs4 hd =>
    simp only [hc] at h
    simp only [Udp.IpAddrs.src]
    split at h
    · rcases h with ⟨sd', hsd', hl, -⟩ | ⟨hn, -⟩
      · rw [hs] at hsd'
        cases hsd'
        rw [hl, hs4]
      · rw [hs] at hn
        cases hn
    · rw [hs] at h
      cases h
      rw [hd, hs4]
  | v6 s d hs6 hd =>
    simp only [hc] at h
    simp only [Udp.IpAddrs.src]
    rw [hs] at h
    cases h
    rw [hd, hs6]

/-- Up: a datagram UDP accepts for port 53, with a source port and a
specific destination, gives DNS a query whose source and destination are
valid endpoints of one family (RFC 791 3.1, RFC 8200 3), its destination
port 53 (RFC 1035 4.2.1, `QueryAddressing`), and its source port the one to
reply to (RFC 2181 4.2, RFC 768). -/
theorem delivered_endpoints {ctx : Udp.RecvCtx} {b : Bytes} {d : Udp.Delivered}
    (h : Udp.AcceptAllowed ctx b d) {sp : Nat} (hsp : d.srcPort = some sp)
    (hdp : d.dstPort = serverPort) {sd : Bytes} (hsd : d.specificDestination = some sd) :
    ∃ (hlt : sp < 2 ^ 16) (hdlt : d.dstPort < 2 ^ 16),
      let src : Endpoint := ⟨d.addrs.src, ⟨sp, hlt⟩⟩
      let dst : Endpoint := ⟨sd, ⟨d.dstPort, hdlt⟩⟩
      src.Valid ∧ dst.Valid ∧ Endpoint.SameFamily src dst ∧ QueryAddressing dst := by
  obtain ⟨hd, hp, -, -, -, hsrc, -, -, haddrs, hspec, hvalid⟩ := h
  have hpos : sp ≠ 0 ∧ sp = hd.srcPort := by
    unfold Udp.replyPort at hsrc
    rw [hsp] at hsrc
    split at hsrc
    · cases hsrc
    · rename_i hz
      cases hsrc
      exact ⟨hz, rfl⟩
  have hlt : sp < 2 ^ 16 := by
    obtain ⟨-, rfl⟩ := hpos
    unfold Udp.parseHeader at hp
    split at hp
    · cases hp
      exact Udp.be16_lt _ _
    · cases hp
  have hdlt : d.dstPort < 2 ^ 16 := by rw [hdp]; decide
  have hsl : sd.length = ctx.addrs.src.length :=
    specificDestination_length hvalid (by rw [← hspec, hsd])
  refine ⟨hlt, hdlt, ⟨src_length _, Nat.pos_of_ne_zero hpos.1⟩,
    ⟨?_, show 0 < d.dstPort by rw [hdp]; decide⟩, ?_, hdp⟩
  · rw [hsl]
    exact src_length _
  · show d.addrs.src.length = sd.length
    rw [hsl, haddrs]

/-- Where they disagree: UDP accepts a broadcast to port 53 at a host whose
arrival interface has no address yet and passes up no specific destination
(RFC 1122 3.2.1.3, RFC 2131 2), so DNS has no address of its own to answer
from (RFC 2181 4.1). -/
theorem broadcast_without_destination :
    ∃ (ctx : Udp.RecvCtx) (b : Bytes) (d : Udp.Delivered), Udp.AcceptAllowed ctx b d ∧
      d.srcPort = some 1234 ∧ d.dstPort = serverPort ∧ d.specificDestination = none :=
  ⟨{ addrs := .v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl, sourceInvalid := false,
      specificDestination := none },
    Udp.layout ⟨1234, 53, [97, 98, 99]⟩ 0,
    ⟨some 1234, 53, [97, 98, 99], .v4 [192, 0, 2, 1] [255, 255, 255, 255] rfl rfl, false, none⟩,
    ⟨⟨1234, 53, 11, 0⟩, by decide, ⟨by decide, by decide⟩, rfl,
      Or.inr ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl, rfl,
      Or.inr ⟨rfl, rfl⟩⟩, rfl, rfl, rfl⟩

/-- A datagram whose Source Port is zero ("If not used, a value of zero is
inserted", RFC 768) gives no port to reply to. -/
theorem zero_source_no_reply : Udp.replyPort 0 = none := rfl

/-- The disagreement the RFC 768 cap removes: an OPT payload size the field
allows (65535) names more octets than one UDP datagram carries, so a reply
of that size has no UDP encoding. -/
theorem payloadSize_exceeds_udp :
    ∃ o : Opt, ∀ (ctx : Udp.SendCtx) (sp dp : Nat) (rb : Bytes), rb.length = o.payloadSize →
      ¬ ∃ out, Udp.Encodes ctx ⟨sp, dp, rb⟩ out := by
  refine ⟨⟨65535, 0, 0, false, 0, []⟩, fun ctx sp dp rb hl => ?_⟩
  rw [Udp.encodes_iff_fits]
  rintro ⟨-, -, h⟩
  have h65 : Opt.payloadSize ⟨65535, 0, 0, false, 0, []⟩ = 65535 := by decide
  rw [h65] at hl
  simp only [Udp.headerLen, Udp.maxLength, hl] at h
  omega

#print axioms delivered_endpoints
#print axioms response_fits_udp

end Dns.OnUdp
