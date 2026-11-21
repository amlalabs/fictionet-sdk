import TcpProtoSpec
import IpTransport

/-!
# TCP on IP: the segment TCP takes is the datagram data IP hands up

`TcpProtoSpec.Received net bytes` judges the octets of one segment, under
the `Network` whose addresses form the checksum's pseudo-header (RFC 9293
§3.1). `FictionetSpec.Ip.Host.Recv4` and `Recv6` say what IP hands a
transport (RFC 791 3.3, RFC 1122 3.4): the protocol the header names and a
record with the source, the destination and the data. Each theorem below
relates the two with each package's own definitions.

* IPv4: IP hands TCP exactly the datagrams whose Protocol field is 6, TCP's
  `protocolTcp` (`recv4_protocol`); the data is never longer than TCP's
  bound for IPv4, 65535 - 20 octets (`recv4_length`); the addresses are four
  octets each, and TCP's pseudo-header carries exactly those octets
  (`recv4_pseudoHeader`).
* IPv6: TCP's pseudo-header is IP's upper-layer pseudo-header
  (`pseudoHeader6_agree`, RFC 8200 8.1 with Next Header 6); without a
  Jumbo Payload option the data is never longer than TCP's bound for IPv6,
  65535 octets (`recv6_length`). A jumbogram's data is longer, and TCP's
  decoder refuses it as too long (`decode6_tooLong`): rfc/ip hands up
  jumbograms (RFC 2675 3) and rfc/tcp does not take on RFC 2675 5.
-/

namespace TcpProtoSpec.IpAgreement

open TcpProtoSpec FictionetSpec.Ip.Host

/-- TCP's network for an IPv4 datagram IP hands up: its source and
destination, as 32-bit numbers. -/
def network4 (d : FictionetSpec.Ip.Host.Received) : Network :=
  .ipv4 (BitVec.ofNat 32 (FictionetSpec.Ip.beNat d.source 0 4))
    (BitVec.ofNat 32 (FictionetSpec.Ip.beNat d.destination 0 4))

theorem byteAt_lt (b : List UInt8) (i : Nat) : FictionetSpec.Ip.byteAt b i < 256 := by
  unfold FictionetSpec.Ip.byteAt
  cases h : b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem totalLength_le (p : List UInt8) : FictionetSpec.Ip.v4TotalLength p ≤ 65535 := by
  have h2 := byteAt_lt p (2 + 0)
  have h3 := byteAt_lt p (2 + 1)
  have : FictionetSpec.Ip.v4TotalLength p =
      (0 * 256 + FictionetSpec.Ip.byteAt p (2 + 0)) * 256 + FictionetSpec.Ip.byteAt p (2 + 1) := rfl
  omega

/-- RFC 791 3.3, RFC 1122 3.4: IP hands TCP a datagram only when its Protocol
field names TCP, number 6 (`protocolTcp`). -/
theorem recv4_protocol {cfg : HostConfig} {p : List UInt8} {link : LinkCast} {d : FictionetSpec.Ip.Host.Received}
    (h : Recv4 cfg p link (.transport protocolTcp.toNat d)) :
    FictionetSpec.Ip.v4Protocol p = protocolTcp.toNat :=
  h.2.1.symm

/-- The data IP hands up is never longer than TCP's bound for IPv4,
`maxSegmentLen`: Total Length is 16 bits and counts a header of at least
five words (RFC 791 3.1), which TCP's bound of 65535 - 20 octets assumes. -/
theorem recv4_length {cfg : HostConfig} {p : List UInt8} {link : LinkCast} {protocol : Nat}
    {d : FictionetSpec.Ip.Host.Received} (h : Recv4 cfg p link (.transport protocol d)) :
    d.bytes.length ≤ maxSegmentLen (network4 d) := by
  obtain ⟨⟨⟨_, _, hihl, hle, _, _⟩, _⟩, _, _, _, spec, ifs, _, _, rfl⟩ := h
  have htot := totalLength_le p
  simp only [received4, payload4, FictionetSpec.Ip.slice, network4, maxSegmentLen, List.length_take]
  omega

theorem slice_length {b : List UInt8} {off len : Nat} (h : off + len ≤ b.length) :
    (FictionetSpec.Ip.slice b off len).length = len := by
  simp [FictionetSpec.Ip.slice]
  omega

theorem beNat4 (a b c e : UInt8) :
    FictionetSpec.Ip.beNat [a, b, c, e] 0 4 =
      (((0 * 256 + a.toNat) * 256 + b.toNat) * 256 + c.toNat) * 256 + e.toNat := rfl

/-- Four octets read as a number and written back are the same octets. -/
theorem beBytes_beNat (l : List UInt8) (h : l.length = 4) :
    beBytes 4 (FictionetSpec.Ip.beNat l 0 4) = l := by
  match l, h with
  | [a, b, c, e], _ =>
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have he := e.toNat_lt
    rw [beNat4]
    simp only [beBytes, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.map_append]
    refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩⟩
    all_goals
      apply UInt8.toNat.inj
      simp
      try omega

/-- The addresses IP hands TCP are four octets each, and the IPv4
pseudo-header of TCP's checksum (RFC 9293 §3.1, Figure 2) carries exactly
those octets: the source and destination IP read. -/
theorem recv4_pseudoHeader {cfg : HostConfig} {p : List UInt8} {link : LinkCast} {protocol : Nat}
    {d : FictionetSpec.Ip.Host.Received} (h : Recv4 cfg p link (.transport protocol d)) (len : Nat) :
    d.source.length = 4 ∧ d.destination.length = 4 ∧
    pseudoHeader (network4 d) len = d.source ++ d.destination ++ [0, protocolTcp] ++ beBytes 2 len := by
  obtain ⟨⟨⟨hlen, _⟩, _⟩, _, _, _, spec, ifs, _, _, rfl⟩ := h
  have hs : (received4 cfg p link spec ifs).source.length = 4 := slice_length (by omega)
  have hd : (received4 cfg p link spec ifs).destination.length = 4 := slice_length (by omega)
  refine ⟨hs, hd, ?_⟩
  have hlt : ∀ l : List UInt8, l.length = 4 → FictionetSpec.Ip.beNat l 0 4 < 2 ^ 32 := by
    intro l hl
    match l, hl with
    | [a, b, c, e], _ =>
      have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := e.toNat_lt
      rw [beNat4]
      omega
  simp only [network4, pseudoHeader, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlt _ hs),
    Nat.mod_eq_of_lt (hlt _ hd), beBytes_beNat _ hs, beBytes_beNat _ hd]

theorem uint8_ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
  apply UInt8.toNat.inj
  simp

/-- TCP's IPv6 pseudo-header (RFC 9293 §3.1) is IP's upper-layer
pseudo-header (RFC 8200 8.1) with Next Header 6. -/
theorem pseudoHeader6_agree (s d : BitVec 128) (len : Nat) :
    pseudoHeader (.ipv6 s d) len = FictionetSpec.Ip.pseudoHeader6 s d len protocolTcp.toNat := by
  simp only [pseudoHeader, FictionetSpec.Ip.pseudoHeader6, beBytes, FictionetSpec.Ip.natBytes, uint8_ofNat_mod]
  rfl

/-! ## IPv6: the data IP hands up fits TCP's bound, except in a jumbogram -/

/-- The walk of the extension headers only moves forward: the upper-layer
header it finds is at or after where it started (RFC 8200 4). -/
theorem walk_upper_ge (cfg : HostConfig) (p : List UInt8) (limit : Nat) (mc : Bool) :
    ∀ fuel nh position field first protocol pos,
      FictionetSpec.Ip.Host.walk cfg p limit mc fuel nh position field first = .upper protocol pos →
      position ≤ pos := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [FictionetSpec.Ip.Host.walk] at h
  | succ fuel ih =>
    intro nh position field first protocol pos h
    unfold FictionetSpec.Ip.Host.walk at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (injection h with _ h2; omega)
      | (have := ih _ _ _ _ _ _ h; omega)

/-- RFC 8200 3, RFC 2675 2: without a Jumbo Payload option (a Payload
Length other than zero), the data IP hands TCP is never longer than TCP's
bound for IPv6, `maxSegmentLen`: 65535 octets, the most the 16-bit Payload
Length counts, extension headers included. -/
theorem recv6_length {cfg : HostConfig} {p : List UInt8} {link : Bool} {protocol : Nat}
    {d : FictionetSpec.Ip.Host.Received} (h : Recv6 cfg p link (.transport protocol d))
    (hj : FictionetSpec.Ip.v6PayloadLength p ≠ 0) (s t : BitVec 128) :
    d.bytes.length ≤ maxSegmentLen (.ipv6 s t) := by
  obtain ⟨position, ⟨_, _, hw⟩, _, _, _, _, spec, ifs, _, _, rfl⟩ := h
  have hpos : 40 ≤ position := walk_upper_ge _ _ _ _ _ _ _ _ _ _ _ hw
  have hlen : FictionetSpec.Ip.v6PayloadLength p < 65536 := by
    unfold FictionetSpec.Ip.v6PayloadLength FictionetSpec.Ip.be16 FictionetSpec.Ip.beNat
    have h0 := byteAt_lt p (4 + 0)
    have h1 := byteAt_lt p (4 + 1)
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil,
      List.cons_append]
    omega
  have hpl : FictionetSpec.Ip.Host.payloadLength6 p = FictionetSpec.Ip.v6PayloadLength p := by
    simp [FictionetSpec.Ip.Host.payloadLength6, FictionetSpec.Ip.v6PacketPayloadLength, hj]
  simp only [received6, FictionetSpec.Ip.slice, List.length_take, limit6, hpl, maxSegmentLen]
  omega

/-- RFC 9293 §3.1 with the IPv6 bound: TCP's decoder takes no segment longer
than 65535 octets over IPv6. A jumbogram's data (RFC 2675 2, "Must be
greater than 65,535"), which IP hands up (`Recv6`), is refused as too long:
this spec does not take on the TCP changes of RFC 2675 5. -/
theorem decode6_tooLong (s t : BitVec 128) (bs : Bytes) (h : 65535 < bs.length) :
    decode (.ipv6 s t) bs = .error .tooLong := by
  unfold decode
  simp [maxSegmentLen, fixedHeaderLen, h, show ¬bs.length < 20 by omega]

end TcpProtoSpec.IpAgreement
