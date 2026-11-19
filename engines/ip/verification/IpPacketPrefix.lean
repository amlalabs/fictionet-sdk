import IpIcmpResponder

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem slice_take_inside (p : Bytes) (n off count : Nat) (inside : off + count ≤ n) :
    slice (p.take n) off count = slice p off count := by
  simp only [slice, List.drop_take, List.take_take]
  rw [Nat.min_eq_left (by omega)]

/-- Bounding a packet after its complete Hop-by-Hop header preserves the
shared Jumbo lookup. No trailing link padding participates in the lookup. -/
theorem jumboField_take (p : Bytes) (n : Nat)
    (header : 48 + 8 * byteAt p 41 ≤ n) :
    v6JumboField (p.take n) = v6JumboField p := by
  have next : v6NextHeader (p.take n) = v6NextHeader p :=
    byteAt_take p n 6 (by omega)
  have length : byteAt (p.take n) 41 = byteAt p 41 := byteAt_take p n 41 (by omega)
  have bound : (p.take n).length ≥ 48 + 8 * byteAt p 41 ↔
      p.length ≥ 48 + 8 * byteAt p 41 := by
    simp only [List.length_take]
    omega
  have area : slice (p.take n) 42 (6 + 8 * byteAt p 41) =
      slice p 42 (6 + 8 * byteAt p 41) := slice_take_inside p n 42 _ (by omega)
  simp only [v6JumboField, next, length, bound, area]

theorem payloadLength_take (p : Bytes) (n : Nat)
    (header : 48 + 8 * byteAt p 41 ≤ n) :
    payloadLength6 (p.take n) = payloadLength6 p := by
  have length : v6PayloadLength (p.take n) = v6PayloadLength p := by
    simp only [v6PayloadLength, be16_eq, byteAt_take p n 4 (by omega), byteAt_take p n 5 (by omega)]
  simp only [payloadLength6, v6PacketPayloadLength, length, jumboField_take p n header]

theorem ipv6Walk_take (cfg : Ipv6Config) (p : Bytes) (n : Nat)
    (header : 48 + 8 * byteAt p 41 ≤ n) (packet : 40 + payloadLength6 p ≤ n) :
    ipv6Walk cfg (p.take n) = ipv6Walk cfg p := by
  have next : v6NextHeader (p.take n) = v6NextHeader p := byteAt_take p n 6 (by omega)
  have extLength : byteAt (p.take n) 41 = byteAt p 41 := byteAt_take p n 41 (by omega)
  have baseLength : v6PayloadLength (p.take n) = v6PayloadLength p := by
    simp only [v6PayloadLength, be16_eq, byteAt_take p n 4 (by omega), byteAt_take p n 5 (by omega)]
  have packetLength : v6PacketPayloadLength (p.take n) = v6PacketPayloadLength p :=
    payloadLength_take p n header
  have bound : (p.take n).length ≥ 48 + 8 * byteAt p 41 ↔
      p.length ≥ 48 + 8 * byteAt p 41 := by
    simp only [List.length_take]; omega
  have area : slice (p.take n) 42 (6 + 8 * byteAt p 41) =
      slice p 42 (6 + 8 * byteAt p 41) := slice_take_inside p n 42 _ (by omega)
  have payload : v6Payload (p.take n) = v6Payload p := by
    simp only [v6Payload, packetLength]
    exact slice_take_inside p n 40 _ packet
  simp only [ipv6Walk, next, baseLength, extLength, v6ValidJumboField, jumboField_take p n header,
    bound, area, payload]
  rw [packetLength]

theorem ipv6HasError_take (cfg : Ipv6Config) (p : Bytes) (n : Nat)
    (header : 48 + 8 * byteAt p 41 ≤ n) (packet : 40 + payloadLength6 p ≤ n)
    (e : Ipv6Error) : Ipv6HasError cfg (p.take n) e ↔ Ipv6HasError cfg p e := by
  have packetLength : v6PacketPayloadLength (p.take n) = v6PacketPayloadLength p :=
    payloadLength_take p n header
  have version : v6Version (p.take n) = v6Version p := by
    simp only [v6Version, byteAt_take p n 0 (by omega)]
  have fits : (p.take n).length ≥ 40 + v6PacketPayloadLength p ↔
      p.length ≥ 40 + v6PacketPayloadLength p := by
    simp only [List.length_take]
    change 40 + payloadLength6 p ≤ n at packet
    change min n p.length ≥ 40 + payloadLength6 p ↔ p.length ≥ 40 + payloadLength6 p
    omega
  cases e with
  | truncated =>
    simp only [Ipv6HasError, List.length_take, packetLength]
    change 40 + v6PacketPayloadLength p ≤ n at packet
    omega
  | badVersion =>
    simp only [Ipv6HasError, List.length_take, version]
    omega
  | _ => simp only [Ipv6HasError, packetLength, version, ipv6Walk_take cfg p n header packet, fits]

theorem payloadLength_take_prefix (p : Bytes) (n : Nat) (long : 40 ≤ n)
    (header : v6NextHeader p ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ n) :
    payloadLength6 (p.take n) = payloadLength6 p := by
  rcases header with noHbh | hbh
  · have next : v6NextHeader (p.take n) = v6NextHeader p := byteAt_take p n 6 (by omega)
    have baseLength : v6PayloadLength (p.take n) = v6PayloadLength p := by
      simp only [v6PayloadLength, be16_eq, byteAt_take p n 4 (by omega), byteAt_take p n 5 (by omega)]
    simp only [payloadLength6, v6PacketPayloadLength, v6JumboField, next, baseLength,
      noHbh, false_and, ite_false]
  · exact payloadLength_take p n hbh

theorem ipv6Walk_take_prefix (cfg : Ipv6Config) (p : Bytes) (n : Nat) (long : 40 ≤ n)
    (header : v6NextHeader p ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ n)
    (packet : 40 + payloadLength6 p ≤ n) : ipv6Walk cfg (p.take n) = ipv6Walk cfg p := by
  rcases header with noHbh | hbh
  · have next : v6NextHeader (p.take n) = v6NextHeader p := byteAt_take p n 6 (by omega)
    have baseLength : v6PayloadLength (p.take n) = v6PayloadLength p := by
      simp only [v6PayloadLength, be16_eq, byteAt_take p n 4 (by omega), byteAt_take p n 5 (by omega)]
    have packetLength : v6PacketPayloadLength (p.take n) = v6PacketPayloadLength p :=
      payloadLength_take_prefix p n long (Or.inl noHbh)
    have payload : v6Payload (p.take n) = v6Payload p := by
      simp only [v6Payload, packetLength]
      exact slice_take_inside p n 40 _ packet
    simp only [ipv6Walk, next, baseLength, nhHopByHop, noHbh, false_and, and_false,
      ite_false, payload]
    rw [packetLength]
  · exact ipv6Walk_take cfg p n hbh packet

theorem ipv6HasError_take_prefix (cfg : Ipv6Config) (p : Bytes) (n : Nat) (long : 40 ≤ n)
    (header : v6NextHeader p ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ n)
    (packet : 40 + payloadLength6 p ≤ n) (e : Ipv6Error) :
    Ipv6HasError cfg (p.take n) e ↔ Ipv6HasError cfg p e := by
  have packetLength : v6PacketPayloadLength (p.take n) = v6PacketPayloadLength p :=
    payloadLength_take_prefix p n long header
  have version : v6Version (p.take n) = v6Version p := by
    simp only [v6Version, byteAt_take p n 0 (by omega)]
  have fits : (p.take n).length ≥ 40 + v6PacketPayloadLength p ↔
      p.length ≥ 40 + v6PacketPayloadLength p := by
    simp only [List.length_take]
    change 40 + payloadLength6 p ≤ n at packet
    change min n p.length ≥ 40 + payloadLength6 p ↔ p.length ≥ 40 + payloadLength6 p
    omega
  cases e with
  | truncated =>
    simp only [Ipv6HasError, List.length_take, packetLength]
    change 40 + v6PacketPayloadLength p ≤ n at packet
    omega
  | badVersion => simp only [Ipv6HasError, List.length_take, version]; omega
  | _ => simp only [Ipv6HasError, packetLength, version,
      ipv6Walk_take_prefix cfg p n long header packet, fits]

#print axioms jumboField_take
#print axioms payloadLength_take
#print axioms ipv6Walk_take
#print axioms ipv6HasError_take
#print axioms ipv6HasError_take_prefix

end IpSpec.Interface
