import DatagramsInterface.Effect.ErroredCoherence
import IpLayer.Lemmas.DropTo
import IpLayer.Lemmas.FrontFitting

/-! # Endpoint fields supplied with an IP error's quote -/

open Aeneas Aeneas.Std Result IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerQuotedCarrier

/-- Four bytes read from the quote round-trip through the IPv4 address type. -/
theorem quote_v4_address (packet : Slice U8) (offset : Nat) (fits : offset + 4 ≤ packet.val.length) :
    (core.num.U32.to_be_bytes (core.num.U32.from_be_bytes (Array.make 4#usize
      [packet.val[offset]'(by omega), packet.val[offset + 1]'(by omega),
        packet.val[offset + 2]'(by omega), packet.val[offset + 3]'(by omega)]))).val =
      (packet.val.drop offset).take 4 := by
  let octets : Array U8 4#usize := Array.make 4#usize
    [packet.val[offset]'(by omega), packet.val[offset + 1]'(by omega),
      packet.val[offset + 2]'(by omega), packet.val[offset + 3]'(by omega)]
  have roundTrip : core.num.U32.to_be_bytes (core.num.U32.from_be_bytes octets) = octets :=
    AddressOctets.u32_from_be_bytes_inj _ _ (AddressOctets.u32_from_to _)
  change (core.num.U32.to_be_bytes (core.num.U32.from_be_bytes octets)).val = _
  rw [roundTrip, IpLayerReroute.four_bytes packet.val offset (by exact fits)]
  rfl

/-- A fixed IPv6 quote provides the same endpoints as the wire slice. -/
theorem quote_v6_addresses (packet : Slice U8) (source destination : U128)
    (length : 40 ≤ packet.length)
    (readSource : source.val = v6Src (wire packet.val))
    (readDestination : destination.val = v6Dst (wire packet.val)) :
    DatagramsEffect.CoherentQuote false packet (.V6 source destination) := by
  have lengthWire : 40 ≤ (wire packet.val).length := by simpa using length
  refine .v6 rfl length ?_ ?_
  · apply IpLayerDropTo.wire_inj
    rw [u128_to_be_bytes_wire, readSource, ← IpLayerV6.source6_eq _ lengthWire, wire_take, wire_drop]
    rfl
  · apply IpLayerDropTo.wire_inj
    rw [u128_to_be_bytes_wire, readDestination, ← IpLayerV6.destination6_eq _ lengthWire, wire_take, wire_drop]
    rfl

/-- A quote whose transport part is eligible is delivered under its quoted protocol. -/
theorem delivered4_of_eligible {q : Bytes} {pr : Nat} (hq : quotedProtocol q = some pr)
    (he : quotedTransportEligible q pr (v4HeaderLen q) = true) : deliveredQuotedProtocol4 q = some pr := by
  unfold deliveredQuotedProtocol4; rw [hq]; simp [Option.filter, he]

/-- A TCP quote with fewer than eight octets after its header is not delivered. -/
theorem delivered4_tcp_short {q : Bytes} {p len hdr i6 : Nat}
    (hq : quotedProtocol q = some p) (hp : p = 6) (hlen : len = q.length)
    (hhdr : hdr = min (v4Ihl q * 4) q.length) (hi6 : i6 = len - hdr) (hlt : i6 < (8#usize : Usize).val) :
    deliveredQuotedProtocol4 q = none := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  unfold deliveredQuotedProtocol4 quotedTransportEligible v4HeaderLen
  rw [hq, hp]
  have hn : ¬ (v4Ihl q * 4 + 8 ≤ q.length) := by omega
  simp [Option.filter, hn]

/-- A TCP quote with eight octets after its header is delivered. -/
theorem delivered4_tcp_long {q : Bytes} {p len hdr i6 : Nat}
    (hq : quotedProtocol q = some p) (hp : p = 6) (hlen : len = q.length)
    (hhdr : hdr = min (v4Ihl q * 4) q.length) (hi6 : i6 = len - hdr) (hge : ¬ i6 < (8#usize : Usize).val) :
    deliveredQuotedProtocol4 q = some p := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  apply delivered4_of_eligible hq
  unfold quotedTransportEligible v4HeaderLen
  rw [hp]
  have hy : v4Ihl q * 4 + 8 ≤ q.length := by omega
  simp [hy]

/-- A quote of any protocol but TCP is delivered. -/
theorem delivered4_not_tcp {q : Bytes} {p : Nat}
    (hq : quotedProtocol q = some p) (hp : p ≠ 6) : deliveredQuotedProtocol4 q = some p := by
  apply delivered4_of_eligible hq
  unfold quotedTransportEligible
  simp [hp]

end IpLayerQuotedCarrier
