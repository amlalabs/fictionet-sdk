import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.V6.Base.DecodeRead

/-! A whole IPv6 packet whose header names an upper layer is decoded, with that layer right after the header. -/

open Aeneas Aeneas.Std Result
open IpLayerWire IpLayerOwedSource
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV6

theorem decode6_upper {p : Slice U8} {protocol : U8} (whole : WellFormed6 (wire p.val))
    (next : v6NextHeader (wire p.val) = protocol.val) (upper : UpperHeader protocol.val) :
    ∃ header offset, fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
        ok (.Ok header) ∧
      header.tail = .Upper protocol offset ∧ offset.val = 40 ∧ header.end.val ≤ U32.max := by
  obtain ⟨long, version, fits⟩ := whole
  have version : v6Version (wire p.val) = 6 := version
  have fits : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := fits
  have walk := walk6_upper (c := Ipv6Walk.C) (next ▸ upper) (.inr rfl)
  simp only [UpperHeader, List.mem_cons, List.not_mem_nil, or_false, not_or] at upper
  have other : v6NextHeader (wire p.val) ≠ nhHopByHop := next ▸ upper.1
  have early : v6EarlyHbhError Ipv6Walk.C (wire p.val) = none := by simp [v6EarlyHbhError, other]
  have right {e} : ¬ Ipv6HasError Ipv6Walk.C (wire p.val) e := by
    simp only [wire_length] at long fits
    cases e <;> simp [Ipv6HasError, early, walk] <;> omega
  obtain ⟨decoded, run, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases decoded with
  | Err e =>
    cases e
    case OptionLimit =>
      have none_ : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none := by
        unfold ipv6OptionLimitAt v6EarlyHbhLimit walkChainOptionLimit
        simp [next, upper, nhHopByHop, nhNoNext, nhDestination, nhRouting, nhFragment]
      cases none_.symm.trans info
    all_goals exact absurd info right
  | Ok header =>
    obtain ⟨-, ends, -, -, -, -, tail⟩ := decode6_readback p header run
    rw [walk] at tail
    refine ⟨header, ?_⟩
    cases is : header.tail with
    | Upper protocol offset =>
      rw [is] at tail
      injection tail with tail
      injection tail with protocol_ offset_
      rw [next] at protocol_
      refine ⟨offset, run, congrArg (fictionet_proto_ip.ipv6.Tail.Upper · offset) (UScalar.eq_of_val_eq protocol_.symm),
          offset_.symm, ?_⟩
      have small : v6PacketPayloadLength (wire p.val) < 2 ^ 16 := by
        unfold v6PacketPayloadLength v6ValidJumboField v6JumboField
        split
        · simp [next, upper]
        · exact Witness.be16_lt _ 4
      have : header.end.val = 40 + v6PacketPayloadLength (wire p.val) := ends
      have : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
      omega
    | _ => rw [is] at tail; injection tail with tail; cases tail

end IpLayerV6
