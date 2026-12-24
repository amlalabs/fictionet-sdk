import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Deliver

/-! What a successful decode of an IPv6 packet says about the packet. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- A successful native IPv6 decode gives the exact walked terminal, fixed
header endpoints, packet limit and well-formed input. -/
theorem native_v6_decode_ok_readback (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) :
    WellFormed6 (wire p.val) ∧
    header.end.val = limit6 (wire p.val) ∧ header.end.val ≤ p.length ∧
    header.source.val = v6Src (wire p.val) ∧ header.destination.val = v6Dst (wire p.val) ∧
    ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) ∧
    (ipv6Walk Ipv6Walk.C (wire p.val)).result =
      .ok (match header.tail with
           | .Upper pr at_ => .upper pr.val at_.val
           | .Ipsec pr at_ => .ipsec pr.val at_.val
           | .NoNext at_ => .noNext at_.val
           | .Fragment at_ => .fragmentData (at_.val + 8)) := by
  obtain ⟨dec, ran, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  rw [decode, ok.injEq] at ran
  subst dec
  obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq, _⟩ := info
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean; by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [ite_eq_right hneg] at hmean; cases hmean
  have hend_w : header.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
  have hsrc_w : header.source.val = v6Src (wire p.val) := hsrc_eq
  have hdst_w : header.destination.val = v6Dst (wire p.val) := hdst_eq
  have hend_le : header.end.val ≤ p.length := by rw [hend_w]; simpa [wire_length] using hcond.2.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean; rw [ite_eq_left hcond', ite_eq_left hmj'] at hmean
    by_cases h42 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length < 42
    · rw [ite_eq_left h42] at hmean; cases hmean
    · rw [ite_eq_right h42] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length <
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
      · rw [ite_eq_left h48] at hmean; cases hmean
      · rw [ite_eq_right h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
  have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
      .ok (match header.tail with
           | .Upper pr a => .upper pr.val a.val | .Ipsec pr a => .ipsec pr.val a.val
           | .NoNext a => .noNext a.val | .Fragment a => .fragmentData (a.val + 8)) := by
    unfold ipv6Meaning at hmean
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    rw [ite_eq_left hcond'] at hmean
    cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
    | error _ =>
      change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
      rw [hw] at hmean; cases hmean
    | ok t0 =>
      change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
      rw [hw] at hmean; simp only [Option.some.injEq] at hmean; have ht0 : m.tail = t0 := by rw [← hmean]
      rw [← ht0, hmtail]; rfl
  exact ⟨⟨hcond.1, hcond.2.2, hcond.2.1⟩, hend_w, hend_le, hsrc_w, hdst_w, hno_mj, hcw_ok⟩

#print axioms native_v6_decode_ok_readback

/-- A successful native IPv6 decode also implies no receive option or padding limit violation. -/
theorem native_v6_decode_ok_option_limit (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) :
    ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none := by
  obtain ⟨dec, ran, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  rw [decode, ok.injEq] at ran
  subst dec
  obtain ⟨_, _, _, _, _, _, hlim⟩ := info
  exact hlim

/-- The header the walk of a decoded packet ends at lies between the fixed header and the packet's end. -/
theorem native_v6_upper_inside {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (tail : header.tail = .Upper protocol offset) :
    40 ≤ offset.val ∧ offset.val ≤ header.end.val := by
  obtain ⟨wf, limit, _, _, _, jumbo, walk⟩ := native_v6_decode_ok_readback p header decode
  rw [tail] at walk
  have bounds := chainUpperAt_bounds _ _ _ _ _
    (chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
      (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
      protocol.val offset.val (by unfold ipv6Walk at walk; rw [ite_eq_right jumbo] at walk; exact walk))
  refine ⟨bounds.1, ?_⟩
  have dataLen : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
    unfold v6Payload slice
    simp only [List.length_take, List.length_drop]
    have enough : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := wf.2.2
    omega
  have := bounds.2
  rw [dataLen] at this
  change header.end.val = 40 + v6PacketPayloadLength (wire p.val) at limit
  omega

end StackGlue.Poll
