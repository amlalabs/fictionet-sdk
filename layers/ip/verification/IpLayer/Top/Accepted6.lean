import IpLayer.Lemmas.V6.Field.DecodeFieldUnrecognized
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr

/-! # An IPv6 packet the rules accept is one the native decoder reads -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- A packet accepted for a protocol other than IPsec decodes to that protocol. -/
theorem accepted6_decodes {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} (p : Slice U8) {protocol position : Nat}
    (accepted : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) protocol position)
    (esp : protocol ≠ 50) (ah : protocol ≠ 51) :
    ∃ h pr at_, fictionet_proto_ip.ipv6.decode
        fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h) ∧
      h.tail = .Upper pr at_ ∧ pr.val = protocol := by
  obtain ⟨decoded, run, spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases decoded with
  | Err e =>
    have := reasm_not_acc_of_decode_err c e4 e6 g4 g6 _ e (by cases e <;> exact spec) _ _ accepted
    omega
  | Ok h =>
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
    rw [run, WP.spec_ok] at shown
    obtain ⟨result, long, whole, version, -, -, -, -, within⟩ := shown
    have agrees := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) whole
      (decode_walk_ok p h run).no_missing_jumbo long version within
    have walked := accepted.2.2
    cases tail : h.tail with
    | Upper pr at_ =>
      rw [tail] at result
      have := (agrees.upper _ _ result).symm.trans walked
      injection this with same
      exact ⟨h, pr, at_, run, tail, same⟩
    | Ipsec pr at_ =>
      rw [tail] at result
      obtain ⟨ipsec, walk⟩ := agrees.ipsec _ _ result
      have := walk.symm.trans walked
      injection this with same
      omega
    | NoNext at_ =>
      rw [tail] at result
      cases (agrees.no_next _ result).symm.trans walked
    | Fragment at_ =>
      rw [tail] at result
      obtain ⟨_, _, walk⟩ := agrees.fragment _ result
      cases walk.symm.trans walked

#print axioms accepted6_decodes

end IpLayerTop
