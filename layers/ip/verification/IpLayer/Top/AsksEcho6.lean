import IpLayer.Lemmas.V6.Field.DecodeFragmentProps
import IpLayer.Lemmas.V6.Field.DecodeFieldUnrecognized
import IpLayer.Lemmas.V6.Icmp.V6AsksEcho

/-! # Which ICMPv6 message waits for a free place

Only an Echo Request does: the host drops one when no place is free for the reply. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The host asks for a place exactly for an ICMPv6 message of type 128 with no error in it, and any message
goes on at once unless it asks and no place is free. -/
theorem asks_echo6 {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {offset : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (tail : header.tail = .Upper protocol offset) :
    ∃ asks, v6.asks_echo header offset p = ok asks ∧
      (asks = true ↔ byteAt (wire p.val) offset.val = 128 ∧
        ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
          (slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)) e) ∧
      ∀ {len count : Usize}, ¬ (asks = true ∧ len ≥ count) →
        (if len ≥ count then v6.asks_echo header offset p else ok false) = ok false := by
  have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [decode, WP.spec_ok, ← wire_eq] at shown
  obtain ⟨walk, long, fits, -, ends, source, destination, -⟩ := shown
  have payload : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
    unfold v6Payload slice; simp only [List.length_take, List.length_drop]; omega
  unfold ipv6Walk at walk
  rw [tail, ite_eq_right (decode_walk_ok p header decode).no_missing_jumbo] at walk
  have inside := (chainUpperAt_bounds _ _ _ _ _ (chainUpperAt_of_walkChain_upper _ _ _ _ 6 40 true _ _ walk)).2
  obtain ⟨asks, run, reads⟩ := v6_asks_echo_spec header offset p (by simpa [wire_length] using long) (by omega)
    (by rw [ends]; simpa [wire_length] using fits) source destination ends
  exact ⟨asks, run, reads, v6_goes_on run⟩

#print axioms asks_echo6

end IpLayerTop
