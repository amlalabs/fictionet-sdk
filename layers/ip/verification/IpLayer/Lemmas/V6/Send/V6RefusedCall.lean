import IpLayer.Lemmas.V6.Base.DecodeRead
import FictionetLayerIp.Groups.v6_refused

/-! # What `v6.refused` calls

It reports about the octets of the packet the rules quote, or, for an ICMPv6 message, leaves the host as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem v6_refused_call (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused) {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {position : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (tail : header.tail = .Upper protocol position) :
    (protocol.val = 58 ∧ v6.refused mem host now cast p why = ok host) ∨
    (protocol.val ≠ 58 ∧ ∃ (quoted : Slice U8) (error : fictionet_proto_ip.icmp.Message),
      wire quoted.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) ∧
      40 ≤ v6ErrorInspectLength (wire p.val) ∧
      (why = .Protocol ∧ error = .V6ParameterProblem 1#u8 (UScalar.cast .U32 header.field) ∨
        why = .Port ∧ error = .V6DestinationUnreachable 4#u8) ∧
      v6.refused mem host now cast p why = v6.report mem host now cast
        (Array.make 3#usize [quoted, Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)])
        { error, group := false }) := by
  have icmp6 : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
  unfold v6.refused
  simp only [decode, bind_ok, tail, icmp6, core.slice.index.Slice.index]
  by_cases is58 : protocol = 58#u8
  · exact .inl ⟨by rw [is58]; rfl, ite_eq_left is58⟩
  obtain ⟨-, end_, within, -, -, jumbo, -⟩ := decode6_readback p header decode
  have inspected : v6ErrorInspectLength (wire p.val) = header.end.val := by
    unfold v6ErrorInspectLength
    rw [ite_eq_right fun ⟨zero, options, none_⟩ => jumbo ⟨zero, options, Option.isNone_iff_eq_none.mp none_⟩, end_]
    exact Nat.min_eq_right ((end_.symm.le.trans within).trans_eq (wire_length p.val).symm)
  obtain ⟨quoted, run, value, -⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := header.end } p within)
  refine .inr ⟨fun same => is58 (UScalar.eq_of_val_eq same), quoted,
    match why with
    | .Protocol => .V6ParameterProblem 1#u8 (UScalar.cast .U32 header.field)
    | .Port => .V6DestinationUnreachable 4#u8, ?_, ?_, ?_, ?_⟩
  · rw [value, inspected, ← wire_take, List.slice, List.drop_zero, Nat.sub_zero]
  · rw [inspected, end_]; exact Nat.le_add_right 40 _
  · cases why <;> simp
  · cases why <;> simp only [is58, ite_false, lift, bind_ok, run]

#print axioms v6_refused_call

end IpLayerV6
