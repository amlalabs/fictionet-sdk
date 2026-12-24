import IpLayer.Top.Unreported6
import IpLayer.Top.WrongHeader6
import StackProofs.Top.Glue.PollAnyIpV6ArrivalError
import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback

/-! # An IPv6 packet the host drops whatever it is

A packet for no address of the host, one with no next header, one of 2^32 octets or more, one cut short
and one of another version leave IP as it is. The event is the receipt of the packet, with nothing handed
up, and its silence has its reason.

Not said here: a packet whose headers end at ESP or AH; one with an error the host is silent about. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State} {st st' : IpEvolvedState}

/-- What the native code and the rules make of a packet of the kinds above. -/
theorem native_v6_dropped (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) (p : Slice U8)
    (mc : Bool)
    (kind : ¬ Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) ∨
      (∃ header, fictionet_proto_ip.ipv6.decode
          fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header) ∧
        ((∃ at_, header.tail = .NoNext at_) ∨ ∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) ∨
      ∃ refusal, fictionet_proto_ip.ipv6.decode
          fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal) ∧
        (refusal = .Truncated ∨ refusal = .BadVersion)) :
    let wide := hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)
    v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = ok (.Done, s) ∧
      Whole.Step wide ipChoices q (.recv6 (wire p.val) mc .none) q ∧ Dropped6 wide q.loopback (wire p.val) := by
  dsimp only
  by_cases addressed : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)
  swap
  · exact ⟨(native_v6_arrive_not_accepted inv now p mc addressed).1, recv6_not_ours addressed,
      .inr (.inr (.inl (.inl addressed)))⟩
  rcases kind with foreign | ⟨header, decode, tail⟩ | ⟨refusal, decode, which⟩
  · exact absurd addressed foreign
  · obtain ⟨run, step⟩ := native_v6_arrive_no_delivery inv now p mc header decode addressed (tail.imp_right .inr)
    refine ⟨run, step, ?_⟩
    obtain ⟨wf, limit, _, _, _, jumbo, walk⟩ := native_v6_decode_ok_readback p header decode
    rcases tail with ⟨at_, tail⟩ | ⟨pr, at_, tail, size⟩
    · rw [tail] at walk
      refine .inr (.inr (.inr (.inr (.inl ?_))))
      rw [walked, hostTaking6, walkFrom_taking]
      exact (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo wf.1 wf.2.1
        (native_v6_decode_ok_option_limit p header decode)).no_next at_.val walk
    · refine .inr (.inr (.inr (.inr (.inr ⟨?_, not_stops6_of_upper decode tail⟩))))
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [← limit]; omega
  · have known {e : Ipv6Error} := (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) e).mpr
    rcases native_v6_arrive_wrong inv now p mc refusal decode with
      ⟨run, step, _⟩ | ⟨_, _, named, _, _, _, _, _, report, _⟩
    · refine ⟨run, step, ?_⟩
      rcases which with rfl | rfl
      · exact .inl (known (decode6_error decode rfl).1)
      · exact .inr (.inl (known (decode6_error decode rfl).1))
    · rcases which with rfl | rfl <;>
        (have same := Option.some.inj named; subst same; cases report)

#print axioms native_v6_dropped

end StackGlue.Poll
