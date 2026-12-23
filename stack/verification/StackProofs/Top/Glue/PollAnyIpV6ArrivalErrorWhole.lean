import StackProofs.Top.Glue.PollAnyIpV6ArrivalError
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6ParameterBody

/-! # The whole arrival of an IPv6 packet whose headers are wrong, with `any_ip` on or off -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- The whole arrival of a packet that does not decode, on the routed native state: it is dropped, or
the ring stays full and nothing is said, or the wider host rejects it. Its report is sent from an
address held. -/
theorem native_v6_arrive_wrong_whole (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (admitted : s.host.now.val ≤ callTime now) (p : Slice U8) (mc : Bool)
    (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let wide := hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)
    ∃ s', v6.arrive (ipMem R MB) s now link p = ok (.Done, s') ∧
      ((s' = s ∧ Whole.Step wide ipChoices q (.recv6 (wire p.val) mc .none) q) ∨
       (s' = s ∧ Addressed6 wide (wire p.val) ∧
        (∃ err, Ipv6Walk.spec6 refusal = some err ∧
          Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err) ∧
        LeftOwed (ipMem R MB) s.host now) ∨
       ∃ (drops : List StackBoundary.Frame) (qs : Whole.State) (owe : Option StackBoundary.Frame)
         (sg6 : Option U128) (err : Ipv6Error),
        Ipv6Walk.spec6 refusal = some err ∧
        qs = { q with owed := qs.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig (callTime now))) qs ∧
        (∀ gw, sg6 = some gw →
          ∃ dst, LongestPrefixRoute6 (r6.map toSpecRoute6) dst (callTime now) (some gw.bv)) ∧
        let next := { qs.owe qs.paths owe with
          errors6 := qs.errors6 ++ (owe.map (fun _ => callTime now)).toList }
        TakenStep (hostConfigWithStatic wide none sg6)
          (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices qs
          (.reject6 (callTime now) (wire p.val) (IpLayerV4.castOf link != .unicast)
            err owe) next ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' next ∧ s'.host.now.val = callTime now ∧
        redirOf s'.host = redirOf s.host) := by
  dsimp only
  rcases native_v6_arrive_wrong inv now p mc refusal decode with
    ⟨run, quiet⟩ | ⟨problem, err, hspec_eq, long, version, accepted, wrong, code, pointer, group, run⟩
  · exact ⟨s, run, .inl ⟨rfl, quiet⟩⟩
  · obtain ⟨s', report, rest⟩ := native_v6_parameter_arrival_routed_taking (takenFor6_fits inv (wire p.val))
      inv now admitted p (if mc then .Multicast else .Unicast) problem err long version
      accepted wrong code pointer group
    refine ⟨s', run.trans report, .inr ?_⟩
    rcases rest with ⟨same, left⟩ | ⟨drops, qs, owe, sg6, hrest⟩
    · exact .inl ⟨same, accepted, ⟨err, hspec_eq, wrong⟩, left⟩
    · exact .inr ⟨drops, qs, owe, sg6, err, hspec_eq, hrest⟩

#print axioms native_v6_arrive_wrong_whole

end StackGlue.Poll
