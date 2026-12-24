import IpLayer.Top.OverPaddedReport
import IpLayer.Top.WrongHeader6
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollControlRefusedV6
import StackProofs.Top.Glue.PollAnyIpV6ArrivalError
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6ParameterBody
import StackProofs.Top.Glue.PollNativeOwedHop6Route
import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeRefused6

/-! # An IPv6 packet with a wrong header is answered, or dropped in silence

The host owes a Parameter Problem to a first hop of its path, or nothing, and the error it names ends
the processing of the packet. Or it is silent: no message has to be sent about the error, or the options break a limit
(RFC 8504 5.3). A silent packet with an error in an AH or ESP header, whose options break no limit, is not covered
here, and the caller has to say that the packet is none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)
open Machines Machines.Calls
open StackAccept

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config}

/-- What holds of the answer to a wrong header holds of its event. It needs of its caller the route of
the message, the error, and that the packet is not one to drop in silence. -/
theorem controlled_reject6 {past : List Nat} {st st' : IpEvolvedState} {t : U64} {p : List UInt8}
    {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} {address sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.reject6 t.val p group e owe) t address sg6) st')
    (routed : ∀ f, owe = some f → version f.bytes = 6 ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.routes4
        st.routes6 st.q.paths t.val (Whole.key6 f.bytes) f.nextHop)
    (stops : Stops6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p e)
    (kept : ¬ Dropped6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.q.loopback p) :
    Accounted c₀ past st (arrivalEv6 (.reject6 t.val p group e owe) t address sg6) st' := by
  refine ⟨by unfold Explained; rw [(arrivalEv6_reading ..).1]; trivial, fun _ more added f member => ?_, ?_⟩
  · have goes := owed_only (reject6_owed step) routed added f member
    refine ⟨t.val, .inr (by rw [arrivalEv6_time]; rfl), ?_⟩
    rw [(arrivalEv6_reading ..).2, ite_eq_left goes.1]
    exact goes.2
  · unfold Arrived
    rw [(arrivalEv6_reading ..).1, (arrivalEv6_reading ..).2]
    exact ⟨kept, stops⟩

/-- **A packet whose headers do not decode arrives.** It is dropped, with a reason for the silence, or the
ring of messages owed is full and IP leaves it, or it is answered, and the answer is accounted for. The report
is sent from an address held. The packet the head names is `Covered6`'s. -/
theorem native_v6_wrong_header_controlled {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6} {s : StackDriven.IpState R MB}
    {q : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now) (p : Slice U8) (mc : Bool)
    (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let wide := hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)
    ∃ s', v6.arrive (ipMem R MB) s now link p = ok (.Done, s') ∧
      ((s' = s ∧ Whole.Step wide ipChoices q (.recv6 (wire p.val) mc .none) q ∧
        (Covered6 c₀ (.recv6 (wire p.val) mc .none) (wire p.val) → Silent6 wide q q.aged (wire p.val))) ∨
       (s' = s ∧ Addressed6 wide (wire p.val) ∧
        (∃ err, Ipv6Walk.spec6 refusal = some err ∧
          Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) err) ∧
        LeftOwed (ipMem R MB) s.host now) ∨
       (∃ (drops : List StackBoundary.Frame) (qs : Whole.State),
        qs = { q with owed := qs.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig (callTime now))) qs ∧
        Whole.Step wide ipChoices qs (.recv6 (wire p.val) mc .none) qs ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' qs ∧ s'.host.now.val = callTime now ∧
        redirOf s'.host = redirOf s.host ∧ Silent6 wide qs qs.aged (wire p.val)) ∨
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
        redirOf s'.host = redirOf s.host ∧
        ∀ {st st' : IpEvolvedState} {t : U64} {group : Bool}, t.val = callTime now →
          st.hostConfig c₀ = hostOf c e4 e6 g4 g6 → st.routes4 = r4 → st.routes6 = r6 →
          st.q = qs → IpNativeStaticRoutes6Clean r6 q.paths →
          let ev := arrivalEv6 (.reject6 (callTime now) (wire p.val) group err owe)
            t (takenFor6 s.host (wire p.val)).v6 sg6
          IpNativeRoutedStep c₀ st ev st' → JudgedStep c₀ st ev st') := by
  dsimp only
  rcases native_v6_arrive_wrong inv now p mc refusal decode with
    ⟨run, quiet, why⟩ | ⟨problem, err, named, long, version, accepted, reported, code, pointer, group, run⟩
  · refine ⟨s, run, .inl ⟨rfl, quiet, fun covered => ?_⟩⟩
    rcases why with dropped | silent | ⟨at_, ipsec⟩
    · exact .inl dropped
    · exact .inr (.inl silent)
    · by_cases within : ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = none
      · exact absurd ipsec ((covered.silent rfl).whole within at_)
      · exact .inl (.inr (.inr (.inr (.inl (overPadded6_of_native_limit within)))))
  obtain ⟨s', report, rest⟩ := native_v6_parameter_arrival_routed_taking (takenFor6_fits inv (wire p.val))
    inv now admitted p (if mc then .Multicast else .Unicast) problem err long version
    accepted reported code pointer group
  refine ⟨s', run.trans report, .inr (rest.imp (fun ⟨same, left⟩ => ⟨same, accepted, ⟨err, named, reported⟩, left⟩) ?_)⟩
  rintro ⟨drops, qs, owe, sg6, same, dropped, selected, reject, reached, ended, redirect, routed⟩
  have stops := stops6_of_decode (cfg := hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) named reported pointer
  by_cases silent : OverPadded6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)
  · obtain rfl : owe = none := reject6_unowed reject.1 (unknownOption6 decode named stops silent)
      fun _ _ same => by cases pointer.symm.trans same; scalar_tac
    have idle : ({ qs.owe qs.paths none with
        errors6 := qs.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => callTime now)).toList } : Whole.State) = qs := by
      cases qs; simp [Whole.State.owe]
    dsimp only at reached
    rw [idle] at reached
    have unread := OverPadded6.not_read silent
    refine .inl ⟨drops, qs, same, dropped, recv6_silent ?_ ?_, reached, ended, redirect, .inl (.inr (.inr (.inr (.inl silent))))⟩
    · rintro protocol position ⟨-, -, ends⟩
      rcases unread with ⟨_, _, _, other⟩ | other <;> cases ends.symm.trans other
    · rintro position ⟨-, -, ⟨field, ends⟩, -⟩
      rcases unread with ⟨_, _, _, other⟩ | other <;> cases ends.symm.trans other
  refine .inr ⟨drops, qs, owe, sg6, err, named, same, dropped, selected, reject, reached, ended, redirect, ?_⟩
  intro st st' t group clock host routes4 routes6 here clean
  rw [← clock]
  refine fun step => ⟨step, fun _ past => ?_⟩
  have refused : Refused6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) err :=
    refused6_of_stops decode named stops accepted silent
  refine controlled_reject6 step (fun f owed => ⟨(routed f owed).version, ?_⟩) ?_ ?_
  · rw [host, routes4, routes6, here, same, clock]
    exact (routed f owed).firstHop inv.paths clean _
  · rw [host]
    exact refused.stops
  · rw [host, here, same]
    exact refused.not_dropped inv.loopback

#print axioms controlled_reject6
#print axioms native_v6_wrong_header_controlled

end StackGlue.Poll
