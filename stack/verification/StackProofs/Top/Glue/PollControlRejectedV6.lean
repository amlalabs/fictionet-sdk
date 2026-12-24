import IpLayer.Top.OverPaddedReport
import IpLayer.Top.Refused6
import IpLayer.Top.WrongHeader6
import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollAnyIpV6ArrivalError
import StackProofs.Top.Glue.PollControlEnds
import StackProofs.Top.Glue.PollControlRefusedV6
import StackProofs.Top.Glue.PollNativeAccounted6
import StackProofs.Top.Glue.PollNativeOwedHop6Route
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6ParameterBody

/-! # An IPv6 packet with a wrong header is answered, or dropped in silence

The host owes a Parameter Problem to a first hop of its path, or nothing, and the error it names ends
the processing of the packet. Or it is silent: no message has to be sent about the error, or the options break a limit
(RFC 8504 5.3). A whole AH or ESP header is a wrong one here: the host does not recognize it. -/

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
the message, the error, that the packet is not one to drop in silence, and the reason for no message about a Next Header
the host does not recognize. -/
theorem controlled_reject6 {past : List Nat} {st st' : IpEvolvedState} {t : U64} {p : List UInt8}
    {group : Bool} {e : Ipv6Error} {owe : Option StackBoundary.Frame} {address sg6 : Option U128}
    (step : IpNativeRoutedStep c₀ st (arrivalEv6 (.reject6 t.val p group e owe) t address sg6) st')
    (routed : ∀ f, owe = some f → version f.bytes = 6 ∧
      OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.routes4
        st.routes6 st.q.paths t.val (Whole.key6 f.bytes) f.nextHop)
    (stops : Stops6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) p e)
    (kept : ¬ Dropped6 (hostConfigTaking (st.hostConfig c₀) { v6 := address }) st.q.loopback p)
    (quiet : owe = none → Unrecognized6 e →
      IpLayerTop.QuietError6 (st.hostConfig c₀) st.routes4 st.routes6 st.q t.val p group) :
    Accounted c₀ past st (arrivalEv6 (.reject6 t.val p group e owe) t address sg6) st' := by
  refine ⟨?_, fun _ more added f member => ?_, ?_⟩
  · unfold Explained
    rw [(arrivalEv6_reading ..).1]
    cases owe with
    | none => exact fun unknown => quietError6_reasons (quiet rfl unknown)
    | some _ => trivial
  · have goes := owed_only (reject6_owed step) routed added f member
    refine ⟨t.val, .inr (by rw [arrivalEv6_time]; rfl), ?_⟩
    rw [(arrivalEv6_reading ..).2, ite_eq_left goes.1]
    exact goes.2
  · unfold Arrived
    rw [(arrivalEv6_reading ..).1, (arrivalEv6_reading ..).2]
    exact ⟨kept, stops⟩

/-- **A packet whose headers do not decode, or end at an AH or ESP, arrives.** It is dropped, with a reason for the
silence, or the ring of messages owed is full and IP leaves it, or it is answered, and the answer is accounted for. The
report is sent from an address held. -/
theorem native_v6_wrong_header_controlled {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6} {s : StackDriven.IpState R MB}
    {q : Whole.State} (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (admitted : s.host.now.val ≤ callTime now) (p : Slice U8) (mc : Bool)
    (decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (wrong : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let wide := hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)
    ∃ s', v6.arrive (ipMem R MB) s now link p = ok (.Done, s') ∧
      ((s' = s ∧ Whole.Step wide ipChoices q (.recv6 (wire p.val) mc .none) q ∧
        Silent6 wide q q.aged (wire p.val)) ∨
       (s' = s ∧ Addressed6 wide (wire p.val) ∧
        (∃ err, Stops6 (hostOf c e4 e6 g4 g6) (wire p.val) err) ∧
        s.host.icmp.count ≤ s.host.icmp.len ∧ LeftOwed (ipMem R MB) s.host now) ∨
       (∃ (drops : List StackBoundary.Frame) (qs : Whole.State),
        qs = { q with owed := qs.owed } ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
          (drops.map (Whole.Ev.outTooBig (callTime now))) qs ∧
        Whole.Step wide ipChoices qs (.recv6 (wire p.val) mc .none) qs ∧
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' qs ∧ s'.host.now.val = callTime now ∧
        redirOf s'.host = redirOf s.host ∧ Silent6 wide qs qs.aged (wire p.val)) ∨
       ∃ (drops : List StackBoundary.Frame) (qs : Whole.State) (owe : Option StackBoundary.Frame)
         (sg6 : Option U128) (err : Ipv6Error),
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
        ∀ {st st' : IpEvolvedState} {t : U64}, t.val = callTime now →
          st.hostConfig c₀ = hostOf c e4 e6 g4 g6 → st.routes4 = r4 → st.routes6 = r6 →
          st.q = qs → IpNativeStaticRoutes6Clean r6 q.paths →
          let ev := arrivalEv6 (.reject6 (callTime now) (wire p.val) (IpLayerV4.castOf link != .unicast) err owe)
            t (takenFor6 s.host (wire p.val)).v6 sg6
          IpNativeRoutedStep c₀ st ev st' → JudgedStep c₀ st ev st') := by
  dsimp only
  rcases native_v6_arrive_wrong inv now p mc decoded decode wrong with
    ⟨run, quiet, why⟩ | ⟨problem, err, named, long, version, accepted, reported, code, pointer, group, run⟩
  · exact ⟨s, run, .inl ⟨rfl, quiet, why.imp_right .inl⟩⟩
  obtain ⟨s', report, rest⟩ := native_v6_parameter_arrival_routed_taking
    inv now admitted p (if mc then .Multicast else .Unicast) problem err long version
    accepted reported code pointer group
  refine ⟨s', run.trans report, .inr (rest.imp (fun ⟨same, full, left⟩ => ⟨same, accepted, ⟨err, stops6_of_decode named reported pointer⟩, full, left⟩) ?_)⟩
  rintro ⟨drops, qs, owe, sg6, same, dropped, selected, reject, reached, ended, redirect, routed, unsent⟩
  have stops := stops6_of_decode (cfg := hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) named reported pointer
  by_cases silent : OverPadded6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)
  · obtain rfl : owe = none := reject6_unowed reject.1 (unknownOption6
        (decode6_error (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) decode wrong named).2.1 stops silent)
      fun _ _ same => by cases pointer.symm.trans same; exact UScalar.hBounds _
    have idle : ({ qs.owe qs.paths none with
        errors6 := qs.errors6 ++ ((none : Option StackBoundary.Frame).map (fun _ => callTime now)).toList } : Whole.State) = qs := by
      simp only [Whole.State.owe, Option.map_none, Option.toList_none, List.append_nil]
    dsimp only at reached
    rw [idle] at reached
    have unread := OverPadded6.not_read silent
    refine .inl ⟨drops, qs, same, dropped, recv6_silent ?_ ?_, reached, ended, redirect, .inl (.inr (.inr (.inr (.inl silent))))⟩
    · rintro protocol position ⟨-, -, ends⟩
      rcases unread with ⟨_, _, _, other⟩ | other <;> cases ends.symm.trans other
    · rintro position ⟨-, -, ⟨field, ends⟩, -⟩
      rcases unread with ⟨_, _, _, other⟩ | other <;> cases ends.symm.trans other
  refine .inr ⟨drops, qs, owe, sg6, err, same, dropped, selected, reject, reached, ended, redirect, ?_⟩
  intro st st' t clock host routes4 routes6 here clean
  rw [← clock]
  refine fun step => ⟨step, fun _ past => ?_⟩
  have refused : Refused6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) err :=
    refused6_of_stops decode wrong named stops accepted silent
  refine controlled_reject6 step (fun f owed => ⟨(routed f owed).version, ?_⟩) ?_ ?_ fun none_ _ => ?_
  · rw [host, routes4, routes6, here, same, clock]
    exact (routed f owed).firstHop inv.paths clean _
  · rw [host]
    exact refused.stops
  · rw [host, here, same]
    exact refused.not_dropped inv.loopback
  · rw [host, routes4, routes6, here, clock]
    exact unsent none_

#print axioms controlled_reject6
#print axioms native_v6_wrong_header_controlled

end StackGlue.Poll
