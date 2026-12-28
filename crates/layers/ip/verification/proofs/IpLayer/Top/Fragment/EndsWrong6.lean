import IpLayer.Top.Fragment.Ends6
import IpLayer.Top.Routed.Wrong6
import IpLayer.Top.Routed.ReportPrefixRun

/-! # The packet put together from fragments has an error in its headers

As in `arrive_wrong6`, a Parameter Problem is owed for it, or it is dropped, or the ring of owed messages is full. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {now : U64} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {stx sty : IpEvolvedState}
  {k : Key} {entry : Reassembly} {made : Slice U8} {cast : fictionet_interface_packets.LinkCast} {destination : U128}
  {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}

private theorem reportQuiet (at_ : RoutedAt mem c₀ h s sty) (clock : s.host.now = now)
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {drops : List StackBoundary.Frame}
    (prefix_ : ReportPrefix mem h.host s.host sty.q now now.val ring left drops) :
    Quiet6 mem c₀ h now s sty { s.host with icmp := ring } left := by
  have same := prefix_.state
  refine ⟨?_, ⟨_, at_.report_prefix prefix_, ?_, .inr clock⟩, rfl, .refl _, ?_⟩
  · have inv := prefix_.routed_inv at_.inv
    rw [same] at inv ⊢
    exact at_.with_host inv rfl
  · intro e member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    rfl
  · rw [same]
    exact ⟨rfl, rfl, rfl⟩

open scoped Classical in
/-- **The host calls for a Parameter Problem about the packet.** -/
theorem HeldAt.wrong (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty) (clock : s.host.now = now)
    (aged : sty.q.aged = now.val) (done : Completes6 k entry (wire made.val) (cast != .Unicast))
    (long : 40 ≤ made.length) (version : v6Version (wire made.val) = 6)
    (to_ : destination6 (wire made.val) = natBytes 16 destination.val)
    (addressed : Addressed6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val))
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes made = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) {problem : v6.Problem}
    (posed : v6.problem_of decoded = ok (some problem)) :
    ∃ host, v6.parameter mem s.host now cast made problem = ok host ∧
      Ended6 mem c₀ h now (sty.takenFor6 c₀ now (wire made.val)) stx sty s { s with host } := by
  obtain ⟨answer, again, said⟩ := ok_of_spec
    (problemOf_report h.config h.addresses4 h.addresses6 h.groups4 h.groups6 made decoded decode)
  cases Library.ok_inj (posed.symm.trans again)
  obtain ⟨err, has, code, report, groups, named, -⟩ := said
  have stops := stops6_of_decode (cfg := hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val)))
    named has report
  rcases v6_parameter_routed mem _ _ _ _ _ _ _ _ sty.q now cast made problem err at_.inv
      (congrArg _ clock.symm) long version addressed has code report groups with
    ⟨host, owe, left, drops, told⟩ | ⟨ring, left, drops, run, prefix_, full⟩
  swap
  · have quiet := reportQuiet at_ clock prefix_
    have at_now : left.aged = now.val := by rw [prefix_.state]; exact aged
    obtain ⟨-, -, -, -, key, -⟩ := id done
    refine ⟨_, run, held.dropped at_ quiet clock at_now to_ key
      (.inr ⟨_, _, done, addressed, ?_, .inr ⟨err, stops⟩⟩)⟩
    rw [quiet.left.inv.ringFrozen, quiet.left.inv.messages]
    exact full.ge
  obtain ⟨ring, prefix_⟩ := told.prefix_
  have quiet := reportQuiet at_ clock prefix_
  have at_now : left.aged = now.val := by rw [prefix_.state]; exact aged
  have redirect := hostSameCore_redirOf told.core
  have ids : hostIds host = hostIds s.host := hostIds_same told.core.ident4 told.core.now_eq
  have owing : Owing6 mem h.config h.addresses6 h.routes6
      { s with host := { s.host with icmp := ring } } left now host owe := {
    told.toOwing6 with
    core := { told.core with icmp_count := told.core.icmp_count.trans prefix_.count.symm }
    size := told.size.trans prefix_.size.symm }
  have related := owing.at_ (s := s) (host := { s.host with icmp := ring }) told.wrote quiet.left clock
  by_cases over : OverPadded6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val)
  · obtain rfl : owe = none := reject6_unowed told.step.1
      (unknownOption6 (decode6_error (c := h.config) (e4 := h.addresses4) (e6 := h.addresses6) (g4 := h.groups4)
        (g6 := h.groups6) decode ipsec named).2.1 stops over)
      fun _ _ same => by cases report.symm.trans same; exact UScalar.hBounds _
    refine ⟨host, told.run, held.ends at_ quiet at_now to_
      (ev := .completeReasm6 k (wire made.val) (cast != .Unicast) .none) (router := none) nofun
      (by not_sets_host) id rfl trivial rfl (fun _ with_ => takenStep_of_plain rfl (done.dropped with_
        (fun ⟨protocol, position, accepted, _⟩ => (OverPadded6.unread over).1 protocol position accepted)
        (fun ⟨position, accepted⟩ => (OverPadded6.unread over).1 58 position accepted)
        (fun position input => ((OverPadded6.unread over).2 position input).elim)))
      (fun qx with_ host_ => ?_) (fun _ owed => none_owed owed)
      (by simpa [Whole.State.owe] using related) redirect (told.core.now_eq.trans clock) ids rfl rfl⟩
    unfold Reasoned6
    dsimp only [IpNativeRoutedEv.rule]
    rw [host_, show released qx k = left from with_.released]
    exact .inl (.inl (.inr (.inr (.inr (.inl over)))))
  have refused := refused6_of_stops decode ipsec named stops addressed over
  refine ⟨host, told.run, held.ends at_ quiet at_now to_
    (ev := .completeReasmReject6 now.val k (wire made.val) (cast != .Unicast) err owe) (router := none) nofun
    (by not_sets_host) id rfl rfl rfl (fun qx with_ => ?_) (fun qx with_ host_ => ?_) (fun more owed => ?_)
    related redirect (told.core.now_eq.trans clock) ids rfl rfl⟩
  · obtain ⟨n, z, body, code, key, live, fits, finished, bytes, ecn, same, group⟩ := done
    refine ⟨entry, n, z, body, code, with_.mem, key, live, fits, finished, bytes, ecn, same, group, ?_, ?_⟩
    · rw [with_.state_eq]; exact told.step.1
    · exact congrArg (fun q : Whole.State => { q.owe q.paths owe with
        errors6 := q.errors6 ++ (owe.map fun _ => now.val).toList }) with_.released.symm
  · have wrong := And.intro (show ¬ Dropped6 _ left.loopback _ by rw [quiet.left.inv.loopback]; exact refused.not_dropped rfl)
      stops
    unfold Reasoned6
    cases owe <;> dsimp only [IpNativeRoutedEv.rule, Told6] <;> rw [host_, with_.state_eq]
    · exact ⟨wrong, fun _ => by rw [at_.routes4, at_.routes6]; exact told.quiet rfl⟩
    · exact wrong
  · cases List.append_cancel_left owed
    exact owing.goes quiet.left

end IpLayerTop
