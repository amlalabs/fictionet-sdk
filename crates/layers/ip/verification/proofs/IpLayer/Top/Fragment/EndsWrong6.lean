import IpLayer.Top.Fragment.Ends6
import IpLayer.Top.Routed.Wrong6

/-! # The packet put together from fragments has an error in its headers

As in `arrive_wrong6`, a Parameter Problem is owed for it, or it is dropped, or the ring of owed messages is full. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {now : U64} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {stx sty : IpEvolvedState}
  {k : Key} {entry : Reassembly} {made : Slice U8} {cast : fictionet_interface_packets.LinkCast} {destination : U128}
  {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}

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
      (congrArg _ clock.symm) long version addressed has code report groups with ⟨host, owe, told⟩ | ⟨run, full⟩
  swap
  · obtain ⟨-, -, -, -, key, -⟩ := id done
    refine ⟨_, run, held.dropped at_ (.start at_) clock aged to_ key
      (.inr ⟨_, _, done, addressed, ?_, .inr ⟨err, stops⟩⟩)⟩
    rw [at_.inv.ringFrozen, at_.inv.owed.frames_len]
    exact full.ge
  have redirect := hostSameCore_redirOf told.core
  have ids : hostIds host = hostIds s.host := hostIds_same told.core.ident4 told.core.now_eq
  have left := told.at_ told.wrote at_ clock
  by_cases over : OverPadded6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val)
  · -- The rules drop it in silence, and the host owes no message about its unknown option.
    obtain rfl : owe = none := reject6_unowed told.step.1
      (unknownOption6 (decode6_error (c := h.config) (e4 := h.addresses4) (e6 := h.addresses6) (g4 := h.groups4)
        (g6 := h.groups6) decode ipsec named).2.1 stops over)
      fun _ _ same => by cases report.symm.trans same; exact UScalar.hBounds _
    obtain ⟨es, st', last, same, routes, six, moved, time⟩ := held.silent (s := { s with host })
      (by simpa [Whole.State.owe] using left) (told.core.now_eq.trans clock) aged done to_
      (OverPadded6.unread over).1 (OverPadded6.unread over).2 (.inl (.inr (.inr (.inr (.inl over)))))
    exact ⟨host, told.run, es, st', by rw [← ids]; exact last, same, routes, six, moved.trans redirect, time⟩
  have refused := refused6_of_stops decode ipsec named stops addressed over
  refine ⟨host, told.run, held.ends at_ (.start at_) aged to_
    (ev := .completeReasmReject6 now.val k (wire made.val) (cast != .Unicast) err owe) (router := none) nofun
    (by not_sets_host) id rfl rfl rfl (fun qx with_ => ?_) (fun qx with_ host_ => ?_) (fun more owed => ?_)
    left redirect (told.core.now_eq.trans clock) ids rfl rfl⟩
  · obtain ⟨n, z, body, code, key, live, fits, finished, bytes, ecn, same, group⟩ := done
    refine ⟨entry, n, z, body, code, with_.mem, key, live, fits, finished, bytes, ecn, same, group, ?_, ?_⟩
    · rw [with_.state_eq]; exact told.step.1
    · exact congrArg (fun q : Whole.State => { q.owe q.paths owe with
        errors6 := q.errors6 ++ (owe.map fun _ => now.val).toList }) with_.released.symm
  · have wrong := And.intro (show ¬ Dropped6 _ sty.q.loopback _ by rw [at_.inv.loopback]; exact refused.not_dropped rfl)
      stops
    unfold Reasoned6
    cases owe <;> dsimp only [IpNativeRoutedEv.rule, Told6] <;> rw [host_, with_.state_eq]
    · exact ⟨wrong, fun _ => by rw [at_.routes4, at_.routes6]; exact told.quiet rfl⟩
    · exact wrong
  · cases List.append_cancel_left owed
    exact told.goes at_

end IpLayerTop
