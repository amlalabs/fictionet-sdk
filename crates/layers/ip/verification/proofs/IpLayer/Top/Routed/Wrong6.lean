import IpLayer.Lemmas.V6.Arrive.V6Ends
import IpLayer.Lemmas.V6.Send.V6Parameter
import IpLayer.Top.OverPadded
import IpLayer.Top.OverPaddedReport
import IpLayer.Top.Refused6
import IpLayer.Top.Routed.AnswerLost6
import IpLayer.Top.Routed.Arrival6
import IpLayer.Top.Routed.Owing6
import IpLayer.Top.Routed.Room6
import IpLayer.Top.Routed.TakenHop6
import IpLayer.Top.Unreported6

/-! # An IPv6 packet with an error in its headers arrives

`arrive_wrong6`: a Parameter Problem is owed for it, or lost, or it is dropped, or the ring of owed messages has no room. An AH or
ESP header is such an error: this host does not recognize it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

open scoped Classical

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {p : Slice U8} {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}

/-- Such a packet reaches no upper layer, and no Fragment header when the host has no message for it. -/
theorem wrong_not_walked {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (well : WellFormed6 (wire p.val)) :
    let walk := walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val)) (byteAt (wire p.val) 6) 40 6 true
    (∀ protocol position, walk ≠ .upper protocol position) ∧
      (v6.problem_of decoded = ok none → ∀ position field, walk ≠ .fragment position field) := by
  intro walk
  cases decoded with
  | Ok header =>
    obtain ⟨protocol, at_, tail⟩ := ipsec header rfl
    obtain ⟨_, _, _, _, _, jumbo, ends⟩ := decode6_readback p header decode
    rw [tail] at ends
    obtain ⟨_, other⟩ := (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) well.2.2 jumbo well.1 well.2.1
      (decode6_option_limit p header decode)).ipsec _ _ ends
    exact ⟨fun _ _ same => (nomatch other.symm.trans same), fun _ _ _ same => (nomatch other.symm.trans same)⟩
  | Err refusal =>
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
    rw [decode, WP.spec_ok, ← wire_eq] at shown
    have refused : match (generalizing := false) refusal with
        | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 (wire p.val) = some q.val
        | _ => match Ipv6Walk.spec6 refusal with
          | some err => Ipv6HasError Ipv6Walk.C (wire p.val) err
          | none => False := by
      cases refusal <;> first | exact shown | exact shown.1
    exact ⟨refused_not_walked c e4 e6 g4 g6 _ well refusal refused, fun silent =>
      no_fragment_of_silent_refusal c e4 e6 g4 g6 _ refusal refused
        (Library.ok_inj ((IpEffect.problem_of_eq (.Err refusal)).symm.trans silent)) well⟩

variable {c₀ : Config} {h : Hosted} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- A packet too short for a destination is dropped, and the host takes no address in for it. -/
private theorem RoutedAt.short6 (at_ : RoutedAt mem c₀ h s' st)
    (clock : h.routes6 = [] ∧ s'.host.now = s.host.now ∨ s'.host.now = now)
    (redirect : redirOf s'.host = redirOf s.host) (idle : (hostIds s.host).Idle (hostIds s'.host)) {p : List UInt8}
    (group : Bool) (short : p.length < 40) :
    Answered6 mem c₀ h now s st (.recv6 p group .none) (st.takenFor6 c₀ now p) none st s' st := by
  have none_ : st.takenFor6 c₀ now p = {} := by
    unfold IpEvolvedState.takenFor6
    rw [show ((destination6 p).length == 16) = false by simp [destination6, slice]; omega]
    rfl
  have silent : Whole.Step (st.hostConfig c₀) ipChoices st.q (.recv6 p group .none) st.q :=
    recv6_silent (fun _ _ taken => absurd taken.1.1 (by omega)) fun _ fragment => absurd fragment.1.1 (by omega)
  rw [none_]
  exact {
    first := ⟨[], .idle .nil idle, List.forall_mem_nil _, clock.imp_left fun ⟨none_, same⟩ => ⟨none_, same, rfl, rfl, rfl⟩⟩
    step := ⟨⟨IpEvolvedStep.normal (by not_sets_host) st.q id silent, IpEvolvedEv.noEnd4 rfl⟩,
      .inl (.inl (.inl (.inl short))), .of_no_more le_rfl⟩
    left := at_, same := ⟨rfl, rfl, rfl, rfl⟩, redirect }

/-- What follows after such events is what follows from the state before them. -/
private theorem Quiet6.then_answered {s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (quiet : Quiet6 mem c₀ h now s1 st host q)
    {ev : Whole.Ev} {address : TakenAddress} {router : Option U128} {st0 st' : IpEvolvedState}
    (answered : Answered6 mem c₀ h now { s1 with host } { st with q } ev address router st0 s' st')
    (late : s'.host.now = now) (redirect : redirOf s1.host = redirOf s.host) (idle : (hostIds s.host).Idle (hostIds s1.host)) :
    Answered6 mem c₀ h now s st ev address router st0 s' st' := by
  obtain ⟨before, run, between, -⟩ := quiet.first
  obtain ⟨after, run', between', -⟩ := answered.first
  exact { answered with
    first := ⟨before ++ after, (run.after idle).append run', fun e member =>
      (List.mem_append.mp member).elim (between e) (between' e), .inr late⟩
    same := ⟨answered.same.1, answered.same.2.1.trans quiet.same.1, answered.same.2.2.1.trans quiet.same.2.1,
      answered.same.2.2.2.trans quiet.same.2.2⟩
    redirect := answered.redirect.trans (quiet.redirect.trans redirect) }

section Report

variable {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cast : fictionet_interface_packets.LinkCast}
  {problem : v6.Problem} {err : Ipv6Error} {owe : Option StackBoundary.Frame}

/-- The call writes the messages owed and the limits on errors. -/
theorem _root_.IpLayerV6.Parameter6.wrote {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {wide : HostConfig} {q left : Whole.State}
    {drops : List StackBoundary.Frame} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (made : Parameter6 mem c e4 e6 r4 r6 g4 g6 wide { s with host } q now cast p problem err host' owe ring left drops) :
    host' = withOwed host (hostOwed host') := by
  have frame : v6.parameter mem host now cast p problem =
      Std.bind (v6.parameter mem host now cast p problem) (fun r => ok (withOwedSameLimit4 { host with now := r.now } r)) := by
    unfold v6.parameter
    frame_steps closing (v6_report_same_limit4 _ _ _ _ _ _)
  rw [made.run, bind_ok, made.core.now_eq] at frame
  exact (Library.ok_inj frame).trans (by
    simp only [withOwedSameLimit4, withOwed, made.core.limit4])

/-- The host reports the error, or has a reason to owe no message, by one event of the rules. -/
private theorem _root_.IpLayerV6.Parameter6.answered {s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {destination : U128}
    {drops : List StackBoundary.Frame} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (at_ : RoutedAt mem c₀ h { s1 with host := { host with icmp := ring } } st) (clock : host.now = now) (redirect : redirOf host = redirOf s.host)
    (idle : (hostIds s.host).Idle (hostIds host)) (to_ : destination6 (wire p.val) = natBytes 16 destination.val)
    (made : Parameter6 mem h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6
      (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) { s1 with host } st.q now cast p problem err host' owe
        ring st.q drops)
    (refused : Refused6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val) err) :
    ∃ st', Answered6 mem c₀ h now s st (.reject6 now.val (wire p.val) (cast != .Unicast) err owe)
      (st.takenFor6 c₀ now (wire p.val)) none st { s1 with host := host' } st' := by
  refine made.toOwing6.answered made.wrote at_ clock redirect idle to_
    (by not_sets_host) id rfl rfl made.step ?_
  unfold Reasoned6
  rw [routedEv_rule, at_.host, at_.routes4, at_.routes6]
  simp only [routedEv_seen]
  have told := And.intro (show ¬ Dropped6 _ st.q.loopback _ by rw [at_.inv.loopback]; exact refused.not_dropped rfl)
    refused.stops
  cases owe with
  | none => exact ⟨told, fun _ => made.quiet rfl⟩
  | some _ => exact told

end Report

/-- No upper layer reads a packet the rules drop for its options, and it is no fragment. -/
theorem OverPadded6.unread {cfg : HostConfig} {b : List UInt8} (over : OverPadded6 cfg b) :
    (∀ protocol position, ¬ Accepted6 cfg b protocol position) ∧ ∀ position, ¬ Frag6Input cfg b position := by
  have unread := OverPadded6.not_read over
  refine ⟨fun _ _ taken => ?_, fun _ fragment => ?_⟩
  · rcases unread with ⟨_, _, _, other⟩ | other <;> cases taken.2.2.symm.trans other
  · obtain ⟨_, walk⟩ := fragment.2.2.1
    rcases unread with ⟨_, _, _, other⟩ | other <;> cases walk.symm.trans other

/-- **An IPv6 packet with an error in its headers arrives.** The error is the packet's own, and the event says what is
owed for it, or that the message about it is lost; or the packet is dropped, with a reason of the rules; or the ring of owed messages has no room. -/
theorem arrive_wrong6 (at_ : RoutedAt mem c₀ h s st)
    (now : U64) (forward : s.host.now.val ≤ (callNow now).val) (p : Slice U8) (group : Bool)
    {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    ∃ s', (ipCompletionNativeLayer mem).arrive s now (.Packet (.Ipv6 p group)) = ok (.Done, s') ∧
      let taken := st.takenFor6 c₀ (callNow now) (wire p.val)
      ((∃ st0 st' ev, Answered6 mem c₀ h (callNow now) s st ev taken none st0 s' st' ∧
          (ev = .recv6 (wire p.val) group .none ∨
            (∃ err owe, Ipv6HasError (protocolConfig6 (st.hostConfig c₀)) (wire p.val) err ∧
              ev = .reject6 (callNow now).val (wire p.val) group err owe) ∨
            ∃ no, ev = .refused (.answer (.input (.ipv6 (wire p.val) group))) no)) ∨
        ∃ st', Unanswered6 mem c₀ h (callNow now) s st s' st'
          (∃ err, Stops6 (hostConfigTaking (st.hostConfig c₀) taken) (wire p.val) err)) := by
  have again : callNow (callNow now) = callNow now := UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
  have cast : ((if group then .Multicast else .Unicast : fictionet_interface_packets.LinkCast) != .Unicast) = group := by
    cases group <;> simp
  obtain ⟨s1, at1, clock, reached, redirect, idle, waits, called⟩ := at_.arrive6 forward p group
  rw [called]
  obtain ⟨answer, posed, said⟩ := ok_of_spec
    (problemOf_report h.config h.addresses4 h.addresses6 h.groups4 h.groups6 p decoded decode)
  obtain ⟨found, ends, read⟩ := ok_of_spec (v6_ends_spec p decoded decode)
  cases found with
  | none =>
    refine ⟨s1, v6_arrive_headless decode ends, .inl ?_⟩
    by_cases long : 40 ≤ (wire p.val).length
    swap
    · exact ⟨st, st, _, at1.short6 clock redirect idle group (by omega), .inl rfl⟩
    have to_ : destination6 (wire p.val) = natBytes 16 (⟨BitVec.ofNat 128 (v6Dst (wire p.val))⟩ : U128).val := by
      rw [destination6_eq _ long]
      exact congrArg _ (Nat.mod_eq_of_lt (IpLayerWire.beNat_lt _ 24 16)).symm
    obtain ⟨st0, answered⟩ := at1.silent6 clock redirect idle group to_
      (fun _ => recv6_silent (fun _ _ taken => read ⟨taken.1.1, taken.1.2.1⟩) fun _ fragment =>
        absurd ⟨fragment.1.1, fragment.1.2.1⟩ read)
      (.inl (.inr (.inl ⟨by omega, fun version => read ⟨long, version⟩⟩)))
    exact ⟨st0, st0, _, answered, .inl rfl⟩
  | some found =>
  obtain ⟨source, destination⟩ := found
  obtain ⟨long, version, from_, to_⟩ := read
  have there : destination6 (wire p.val) = natBytes 16 destination.val := by rw [destination6_eq _ long, to_]
  obtain ⟨good, ours, sends, mine, meant⟩ := at1.inv.ends6 long from_ to_
  rw [← at1.taken6 (clock.imp_left And.left) there] at meant
  by_cases both : good = true ∧ ours = true
  case neg =>
    have foreign := mt meant.mp both
    obtain ⟨st0, answered⟩ := at1.silent6 clock redirect idle group there
      (fun _ => recv6_silent (fun _ _ taken => foreign taken.2.1) fun _ fragment => absurd fragment.2.1 foreign)
      (.inl (.inr (.inr (.inl (.inl foreign)))))
    exact ⟨s1, v6_arrive_foreign decode ends sends fun yes => by
      rw [mine, Bool.eq_false_iff.mpr fun is => both ⟨yes, is⟩], .inl ⟨st0, st0, _, answered, .inl rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := both
  have addressed := meant.mpr ⟨rfl, rfl⟩
  rw [v6_arrive_wrong decode ipsec ends sends mine posed]
  cases answer with
  | none =>
    obtain ⟨st0, answered⟩ := at1.silent6 clock redirect idle group there
      (fun _ => recv6_silent
        (fun _ _ taken => (wrong_not_walked decode ipsec taken.1).1 _ _ (accepted6_taking.mp taken).2.2)
        fun position ⟨well, _, ⟨field, walk⟩, _⟩ => by
          rw [walkFrom_taking] at walk
          exact ((wrong_not_walked decode ipsec well).2 posed position field walk).elim)
      ((quiet_error6 decode ipsec posed).imp_right fun ⟨err, _, stops, allowed, other⟩ => ⟨err, stops, allowed _, other⟩)
    exact ⟨s1, rfl, .inl ⟨st0, st0, _, answered, .inl rfl⟩⟩
  | some problem =>
  obtain ⟨err, has, code, report, groups, named, -⟩ := said
  have stops := stops6_of_decode (cfg := hostConfigTaking h.host (st.takenFor6 c₀ (callNow now) (wire p.val))) named has report
  rcases at1.makes_room again reached (fun host => ok (fictionet_core.layer.Arrival.Done, { s1 with host })) (fun time host => do
      let host' ← v6.parameter mem host time (if group then .Multicast else .Unicast) p problem
      ok (fictionet_core.layer.Arrival.Done, { s1 with host := host' })) with
    ⟨host, q, quiet, time, aged, room, run⟩ | ⟨host, q, quiet, full, still, late, run⟩
  case inr =>
    exact ⟨_, run, .inr ⟨_, quiet.waits redirect idle
      (late.elim (fun same => clock.imp (fun stays => ⟨stays.1, same.trans stays.2⟩) same.trans) .inr) full (waits still)
      ⟨err, by rw [at_.host]; exact stops⟩⟩⟩
  have at2 := quiet.left
  have taken : ({ st with q } : IpEvolvedState).takenFor6 c₀ (callNow now) (wire p.val) =
      st.takenFor6 c₀ (callNow now) (wire p.val) :=
    quiet.taken at1 _ _
  have retained {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State}
      {drops : List StackBoundary.Frame}
      (prefix_ : ReportPrefix mem h.host host q (callNow now) (callNow now).val ring left drops) :
      left = q ∧ drops = [] := by
    have checked := prefix_.room_made at2.inv time.symm
    have empty : drops = [] := by
      by_contra some_
      exact (Nat.not_le_of_lt room) (checked.full some_)
    have order := prefix_.went
    rw [empty] at order
    replace order := order.owed_of_nil
    exact ⟨prefix_.state.trans (by rw [← order]), empty⟩
  obtain ⟨host', ring, left, drops, ends⟩ := v6_parameter_routed mem _ _ _ _ _ _ _ _ q (callNow now)
      (if group then .Multicast else .Unicast) p problem err at2.inv (congrArg _ time.symm) (by simpa [wire_length] using long) version
      addressed has code report groups
  rcases ends with ⟨owe, made⟩ | ⟨_, _, prefix_, full, -⟩ | ⟨no, called, _, short, lost⟩
  · -- The memory had the octets, or none were asked for.
    obtain ⟨same, none_⟩ := retained made.prefix_
    subst left
    subst drops
    replace at2 : RoutedAt mem c₀ h { s1 with host := { host with icmp := ring } } { st with q } :=
      { at2 with inv := made.prefix_.routed_inv at2.inv }
    rw [← taken] at made addressed stops ⊢
    refine ⟨_, run.trans (by rw [made.run, bind_ok]), .inl ?_⟩
    by_cases over : OverPadded6 (hostConfigTaking h.host (IpEvolvedState.takenFor6 c₀ { st with q } (callNow now) (wire p.val)))
        (wire p.val)
    · -- The rules drop it in silence, and the host owes no message about its unknown option.
      obtain rfl : owe = none := reject6_unowed made.step.1
        (unknownOption6 (decode6_error (c := h.config) (e4 := h.addresses4) (e6 := h.addresses6) (g4 := h.groups4)
          (g6 := h.groups6) decode ipsec named).2.1 stops over)
        fun _ _ same => by cases report.symm.trans same; exact UScalar.hBounds _
      have at3 : RoutedAt mem c₀ h { s1 with host := host' } { st with q } := by
        simpa [Whole.State.owe] using made.toOwing6.at_ (s := s1) (host := { host with icmp := ring }) made.wrote at2 time
      obtain ⟨st0, answered⟩ := at3.silent6 (s := { s1 with host }) (.inr (made.core.now_eq.trans time))
        (hostSameCore_redirOf made.core :) (hostIds_idle made.core.ident4 (congrArg _ made.core.now_eq).ge) group there
        (fun _ => recv6_silent (OverPadded6.unread over).1 fun _ fragment => absurd fragment
          ((OverPadded6.unread over).2 _))
        (.inl (.inr (.inr (.inr (.inl over)))))
      exact ⟨st0, st0, _, quiet.then_answered answered (made.core.now_eq.trans time) redirect idle, .inl rfl⟩
    · obtain ⟨st', answered⟩ := made.answered (s := { s1 with host }) at2 time rfl (.refl _) there
        (refused6_of_stops decode ipsec named stops addressed over)
      rw [cast] at answered
      exact ⟨_, st', _, quiet.then_answered answered (made.core.now_eq.trans time) redirect idle,
        .inr (.inl ⟨err, owe, by rw [at_.host]; exact has, rfl⟩)⟩
  · have inv := prefix_.routed_inv at2.inv
    rw [(retained prefix_).1] at inv
    exact absurd full (Nat.not_le_of_lt (inv.room_iff.mp room))
  · obtain ⟨rfl, rfl⟩ := retained lost.prefix_
    exact ⟨_, run.trans (by rw [called, bind_ok]), .inl ⟨_, _, _, quiet.loses at1 redirect idle (.inr time) group there
      (fun _ => aged.symm) (.inr ⟨err, stops⟩) (by simpa [wire_length] using short) lost, .inr (.inr ⟨no, rfl⟩)⟩⟩

end IpLayerTop
