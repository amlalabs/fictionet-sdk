import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Waits
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Quiet
import StackProofs.Top.Glue.PollAnyIpV6ArrivalIcmp
import StackProofs.Top.Glue.PollNativeDropped6
import StackProofs.Top.Glue.PollNativeEcho6
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6IcmpBody
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude

/-! Full routed native whole IPv6 ICMP arrival and quoted-error refusal. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Quiet-tail whole ICMPv6 packet arrival. -/
theorem IpNativeUnifiedAt.arrive_v6_icmp_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l₀ : List IpNativeRoutedEv}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
  let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let b : fictionet_interface_packets.ToIp (Slice U8) := .Packet packet
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have castRead : (castOf link != .unicast) = mc := by cases mc <;> rfl
  have clock : r.clock l now = t := by
    change max (callTime now) (r.latest l) = t
    rw [← atSt.now_eq]
    exact Nat.max_eq_left admitted
  have callClock : callTime (callNow now) = t := by
    simpa only [callNow_val, callTime, t] using
      congrArg (fun value : U64 => value.val) (callNow_callNow now)
  obtain ⟨s1, q1, pre, prelude⟩ := atSt.v6_arrival_prelude now admitted
  let st1 := { st with q := q1 }
  have configAt {q' : Whole.State} {s' : StackDriven.IpState R MB}
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q') :
      ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv.loopback inv.timeout4
  have preSix : ∀ e ∈ pre, e.PreservesSix := by
    rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
      simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
  have admit1 : s1.host.now.val ≤ callTime (callNow now) := by rw [callClock]; exact prelude.admitted
  let address := (takenFor6 s1.host (wire p.val)).v6
  have takenHere : TakenAt6 st1 (hostOf c e4 e6 st.groups4 st.groups6) e6 s1.host.now address :=
    takenAt6_packet prelude.inv (by rw [atSt.cfgBase]) atSt.routes6Eq _
  by_cases acceptedHere :
      Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) (wire p.val)
  swap
  · obtain ⟨run, step, dropped⟩ := native_v6_dropped prelude.inv (callNow now) p mc (.inl acceptedHere)
    exact (atSt.arrive_v6_quiet_tail htail now p mc admitted prelude run step (.inl dropped)).arrives
  obtain ⟨a, next, native, outcome⟩ := native_v6_arrive_icmp prelude.inv (callNow now) admit1 p mc header
    offset decode tail bound acceptedHere
  have actual : (ipTakes R MB).arrive s now b = ok (a, { s1 with host := next }) :=
    prelude.arrive p mc native
  rcases outcome with ⟨finished, unchanged, left⟩ | nativeDelivery
  · have leftOriginal := prelude.leftOwed left
    have accepted : Accepted6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val))
        (wire p.val) 58 offset.val := by
      obtain ⟨wf, _, _, _, _, jumbo, walked⟩ := native_v6_decode_ok_readback p header decode
      rw [tail] at walked
      exact accepted6_taking.2 ⟨wf, acceptedHere, (walkChain_to_walkFrom c e4 e6 st.groups4 st.groups6 (wire p.val) wf.2.2 jumbo wf.1 wf.2.1
        (native_v6_decode_ok_option_limit p header decode)).upper _ _ walked⟩
    have done : (ipTakes R MB).arrive s now b = ok (.Done, s1) := by
      rw [finished, unchanged] at actual
      exact actual
    obtain ⟨related, atTime, onTime⟩ :=
      atSt.arrive_routed_onTime (xs := [.offered b]) now packet done prelude.run
        prelude.inv prelude.redirect prelude.routes prelude.reasm
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        prelude.clock prelude.aged (by rw [clock]; exact prelude.timed) (about := .inl prelude.unjudged)
    refine ⟨.Done, _, done, trivial, .inr ⟨rfl, atSt.waiting_of_leftOwed now admitted leftOriginal,
      pre, atSt.v6_control_waits prelude (p := wire p.val) related.runsInit ?_,
      ⟨⟨c, e4, e6, r4, r6, _, related⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preSix e he)⟩,
      atTime, onTime⟩⟩
    simpa [b, packet, RfcFormIpReading.ipReading, Whole.controlOnly, ipWire_eq_ev] using
      (show (∃ pos, Accepted6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val))
            (wire p.val) 58 pos) ∨
          (∃ e, Ipv6HasError (protocolConfig6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host
            (wire p.val))) (wire p.val) e) from Or.inl ⟨offset.val, accepted⟩)
  · obtain ⟨delivery, redirect⟩ := nativeDelivery
    let post := delivery.checked
    let s' : StackDriven.IpState R MB := { s1 with host := post.host }
    let q2 := delivery.qDrop
    let q3 := delivery.qAge
    let q4 : Whole.State := { q3 with owed := q3.owed ++ post.owe, sent6Frag := post.fragments }
    let st2 := { st with q := q2 }
    let st3 := { st with q := q3 }
    let dropEvents : List IpNativeRoutedEv := (delivery.drops.map (Whole.Ev.outTooBig t)).map (fun e => .evolved (.normal e))
    let age : IpNativeRoutedEv := .evolved (.normal (.age t delivery.k4 delivery.k6))
    let controlEvent : Whole.Ev := .icmp6 t (wire p.val) mc post.out post.action post.owe
    let ev : IpNativeRoutedEv := arrivalEv6 controlEvent (callNow now) address post.sg6
    have nowVal : (callNow now).val = t := by rw [callNow_val]; rfl
    have evBelow : ipNativeRoutedBelow c₀ ev = _ := arrivalEv6_below _ _ _ _
    have evAbove : ipNativeRoutedAbove c₀ ev = _ := arrivalEv6_above _ _ _ _
    have evUp : ipNativeRoutedUp c₀ ev = _ := arrivalEv6_up _ _ _ _
    have evDown : ipNativeRoutedDown c₀ ev = _ := arrivalEv6_down _ _ _ _
    have evTime : ipNativeRoutedTime c₀ ev = some t := arrivalEv6_time _ _ _ _
    let es := pre ++ (dropEvents ++ [age, ev])
    have ran : (ipTakes R MB).arrive s now b = ok (post.arrived, s') := by
      have pair : (a, { s1 with host := next }) = (post.arrived, s') :=
        Prod.ext delivery.result.1 (congrArg (fun value : StackHost R MB => { s1 with host := value }) delivery.result.2)
      exact actual.trans (congrArg ok pair)
    have finalInv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q4 := by
      have same : { delivery.ticked with host := post.host } = s' :=
        congrArg (fun ip : StackDriven.IpState R MB => { ip with host := post.host }) delivery.tickHost
      exact same ▸ post.inv
    have timeEq : delivery.clock.val = t := delivery.clockTime.trans callClock
    have actualClock : s'.host.now.val = t := by
      change post.host.now.val = t
      rw [post.clock, delivery.tickClock]
      exact timeEq
    have dropped : Machines.Rfc.Runs (· = st1) (IpNativeRoutedStep c₀) dropEvents st2 :=
      runs_native_normal_to_routed (configAt prelude.inv)
        (by simpa only [callClock] using delivery.dropRuns)
        (by intro e member; obtain ⟨f, _, rfl⟩ := List.mem_map.mp member; simp [Whole.Ev.Reconfig])
        (by intro e member; obtain ⟨f, _, rfl⟩ := List.mem_map.mp member; simp [Whole.Ev.SetsHost])
        (by intro e member; obtain ⟨f, _, rfl⟩ := List.mem_map.mp member; rfl)
    have appendDrops := runs_append_list prelude.run dropped
    have dropSix : q2.six = q1.six := by
      have same := congrArg Whole.State.six delivery.dropShape
      exact same
    have cfg2 : st2.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      exact (IpEvolvedState.hostConfig_of_now dropSix (by have same := congrArg Whole.State.loopback delivery.dropShape; exact same)
        (by have same := congrArg Whole.State.timeout4 delivery.dropShape; exact same)
        (by have same := congrArg Whole.State.gateway4 delivery.dropShape; exact same)).trans (configAt prelude.inv)
    have agedRuns : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀)
        ((pre ++ dropEvents) ++ [age]) st3 := by
      refine .snoc appendDrops ⟨(IpEvolvedStep.normal id q3 (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
      change Whole.Step (st2.hostConfig c₀) ipChoices q2 (.age t delivery.k4 delivery.k6) q3
      rw [cfg2]
      simpa only [callClock] using delivery.ageStep
    have ageSix : q3.six = q2.six := by
      have same := congrArg Whole.State.six delivery.ageShape
      exact same
    have cfg3 : st3.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      exact (IpEvolvedState.hostConfig_of_now ageSix (by have same := congrArg Whole.State.loopback delivery.ageShape; exact same)
        (by have same := congrArg Whole.State.timeout4 delivery.ageShape; exact same)
        (by have same := congrArg Whole.State.gateway4 delivery.ageShape; exact same)).trans cfg2
    have checkedStep : IpNativeRoutedStep c₀ st3 ev { st with q := q4 } := by
      refine arrivalEv6_step (st := st) (q := q3) (q' := q4) cfg3 (by simp [controlEvent, Whole.Ev.Reconfig])
        (.inr (congrArg some nowVal.symm)) (fun _ => congrArg some nowVal.symm) (fun d named => ?_)
        (fun gw selection => ?_) ?_
      · have moved : s1.host.now = callNow now := UScalar.eq_of_val_eq
          ((prelude.routed (takenFor6_routes (p := wire p.val) (by
            change address.isSome = true; rw [named]; rfl))).trans nowVal.symm)
        rw [← moved]
        exact (takenHere.of_same (st' := st3) rfl rfl
          (congrArg Whole.Six.held (ageSix.trans dropSix))).takes d named
      · rw [atSt.routes6Eq, nowVal, ← timeEq, ← delivery.tickClock]
        exact post.selected gw selection
      · have checked := post.step
        rw [castRead, timeEq] at checked
        exact checked
    have accounted : JudgedStep c₀ st3 ev { st with q := q4 } := by
      refine ⟨checkedStep, fun _ past => ?_⟩
      by_cases echo : IpLayerAcceptance.Runs.EchoRequest6
          (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) { v6 := address }) (wire p.val)
      · have clean3 : IpNativeStaticRoutes6Clean r6 q3.paths := atSt.clean6.of_same_routes (by
          change delivery.qAge.paths.routes = _
          rw [delivery.ageShape]
          change delivery.qDrop.paths.routes = _
          rw [delivery.dropShape]
          exact prelude.routes)
        have aged3 : q3.aged = delivery.ticked.host.now.val := by
          change delivery.qAge.aged = _
          rw [delivery.ageShape, delivery.tickClock, delivery.clockTime]
        have answered := echo6_accounted (st := st) (mc := mc) (t := callNow now) (st' := { st with q := q4 }) past
          delivery.before post cfg3 atSt.routes4Eq atSt.routes6Eq aged3 clean3
          takenHere.fits echo
        rw [timeEq] at answered
        exact answered checkedStep
      · refine (icmp6_not_echo_accounted past checkedStep (by rwa [cfg3]) ?_).2
        rw [← (native_v6_decode_ok_readback p header decode).2.1]
        have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
        omega
    have dropsPlain : dropEvents.all unjudged = true := by
      simp only [dropEvents, List.all_map, List.all_eq_true]
      exact fun _ _ => rfl
    have judged : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q4 } := by
      rw [show es = ((pre ++ dropEvents) ++ [age]) ++ [ev] by simp [es, List.append_assoc]]
      exact (runs_judged agedRuns (by
        rw [List.all_append, List.all_append, prelude.unjudged, dropsPlain]; rfl)).snoc accounted
    have runs := steps_of_judged judged
    have quietArrival : post.arrived ≠ .Held ∧ ∀ datum, post.arrived ≠ .Refused datum := by
      constructor
      · intro impossible
        have read := post.readout
        rw [impossible] at read
        exact read
      · intro datum impossible
        have read := post.readout
        rw [impossible] at read
        exact read
    have noTransport (proto : Nat) (record : Received) : post.out ≠ .transport proto record := by
      intro impossible
      obtain ⟨_, _, _, facts⟩ := Whole.step_icmp6_facts post.step
      have upper := facts.upward
      rw [impossible] at upper
      cases actionEq : post.action <;> simp [actionEq, RecvIcmp6] at upper
    have upRead : List.Forall₂ RfcFormIpReading.ipReading.up
        (ups ((.below b :: answer post.arrived) : List IpEv)) ([ev].flatMap (ipNativeRoutedUp c₀)) := by
      have read := post.readout
      cases aEq : post.arrived with
      | Done =>
        rw [aEq] at read
        rw [List.flatMap_singleton, evUp]
        simp [controlEvent, read, answer, ups, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps]
      | Up u =>
        rw [aEq] at read
        cases outEq : post.out with
        | none =>
          rw [outEq] at read
          cases u with
          | ProbeDue _ _ => exact False.elim read
          | Upward upper => cases upper <;> exact False.elim read
        | transport protocol record => exact False.elim (noTransport protocol record outEq)
        | error protocol record =>
          rw [outEq] at read
          have obs : List.Forall₂ RfcFormIpReading.ipReading.up [.record u] [.upward (.error protocol record)] :=
            .cons (readUp6_to_reading u _ read) .nil
          change List.Forall₂ RfcFormIpReading.ipReading.up [.record u] ([ev].flatMap (ipNativeRoutedUp c₀))
          rw [List.flatMap_singleton, evUp]
          simpa [controlEvent, outEq, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps] using obs
      | Held => exact False.elim (quietArrival.1 aEq)
      | Refused datum => exact False.elim (quietArrival.2 datum aEq)
    have dropsBelow : dropEvents.flatMap (ipNativeRoutedBelow c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedBelow, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps]
    have dropsAbove : dropEvents.flatMap (ipNativeRoutedAbove c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps]
    have dropsUp : dropEvents.flatMap (ipNativeRoutedUp c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps]
    have dropsDown : dropEvents.flatMap (ipNativeRoutedDown c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedDown, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps]
    have obs :
        es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h (.below b :: answer post.arrived) ∧
        es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h (.below b :: answer post.arrived) ∧
        List.Forall₂ RfcFormIpReading.ipReading.up (ups ((.below b :: answer post.arrived) : List IpEv))
          (es.flatMap (ipNativeRoutedUp c₀)) ∧
        List.Forall₂ RfcFormIpReading.ipReading.down (downs ((.below b :: answer post.arrived) : List IpEv))
          (es.flatMap (ipNativeRoutedDown c₀)) := by
      rcases prelude.shape with rfl | ⟨pk4, pk6, rfl⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp only [es, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, evBelow, evAbove, evDown]
        first
        | (simpa [age, dropsUp, ipNativeRoutedUp, ipEvolvedUp, Whole.whole,
            Machines.Rfc.ofSteps] using upRead)
        | (cases aEq : post.arrived <;>
            first
            | exact False.elim (quietArrival.2 _ aEq)
            | simp [age, controlEvent, b, dropsBelow, dropsAbove, dropsDown,
                ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove,
                ipNativeRoutedDown, ipEvolvedDown, downs, answer, packet, RfcFormIpReading.ipReading,
                Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
    have timed : r.At t es := by
      intro event member time ht
      rcases List.mem_append.mp member with before | rest
      · exact prelude.timed event before time ht
      · rcases List.mem_append.mp rest with dropped | last
        · obtain ⟨e, em, rfl⟩ := List.mem_map.mp dropped
          obtain ⟨frame, _, rfl⟩ := List.mem_map.mp em
          change some t = some time at ht
          exact (Option.some.inj ht).symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
          rcases last with rfl | rfl
          · exact (Option.some.inj ht).symm
          · rw [show r.time ev = some t from evTime] at ht; exact (Option.some.inj ht).symm
    have nowEq : s'.host.now.val = r.latest (l ++ es) := by
      have last : t ≤ r.latest es :=
        le_latest_of_mem r t es ⟨ev, by simp [es], evTime⟩
      have le := latest_le_of_at r t es timed
      rw [IpLayerTop.latest_append, ← atSt.now_eq, actualClock]
      omega
    have routeEq : q4.paths.routes = st.q.paths.routes := by
      change delivery.qAge.paths.routes = _
      rw [delivery.ageShape]
      change delivery.qDrop.paths.routes = _
      rw [delivery.dropShape]
      exact prelude.routes
    have reasmEq : q4.reasm = st.q.reasm := by
      change delivery.qAge.reasm = _
      rw [delivery.ageShape]
      change delivery.qDrop.reasm = _
      rw [delivery.dropShape]
      exact prelude.reasm
    have aged : q4.aged = s'.host.now.val := by
      change delivery.qAge.aged = _
      rw [delivery.ageShape, actualClock]
      exact callClock
    have preserves : ∀ e ∈ es, e.PreservesSix := by
      intro e member
      rcases List.mem_append.mp member with early | rest
      · exact preSix e early
      · rcases List.mem_append.mp rest with dropped | last
        · obtain ⟨e', belongs, rfl⟩ := List.mem_map.mp dropped
          obtain ⟨f, _, rfl⟩ := List.mem_map.mp belongs
          simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
          rcases last with rfl | rfl
          · simp [age, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
          · exact arrivalEv6_preservesSix (by simp [controlEvent, Whole.Ev.Reconfig]) _ _ _
    obtain ⟨reached, atTime, onTime⟩ :=
      atSt.arrive_routed_onTime now packet ran runs finalInv
        (redirect.trans prelude.redirect) routeEq reasmEq
        obs.1 obs.2.1 obs.2.2.1 obs.2.2.2 nowEq aged (by rw [clock]; exact timed)
        (silent := by
          cases aEq : post.arrived with
          | Done | Up _ | Held => rfl
          | Refused datum => exact False.elim (quietArrival.2 datum aEq))
        (about := .inr judged)
    have hands : Hands RfcFormIpReading.ipBack b post.arrived := by
      cases arrival : post.arrived with
      | Done | Up _ | Held => trivial
      | Refused datum => exact False.elim (quietArrival.2 datum arrival)
    have htail' : EventTailFrom IpEvQuiet l₀ (l ++ es) :=
      htail.append fun e he => ipEvQuiet_of_preservesSix (preserves e he)
    refine ⟨post.arrived, _, ran, hands, Or.inl ⟨es, fun _ => ⟨⟨c, e4, e6, r4, r6, _, reached⟩, htail'⟩,
      atTime, onTime, fun impossible => False.elim (quietArrival.1 impossible), ?_⟩⟩
    intro u arrival why back
    have read := post.readout
    rw [arrival] at read
    have isError : ∃ protocol record, u = .Upward (.Error protocol record) := by
      cases u with
      | ProbeDue _ _ => cases post.out <;> exact False.elim read
      | Upward upper =>
        cases upper with
        | Error protocol record => exact ⟨protocol, record, rfl⟩
        | Transport protocol dg =>
          cases eq : post.out with
          | none | error _ _ => rw [eq] at read; exact False.elim read
          | transport proto record => exact False.elim (noTransport proto record eq)
    obtain ⟨protocol, record, rfl⟩ := isError
    rcases back with rfl | ⟨_, _, impossible, _⟩
    · exact IpNativeUnifiedAt.refused_icmp_error_quiet now protocol record reached htail'
    · cases impossible

/-- A decoded whole ICMPv6 packet, accepted or not, satisfies the actual native
arrival clause including the reached full ring and quoted-error handback, or it waits with
the clause on it read at the arrival's own clock. -/
theorem IpNativeUnifiedAt.arrive_v6_icmp
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (atSt.arrive_v6_icmp_quiet (l₀ := l) now p mc (.refl) admitted header offset decode tail bound).imp (·.1)

#print axioms IpNativeUnifiedAt.arrive_v6_icmp_quiet
#print axioms IpNativeUnifiedAt.arrive_v6_icmp

end StackGlue.Poll
