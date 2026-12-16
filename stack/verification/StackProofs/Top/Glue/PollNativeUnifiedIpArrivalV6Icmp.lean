import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6IcmpBody
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalControl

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

/-- An addressed decoded whole ICMPv6 packet satisfies the actual native
arrival clause including the reached ring gate and quoted-error handback. -/
theorem IpNativeUnifiedAt.arrive_v6_icmp
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper 58#u8 offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let sSh := withShadowSix s e6
  let qSh := withShadowQSix st.q s.host.six e6
  let stSh : IpEvolvedState := { st with q := qSh }
  let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let b : fictionet_interface_packets.ToIp (Slice U8) := .Packet packet
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have castRead : (castOf link != .unicast) = mc := by cases mc <;> rfl
  have clock : r.clock l now = t := by
    change max (callTime now) (r.latest l) = t
    rw [← atSt.now_eq]
    exact Nat.max_eq_left admitted
  have callId : callNow (callNow now) = callNow now := callNow_callNow now
  have limit : (callNow now).val < U64.max := by
    rw [callNow_val]
    have positive : 0 < U64.max := by rw [U64.max_eq]; decide
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have callClock : callTime (callNow now) = t := by
    simpa only [callNow_val, callTime, t] using congrArg (fun value : U64 => value.val) callId
  have admittedNow : s.host.now.val ≤ (callNow now).val := by simpa only [callNow_val, callTime] using admitted
  obtain ⟨s1, q1, pre, setRun, s1Eq, inv1, reasm1, routes1, _, redirect1, prelude⟩ :=
    native_v6_arrival_clock_prelude_routed now atSt.inv.shadowRouted atSt.aged (Or.inr admittedNow)
  let st1 := { st with q := q1 }
  have configAt {q' : Whole.State} {s' : StackDriven.IpState R MB}
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q') :
      ({ st with q := q' } : IpEvolvedState).hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv.six
  have preRuns : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀ g4 g6) pre st1 := by
    have init : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀ g4 g6) [] stSh := .nil rfl
    rcases prelude with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, step⟩
    · exact init
    · have native : IpNativeRoutedStep c₀ g4 g6 stSh (.evolved (.normal (.age (callNow now).val k4 k6))) st1 := by
        refine ⟨q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
        change Whole.Step (stSh.hostConfig c₀ g4 g6) ipChoices qSh _ q1
        rw [configAt atSt.inv.shadowRouted]
        exact step
      simpa only [List.nil_append] using init.snoc native
  have preAt : r.At t pre := by
    intro ev present time timed
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩
    · cases present
    · rw [List.mem_singleton] at present
      subst ev
      change some (callNow now).val = some time at timed
      simpa only [callNow_val, callTime, t] using (Option.some.inj timed).symm
  have preClock : s1.host.now.val = r.latest (l ++ pre) ∧ q1.aged = s1.host.now.val ∧ s1.host.now.val ≤ t := by
    rcases prelude with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, clock1, aged1, _, _⟩
    · exact ⟨by rw [List.append_nil]; exact atSt.now_eq, atSt.aged, admitted⟩
    · refine ⟨?_, by rw [aged1, clock1], by rw [clock1]; simpa only [callNow_val, callTime, t] using le_refl t⟩
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ (callNow now).val rfl, ← atSt.now_eq, clock1]
      exact (Nat.max_eq_right admittedNow).symm
  have outer {a : RoutedV6IcmpArrival} {next : StackDriven.IpState R MB}
      (native : v6.arrive mem s1 (callNow now) link p = ok (a, next)) :
      (ipTakes R MB).arrive sSh now b = ok (a, next) := by
    dsimp only [ipTakes, b]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let updated ← (if sSh.host.routes6_len != 0#usize then Host.set_now mem sSh.host (callNow now) else ok sSh.host)
               let cast ← cast6 mc
               v6.arrive mem { sSh with host := updated } (callNow now) cast p) = _
    have castRun : cast6 mc = ok link := by cases mc <;> rfl
    rw [setRun, bind_tc_ok, castRun, bind_tc_ok, ← s1Eq]
    exact native
  have finish {es : List IpNativeRoutedEv} {q' : Whole.State}
      {s' : StackDriven.IpState R MB} {xs : List IpEv} {a : RoutedV6IcmpArrival}
      (actual : (ipTakes R MB).arrive sSh now b = ok (a, s'))
      (runs : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀ g4 g6) es { st with q := q' })
      (preserves : ∀ e ∈ es, e.PreservesSix)
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q')
      (redir : redirOf s'.host = redirOf sSh.host)
      (routes : q'.paths.routes = st.q.paths.routes) (reasm : q'.reasm = st.q.reasm)
      (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
      (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
      (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
      (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
      (nowEq : s'.host.now.val = r.latest (l ++ es)) (aged : q'.aged = s'.host.now.val)
      (timed : r.At t es) :
      ∃ so, (ipTakes R MB).arrive s now b = ok (a, so) ∧
        IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 so (l ++ es) (h ++ xs)
          { st with q := { q' with six := st.q.six } } ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
    have mtu : c.mtu = c₀.mtu := atSt.mtu_eq_base
    obtain ⟨so, native, _, _, reached⟩ := atSt.arrive_packet_of_routed_shadow_suffix now packet actual
      runs preserves inv redir routes (by rw [reasm]; exact atSt.v6_entries) nowEq aged below above up down
    refine ⟨so, native, reached, ?_, ?_⟩
    · rw [clock]; exact timed
    · rw [clock]
      exact ipNativeRouted_onTime_of_runs atSt.runsInit (fun k entry member _ => atSt.inv.shadowRouted.sound k entry member)
        reached.runsInit inv.heldNone (fun f member => by rw [← mtu]; exact inv.owedWire f member) timed
  have preSix : ∀ e ∈ pre, e.PreservesSix := by
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
      simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
  have admit1 : s1.host.now.val ≤ callTime (callNow now) := by rw [callClock]; exact preClock.2.2
  obtain ⟨a, next, native, outcome⟩ :=
    native_v6_deliver_icmp_routed_redirect inv1 (callNow now) admit1 link p header offset decode tail bound addressed
  have actual : (ipTakes R MB).arrive sSh now b = ok (a, { s1 with host := next }) :=
    outer (native_v6_arrive_icmp_dispatch inv1 (callNow now) p mc header offset decode tail addressed native)
  rcases outcome with ⟨finished, unchanged, left⟩ | nativeDelivery
  · have leftOriginal : LeftOwed mem sSh.host (callNow now) := by
      change (if sSh.host.routes6_len != 0#usize then Host.set_now mem sSh.host (callNow now)
        else ok sSh.host) = ok s1.host at setRun
      by_cases empty : sSh.host.routes6_len = 0#usize
      · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at setRun
        rwa [setRun]
      · have nativeSet : Host.set_now mem sSh.host (callNow now) = ok s1.host := by simpa [empty] using setRun
        exact native_leftOwed_of_set_now nativeSet admittedNow limit left
    have accepted : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 offset.val := by
      obtain ⟨wf, _, _, _, _, jumbo, walked⟩ := native_v6_decode_ok_readback p header decode
      rw [tail] at walked
      exact ⟨wf, addressed, (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo).upper _ _ walked⟩
    have control : r.controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)) := by
      intro endState runs
      have eq := ipNativeRoutedRuns_det atSt.runsInit runs
      have cfg : endState.hostConfig c₀ g4 g6 = st.hostConfig c₀ g4 g6 := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
        rw [← eq.1, ← eq.2.1, ← eq.2.2.2.2.2.2]
      rw [cfg, atSt.hostConfig_eq]
      simpa [b, RfcFormIpReading.ipReading, Whole.controlOnly, ipWire_eq_ev] using
        (show (∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos) ∨
            (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) e) from
          Or.inl ⟨offset.val, accepted⟩)
    have done : (ipTakes R MB).arrive sSh now b = ok (.Done, s1) := by
      rw [finished, unchanged] at actual
      exact actual
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      finish (xs := [.offered b]) done preRuns preSix inv1 redirect1 routes1 reasm1
        (by rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> rfl)
        (by rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> rfl)
        (by rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> exact .nil)
        (by rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> exact .nil)
        preClock.1 preClock.2.1 preAt
    exact ⟨.Done, so, actual, trivial, Or.inr ⟨rfl, atSt.waiting_of_leftOwed now admitted leftOriginal,
      control, pre, ⟨c, e4, e6, r4, r6, _, related⟩, atTime, onTime⟩⟩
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
    let ev : IpNativeRoutedEv := .evolved (.routed controlEvent t none post.sg6)
    let es := pre ++ (dropEvents ++ [age, ev])
    have ran : (ipTakes R MB).arrive sSh now b = ok (post.arrived, s') := by
      have pair : (a, { s1 with host := next }) = (post.arrived, s') :=
        Prod.ext delivery.result.1 (congrArg (fun value : StackHost R MB => { s1 with host := value }) delivery.result.2)
      exact actual.trans (congrArg ok pair)
    have finalInv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q4 := by
      have same : { delivery.ticked with host := post.host } = s' :=
        congrArg (fun ip : StackDriven.IpState R MB => { ip with host := post.host }) delivery.tickHost
      exact same ▸ post.inv
    have timeEq : delivery.clock.val = t := delivery.clockTime.trans callClock
    have actualClock : s'.host.now.val = t := by
      change post.host.now.val = t
      rw [post.clock, delivery.tickClock]
      exact timeEq
    have dropped : Machines.Rfc.Runs (· = st1) (IpNativeRoutedStep c₀ g4 g6) dropEvents st2 :=
      runs_native_normal_to_routed (configAt inv1)
        (by simpa only [callClock] using delivery.dropRuns)
        (by intro e member; obtain ⟨f, _, rfl⟩ := List.mem_map.mp member; simp [Whole.Ev.Reconfig])
    have appendDrops := runs_append_list preRuns dropped
    have dropSix : q2.six = q1.six := by
      have same := congrArg Whole.State.six delivery.dropShape
      exact same
    have cfg2 : st2.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 := by
      unfold st2 IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq, dropSix]
      exact hostsOfConfig_now atSt.cfgBase inv1.six
    have agedRuns : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀ g4 g6)
        ((pre ++ dropEvents) ++ [age]) st3 := by
      refine .snoc appendDrops ⟨q3, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st2.hostConfig c₀ g4 g6) ipChoices q2 (.age t delivery.k4 delivery.k6) q3
      rw [cfg2]
      simpa only [callClock] using delivery.ageStep
    have ageSix : q3.six = q2.six := by
      have same := congrArg Whole.State.six delivery.ageShape
      exact same
    have cfg3 : st3.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6 := by
      unfold st3 IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq, ageSix, dropSix]
      exact hostsOfConfig_now atSt.cfgBase inv1.six
    have checkedStep : IpNativeRoutedStep c₀ g4 g6 st3 ev { st with q := q4 } := by
      change IpNativeEvolvedStep c₀ g4 g6 st3 (.routed controlEvent t none post.sg6) { st with q := q4 }
      refine ⟨by simp [controlEvent, Whole.Ev.Reconfig], Or.inr rfl, (fun _ impossible => by cases impossible),
        ?_, q4, ?_, rfl⟩
      · intro gw selection
        change ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst t (some gw.bv)
        rw [atSt.routes6Eq, ← timeEq, ← delivery.tickClock]
        exact post.selected gw selection
      · rw [cfg3]
        simpa only [controlEvent, ← castRead, ← timeEq] using post.step
    have runs : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀ g4 g6) es { st with q := q4 } := by
      rw [show es = ((pre ++ dropEvents) ++ [age]) ++ [ev] by simp [es, List.append_assoc]]
      exact agedRuns.snoc checkedStep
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
        simp [ev, controlEvent, read, answer, ups, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps]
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
          simpa [ev, controlEvent, outEq, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps] using obs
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
      rcases prelude with ⟨rfl, _, _⟩ | ⟨pk4, pk6, rfl, _, _, _, _⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        first
        | (simpa [es, age, List.flatMap_append, dropsUp, ipNativeRoutedUp, ipEvolvedUp, Whole.whole,
            Machines.Rfc.ofSteps] using upRead)
        | (cases aEq : post.arrived <;>
            first
            | exact False.elim (quietArrival.2 _ aEq)
            | simp [es, ev, age, controlEvent, b, List.flatMap_append, dropsBelow, dropsAbove, dropsDown,
                ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove,
                ipNativeRoutedDown, ipEvolvedDown, downs, answer, packet, RfcFormIpReading.ipReading,
                Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
    have timed : r.At t es := by
      intro event member time ht
      rcases List.mem_append.mp member with before | rest
      · exact preAt event before time ht
      · rcases List.mem_append.mp rest with dropped | last
        · obtain ⟨e, em, rfl⟩ := List.mem_map.mp dropped
          obtain ⟨frame, _, rfl⟩ := List.mem_map.mp em
          change some t = some time at ht
          exact (Option.some.inj ht).symm
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
          rcases last with rfl | rfl <;> exact (Option.some.inj ht).symm
    have nowEq : s'.host.now.val = r.latest (l ++ es) := by
      have last : t ≤ r.latest es :=
        le_latest_of_mem r t es ⟨ev, by simp [es], rfl⟩
      have le := latest_le_of_at r t es timed
      rw [IpLayerTop.latest_append, ← atSt.now_eq, actualClock]
      omega
    have routeEq : q4.paths.routes = st.q.paths.routes := by
      change delivery.qAge.paths.routes = _
      rw [delivery.ageShape]
      change delivery.qDrop.paths.routes = _
      rw [delivery.dropShape]
      exact routes1
    have reasmEq : q4.reasm = st.q.reasm := by
      change delivery.qAge.reasm = _
      rw [delivery.ageShape]
      change delivery.qDrop.reasm = _
      rw [delivery.dropShape]
      exact reasm1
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
          rcases last with rfl | rfl <;>
            simp [age, ev, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
    obtain ⟨so, actual, reached, atTime, onTime⟩ :=
      finish ran runs preserves finalInv (redirect.trans redirect1) routeEq reasmEq
        obs.1 obs.2.1 obs.2.2.1 obs.2.2.2 nowEq aged timed
    have hands : Hands RfcFormIpReading.ipBack b post.arrived := by
      cases arrival : post.arrived with
      | Done | Up _ | Held => trivial
      | Refused datum => exact False.elim (quietArrival.2 datum arrival)
    refine ⟨post.arrived, so, actual, hands, Or.inl ⟨es, fun _ => ⟨c, e4, e6, r4, r6, _, reached⟩,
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
    · exact IpNativeUnifiedAt.refused_icmp_error now protocol record reached
    · cases impossible

end StackGlue.Poll
