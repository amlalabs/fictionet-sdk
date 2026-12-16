import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6ParameterBody

/-! Full routed IPv6 arrival for every actual native decoder failure. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native IPv6 decoder failure runs its actual endpoint and problem checks,
settles the native owed ring when needed, and records its output or deferral. -/
theorem ipNativeRoutedAt_arrive_v6_decode_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (admitted : s.host.now.val ≤ callTime now)
    (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err refusal)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let b : fictionet_interface_packets.ToIp (Slice U8) := .Packet (.Ipv6 p mc)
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
  obtain ⟨s1, q1, pre, setRun, s1Eq, inv1, reasm1, routes1, prelude⟩ :=
    ipNativeRoutedAt_arrive_v6_clock_prelude now atSt (Or.inr admittedNow)
  let st1 := { st with q := q1 }
  have initRuns {es state} (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ es) state) : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) state :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have configAt {q' : Whole.State} {s' : StackDriven.IpState R MB}
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q') :
      ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv.six
  have preRuns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ pre) st1 := by
    rcases prelude with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, step⟩
    · simpa [st1] using atSt.runs
    · refine .snoc atSt.runs ⟨q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ q1
      rw [atSt.hostConfig_eq]
      exact step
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
    · exact ⟨by simpa only [List.append_nil] using atSt.now_eq, atSt.aged, admitted⟩
    · refine ⟨?_, by rw [aged1, clock1], by rw [clock1]; simpa only [callNow_val, callTime, t] using le_refl t⟩
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ (callNow now).val rfl, ← atSt.now_eq, clock1]
      exact (Nat.max_eq_right admittedNow).symm
  have outer {next : StackDriven.IpState R MB}
      (native : v6.arrive mem s1 (callNow now) link p = ok (.Done, next)) :
      (ipTakes R MB).arrive s now b = ok (.Done, next) := by
    dsimp only [ipTakes, b]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let updated ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let cast ← cast6 mc
               v6.arrive mem { s with host := updated } (callNow now) cast p) = _
    have castRun : cast6 mc = ok link := by cases mc <;> rfl
    rw [setRun, bind_tc_ok, castRun, bind_tc_ok, ← s1Eq]
    exact native
  have finish {es : List IpNativeRoutedEv} {q' : Whole.State} {s' : StackDriven.IpState R MB} {xs : List IpEv}
      (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ es) { st with q := q' })
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
      (routes : q'.paths.routes = st.q.paths.routes) (reasm : q'.reasm = st.q.reasm)
      (kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ xs))
      (nowEq : s'.host.now.val = r.latest (l ++ es)) (aged : q'.aged = s'.host.now.val)
      (timed : r.At t es) :
      IpNativeRoutedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ xs) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    refine ⟨⟨c, e4, e6, r4, r6, { st with q := q' }, {
      cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := runs, inv := inv, clean6 := atSt.clean6.of_same_routes routes
      v6_entries := by rw [reasm]; exact atSt.v6_entries, kept := kept, now_eq := nowEq, aged := aged }⟩, ?_, ?_⟩
    · rw [clock]; exact timed
    · rw [clock]
      exact ipNativeRouted_onTime_of_runs atSt.runsInit (fun k entry member _ => atSt.inv.sound k entry member)
        (initRuns runs) inv.heldNone (fun f member => by rw [← mtu]; exact inv.owedWire f member) timed
  rcases native_v6_arrive_decode_error_dispatch inv1 (callNow now) p mc refusal decode with ⟨quiet, step⟩ |
    ⟨problem, h40, version, addressed, decoded, code, pointer, group, dispatch⟩
  · let ev : IpNativeRoutedEv := .evolved (.normal (.recv6 (wire p.val) mc .none))
    have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ (pre ++ [ev])) st1 := by
      rw [← List.append_assoc]
      refine preRuns.snoc ⟨q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st1.hostConfig c₀) ipChoices q1 _ q1
      rw [configAt inv1]
      exact step
    have kept : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev])) (h ++ [.below b]) := by
      rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
        exact kept_native_routed_append (initRuns runs) atSt.kept
          (by simp [ev, b, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, RfcFormIpReading.ipReading,
            Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev]) rfl .nil .nil
    have nowEq : s1.host.now.val = r.latest (l ++ (pre ++ [ev])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
      exact preClock.1
    have timed : r.At t (pre ++ [ev]) := by
      intro event member time ht
      rcases List.mem_append.mp member with before | exactEv
      · exact preAt event before time ht
      · rw [List.mem_singleton] at exactEv
        subst event
        cases ht
    obtain ⟨related, atTime, onTime⟩ := finish runs inv1 routes1 reasm1 kept nowEq preClock.2.1 timed
    exact ⟨.Done, s1, outer quiet, trivial, Or.inl ⟨pre ++ [ev], fun _ => related, atTime, onTime,
      (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩
  have admit1 : s1.host.now.val ≤ callTime (callNow now) := by rw [callClock]; exact preClock.2.2
  obtain ⟨s', run, outcome⟩ := native_v6_parameter_arrival_routed inv1 (callNow now) admit1 p link problem
    (Ipv6Walk.spec6 refusal) h40 version addressed decoded code pointer group
  have actual : (ipTakes R MB).arrive s now b = ok (.Done, s') := outer (dispatch.trans run)
  rcases outcome with ⟨same, left⟩ |
    ⟨drops, q2, owe, sg6, q2Eq, dropsRun, selected, reject, inv', ended⟩
  · have leftOriginal : LeftOwed mem s.host (callNow now) := by
      by_cases empty : s.host.routes6_len = 0#usize
      · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at setRun
        rwa [setRun]
      · have nativeSet : Host.set_now mem s.host (callNow now) = ok s1.host := by simpa [empty] using setRun
        exact native_leftOwed_of_set_now nativeSet admittedNow limit left
    have control : r.controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)) := by
      intro endState runs
      have eq := ipNativeRoutedRuns_det atSt.runsInit runs
      have cfg : endState.hostConfig c₀ = st.hostConfig c₀ := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
        rw [← eq.1, ← eq.2.1, ← eq.2.2.2.2.2.2]
      rw [cfg, atSt.hostConfig_eq]
      simpa [b, RfcFormIpReading.ipReading, Whole.controlOnly, ipWire_eq_ev] using
        (show (∃ pos, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) 58 pos) ∨
            (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 st.groups4 st.groups6)) (wire p.val) e) from
          Or.inr ⟨_, decoded⟩)
    have kept : Kept r RfcFormIpReading.ipReading (l ++ pre) (h ++ [.offered b]) := by
      rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
        exact kept_native_routed_append (initRuns preRuns) atSt.kept rfl rfl .nil .nil
    obtain ⟨related, atTime, onTime⟩ := finish preRuns inv1 routes1 reasm1 kept preClock.1 preClock.2.1 preAt
    exact ⟨.Done, s1, by simpa only [same] using actual, trivial, Or.inr ⟨rfl,
      ipNativeRoutedAt_waiting_of_leftOwed now atSt noStale admitted leftOriginal, control,
      pre, related, atTime, onTime⟩⟩
  · rw [callClock] at dropsRun selected reject inv' ended
    let q3 := { q2.owe q2.paths owe with errors6 := q2.errors6 ++ (owe.map (fun _ => t)).toList }
    let st2 := { st with q := q2 }
    let st3 := { st with q := q3 }
    let dropEvents : List IpNativeRoutedEv := (drops.map (Whole.Ev.outTooBig t)).map (fun e => .evolved (.normal e))
    let rejectEvent : Whole.Ev := .reject6 t (wire p.val) mc (Ipv6Walk.spec6 refusal) owe
    let ev : IpNativeRoutedEv := .evolved (.routed rejectEvent t none sg6)
    have qAged : q3.aged = q1.aged := by
      change q2.aged = q1.aged
      rw [q2Eq]
    obtain ⟨k4, k6, qa, ageStep, agedInv, agedEq⟩ := inv'.age_step t
      (by rw [qAged, preClock.2.1]; exact preClock.2.2) (by rw [ended])
    let age : IpNativeRoutedEv := .evolved (.normal (.age t k4 k6))
    let es := pre ++ (dropEvents ++ [ev, age])
    have dropped : Machines.Rfc.Runs (· = st1) (IpNativeRoutedStep c₀) dropEvents st2 :=
      runs_native_normal_to_routed (configAt inv1) dropsRun (by
        intro event member
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
        simp [Whole.Ev.Reconfig])
    have appendDrops := runs_append_list preRuns dropped
    have rejected : IpNativeRoutedStep c₀ st2 ev st3 := by
      change IpNativeEvolvedStep c₀ st2 (.routed rejectEvent t none sg6) st3
      refine ⟨by simp [rejectEvent, Whole.Ev.Reconfig], Or.inr rfl, (fun _ impossible => by cases impossible),
        ?_, q3, ?_, rfl⟩
      · intro gw selection
        change ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst t (some gw.bv)
        rw [atSt.routes6Eq]
        exact selected gw selection
      · have hcfg : st2.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
          unfold st2 IpEvolvedState.hostConfig IpEvolvedState.hosts
          rw [atSt.addrs4Eq, show q2.six = q1.six by rw [q2Eq]]
          exact hostsOfConfig_now atSt.cfgBase inv1.six
        rw [hcfg]
        simpa only [rejectEvent, ← castRead] using reject
    have runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
        (IpNativeRoutedStep c₀) (l ++ es) { st with q := qa } := by
      rw [show l ++ es = (((l ++ pre) ++ dropEvents) ++ [ev]) ++ [age] by simp [es, List.append_assoc]]
      refine .snoc (.snoc appendDrops rejected) ⟨qa, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st3.hostConfig c₀) ipChoices q3 _ qa
      rw [configAt inv']
      exact ageStep
    have dropsBelow : dropEvents.flatMap (ipNativeRoutedBelow c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedBelow, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps]
    have dropsAbove : dropEvents.flatMap (ipNativeRoutedAbove c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps]
    have dropsUp : dropEvents.flatMap (ipNativeRoutedUp c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps]
    have dropsDown : dropEvents.flatMap (ipNativeRoutedDown c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedDown, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps]
    have kept : Kept r RfcFormIpReading.ipReading (l ++ es) (h ++ [.below b]) := by
      rcases prelude with ⟨rfl, _, _⟩ | ⟨pk4, pk6, rfl, _, _, _, _⟩ <;>
        exact kept_native_routed_append (initRuns runs) atSt.kept
          (by simp [es, ev, age, rejectEvent, b, List.flatMap_append, dropsBelow, ipNativeRoutedBelow, ipEvolvedBelow,
            tookBelow, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
          (by simp [es, ev, age, rejectEvent, List.flatMap_append, dropsAbove, ipNativeRoutedAbove, ipEvolvedAbove,
            tookAbove, Whole.whole, Machines.Rfc.ofSteps])
          (by simp [es, ev, age, rejectEvent, List.flatMap_append, dropsUp, ipNativeRoutedUp, ipEvolvedUp, Whole.whole,
            Machines.Rfc.ofSteps])
          (by simp [es, ev, age, rejectEvent, List.flatMap_append, dropsDown, ipNativeRoutedDown, ipEvolvedDown,
            Whole.whole, Machines.Rfc.ofSteps])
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
        le_latest_of_mem r t es ⟨age, by simp [es], rfl⟩
      have le := latest_le_of_at r t es timed
      rw [IpLayerTop.latest_append, ← atSt.now_eq, ended]
      omega
    have pathEq : qa.paths.routes = st.q.paths.routes := by
      rw [agedEq]
      change q2.paths.routes = _
      rw [q2Eq]
      exact routes1
    have reasmEq : qa.reasm = st.q.reasm := by
      rw [agedEq]
      change q2.reasm = _
      rw [q2Eq]
      exact reasm1
    obtain ⟨related, atTime, onTime⟩ := finish runs agedInv pathEq reasmEq kept nowEq
      (by rw [agedEq, ended]) timed
    exact ⟨.Done, s', actual, trivial, Or.inl ⟨es, fun _ => related, atTime, onTime,
      (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

end StackGlue.Poll
