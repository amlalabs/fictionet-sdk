import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6DecodeErrorFull

/-! Native IPv6 decoder failure on the capacity-aware unified relation. -/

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
theorem IpNativeUnifiedAt.arrive_v6_decode_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (admitted : s.host.now.val ≤ callTime now)
    (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err refusal)) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let sSh := withShadowSix s e6
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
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
    exact hostsOfConfig_now atSt.cfgBase inv.six
  have preSix : ∀ e ∈ pre, e.PreservesSix := by
    rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
      simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
  rcases native_v6_arrive_decode_error_dispatch prelude.inv (callNow now) p mc refusal decode with ⟨quiet, step⟩ |
    ⟨problem, h40, version, addressed, decoded, code, pointer, group, dispatch⟩
  · let ev : IpNativeRoutedEv := .evolved (.normal (.recv6 (wire p.val) mc .none))
    have runs : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) (pre ++ [ev]) st1 := by
      refine prelude.run.snoc ⟨q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st1.hostConfig c₀) ipChoices q1 _ q1
      rw [configAt prelude.inv]
      exact step
    have preserves : ∀ e ∈ pre ++ [ev], e.PreservesSix := by
      intro e member
      rcases List.mem_append.mp member with early | last
      · exact preSix e early
      · rw [List.mem_singleton] at last
        subst e
        simp [ev, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
    have nowEq : s1.host.now.val = r.latest (l ++ (pre ++ [ev])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
      exact prelude.clock
    have timed : r.At t (pre ++ [ev]) := by
      intro event member time ht
      rcases List.mem_append.mp member with before | exactEv
      · exact prelude.timed event before time ht
      · rw [List.mem_singleton] at exactEv
        subst event
        cases ht
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      atSt.arrive_routed_shadow_onTime (xs := [.below b]) now packet (prelude.arrive p mc quiet)
        runs preserves prelude.inv prelude.redirect prelude.routes
        prelude.reasm
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
          simp [ev, packet, b, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, RfcFormIpReading.ipReading,
            Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        nowEq prelude.aged (by rw [clock]; exact timed)
    exact ⟨.Done, so, actual, trivial, Or.inl ⟨pre ++ [ev], fun _ => ⟨c, e4, e6, r4, r6, _, related⟩, atTime, onTime,
      (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩
  have admit1 : s1.host.now.val ≤ callTime (callNow now) := by rw [callClock]; exact prelude.admitted
  obtain ⟨s', run, outcome⟩ := native_v6_parameter_arrival_routed_redirect prelude.inv (callNow now) admit1 p link problem
    (Ipv6Walk.spec6 refusal) h40 version addressed decoded code pointer group
  have actual : (ipTakes R MB).arrive sSh now b = ok (.Done, s') := prelude.arrive p mc (dispatch.trans run)
  rcases outcome with ⟨same, left⟩ |
    ⟨drops, q2, owe, sg6, q2Eq, dropsRun, selected, reject, inv', ended, redirect⟩
  · have leftOriginal := prelude.leftOwed left
    have control : r.controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)) := by
      intro endState runs
      have eq := ipNativeRoutedRuns_det atSt.runsInit runs
      have cfg : endState.hostConfig c₀ = st.hostConfig c₀ := by
        unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
        rw [← eq.1, ← eq.2.1, ← eq.2.2.2.2.2.2]
      rw [cfg, atSt.hostConfig_eq]
      simpa [b, packet, RfcFormIpReading.ipReading, Whole.controlOnly, ipWire_eq_ev] using
        (show (∃ pos, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) 58 pos) ∨
            (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 st.groups4 st.groups6)) (wire p.val) e) from
          Or.inr ⟨_, decoded⟩)
    rw [same] at actual
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      atSt.arrive_routed_shadow_onTime (xs := [.offered b]) now packet actual prelude.run preSix
        prelude.inv prelude.redirect prelude.routes prelude.reasm
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        prelude.clock prelude.aged (by rw [clock]; exact prelude.timed)
    exact ⟨.Done, so, actual, trivial, Or.inr ⟨rfl, atSt.waiting_of_leftOwed now admitted leftOriginal,
      control, pre, ⟨c, e4, e6, r4, r6, _, related⟩, atTime, onTime⟩⟩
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
      (by rw [qAged, prelude.aged]; exact prelude.admitted) (by rw [ended])
    let age : IpNativeRoutedEv := .evolved (.normal (.age t k4 k6))
    let es := pre ++ (dropEvents ++ [ev, age])
    have dropped : Machines.Rfc.Runs (· = st1) (IpNativeRoutedStep c₀) dropEvents st2 :=
      runs_native_normal_to_routed (configAt prelude.inv) dropsRun (by
        intro event member
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
        simp [Whole.Ev.Reconfig])
    have appendDrops := runs_append_list prelude.run dropped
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
          exact hostsOfConfig_now atSt.cfgBase prelude.inv.six
        rw [hcfg]
        simpa only [rejectEvent, ← castRead] using reject
    have runs : Machines.Rfc.Runs (· = stSh)
        (IpNativeRoutedStep c₀) es { st with q := qa } := by
      rw [show es = ((pre ++ dropEvents) ++ [ev]) ++ [age] by simp [es, List.append_assoc]]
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
    have observations :
        es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h [.below b] ∧
        es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h [.below b] ∧
        List.Forall₂ RfcFormIpReading.ipReading.up (ups ([.below b] : List IpEv))
          (es.flatMap (ipNativeRoutedUp c₀)) ∧
        List.Forall₂ RfcFormIpReading.ipReading.down (downs ([.below b] : List IpEv))
          (es.flatMap (ipNativeRoutedDown c₀)) := by
      rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp [es, ev, age, rejectEvent, b, packet, List.flatMap_append, dropsBelow, dropsAbove,
          dropsUp, dropsDown, ipNativeRoutedBelow, ipEvolvedBelow, ipNativeRoutedAbove, ipEvolvedAbove,
          ipNativeRoutedUp, ipEvolvedUp, ipNativeRoutedDown, ipEvolvedDown, tookBelow, tookAbove, ups, downs,
          RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev]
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
      exact prelude.routes
    have reasmEq : qa.reasm = st.q.reasm := by
      rw [agedEq]
      change q2.reasm = _
      rw [q2Eq]
      exact prelude.reasm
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
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      atSt.arrive_routed_shadow_onTime (xs := [.below b]) now packet actual runs preserves agedInv
        (redirect.trans prelude.redirect) pathEq reasmEq
        observations.1 observations.2.1 observations.2.2.1 observations.2.2.2 nowEq
        (by rw [agedEq, ended]) (by rw [clock]; exact timed)
    exact ⟨.Done, so, actual, trivial, Or.inl ⟨es, fun _ => ⟨c, e4, e6, r4, r6, _, related⟩, atTime, onTime,
      (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

end StackGlue.Poll
