import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude
import StackProofs.Top.Glue.PollAnyIpV6ArrivalErrorWhole
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent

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

/-- Quiet-tail native IPv6 decoder failure on the capacity-aware unified relation. -/
theorem IpNativeUnifiedAt.arrive_v6_decode_error_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l₀ : List IpNativeRoutedEv}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (admitted : s.host.now.val ≤ callTime now)
    (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err refusal)) :
    IpNativeUnifiedArrivesQuiet c₀ e4₀ g4 g6 six₀ ctor l₀ s l h now (.Packet (.Ipv6 p mc)) := by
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
    exact hostsOfConfig_now atSt.cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv.loopback inv.timeout4
  have preSix : ∀ e ∈ pre, e.PreservesSix := by
    rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
      simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
  let named := (takenFor6 s1.host (wire p.val)).v6
  have anyIp : st.anyIp = c.any_ip := by rw [atSt.cfgBase]
  have taking d (same : named = some d) :=
    takenFor6_taking prelude.inv anyIp atSt.routes6Eq same
  have admit1 : s1.host.now.val ≤ callTime (callNow now) := by rw [callClock]; exact prelude.admitted
  obtain ⟨s', run, outcome⟩ := native_v6_arrive_wrong_whole prelude.inv (callNow now) admit1 p mc refusal decode
  have actual := prelude.arrive p mc run
  rcases outcome with ⟨same, step⟩ | ⟨same, addressed, ⟨err, _, decoded⟩, left⟩ |
    ⟨drops, q2, owe, sg6, err, _, q2Eq, dropsRun, selected, reject, inv', ended, redirect⟩
  · rw [same] at actual
    let receive : Whole.Ev := .recv6 (wire p.val) mc .none
    let ev := arrivalEv6 receive s1.host.now named none
    have reads := arrivalEv6_reads (c₀ := c₀) receive s1.host.now named none
    have readTime : r.time ev = none := reads.2.2.2.2
    have runs : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) (pre ++ [ev]) st1 := by
      exact prelude.run.snoc (arrivalEv6_step (configAt prelude.inv) (by simp [receive, Whole.Ev.Reconfig])
        (.inl prelude.aged.symm) (fun no => absurd rfl no) taking (fun _ no => by cases no) step)
    have preserves : ∀ e ∈ pre ++ [ev], e.PreservesSix := by
      intro e member
      rcases List.mem_append.mp member with early | last
      · exact preSix e early
      · rw [List.mem_singleton] at last
        subst e
        exact arrivalEv6_preservesSix (by simp [receive, Whole.Ev.Reconfig]) _ _ _
    have nowEq : s1.host.now.val = r.latest (l ++ (pre ++ [ev])) := by
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_none _ _ readTime, Nat.max_zero]
      exact prelude.clock
    have timed : r.At t (pre ++ [ev]) := by
      intro event member time ht
      rcases List.mem_append.mp member with before | exactEv
      · exact prelude.timed event before time ht
      · rw [List.mem_singleton] at exactEv
        subst event
        rw [readTime] at ht
        cases ht
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      atSt.arrive_routed_shadow_onTime (xs := [.below b]) now packet actual
        runs preserves prelude.inv prelude.redirect prelude.routes
        prelude.reasm
        (by rw [List.flatMap_append, List.flatMap_singleton, reads.1]
            rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;>
              simp [receive, packet, b, ipNativeRoutedBelow, ipEvolvedBelow, tookBelow, RfcFormIpReading.ipReading,
                Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by rw [List.flatMap_append, List.flatMap_singleton, reads.2.1]
            rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rw [List.flatMap_append, List.flatMap_singleton, reads.2.2.1]
            rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        (by rw [List.flatMap_append, List.flatMap_singleton, reads.2.2.2.1]
            rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        nowEq prelude.aged (by rw [clock]; exact timed)
    exact ⟨.Done, so, actual, trivial, Or.inl ⟨pre ++ [ev],
      fun _ => ⟨⟨c, e4, e6, r4, r6, _, related⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preserves e he)⟩,
      atTime, onTime, (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩
  · rw [same] at actual
    have leftOriginal := prelude.leftOwed left
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      atSt.arrive_routed_shadow_onTime (xs := [.offered b]) now packet actual prelude.run preSix
        prelude.inv prelude.redirect prelude.routes prelude.reasm
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        prelude.clock prelude.aged (by rw [clock]; exact prelude.timed)
    have control : r.controlOnly (l ++ pre) (RfcFormIpReading.ipReading.below (downs h) (.record b)) := by
      intro endState runs
      refine IpEvolvedState.controlOnlyAt_held ?_
      rw [ipNativeRoutedRuns_hostConfig_det runs related.runsInit, related.hostConfig_eq]
      simpa [b, packet, RfcFormIpReading.ipReading, Whole.controlOnly, ipWire_eq_ev] using
        (show (∃ pos, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) 58 pos) ∨
            (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 st.groups4 st.groups6)) (wire p.val) e) from
          Or.inr ⟨err, decoded⟩)
    exact ⟨.Done, so, actual, trivial, Or.inr ⟨rfl, atSt.waiting_of_leftOwed now admitted leftOriginal,
      pre, control,
      ⟨⟨c, e4, e6, r4, r6, _, related⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preSix e he)⟩,
      atTime, onTime⟩⟩
  · rw [callClock] at dropsRun selected reject inv' ended
    let q3 := { q2.owe q2.paths owe with errors6 := q2.errors6 ++ (owe.map (fun _ => t)).toList }
    let st2 := { st with q := q2 }
    let st3 := { st with q := q3 }
    let dropEvents : List IpNativeRoutedEv := (drops.map (Whole.Ev.outTooBig t)).map (fun e => .evolved (.normal e))
    let rejectEvent : Whole.Ev := .reject6 t (wire p.val) mc err owe
    let ev := arrivalEv6 rejectEvent (callNow now) named sg6
    have reads := arrivalEv6_reads (c₀ := c₀) rejectEvent (callNow now) named sg6
    have readTime : r.time ev = some t := reads.2.2.2.2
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
        simp [Whole.Ev.Reconfig]) (by
        intro event member
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp member
        simp [Whole.Ev.SetsHost])
        (by intro event member; obtain ⟨f, _, rfl⟩ := List.mem_map.mp member; rfl)
    have appendDrops := runs_append_list prelude.run dropped
    have sameTime : ipEvolvedTime c₀ (.normal rejectEvent) = some (callNow now).val :=
      congrArg some (callNow_val now).symm
    have rejected : IpNativeRoutedStep c₀ st2 ev st3 := by
      have hcfg : st2.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
        exact (IpEvolvedState.hostConfig_of_now (by rw [q2Eq]) (by rw [q2Eq]) (by rw [q2Eq]) (by rw [q2Eq])).trans (configAt prelude.inv)
      have takingAt d (same : named = some d) : st2.takes6 (callNow now) d = true ∧
          (hostOf c e4 e6 st.groups4 st.groups6).own6 (natBytes 16 d.val) = false := by
        have hit := taking d same
        have modelSix : q2.six = q1.six := by rw [q2Eq]
        have clockEq : s1.host.now = callNow now := UScalar.eq_of_val_eq
          ((prelude.routed (takenFor6_routes (Option.isSome_iff_exists.mpr ⟨d, same⟩))).trans (callNow_val now).symm)
        simpa only [st1, st2, IpEvolvedState.takes6, modelSix, clockEq] using hit
      refine arrivalEv6_step hcfg (by simp [rejectEvent, Whole.Ev.Reconfig]) (.inr sameTime)
        (fun _ => sameTime) takingAt ?_ ?_
      · intro gw selection
        rw [atSt.routes6Eq]
        simpa only [t, callNow_val, callTime] using selected gw selection
      · rw [show (castOf (if mc then .Multicast else .Unicast) != .unicast) = mc from castRead] at reject
        exact reject
    have runs : Machines.Rfc.Runs (· = stSh)
        (IpNativeRoutedStep c₀) es { st with q := qa } := by
      rw [show es = ((pre ++ dropEvents) ++ [ev]) ++ [age] by simp [es, List.append_assoc]]
      refine .snoc (.snoc appendDrops rejected) ⟨(IpEvolvedStep.normal id qa (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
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
    have evBelow : ipNativeRoutedBelow c₀ ev = [.input (.ipv6 (wire p.val) mc)] := reads.1.trans rfl
    have evAbove : ipNativeRoutedAbove c₀ ev = [] := reads.2.1.trans rfl
    have evUp : ipNativeRoutedUp c₀ ev = [] := reads.2.2.1.trans rfl
    have evDown : ipNativeRoutedDown c₀ ev = [] := reads.2.2.2.1.trans rfl
    have quiet : pre.flatMap (ipNativeRoutedBelow c₀) = [] ∧ pre.flatMap (ipNativeRoutedAbove c₀) = [] ∧
        pre.flatMap (ipNativeRoutedUp c₀) = [] ∧ pre.flatMap (ipNativeRoutedDown c₀) = [] := by
      rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have observations :
        es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h [.below b] ∧
        es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h [.below b] ∧
        List.Forall₂ RfcFormIpReading.ipReading.up (ups ([.below b] : List IpEv))
          (es.flatMap (ipNativeRoutedUp c₀)) ∧
        List.Forall₂ RfcFormIpReading.ipReading.down (downs ([.below b] : List IpEv))
          (es.flatMap (ipNativeRoutedDown c₀)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [es, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, quiet.1, dropsBelow, evBelow,
          show ipNativeRoutedBelow c₀ age = [] from rfl]
        simp [b, packet, tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]
      · simp only [es, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, quiet.2.1, dropsAbove, evAbove,
          show ipNativeRoutedAbove c₀ age = [] from rfl]
        rfl
      · simp only [es, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, quiet.2.2.1, dropsUp, evUp,
          show ipNativeRoutedUp c₀ age = [] from rfl]
        exact .nil
      · simp only [es, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, quiet.2.2.2, dropsDown, evDown,
          show ipNativeRoutedDown c₀ age = [] from rfl]
        exact .nil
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
          · rw [readTime] at ht
            exact (Option.some.inj ht).symm
          · exact (Option.some.inj ht).symm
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
          rcases last with rfl | rfl
          · exact arrivalEv6_preservesSix (by simp [rejectEvent, Whole.Ev.Reconfig]) _ _ _
          · simp [age, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
    obtain ⟨so, actual, related, atTime, onTime⟩ :=
      atSt.arrive_routed_shadow_onTime (xs := [.below b]) now packet actual runs preserves agedInv
        (redirect.trans prelude.redirect) pathEq reasmEq
        observations.1 observations.2.1 observations.2.2.1 observations.2.2.2 nowEq
        (by rw [agedEq, ended]) (by rw [clock]; exact timed)
    exact ⟨.Done, so, actual, trivial, Or.inl ⟨es,
      fun _ => ⟨⟨c, e4, e6, r4, r6, _, related⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preserves e he)⟩,
      atTime, onTime, (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩⟩

/-- Native IPv6 decoder failure runs its actual endpoint and problem checks,
settles the native owed ring when needed, and records its output or deferral. -/
theorem IpNativeUnifiedAt.arrive_v6_decode_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (admitted : s.host.now.val ≤ callTime now)
    (refusal : fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Err refusal)) :
    IpNativeUnifiedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) :=
  (atSt.arrive_v6_decode_error_quiet (l₀ := l) now p mc (.refl) admitted refusal decode).imp (·.1)

#print axioms IpNativeUnifiedAt.arrive_v6_decode_error_quiet
#print axioms IpNativeUnifiedAt.arrive_v6_decode_error

end StackGlue.Poll
