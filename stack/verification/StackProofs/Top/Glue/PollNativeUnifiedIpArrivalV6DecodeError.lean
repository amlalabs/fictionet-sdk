import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Done
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Prelude
import StackProofs.Top.Glue.PollControlRejectedV6
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalV6Quiet
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollNativeSilentJudged6

/-! Native IPv6 decoder failure, or a decoded AH or ESP, on the capacity-aware unified relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A native IPv6 decoder failure, or a decoded AH or ESP, runs its actual endpoint and problem checks,
settles the native owed ring when needed, and is done. It waits only when the ring is full and stays as it was:
**ours**, no RFC asks for it. `admitted`: a call with a time before the host's clock is not stated here, a host without IPv6
routes included. The events it adds are quiet. -/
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
    (decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok decoded)
    (wrong : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    IpNativeUnifiedV6DoneQuiet (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀) (ctor := ctor) l₀ s l h now p mc ∨
    IpNativeUnifiedV6WaitsOn (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀) s l h now p mc := by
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
  obtain ⟨s', run, outcome⟩ := native_v6_wrong_header_controlled (c₀ := c₀) prelude.inv (callNow now) admit1 p mc decoded decode wrong
  have actual := prelude.arrive p mc run
  have six := (IpLayerTop.arrive_packet StackDriven.ipMem_laws actual).2
  obtain ⟨-, -, -, -, -, -, -, -, limits, -⟩ := IpLayerTop.arrive_settings StackDriven.ipMem_laws actual
  have cfgAfter {q2 : Whole.State} (q2Eq : q2 = { q1 with owed := q2.owed }) :
      ({ st with q := q2 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    (IpEvolvedState.hostConfig_of_now (by rw [q2Eq]) (by rw [q2Eq]) (by rw [q2Eq]) (by rw [q2Eq])).trans (configAt prelude.inv)
  have takingAt {q2 : Whole.State} (q2Eq : q2 = { q1 with owed := q2.owed }) d (same : named = some d) :
      ({ st with q := q2 } : IpEvolvedState).takes6 s1.host.now d = true ∧
        (hostOf c e4 e6 st.groups4 st.groups6).own6 (natBytes 16 d.val) = false := by
    have modelSix : q2.six = q1.six := by rw [q2Eq]
    simpa only [st1, IpEvolvedState.takes6, modelSix] using taking d same
  -- the run is the drops, the one event about the packet, and the clock
  have finish {drops : List StackBoundary.Frame} {q2 q3 : Whole.State} {ev : IpNativeRoutedEv}
      (q2Eq : q2 = { q1 with owed := q2.owed })
      (dropsRun : Machines.Rfc.Runs (· = q1) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices)
        (drops.map (Whole.Ev.outTooBig t)) q2)
      (inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q3) (ended : s'.host.now.val = t)
      (redirect : redirOf s'.host = redirOf s1.host)
      (agedSame : q3.aged = q2.aged) (routesSame : q3.paths.routes = q2.paths.routes) (reasmSame : q3.reasm = q2.reasm)
      (reads : ipNativeRoutedBelow c₀ ev = [.input (.ipv6 (wire p.val) mc)] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
        ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [])
      (evTime : ∀ time, r.time ev = some time → time = t)
      (evSix : ev.PreservesSix) (judged : JudgedStep c₀ { st with q := q2 } ev { st with q := q3 }) :
      IpNativeUnifiedV6DoneQuiet (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀) (ctor := ctor) l₀ s l h now p mc := by
    let st2 := { st with q := q2 }
    let st3 := { st with q := q3 }
    let dropEvents : List IpNativeRoutedEv := (drops.map (Whole.Ev.outTooBig t)).map (fun e => .evolved (.normal e))
    have qAged : q3.aged = q1.aged := by rw [agedSame, q2Eq]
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
    have dropsPlain : dropEvents.all unjudged = true := by
      simp only [dropEvents, List.all_map, List.all_eq_true]
      exact fun _ _ => rfl
    have whole : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := qa } := by
      rw [show es = ((pre ++ dropEvents) ++ [ev]) ++ [age] by simp [es, List.append_assoc]]
      refine .snoc (.snoc (runs_judged appendDrops (by rw [List.all_append, prelude.unjudged, dropsPlain]; rfl))
        judged) (judgedStep_plain ⟨(IpEvolvedStep.normal id qa (by simp [Whole.Ev.Reconfig]) ?_),
          IpEvolvedEv.noEnd4 rfl⟩ (by rintro _ ⟨⟩; rfl))
      change Whole.Step (st3.hostConfig c₀) ipChoices q3 _ qa
      rw [configAt inv']
      exact ageStep
    have runs := steps_of_judged whole
    have dropsBelow : dropEvents.flatMap (ipNativeRoutedBelow c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedBelow, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps]
    have dropsAbove : dropEvents.flatMap (ipNativeRoutedAbove c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps]
    have dropsUp : dropEvents.flatMap (ipNativeRoutedUp c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedUp, ipEvolvedUp, Whole.whole, Machines.Rfc.ofSteps]
    have dropsDown : dropEvents.flatMap (ipNativeRoutedDown c₀) = [] := by
      simp [dropEvents, List.flatMap_map, ipNativeRoutedDown, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps]
    obtain ⟨evBelow, evAbove, evUp, evDown⟩ := reads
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
          · exact evTime time ht
          · exact (Option.some.inj ht).symm
    have nowEq : s'.host.now.val = r.latest (l ++ es) := by
      have last : t ≤ r.latest es :=
        le_latest_of_mem r t es ⟨age, by simp [es], rfl⟩
      have le := latest_le_of_at r t es timed
      rw [IpLayerTop.latest_append, ← atSt.now_eq, ended]
      omega
    have pathEq : qa.paths.routes = st.q.paths.routes := by
      rw [agedEq]
      change q3.paths.routes = _
      rw [routesSame, q2Eq]
      exact prelude.routes
    have reasmEq : qa.reasm = st.q.reasm := by
      rw [agedEq]
      change q3.reasm = _
      rw [reasmSame, q2Eq]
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
          · exact evSix
          · simp [age, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
    obtain ⟨related, atTime, onTime⟩ :=
      atSt.arrive_routed_onTime (xs := [.below b]) now packet actual runs agedInv
        (redirect.trans prelude.redirect) pathEq reasmEq
        observations.1 observations.2.1 observations.2.2.1 observations.2.2.2 nowEq
        (by rw [agedEq, ended]) (by rw [clock]; exact timed) (about := .inr whole)
    exact ⟨_, es, actual, six, limits,
      ⟨⟨c, e4, e6, r4, r6, _, related⟩, htail.append fun e he => ipEvQuiet_of_preservesSix (preserves e he)⟩, atTime, onTime⟩
  rcases outcome with ⟨same, step, silent⟩ | ⟨same, addressed, ⟨err, stops⟩, full, left⟩ |
    ⟨drops, q2, q2Eq, dropsRun, quiet, inv', ended, redirect, silent⟩ | ⟨drops, q2, owe, sg6, err, q2Eq, dropsRun, selected, reject, inv', ended, redirect, judges⟩
  · exact .inl <| atSt.arrive_v6_quiet_tail htail now p mc admitted prelude (same ▸ run) step silent
  · rw [same] at actual
    have leftOriginal := prelude.leftOwed left
    obtain ⟨related, atTime, onTime⟩ :=
      atSt.arrive_routed_onTime (xs := []) now packet actual prelude.run
        prelude.inv prelude.redirect prelude.routes prelude.reasm
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        (by rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> exact .nil)
        prelude.clock prelude.aged (by rw [clock]; exact prelude.timed) (about := .inl prelude.unjudged)
    rw [List.append_nil] at related
    have control : r.controlOnly (l ++ pre) (RfcFormIpReading.ipReading.below (downs h) (.record b)) := by
      intro endState runs
      refine IpEvolvedState.controlOnlyAt_held ?_
      rw [ipNativeRoutedRuns_hostConfig_det runs related.runsInit, related.hostConfig_eq]
      simpa [b, packet, RfcFormIpReading.ipReading, Whole.controlOnly, ipWire_eq_ev] using
        (show (∃ pos, Accepted6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) 58 pos) ∨
            (∃ e, Ipv6HasError (protocolConfig6 (hostOf c e4 e6 st.groups4 st.groups6)) (wire p.val) e) from
          Or.inr ⟨err, stops.1⟩)
    exact .inr ⟨_, pre, actual, by rwa [prelude.ring] at full, prelude.ring,
      atSt.waiting_of_leftOwed now admitted leftOriginal, control,
      ⟨⟨c, e4, e6, r4, r6, _, related.leave6 control full (.inr ⟨err, stops⟩)⟩,
        htail.append fun e he => ipEvQuiet_of_preservesSix (preSix e he)⟩, atTime, onTime⟩
  · rw [callClock] at dropsRun ended
    have reads := arrivalEv6_reads (c₀ := c₀) (.recv6 (wire p.val) mc .none) s1.host.now named none
    refine .inl <| finish q2Eq dropsRun inv' ended redirect rfl rfl rfl ⟨reads.1.trans rfl, reads.2.1.trans rfl, reads.2.2.1.trans rfl,
      reads.2.2.2.1.trans rfl⟩ (fun time some_ => by cases reads.2.2.2.2.symm.trans some_)
      (arrivalEv6_preservesSix (by simp [Whole.Ev.Reconfig]) _ _ _)
      (judgedStep_silent (cfgAfter q2Eq) silent (arrivalEv6_step (cfgAfter q2Eq) (by simp [Whole.Ev.Reconfig])
        (.inl (by rw [q2Eq]; exact prelude.aged.symm)) (fun no => absurd rfl no) (takingAt q2Eq) (fun _ none => by cases none) quiet))
  · rw [callClock] at dropsRun selected reject inv' ended judges
    rw [show (castOf (if mc then .Multicast else .Unicast) != .unicast) = mc from castRead] at reject judges
    have sameTime : ipEvolvedTime c₀ (.normal (.reject6 t (wire p.val) mc err owe)) = some (callNow now).val :=
      congrArg some (callNow_val now).symm
    have reads := arrivalEv6_reads (c₀ := c₀) (.reject6 t (wire p.val) mc err owe) (callNow now) named sg6
    refine .inl <| finish q2Eq dropsRun inv' ended redirect rfl rfl rfl ⟨reads.1.trans rfl, reads.2.1.trans rfl, reads.2.2.1.trans rfl,
      reads.2.2.2.1.trans rfl⟩ (fun time some_ => (Option.some.inj (reads.2.2.2.2.symm.trans some_)).symm)
      (arrivalEv6_preservesSix (by simp [Whole.Ev.Reconfig]) _ _ _)
      (judges (callNow_val now) (cfgAfter q2Eq) atSt.routes4Eq atSt.routes6Eq rfl (atSt.clean6.of_same_routes prelude.routes)
        (arrivalEv6_step (cfgAfter q2Eq) (by simp [Whole.Ev.Reconfig]) (.inr sameTime) (fun _ => sameTime) (fun d same => ?_) ?_ ?_))
    · have clockEq : s1.host.now = callNow now := UScalar.eq_of_val_eq
        ((prelude.routed (takenFor6_routes (Option.isSome_iff_exists.mpr ⟨d, same⟩))).trans (callNow_val now).symm)
      rw [← clockEq]
      exact takingAt q2Eq d same
    · intro gw selection
      rw [atSt.routes6Eq]
      simpa only [t, callNow_val, callTime] using selected gw selection
    · exact reject

/-- The same, of the state alone. -/
theorem IpNativeUnifiedAt.arrive_v6_decode_error
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (admitted : s.host.now.val ≤ callTime now)
    (decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok decoded)
    (wrong : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_) :
    IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀) (ctor := ctor) s l h now p mc ∨
    IpNativeUnifiedV6WaitsOn (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now p mc :=
  (atSt.arrive_v6_decode_error_quiet (l₀ := l) now p mc (.refl) admitted decoded decode wrong).imp
    (fun ⟨s', es, run, six, limits, reached, timed, onTime⟩ => ⟨s', es, run, six, limits, reached.1, timed, onTime⟩)
    (fun ⟨s', es, run, full, ring, waiting, control, reached, timed, onTime⟩ =>
      ⟨s', es, run, full, ring, waiting, control, reached.1, timed, onTime⟩)

#print axioms IpNativeUnifiedAt.arrive_v6_decode_error_quiet
#print axioms IpNativeUnifiedAt.arrive_v6_decode_error

end StackGlue.Poll
