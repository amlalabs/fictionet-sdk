import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Terminal

/-! Exact native IPv6 quiet receipts on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact native Done receipt, including the reached capacity-aware
cursor and the actual interval of the emitted IPv6 history. -/
def IpNativeUnifiedV6Done
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (p : Slice U8) (mc : Bool) : Prop :=
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
    ∃ s' es, (ipTakes R MB).arrive s now (.Packet packet) = ok (.Done, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ [.below (.Packet packet)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- Record an exact receive whose body returns Done or Aeneas Up without
further native or model mutation beyond the actual conditional route clock. -/
theorem IpNativeUnifiedAt.arrive_v6_observed
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (readback : Option (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) → Upward → Prop)
    (receive : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      ∃ u out, readback u out ∧
        v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (u.elim .Done .Up, s1) ∧
        Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv6 (wire p.val) mc out) q1 ∧
        List.Forall₂ RfcFormIpReading.ipReading.up
          (ups ((.below (.Packet (.Ipv6 p mc)) :: answer (u.elim .Done .Up)) : List IpEv))
          (ipNativeRoutedUp c₀ (.evolved (.normal (.recv6 (wire p.val) mc out))))) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
    ∃ u out s' es q', readback u out ∧
      (ipTakes R MB).arrive s now (.Packet packet) = ok (u.elim .Done .Up, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet packet) :: answer (u.elim .Done .Up)) { st with q := q' } ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  intro r packet
  let mem := ipMem R MB
  let s0 := withShadowSix s e6
  let q0 := withShadowQSix st.q s.host.six e6
  let st0 : IpEvolvedState := { st with q := q0 }
  obtain ⟨s1, q1, pre, setNow, host, inv, reasm, routes, modelSix, redirect, prelude⟩ :=
    native_v6_arrival_clock_prelude_routed now atSt.inv.shadowRouted atSt.aged monotone
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have cast : cast6 mc = ok link := by unfold cast6; dsimp only [link]; cases mc <;> rfl
  obtain ⟨u, out, read, received, step, readUp⟩ := receive inv
  let a : layer.Arrival _ fictionet_interface_packets.Taken := u.elim .Done .Up
  let xs : List IpEv := .below (.Packet packet) :: answer a
  have packetRun : (ipTakes R MB).arrive s0 now (.Packet packet) = ok (a, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← (if s0.host.routes6_len != 0#usize then Host.set_now mem s0.host (callNow now) else ok s0.host)
               let c0 ← cast6 mc
               v6.arrive mem { s0 with host := h0 } (callNow now) c0 p) = _
    rw [setNow, bind_tc_ok, cast, bind_tc_ok, ← host]
    exact received
  let ev : IpNativeRoutedEv := .evolved (.normal (.recv6 (wire p.val) mc out))
  have normal {q q' : Whole.State} {e : Whole.Ev}
      (six : q.six = q0.six) (ordinary : ¬ e.Reconfig)
      (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q e q') :
      IpNativeRoutedStep c₀ { st with q := q } (.evolved (.normal e)) { st with q := q' } := by
    refine ⟨q', (Whole.hostStep_iff ordinary).2 ?_, rfl⟩
    have config : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
      rw [atSt.addrs4Eq, six]
      exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six
    change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q e q'
    rwa [config]
  have recv := normal modelSix (by simp [Whole.Ev.Reconfig] : ¬ (Whole.Ev.recv6 (wire p.val) mc out).Reconfig) step
  have facts :
      Machines.Rfc.Runs (· = st0) (IpNativeRoutedStep c₀) (pre ++ [ev]) { st with q := q1 } ∧
      (∀ e ∈ pre ++ [ev], IpNativeRoutedEv.PreservesSix e) ∧
      r.At (r.clock l now) (pre ++ [ev]) ∧
      s1.host.now.val = r.latest (l ++ (pre ++ [ev])) ∧ q1.aged = s1.host.now.val := by
    rcases prelude with ⟨rfl, hs1, hq1⟩ | ⟨k4, k6, rfl, clock, age, le, ageStep⟩
    · refine ⟨.snoc (.nil (by exact congrArg (fun q => ({ st with q := q } : IpEvolvedState)) hq1)) recv,
        by simp [ev, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig],
        ?_, ?_, ?_⟩
      · intro e member t timed
        simp only [List.nil_append, List.mem_singleton] at member
        subst e
        cases timed
      · rw [hs1, List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero]
        exact atSt.now_eq
      · rw [hq1, hs1]
        exact atSt.aged
    · let ageEv : IpNativeRoutedEv := .evolved (.normal (.age (callNow now).val k4 k6))
      have ageRun := normal rfl (by simp [Whole.Ev.Reconfig] : ¬ (Whole.Ev.age (callNow now).val k4 k6).Reconfig) ageStep
      have initial : Machines.Rfc.Runs (· = st0) (IpNativeRoutedStep c₀) [] st0 := .nil rfl
      have agedRun : Machines.Rfc.Runs (· = st0) (IpNativeRoutedStep c₀) [ageEv] { st with q := q1 } := by
        simpa only [List.nil_append] using initial.snoc ageRun
      refine ⟨.snoc agedRun recv,
        by simp [ev, IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig], ?_, ?_,
        by rw [age, clock]⟩
      · intro e member t timed
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · change some (callNow now).val = some t at timed
          injection timed with timed
          have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
            simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
          change s.host.now.val ≤ (callNow now).val at le
          rw [hclk, ← callNow_val]
          omega
        · cases timed
      · change s1.host.now.val = r.latest (l ++ ([ageEv] ++ [ev]))
        rw [← List.append_assoc, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ _ rfl, latest_singleton_none _ _ rfl, Nat.max_zero,
          ← atSt.now_eq, clock]
        change s.host.now.val ≤ (callNow now).val at le
        omega
  obtain ⟨run, preserves, timed, clock, aged⟩ := facts
  have below : (pre ++ [ev]).flatMap (ipNativeRoutedBelow c₀) =
      tookBelow RfcFormIpReading.ipReading h xs := by
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> cases u <;>
      simp [xs, a, answer, ipNativeRoutedBelow, ipEvolvedBelow, ev, packet, tookBelow, RfcFormIpReading.ipReading,
        Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev]
  have above : (pre ++ [ev]).flatMap (ipNativeRoutedAbove c₀) =
      tookAbove RfcFormIpReading.ipReading h xs := by
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> cases u <;>
      simp [xs, a, answer, ipNativeRoutedAbove, ipEvolvedAbove, ev, tookAbove, Whole.whole, Machines.Rfc.ofSteps]
  have up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs)
      ((pre ++ [ev]).flatMap (ipNativeRoutedUp c₀)) := by
    have silent : pre.flatMap (ipNativeRoutedUp c₀) = [] := by
      rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> rfl
    rw [List.flatMap_append, silent, List.nil_append, List.flatMap_singleton]
    exact readUp
  have down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs)
      ((pre ++ [ev]).flatMap (ipNativeRoutedDown c₀)) := by
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> cases u <;>
      simp [xs, a, answer, ipNativeRoutedDown, ipEvolvedDown, ev, downs, Whole.whole, Machines.Rfc.ofSteps]
  obtain ⟨s', actual, six, limits, reached⟩ := atSt.arrive_packet_of_routed_shadow_suffix now packet packetRun
    run preserves inv redirect routes (by rw [reasm]; exact atSt.v6_entries) clock aged below above up down
  have mtu : c.mtu = c₀.mtu := atSt.mtu_eq_base
  exact ⟨u, out, s', pre ++ [ev], _, read, actual, six, limits, reached, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k re hm _ => atSt.inv.shadowRouted.sound k re hm)
      reached.runsInit inv.heldNone (fun f hf => by rw [← mtu]; exact inv.owedWire f hf) timed⟩

theorem IpNativeUnifiedAt.arrive_v6_done
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (done : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (.Done, s1) ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv6 (wire p.val) mc .none) q1) :
    IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := st.groups4) (g6 := st.groups6) (six₀ := six₀)
      (ctor := ctor) s l h now p mc := by
  unfold IpNativeUnifiedV6Done
  obtain ⟨u, out, s', es, q', ⟨eq, _⟩, actual, six, limits, reached, timed, onTime⟩ :=
    atSt.arrive_v6_observed now p mc monotone (fun u out => u = none ∧ out = .none) (by
      intro s1 q1 inv
      obtain ⟨received, step⟩ := done inv
      exact ⟨none, .none, ⟨rfl, rfl⟩, received, step, .nil⟩)
  subst u
  exact ⟨s', es, actual, six, limits, ⟨c, e4, e6, r4, r6, { st with q := q' }, reached⟩, timed, onTime⟩

/-- The actual unaddressed whole packet returns Done at native capacity. -/
theorem IpNativeUnifiedAt.arrive_v6_unaddressed
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (unaddressed : ¬ Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := st.groups4) (g6 := st.groups6) (six₀ := six₀)
      (ctor := ctor) s l h now p mc :=
  atSt.arrive_v6_done now p mc monotone
    (fun inv => native_v6_arrive_unaddressed_routed inv (callNow now) p mc unaddressed)

/-- The actual no-next-header, IPsec and oversized upper terminals
return Done at native capacity. -/
theorem IpNativeUnifiedAt.arrive_v6_terminal
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := st.groups4) (g6 := st.groups6) (six₀ := six₀)
      (ctor := ctor) s l h now p mc :=
  atSt.arrive_v6_done now p mc monotone
    (fun inv => native_v6_arrive_terminal_routed inv (callNow now) p mc header decode addressed terminal)

end StackGlue.Poll
