import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollAnyIpV6ArrivalTransport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent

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

/-- Parameterized Done receipt over any state relation `Rel`. -/
def IpNativeUnifiedV6DoneOn
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix}
    (Rel : StackDriven.IpState R MB → List IpNativeRoutedEv → List IpEv → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (p : Slice U8) (mc : Bool) : Prop :=
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
    ∃ s' es, (ipTakes R MB).arrive s now (.Packet packet) = ok (.Done, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      Rel s' (l ++ es) (h ++ [.below (.Packet packet)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)

/-- Exact native Done receipt, including the reached capacity-aware
cursor and the actual interval of the emitted IPv6 history. -/
abbrev IpNativeUnifiedV6Done
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (p : Slice U8) (mc : Bool) : Prop :=
  IpNativeUnifiedV6DoneOn (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
    (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) s l h now p mc

/-- Quiet-tail Done receipt over `IpQuietFrom (IpNativeUnifiedRel ...) l₀`. -/
abbrev IpNativeUnifiedV6DoneQuiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} (l₀ : List IpNativeRoutedEv)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (now : U64) (p : Slice U8) (mc : Bool) : Prop :=
  IpNativeUnifiedV6DoneOn (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
    (IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀) s l h now p mc

/-- Quiet-tail version of `arrive_v6_observed`: also certifies `∀ e ∈ es, IpEvQuiet e`. -/
theorem IpNativeUnifiedAt.arrive_v6_observed_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (readback : StackDifftest.StackHost R MB → Option (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) → Upward → Prop)
    (receive : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      ∃ u out, readback s1.host u out ∧
        v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (u.elim .Done .Up, s1) ∧
        Whole.Step (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) ipChoices q1
          (.recv6 (wire p.val) mc out) q1 ∧
        List.Forall₂ RfcFormIpReading.ipReading.up
          (ups ((.below (.Packet (.Ipv6 p mc)) :: answer (u.elim .Done .Up)) : List IpEv))
          (ipNativeRoutedUp c₀ (.evolved (.normal (.recv6 (wire p.val) mc out))))) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
    ∃ u out s' es q', readback (withShadowSix s' e6).host u out ∧
      (s'.host.routes6_len ≠ 0#usize → s'.host.now.val = callTime now) ∧
      (ipTakes R MB).arrive s now (.Packet packet) = ok (u.elim .Done .Up, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet packet) :: answer (u.elim .Done .Up)) { st with q := q' } ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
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
  let ev : IpNativeRoutedEv := arrivalEv6 (.recv6 (wire p.val) mc out) s1.host.now
    (takenFor6 s1.host (wire p.val)).v6 none
  obtain ⟨readBelow, readAbove, readUps, readDown, readTime⟩ := arrivalEv6_reads (c₀ := c₀)
    (.recv6 (wire p.val) mc out) s1.host.now (takenFor6 s1.host (wire p.val)).v6 none
  have untimed : ipNativeRoutedTime c₀ ev = none := readTime
  have config {q : Whole.State} (six : q.six = q0.six) (loopback : q.loopback = q0.loopback)
      (timeout : q.timeout4 = q0.timeout4) (gateway : q.gateway4 = q0.gateway4) :
      ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    refine (IpEvolvedState.hostConfig_of_now six loopback timeout gateway).trans ?_
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.shadowRouted.six (atSt.inv.shadowRouted.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.shadowRouted.loopback atSt.inv.shadowRouted.timeout4
  have normal {q q' : Whole.State} {e : Whole.Ev}
      (six : q.six = q0.six) (loopback : q.loopback = q0.loopback) (timeout : q.timeout4 = q0.timeout4)
      (gateway : q.gateway4 = q0.gateway4) (ordinary : ¬ e.Reconfig)
      (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q e q')
      (other : endsReasm4 e = false := by rfl) (quiet : ¬ e.SetsHost := by not_sets_host) :
      IpNativeRoutedStep c₀ { st with q := q } (.evolved (.normal e)) { st with q := q' } := by
    refine ⟨(IpEvolvedStep.normal quiet q' ordinary ?_), IpEvolvedEv.noEnd4 other⟩
    change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q e q'
    rwa [config six loopback timeout gateway]
  have agedNow : q1.aged = s1.host.now.val := by
    rcases prelude with ⟨_, hs1, hq1⟩ | ⟨_, _, _, clock, age, _, _⟩
    · rw [hq1, hs1]; exact atSt.aged
    · rw [age, clock]
  have recv : IpNativeRoutedStep c₀ { st with q := q1 } ev { st with q := q1 } :=
    arrivalEv6_step (config modelSix (inv.loopback.trans atSt.inv.shadowRouted.loopback.symm)
      (inv.timeout4.trans atSt.inv.shadowRouted.timeout4.symm) (inv.gateway4.trans atSt.inv.shadowRouted.gateway4.symm))
      (by simp [Whole.Ev.Reconfig]) (.inl agedNow.symm)
      (fun no => absurd rfl no)
      (fun _ named => takenFor6_taking inv (by rw [atSt.cfgBase]) atSt.routes6Eq named)
      (fun _ none => by cases none) step
  have keptSix : ev.PreservesSix := arrivalEv6_preservesSix (by simp [Whole.Ev.Reconfig]) _ _ _
  have facts :
      Machines.Rfc.Runs (· = st0) (IpNativeRoutedStep c₀) (pre ++ [ev]) { st with q := q1 } ∧
      (∀ e ∈ pre ++ [ev], IpNativeRoutedEv.PreservesSix e) ∧
      r.At (r.clock l now) (pre ++ [ev]) ∧
      s1.host.now.val = r.latest (l ++ (pre ++ [ev])) ∧ q1.aged = s1.host.now.val := by
    rcases prelude with ⟨rfl, hs1, hq1⟩ | ⟨k4, k6, rfl, clock, age, le, ageStep⟩
    · refine ⟨.snoc (.nil (by exact congrArg (fun q => ({ st with q := q } : IpEvolvedState)) hq1)) recv,
        fun e member => by rw [List.nil_append, List.mem_singleton] at member; subst e; exact keptSix,
        ?_, ?_, ?_⟩
      · intro e member t timed
        simp only [List.nil_append, List.mem_singleton] at member
        subst e
        rw [show r.time ev = none from untimed] at timed; cases timed
      · rw [hs1, List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ untimed, Nat.max_zero]
        exact atSt.now_eq
      · rw [hq1, hs1]
        exact atSt.aged
    · let ageEv : IpNativeRoutedEv := .evolved (.normal (.age (callNow now).val k4 k6))
      have ageRun := normal rfl rfl rfl rfl (by simp [Whole.Ev.Reconfig] : ¬ (Whole.Ev.age (callNow now).val k4 k6).Reconfig) ageStep
      have initial : Machines.Rfc.Runs (· = st0) (IpNativeRoutedStep c₀) [] st0 := .nil rfl
      have agedRun : Machines.Rfc.Runs (· = st0) (IpNativeRoutedStep c₀) [ageEv] { st with q := q1 } := by
        simpa only [List.nil_append] using initial.snoc ageRun
      refine ⟨.snoc agedRun recv,
        fun e member => by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · simp [IpNativeRoutedEv.PreservesSix, IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig]
          · exact keptSix, ?_, ?_,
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
        · rw [show r.time ev = none from untimed] at timed; cases timed
      · change s1.host.now.val = r.latest (l ++ ([ageEv] ++ [ev]))
        rw [← List.append_assoc, IpLayerTop.latest_append, IpLayerTop.latest_append,
          latest_singleton_some _ _ _ rfl, latest_singleton_none _ _ untimed, Nat.max_zero,
          ← atSt.now_eq, clock]
        change s.host.now.val ≤ (callNow now).val at le
        omega
  obtain ⟨run, preserves, timed, clock, aged⟩ := facts
  have below : (pre ++ [ev]).flatMap (ipNativeRoutedBelow c₀) =
      tookBelow RfcFormIpReading.ipReading h xs := by
    rw [List.flatMap_append, List.flatMap_singleton, show ipNativeRoutedBelow c₀ ev = _ from readBelow]
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> cases u <;>
      simp [xs, a, answer, ipNativeRoutedBelow, ipEvolvedBelow, packet, tookBelow, RfcFormIpReading.ipReading,
        Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev]
  have above : (pre ++ [ev]).flatMap (ipNativeRoutedAbove c₀) =
      tookAbove RfcFormIpReading.ipReading h xs := by
    rw [List.flatMap_append, List.flatMap_singleton, show ipNativeRoutedAbove c₀ ev = _ from readAbove]
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> cases u <;>
      simp [xs, a, answer, ipNativeRoutedAbove, ipEvolvedAbove, tookAbove, Whole.whole, Machines.Rfc.ofSteps]
  have up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs)
      ((pre ++ [ev]).flatMap (ipNativeRoutedUp c₀)) := by
    have silent : pre.flatMap (ipNativeRoutedUp c₀) = [] := by
      rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> rfl
    rw [List.flatMap_append, silent, List.nil_append, List.flatMap_singleton,
      show ipNativeRoutedUp c₀ ev = _ from readUps]
    exact readUp
  have down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs)
      ((pre ++ [ev]).flatMap (ipNativeRoutedDown c₀)) := by
    rw [List.flatMap_append, List.flatMap_singleton, show ipNativeRoutedDown c₀ ev = _ from readDown]
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> cases u <;>
      simp [xs, a, answer, ipNativeRoutedDown, ipEvolvedDown, downs, Whole.whole, Machines.Rfc.ofSteps]
  obtain ⟨s', actual, six, limits, shadow, reached⟩ := atSt.arrive_packet_of_routed_shadow_state now packet packetRun
    run preserves inv redirect routes (by rw [reasm]; exact atSt.v6_entries) clock aged below above up down
  have mtu : c.mtu = c₀.mtu := atSt.mtu_eq_base
  have moved (some_ : s'.host.routes6_len ≠ 0#usize) : s'.host.now.val = callTime now := by
    change (withShadowSix s' e6).host.routes6_len ≠ 0#usize at some_
    change (withShadowSix s' e6).host.now.val = callTime now
    rw [shadow] at some_ ⊢
    rw [v6_arrival_clock_of_routes atSt.inv.shadowRouted now monotone setNow some_, callNow_val]
    rfl
  exact ⟨u, out, s', pre ++ [ev], _, by rw [shadow]; exact read, moved, actual, six, limits, reached,
    fun e he => ipEvQuiet_of_preservesSix (preserves e he), timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k re hm _ => atSt.inv.shadowRouted.sound k re hm)
      reached.runsInit inv.heldNone (fun f hf => by rw [← mtu]; exact inv.owedWire f hf) timed⟩

/-- Record an exact receive whose body returns Done or Aeneas Up without
further native or model mutation beyond the actual conditional route clock.
The receive is judged by the host that accepts the packet at that clock, so
its event names the address taken in, if there is one. -/
theorem IpNativeUnifiedAt.arrive_v6_observed
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (readback : StackDifftest.StackHost R MB → Option (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) → Upward → Prop)
    (receive : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      ∃ u out, readback s1.host u out ∧
        v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (u.elim .Done .Up, s1) ∧
        Whole.Step (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) ipChoices q1
          (.recv6 (wire p.val) mc out) q1 ∧
        List.Forall₂ RfcFormIpReading.ipReading.up
          (ups ((.below (.Packet (.Ipv6 p mc)) :: answer (u.elim .Done .Up)) : List IpEv))
          (ipNativeRoutedUp c₀ (.evolved (.normal (.recv6 (wire p.val) mc out))))) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    let packet := fictionet_interface_packets.IpInput.Ipv6 p mc
    ∃ u out s' es q', readback (withShadowSix s' e6).host u out ∧
      (s'.host.routes6_len ≠ 0#usize → s'.host.now.val = callTime now) ∧
      (ipTakes R MB).arrive s now (.Packet packet) = ok (u.elim .Done .Up, s') ∧
      s'.host.six = s.host.six ∧ s'.host.address_limits = s.host.address_limits ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es)
        (h ++ .below (.Packet packet) :: answer (u.elim .Done .Up)) { st with q := q' } ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) :=
  let ⟨u, out, s', es, q', h1, h2, h3, h4, h5, h6, _, h7, h8⟩ :=
    atSt.arrive_v6_observed_quiet now p mc monotone readback receive
  ⟨u, out, s', es, q', h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem IpNativeUnifiedAt.arrive_v6_done_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l₀ s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (done : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (.Done, s1) ∧
      Whole.Step (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) ipChoices q1
        (.recv6 (wire p.val) mc .none) q1) :
    IpNativeUnifiedV6DoneQuiet (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (ctor := ctor) l₀ s l h now p mc := by
  unfold IpNativeUnifiedV6DoneQuiet IpNativeUnifiedV6DoneOn
  obtain ⟨u, out, s', es, q', ⟨eq, _⟩, _, actual, six, limits, reached, hq, timed, onTime⟩ :=
    atSt.arrive_v6_observed_quiet now p mc monotone (fun _ u out => u = none ∧ out = .none) (by
      intro s1 q1 inv
      obtain ⟨received, step⟩ := done inv
      exact ⟨none, .none, ⟨rfl, rfl⟩, received, step, .nil⟩)
  subst u
  exact ⟨s', es, actual, six, limits, ⟨⟨c, e4, e6, r4, r6, { st with q := q' }, reached⟩, htail.append hq⟩, timed, onTime⟩

theorem IpNativeUnifiedAt.arrive_v6_done
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (done : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (.Done, s1) ∧
      Whole.Step (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) ipChoices q1
        (.recv6 (wire p.val) mc .none) q1) :
    IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (ctor := ctor) s l h now p mc :=
  let ⟨s', es, h1, h2, h3, h4, h5, h6⟩ := atSt.arrive_v6_done_quiet (l₀ := l) (.refl) now p mc monotone done
  ⟨s', es, h1, h2, h3, h4.1, h5, h6⟩

theorem IpNativeUnifiedAt.arrive_v6_terminal_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor l₀ s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom IpEvQuiet l₀ l)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    IpNativeUnifiedV6DoneQuiet (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (ctor := ctor) l₀ s l h now p mc :=
  atSt.arrive_v6_done_quiet htail now p mc monotone
    (fun {s1 _} inv => by
      by_cases accepted :
          Addressed6 (hostTaking6 c e4 e6 st.groups4 st.groups6 s1.host (wire p.val)) (wire p.val)
      · exact native_v6_arrive_no_delivery inv (callNow now) p mc header decode accepted terminal
      · exact ⟨(native_v6_arrive_not_accepted inv (callNow now) p mc accepted).1,
          recv6_nothing fun _ _ taken => absurd taken.2.1 accepted⟩)

/-- The actual no-next-header, IPsec and oversized upper terminals
return Done at native capacity, whether the host accepts them or not. -/
theorem IpNativeUnifiedAt.arrive_v6_terminal
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (p : Slice U8) (mc : Bool)
    (monotone : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨
      (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    IpNativeUnifiedV6Done (c₀ := c₀) (e4₀ := e4₀) (g4 := g4) (g6 := g6) (six₀ := six₀)
      (ctor := ctor) s l h now p mc :=
  let ⟨s', es, h1, h2, h3, h4, h5, h6⟩ :=
    atSt.arrive_v6_terminal_quiet (l₀ := l) (.refl) now p mc monotone header decode terminal
  ⟨s', es, h1, h2, h3, h4.1, h5, h6⟩

end StackGlue.Poll
