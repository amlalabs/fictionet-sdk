import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalControl
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Top.Arrive.Packet

/-! Shared conditional native IPv6 route-clock prelude for control receipt. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

structure UnifiedV6ArrivalPrelude
    (c₀ c : Config) (e4₀ e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv)
    (st : IpEvolvedState) (now : U64) (s1 : StackDriven.IpState R MB) (q1 : Whole.State)
    (pre : List IpNativeRoutedEv) : Prop where
  inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1
  reasm : q1.reasm = st.q.reasm
  routes : q1.paths.routes = st.q.paths.routes
  redirect : redirOf s1.host = redirOf s.host
  run : Machines.Rfc.Runs (· = st)
    (IpNativeRoutedStep c₀) pre { st with q := q1 }
  shape : pre = [] ∨ ∃ k4 k6, pre = [.evolved (.normal (.age (callNow now).val k4 k6))]
  timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) pre
  clock : s1.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre)
  aged : q1.aged = s1.host.now.val
  admitted : s1.host.now.val ≤ callTime now
  arrive (p : Slice U8) (mc : Bool) {a next} :
    v6.arrive (ipMem R MB) s1 (callNow now) (if mc then .Multicast else .Unicast) p = ok (a, next) →
    (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (a, next)
  leftOwed : LeftOwed (ipMem R MB) s1.host (callNow now) → LeftOwed (ipMem R MB) s.host (callNow now)
  /-- The clock's step leaves the messages IP owes. -/
  ring : s1.host.icmp = s.host.icmp
  /-- With IPv6 routes the arrival has moved the clock to the call's. -/
  routed : s1.host.routes6_len ≠ 0#usize → s1.host.now.val = callTime now

/-- The step of the clock is about no packet to be judged. -/
theorem UnifiedV6ArrivalPrelude.unjudged
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ s l st now s1 q1 pre}
    (prelude : UnifiedV6ArrivalPrelude (R := R) (MB := MB) c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ s l st now s1 q1 pre) :
    pre.all unjudged = true := by
  rcases prelude.shape with rfl | ⟨k4, k6, rfl⟩ <;> rfl

/-- Read the actual optional route-clock update once, with its exact local
model age and the reached native IPv6 demultiplexing boundary. -/
theorem IpNativeUnifiedAt.v6_arrival_prelude
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (admitted : s.host.now.val ≤ callTime now) :
    ∃ s1 q1 pre, UnifiedV6ArrivalPrelude c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ s l st now s1 q1 pre := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  have limit : (callNow now).val < U64.max := by
    rw [callNow_val]
    have positive : 0 < U64.max := by rw [U64.max_eq]; decide
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have admittedNow : s.host.now.val ≤ (callNow now).val := by simpa only [callNow_val, callTime] using admitted
  obtain ⟨s1, q1, pre, setRun, s1Eq, inv1, reasm1, routes1, _, redirect1, prelude⟩ :=
    native_v6_arrival_clock_prelude_routed now atSt.inv.toRoutedInv atSt.aged (Or.inr admittedNow)
  let st1 := { st with q := q1 }
  have configAt {q' : Whole.State} {s' : StackDriven.IpState R MB}
      (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q') :
      ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase inv.six (inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) inv.loopback inv.timeout4
  have preRuns : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) pre st1 := by
    have init : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) [] st := .nil rfl
    rcases prelude with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, step⟩
    · exact init
    · have native : IpNativeRoutedStep c₀ st (.evolved (.normal (.age (callNow now).val k4 k6))) st1 := by
        refine ⟨(IpEvolvedStep.normal id q1 (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
        change Whole.Step (st.hostConfig c₀) ipChoices st.q _ q1
        rw [configAt atSt.inv.toRoutedInv]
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
  have outer (p : Slice U8) (mc : Bool) {a next}
      (native : v6.arrive mem s1 (callNow now) (if mc then .Multicast else .Unicast) p = ok (a, next)) :
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (a, next) := by
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let updated ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let cast ← cast6 mc
               v6.arrive mem { s with host := updated } (callNow now) cast p) = _
    have castRun : cast6 mc = ok link := by cases mc <;> rfl
    rw [setRun, bind_tc_ok, castRun, bind_tc_ok, ← s1Eq]
    exact native
  have waiting (left : LeftOwed mem s1.host (callNow now)) : LeftOwed mem s.host (callNow now) := by
    change (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now)
      else ok s.host) = ok s1.host at setRun
    by_cases empty : s.host.routes6_len = 0#usize
    · simp only [empty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at setRun
      rwa [setRun]
    · have nativeSet : Host.set_now mem s.host (callNow now) = ok s1.host := by simpa [empty] using setRun
      exact native_leftOwed_of_set_now nativeSet limit left
  have ring : s1.host.icmp = s.host.icmp := by
    change (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now)
      else ok s.host) = ok s1.host at setRun
    split_ifs at setRun
    · exact (native_set_now_preserves_icmp_redir setRun).1
    · exact (congrArg (fun host => host.icmp) (Result.ok_injective setRun)).symm
  have routed (some_ : s1.host.routes6_len ≠ 0#usize) : s1.host.now.val = t := by
    rw [v6_arrival_clock_of_routes atSt.inv.toRoutedInv now (Or.inr admittedNow) setRun some_, callNow_val]
    rfl
  have shape : pre = [] ∨ ∃ k4 k6, pre = [.evolved (.normal (.age (callNow now).val k4 k6))] := by
    rcases prelude with ⟨pre, _, _⟩ | ⟨k4, k6, pre, _, _, _, _⟩
    · exact Or.inl pre
    · exact Or.inr ⟨k4, k6, pre⟩
  exact ⟨s1, q1, pre, ⟨inv1, reasm1, routes1, redirect1, preRuns, shape,
    preAt, preClock.1, preClock.2.1, preClock.2.2, outer, waiting, ring, routed⟩⟩

/-- Append the on-time local routed history of a packet to the unified history. -/
theorem IpNativeUnifiedAt.arrive_routed_onTime
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st es q' xs a}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (now : U64) (packet : fictionet_interface_packets.IpInput (Slice U8))
    {s' : StackDriven.IpState R MB}
    (actual : (ipTakes R MB).arrive s now (.Packet packet) = ok (a, s'))
    (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q' })
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (redir : redirOf s'.host = redirOf s.host)
    (routes : q'.paths.routes = st.q.paths.routes) (reasm : q'.reasm = st.q.reasm)
    (below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)))
    (down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)))
    (nowEq : s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) (aged : q'.aged = s'.host.now.val)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At
      ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es)
    (silent : tookAbove RfcFormIpReading.ipReading h xs = [] := by rfl)
    (about : es.all unjudged = true ∨
      Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' } := by exact .inl rfl)
    (taken : ∀ b, .offered b ∉ xs := by simp) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs) { st with q := q' } ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  have mtu : c.mtu = c₀.mtu := atSt.mtu_eq_base
  have fit := ip_arrive_keeps_six_fit actual
  have reached := atSt.of_routed_suffix runs inv (IpLayerTop.arrive_packet StackDriven.ipMem_laws actual).2 fit.2.1
    fit.limit4_eq redir routes (by rw [reasm]; exact atSt.v6_entries) nowEq aged below above up down
    (errorTimes4_silent runs (List.Subset.refl _) (above.trans silent)) about taken
  exact ⟨reached, timed,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k entry member _ => atSt.inv.toRoutedInv.sound k entry member)
      reached.runsInit inv.heldNone (fun f member => by rw [← mtu]; exact inv.owedWire f member) timed⟩

end StackGlue.Poll
