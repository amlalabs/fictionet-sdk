import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativeArrivalHighMtu
import StackProofs.Top.Glue.PollEntryIpNativeArrivalApply6
import StackProofs.Top.Glue.PollEntryIpNativePreparedEmit

/-! Low-MTU (`68..575`) exact native packet drops, explicit framing of the
remaining low-MTU packet-body arrival seams, and unified `68..65535` arrival
and `IpNativeAdmittedOperations` assembly:
- `ipNativeEvolvedAt_arrive_v4_malformed`,
  `ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576`, and
  `ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576` prove exact native packet
  drops, histories, and timing across `68..575`;
- `IpNativeLowMtuPacketObligation` frames only the two remaining low-MTU
  packet-body seams (addressed IPv4 / `acquiring4` and multicast-accepted IPv6);
- `ipNativeEvolvedRel_arrive_full_range` and
  `ipNativeAdmittedOperations_full_range_empty_routes` unify high-MTU
  (`576..65535`), full-range link notices, and low-MTU (`68..575`) paths across
  the full `68..65535` native device MTU range.

How a native IPv4 arrival enters the IP layer: with IPv4 routes installed the call first sets
the host clock (`Host.set_now`) to the later of itself and the call's time, which the evolved spec
runs as one `.age` step at that time.
`ipNativeEvolvedAt_v4_enter` gives the entered layer and the steps before the packet is read;
`ipNativeEvolved_v4_done_close` closes an arrival that drops the packet with one untimed `.recv4`.
-/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtu

variable {R MB : Usize}

private theorem set_now_keeps_acquiring4 {h h' : StackDifftest.StackHost R MB} {now : U64}
    (hs : Host.set_now (ipMem R MB) h now = ok h') : h'.acquiring4 = h.acquiring4 := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; rfl)

private theorem set_now_keeps_redirect {h h' : StackDifftest.StackHost R MB} {now : U64}
    (hs : Host.set_now (ipMem R MB) h now = ok h') :
    redirOf h' = redirOf h ∧ h'.redirect4_set = h.redirect4_set := by
  unfold Host.set_now at hs; rw [call_time_eq, bind_ok] at hs
  split_ifs at hs <;> (simp only [bind_ok] at hs; have := Result.ok_injective hs; subst this; exact ⟨rfl, rfl⟩)

private theorem v4_enter_core
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpEvolvedEv),
      (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) =
        ok s1.host ∧
      s1 = { s with host := s1.host } ∧ s1.host.acquiring4 = s.host.acquiring4 ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 ∧
      q1.reasm = st.q.reasm ∧ q1.six = st.q.six ∧
      q1.paths.routes = st.q.paths.routes ∧ redirOf s1.host = redirOf s.host ∧
      s1.host.redirect4_set = s.host.redirect4_set ∧
      (pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ∧
         s1.host.now.val = max (callNow now).val s.host.now.val ∧ q1.aged = max (callNow now).val s.host.now.val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (max (callNow now).val s.host.now.val) k4 k6) q1) := by
  by_cases hr4z : s.host.routes4_len = 0#usize
  · exact ⟨s, st.q, [], by simp [hr4z], rfl, rfl, atSt.inv, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨h0, hset, h0Now, _, _, hinv0⟩ := atSt.inv.with_set_now_later (callNow now)
    have hcn : (callNow (callNow now)).val = (callNow now).val := by rw [callNow_val, callNow_val]; omega
    have h0Now' : h0.now.val = max (callNow now).val s.host.now.val := by rw [h0Now, hcn]
    obtain ⟨k4, k6, q1, hStepA, hInvA, hShapeA⟩ :=
      hinv0.age_step (max (callNow now).val s.host.now.val) (by rw [atSt.aged]; exact Nat.le_max_right _ _)
        (by show _ ≤ h0.now.val; rw [h0Now'])
    have hb : (s.host.routes4_len != 0#usize) = true := by simpa using hr4z
    exact ⟨{ s with host := h0 }, q1, [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)],
      by simp only [hb, ↓reduceIte]; exact hset, rfl, set_now_keeps_acquiring4 hset, hInvA,
      by rw [hShapeA], by rw [hShapeA], by rw [hShapeA], (set_now_keeps_redirect hset).1,
      (set_now_keeps_redirect hset).2, Or.inr ⟨k4, k6, rfl, h0Now', by rw [hShapeA], hStepA⟩⟩

/-- The IP layer a native IPv4 arrival reads the packet at. Without IPv4 routes it is the layer
the call found; with them the clock was set to the later of itself and the call's time, which the spec runs as
one `.age` step. -/
theorem ipNativeEvolvedAt_v4_enter
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpEvolvedEv),
      (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) =
        ok s1.host ∧
      s1 = { s with host := s1.host } ∧ s1.host.acquiring4 = s.host.acquiring4 ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 ∧
      q1.reasm = st.q.reasm ∧ q1.six = st.q.six ∧
      (pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ∧
         s1.host.now.val = max (callNow now).val s.host.now.val ∧ q1.aged = max (callNow now).val s.host.now.val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (max (callNow now).val s.host.now.val) k4 k6) q1) := by
  obtain ⟨s1, q1, pre, hset, hs1, hacq, hinv1, hreasm, hsix, _, _, _, hpre⟩ := v4_enter_core now atSt
  exact ⟨s1, q1, pre, hset, hs1, hacq, hinv1, hreasm, hsix, hpre⟩

/-- A native IPv4 arrival that answers `.Done` at the entered layer `s1`, which the spec runs as
one untimed `.recv4` that changes nothing, after the steps `pre` of entering. -/
theorem ipNativeEvolved_v4_done_close
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {now : U64} {p : Slice U8} {link : fictionet_interface_packets.LinkCast}
    {s1 : StackDriven.IpState R MB} {q1 : Whole.State} {pre : List IpEvolvedEv}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hinv1 : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hq1Reasm : q1.reasm = st.q.reasm)
    (hpreCase : pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ∧
         s1.host.now.val = max (callNow now).val s.host.now.val ∧ q1.aged = max (callNow now).val s.host.now.val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (max (callNow now).val s.host.now.val) k4 k6) q1)
    (harr : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s1))
    (hstep4 : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1
      (.recv4 (wire p.val) (castOf link) .none) q1) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  let ev4 : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) .none)
  have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six (hinv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hinv1.loopback hinv1.timeout4
  have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ (pre ++ [ev4])) { st with q := q1 } := by
    rcases hpreCase with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, hStepA⟩
    · simpa [ev4] using atSt.snoc_normal hstep4 (by intro hr; cases hr)
    · rw [show l ++ ([.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ++ [ev4]) =
          (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) ++ [ev4] by simp]
      exact .snoc (atSt.snoc_normal hStepA (by intro hr; cases hr))
        (IpEvolvedStep.normal id q1 (by intro hr; cases hr) (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q1
          rw [hHost1]; exact hstep4))
  have hRunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev4])) { st with q := q1 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns1
  have hKept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev4]))
      (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _⟩ <;>
      exact kept_native_evolved_append hRunInit1 atSt.kept
        (by simp [ipEvolvedBelow, ev4, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
        (by simp [ipEvolvedAbove, ev4, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedUp, ev4, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedDown, ev4, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt1 : r.At (r.clock l now) (pre ++ [ev4]) := by
    intro x hx tx htx
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _⟩
    · simp only [List.nil_append, List.mem_singleton] at hx; subst hx; cases htx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change some (max (callNow now).val s.host.now.val) = some tx at htx; injection htx with htx
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
        rw [hclk, ← callNow_val]; omega
      · cases htx
  have hNowAged : s1.host.now.val = r.latest (l ++ (pre ++ [ev4])) ∧ q1.aged = s1.host.now.val := by
    rcases hpreCase with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, hs1n, hq1ag, _⟩
    · exact ⟨by rw [List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero], atSt.aged⟩
    · refine ⟨?_, by rw [hq1ag, hs1n]⟩
      rw [show l ++ ([.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ++ [ev4]) =
        (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) ++ [ev4] by simp,
        IpLayerTop.latest_append, IpLayerTop.latest_append,
        latest_singleton_some _ _ (max (callNow now).val s.host.now.val) rfl, latest_singleton_none _ _ rfl,
        Nat.max_zero, ← atSt.now_eq, hs1n]
      omega
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨pre ++ [ev4], fun _ => ⟨c, e4, e6, r4, r6, { st with q := q1 }, { atSt with
    places := atSt.places.kept (by keeps_places)
    runs := hRuns1, inv := hinv1, v6_entries := by rw [hq1Reasm]; exact atSt.v6_entries
    kept := hKept1, now_eq := hNowAged.1, aged := hNowAged.2 }⟩,
    hAt1, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv1.heldNone (fun f hf => by rw [← hMtu]; exact hinv1.owedWire f hf) hAt1,
    ⟨(fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩⟩

/-- One untimed step at the entered layer `s1`, from `q1` to `q'`, after the steps `pre` of
entering: the layer `s'` it leaves stands for the log grown by `pre` and the step, and the step is
on time. -/
theorem ipNativeEvolvedAt_v4_entered_untimed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {now : U64} {s1 s' : StackDriven.IpState R MB} {q1 q' : Whole.State} {pre : List IpEvolvedEv}
    {ev : Whole.Ev} {xs : List IpEv}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hinv1 : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1)
    (hpreCase : pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ∧
         s1.host.now.val = max (callNow now).val s.host.now.val ∧ q1.aged = max (callNow now).val s.host.now.val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (max (callNow now).val s.host.now.val) k4 k6) q1)
    (hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q')
    (hq'Reasm : q'.reasm = st.q.reasm)
    (hnow' : s'.host.now = s1.host.now) (haged' : q'.aged = s'.host.now.val)
    (hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 ev q')
    (hnr : ¬ ev.Reconfig) (htime : ipEvolvedTime c₀ (.normal ev) = none)
    (hB : [IpEvolvedEv.normal ev].flatMap (ipEvolvedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs)
    (hA : [IpEvolvedEv.normal ev].flatMap (ipEvolvedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs)
    (hU : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) ([IpEvolvedEv.normal ev].flatMap (ipEvolvedUp c₀)))
    (hD : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) ([IpEvolvedEv.normal ev].flatMap (ipEvolvedDown c₀)))
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (limits : s'.host.address_limits = s.host.address_limits := by keeps_places) :
    IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ (pre ++ [.normal ev])) (h ++ xs) { st with q := q' } ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) (pre ++ [.normal ev]) ∧
      Machines.Calls.OnTime (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) l (pre ++ [.normal ev])
        ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six (hinv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hinv1.loopback hinv1.timeout4
  have hRunsP : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ pre) { st with q := q1 } := by
    rcases hpreCase with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, hStepA⟩
    · simpa using atSt.runs
    · exact atSt.snoc_normal hStepA (by intro hr; cases hr)
  have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ (pre ++ [.normal ev])) { st with q := q' } := by
    rw [← List.append_assoc]
    exact .snoc hRunsP (IpEvolvedStep.normal quiet q' hnr (by
      change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q'
      rw [hHost1]; exact hstep))
  have hRunInitP : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ pre) { st with q := q1 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRunsP
  have hRunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [.normal ev])) { st with q := q' } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns1
  have hKeptP : Kept r RfcFormIpReading.ipReading (l ++ pre) h := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _⟩
    · simpa using atSt.kept
    · simpa using kept_native_evolved_append (xs := []) hRunInitP atSt.kept rfl rfl .nil .nil
  have hKept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev])) (h ++ xs) := by
    rw [← List.append_assoc] at hRunInit1 ⊢
    exact kept_native_evolved_append hRunInit1 hKeptP hB hA hU hD
  have hAt1 : r.At (r.clock l now) (pre ++ [.normal ev]) := by
    intro x hx tx htx
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _⟩
    · simp only [List.nil_append, List.mem_singleton] at hx; subst hx
      change ipEvolvedTime c₀ (.normal ev) = some tx at htx; rw [htime] at htx; cases htx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change some (max (callNow now).val s.host.now.val) = some tx at htx; injection htx with htx
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
        rw [hclk, ← callNow_val]; omega
      · change ipEvolvedTime c₀ (.normal ev) = some tx at htx; rw [htime] at htx; cases htx
  have hlatEv : r.latest [.normal ev] = 0 := latest_singleton_none _ _ htime
  have hNow1 : s'.host.now.val = r.latest (l ++ (pre ++ [.normal ev])) := by
    rw [hnow', ← List.append_assoc, IpLayerTop.latest_append, hlatEv, Nat.max_zero]
    rcases hpreCase with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, hs1n, _, _⟩
    · rw [List.append_nil, ← atSt.now_eq]
    · rw [IpLayerTop.latest_append, latest_singleton_some _ _ (max (callNow now).val s.host.now.val) rfl, ← atSt.now_eq, hs1n]
      omega
  exact ⟨{ atSt with
    places := atSt.places.kept limits
    runs := hRuns1, inv := hinv', v6_entries := by rw [hq'Reasm]; exact atSt.v6_entries
    kept := hKept1, now_eq := hNow1, aged := haged' },
    hAt1, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv'.heldNone (fun f hf => by rw [← hMtu]; exact hinv'.owedWire f hf) hAt1⟩

/-- The entered layer as an `IpNativeEvolvedAt` at the log grown by the steps `pre` of entering,
which happen at the later of the clock and the call's time and leave the call's time unchanged. -/
theorem ipNativeEvolvedAt_v4_enter_at
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpEvolvedEv),
      (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) =
        ok s1.host ∧
      s1 = { s with host := s1.host } ∧
      IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s1 (l ++ pre) h { st with q := q1 } ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now) pre ∧
      (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock (l ++ pre) now =
        (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).clock l now ∧
      q1.paths.routes = st.q.paths.routes ∧ redirOf s1.host = redirOf s.host ∧
      s1.host.redirect4_set = s.host.redirect4_set := by
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  obtain ⟨s1, q1, pre, hset, hs1, _, hinv1, hreasm, hsix, hroutes, hredir, hredir4, hpre⟩ :=
    v4_enter_core now atSt
  have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
    simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
  rcases hpre with ⟨rfl, hss, hqq⟩ | ⟨k4, k6, rfl, hs1n, hq1ag, hStepA⟩
  · refine ⟨s1, q1, [], hset, hs1, ?_, ?_, ?_, hroutes, hredir, hredir4⟩
    · rw [hss, hqq]; simpa using atSt
    · intro x hx; simp at hx
    · simp only [List.append_nil]
  · have hHost : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := atSt.hostConfig_eq
    have hRuns : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
        (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) { st with q := q1 } :=
      atSt.snoc_normal hStepA (by intro hr; cases hr)
    have hRunInit : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)])
        { st with q := q1 } :=
      runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns
    have hKept : Kept r RfcFormIpReading.ipReading (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) h := by
      simpa using kept_native_evolved_append (xs := []) hRunInit atSt.kept rfl rfl .nil .nil
    have hlatest : r.latest (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) = max (callNow now).val s.host.now.val := by
      rw [IpLayerTop.latest_append, latest_singleton_some _ _ (max (callNow now).val s.host.now.val) rfl, ← atSt.now_eq]; omega
    have hNow : s1.host.now.val = r.latest (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) := by
      rw [hlatest, hs1n]
    have limits : s1.host.address_limits = s.host.address_limits := by
      split at hset
      · exact (host_set_now_keeps_six_fit hset).2.1
      · rw [Library.ok_inj hset]
    refine ⟨s1, q1, _, hset, hs1, { atSt with
      places := atSt.places.kept limits
      runs := hRuns, inv := hinv1, v6_entries := by rw [hreasm]; exact atSt.v6_entries
      kept := hKept, now_eq := hNow, aged := by rw [hq1ag, hs1n] }, ?_, ?_, hroutes, hredir, hredir4⟩
    · intro x hx tx htx
      rw [List.mem_singleton] at hx; subst hx
      change some (max (callNow now).val s.host.now.val) = some tx at htx; injection htx with htx
      rw [hclk, ← callNow_val]; omega
    · have hlatest' : (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀).latest
          (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) = max (callNow now).val s.host.now.val := hlatest
      simp only [Machines.Rfc.clock, Machines.callTime]
      rw [hlatest', ← atSt.now_eq, ← callNow_val]; omega

private theorem low_arr_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-! ## Section 1: Exact native packet drops across low-MTU `68..575` -/

/-- Malformed IPv4 packet (`taken_ingress p = ok none`) across the entire native
`68..65535` range and arbitrary live routes: returns `.Done`
at the entered layer (clock set when IPv4 routes are installed) with a single untimed
`.recv4 ... .none` step after entering. -/
theorem ipNativeEvolvedAt_arrive_v4_malformed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hNone : v4.taken_ingress p = ok none) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  have hotEq : ot = none := Result.ok_injective (hot.symm.trans hNone)
  subst hotEq
  obtain ⟨s1, q1, pre, hsetOk, hs1Eq, _, hinv1, hq1Reasm, _, hpreCase⟩ := ipNativeEvolvedAt_v4_enter now atSt
  have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv4 (wire p.val) (castOf link) .none) q1 := by
    by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
    · exact ⟨Or.inl ⟨allowed,
        ⟨fun hc => htaken ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
         fun hc => htaken ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
        fun hc => htaken ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
        fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ htaken⟩, rfl⟩
    · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]; dsimp only; rw [hsetOk, bind_ok, ← hs1Eq]; unfold v4.arrive; rw [hNone, bind_ok]
  exact ipNativeEvolved_v4_done_close atSt hinv1 hq1Reasm hpreCase harr hstep

/-- Unaddressed IPv4 packet (`¬ Addressed4`) when `s.host.acquiring4 = .No`
across low-MTU `68..575` states and arbitrary live routes: uses
`NativeConfigOk.liftConfigOk_576` without modifying `ConfigOk`. -/
theorem ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (hNoAcq : s.host.acquiring4 = .No)
    (hUnaddr : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt hot
  | some hdr =>
    obtain ⟨s1, q1, pre, hsetOk, hs1Eq, hAcq1, hinv1, hq1Reasm, _, hpreCase⟩ := ipNativeEvolvedAt_v4_enter now atSt
    have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have hCfg576 := hinv1.cfgOk.liftConfigOk_576 (by rw [hMtu]; exact hlt)
    obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv1.addr4
    obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, _, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_none_taken (ipMem R MB) rfl hCfg576 s1.host rfl hinv1.cfgEq hinv1.routes4Take plain4 hinv1.addr4 hinv1.addr6
        hinv1.groups4Len hinv1.groups4Take hdr.source hdr.destination link)
    have haddr_iff := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576
      (wire p.val) hwf.1 hdr.source hdr.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    have hac_not : ac = .Not := by
      by_contra hne
      exact hUnaddr ((hostOf_with_mtu_addressed4 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mp
        (haddr_iff.1.mp hne))
    obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec (ipMem R MB) s1 hdr q1 c e4 e6 st.groups4 st.groups6
      s4 hs4 hs4le hs4eq (by rw [hinv1.cfgEq]) hinv1.acquiring4 (callNow now) link p hot (hac_not ▸ hac) hUnaddr
    have hacqF : q1.acquiring4 = false := by rw [hinv1.acquiring4, hAcq1, hNoAcq]
    have hDoneOut : a = .Done ∧ out = .none := by
      rcases hun.outcome with ⟨rfl, rfl⟩ | ⟨up, rfl, hread, _⟩
      · exact ⟨rfl, rfl⟩
      · exfalso
        have hst := hun.step
        cases out with
        | none =>
          cases up with | Upward rec => cases rec <;> exact False.elim hread | _ => exact False.elim hread
        | transport pr d =>
          rcases hst.1 with ⟨_, hcond⟩ | ⟨_, hne⟩
          · rcases hcond with hrec | ⟨⟨hacc, _⟩, _⟩
            · exact hUnaddr hrec.1.2.2.1
            · obtain ⟨_, _, d0, _, htak⟩ := hacc
              rw [hacqF] at htak
              simp [Ipv4AcquiringTakes] at htak
          · cases hne
        | error pr er =>
          rcases hst.1 with ⟨_, hcond, _, _⟩ | ⟨_, hne⟩
          · simp [Recv4WithAcquiring] at hcond
          · cases hne
    have haDone : a = .Done := hDoneOut.1
    have houtNone : out = .none := hDoneOut.2
    have hstep : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv4 (wire p.val) (castOf link) .none) q1 :=
      houtNone ▸ hun.step
    have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (.Done, s1) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]; dsimp only; rw [hsetOk, bind_ok, ← hs1Eq, ← haDone]; exact hun.run
    exact ipNativeEvolved_v4_done_close atSt hinv1 hq1Reasm hpreCase harr hstep

/-- `v6.Host.for_us6` below MTU 1280: no IPv6 address is held, so none is taken in either. -/
theorem v6_for_us6_of_lt_1280
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280) (d : U128) :
    v6.Host.for_us6 (ipMem R MB) s.host d ⦃ b =>
      b = ((!interfaceLocal6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).loopback) &&
        ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) ||
          (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val))) ⦄ :=
  for_us6_native_not_taken hinv.addr6 hinv.addr4 hinv.groups6Len hinv.groups6Take
    (fun g member => (hinv.cfgOk.groups6_ok g member).1) d
    (IpAdmissionView.takes6_no_address (by
      simp [ipAdmissionView, (hinv.e6_nil_and_v6_len_zero_of_lt_1280 hlt).2]) d)
    (by rw [hinv.cfgEq])

/-- Unaddressed IPv6 packet (`¬ Addressed6`) across low-MTU `68..575` states
(covering every unicast IPv6 packet and every bad-source or truncated packet,
since `e6 = []`), preserving exact native `Host.set_now` clock semantics when
`r6 ≠ []`: the clock becomes the later of itself and the call's time. -/
theorem ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hlt : c₀.mtu.val < 576)
    (hUnaddr : ¬ Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hltC : c.mtu.val < 576 := by rw [hMtu]; exact hlt
  have hCfg576 := atSt.inv.cfgOk.liftConfigOk_576 hltC
  have hpre : ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpEvolvedEv),
      (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host) = ok s1.host ∧
      s1 = { s with host := s1.host } ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 ∧
      q1.reasm = st.q.reasm ∧ q1.six = st.q.six ∧
      (pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ∧
         s1.host.now.val = max (callNow now).val s.host.now.val ∧ q1.aged = max (callNow now).val s.host.now.val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (max (callNow now).val s.host.now.val) k4 k6) q1) := by
    by_cases hr6z : s.host.routes6_len = 0#usize
    · refine ⟨s, st.q, [], by simp [hr6z], rfl, atSt.inv, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨h0, hset, h0Now, _, _, hinv0⟩ := atSt.inv.with_set_now_later (callNow now)
      have hcn : (callNow (callNow now)).val = (callNow now).val := by rw [callNow_val, callNow_val]; omega
      have h0Now' : h0.now.val = max (callNow now).val s.host.now.val := by rw [h0Now, hcn]
      obtain ⟨k4, k6, q1, hStepA, hInvA, hShapeA⟩ :=
        hinv0.age_step (max (callNow now).val s.host.now.val) (by rw [atSt.aged]; exact Nat.le_max_right _ _)
          (by show _ ≤ h0.now.val; rw [h0Now'])
      have hb : (s.host.routes6_len != 0#usize) = true := by simpa using hr6z
      refine ⟨{ s with host := h0 }, q1, [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)],
        by simp only [hb, ↓reduceIte]; exact hset, rfl, hInvA, by rw [hShapeA], by rw [hShapeA],
        Or.inr ⟨k4, k6, rfl, h0Now', by rw [hShapeA], hStepA⟩⟩
  obtain ⟨s1, q1, pre, hsetOk, hs1Eq, hinv1, hq1Reasm, _, hpreCase⟩ := hpre
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  have hv6Done : v6.arrive mem s1 (callNow now) lc p = ok (.Done, s1) := by
    unfold v6.arrive
    obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
    refine low_arr_bind hdec_ok ?_
    cases dec with
    | Err refusal =>
      obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
      have hends : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
        unfold v6.ends; exact low_arr_bind hfix_ok (by cases ofix <;> rfl)
      refine low_arr_bind hends ?_
      cases ofix with
      | none => rfl
      | some f =>
        dsimp only
        obtain ⟨hsok, hsok_ok, hsok_iff⟩ := ok_of_spec (source_ok_spec f.source)
        refine low_arr_bind hsok_ok ?_
        by_cases hst : hsok = true
        · simp only [hst, ↓reduceIte]
          obtain ⟨fus, hfus_ok, hfus_val⟩ := ok_of_spec (v6_for_us6_of_lt_1280 hinv1 (by omega) f.destination)
          refine low_arr_bind hfus_ok ?_
          have hfusF : fus = false := by
            by_contra ht
            have hft : fus = true := by cases fus <;> simp at ht ⊢
            rw [hft] at hfus_val
            have h40 : 40 ≤ (wire p.val).length := hfix_spec.1
            have ha576 : Addressed6 (hostOf { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6) (wire p.val) := by
              rw [addressed6_iff { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576 (wire p.val)]
              have hsw : source6 (wire p.val) = natBytes 16 f.source.val := by
                rw [source6_eq _ h40]; exact congrArg (natBytes 16) hfix_spec.2.2.2.2.2.1.symm
              have hdw : destination6 (wire p.val) = natBytes 16 f.destination.val := by
                rw [destination6_eq _ h40]; exact congrArg (natBytes 16) hfix_spec.2.2.2.2.2.2.symm
              rw [hsw, hdw]; exact ⟨hsok_iff.mp hst, hfus_val.symm⟩
            exact hUnaddr ((hostOf_with_mtu_addressed6 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val)).mp ha576)
          simp only [hfusF, Bool.false_eq_true, ↓reduceIte]
        · simp only [hst]; rfl
    | Ok hdr =>
      obtain ⟨m, hmean, _, _, hsrc_eq, hdst_eq, _⟩ := hdec_spec
      refine low_arr_bind (a := some (hdr.source, hdr.destination)) rfl ?_
      dsimp only
      obtain ⟨hsok, hsok_ok, hsok_iff⟩ := ok_of_spec (source_ok_spec hdr.source)
      refine low_arr_bind hsok_ok ?_
      by_cases hst : hsok = true
      · simp only [hst, ↓reduceIte]
        obtain ⟨fus, hfus_ok, hfus_val⟩ := ok_of_spec (v6_for_us6_of_lt_1280 hinv1 (by omega) hdr.destination)
        refine low_arr_bind hfus_ok ?_
        have hfusF : fus = false := by
          by_contra ht
          have hft : fus = true := by cases fus <;> simp at ht ⊢
          rw [hft] at hfus_val
          have h40 : 40 ≤ (wire p.val).length := by
            unfold ipv6Meaning at hmean; by_contra hc
            have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
                (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                  40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
                v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := fun h => hc h.1
            rw [ite_eq_right hneg] at hmean; cases hmean
          have ha576 : Addressed6 (hostOf { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6) (wire p.val) := by
            rw [addressed6_iff { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 hCfg576 (wire p.val)]
            have hsw : source6 (wire p.val) = natBytes 16 hdr.source.val := by
              rw [source6_eq _ h40]; exact congrArg (natBytes 16) hsrc_eq.symm
            have hdw : destination6 (wire p.val) = natBytes 16 hdr.destination.val := by
              rw [destination6_eq _ h40]; exact congrArg (natBytes 16) hdst_eq.symm
            rw [hsw, hdw]; exact ⟨hsok_iff.mp hst, hfus_val.symm⟩
          exact hUnaddr ((hostOf_with_mtu_addressed6 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val)).mp ha576)
        simp only [hfusF, Bool.false_eq_true, ↓reduceIte]
      · simp only [hst]; rfl
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Done, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let c0 ← cast6 mc
               v6.arrive mem { s with host := h0 } (callNow now) c0 p) = _
    rw [hsetOk, bind_tc_ok, hcast6, bind_tc_ok, ← hs1Eq]; exact hv6Done
  have hstep6 : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv6 (wire p.val) mc .none) q1 :=
    ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hUnaddr ha.2.1, fun ⟨_, ha⟩ => hUnaddr ha.2.1⟩, rfl⟩
  let ev6 : IpEvolvedEv := .normal (.recv6 (wire p.val) mc .none)
  have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six (hinv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hinv1.loopback hinv1.timeout4
  have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
      (l ++ (pre ++ [ev6])) { st with q := q1 } := by
    rcases hpreCase with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, hStepA⟩
    · simpa [ev6] using atSt.snoc_normal hstep6 (by intro hr; cases hr)
    · rw [show l ++ ([.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ++ [ev6]) =
          (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) ++ [ev6] by simp]
      exact .snoc (atSt.snoc_normal hStepA (by intro hr; cases hr))
        (IpEvolvedStep.normal id q1 (by intro hr; cases hr) (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q1
          rw [hHost1]; exact hstep6))
  have hRunInit1 : IpNativeEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev6])) { st with q := q1 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns1
  have hKept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev6]))
      (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _⟩ <;>
      exact kept_native_evolved_append hRunInit1 atSt.kept
        (by simp [ipEvolvedBelow, ev6, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by simp [ipEvolvedAbove, ev6, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedUp, ev6, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipEvolvedDown, ev6, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt1 : r.At (r.clock l now) (pre ++ [ev6]) := by
    intro x hx tx htx
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _⟩
    · simp only [List.nil_append, List.mem_singleton] at hx; subst hx; cases htx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change some (max (callNow now).val s.host.now.val) = some tx at htx; injection htx with htx
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
        rw [hclk, ← callNow_val]; omega
      · cases htx
  have hNowAged : s1.host.now.val = r.latest (l ++ (pre ++ [ev6])) ∧ q1.aged = s1.host.now.val := by
    rcases hpreCase with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, hs1n, hq1ag, _⟩
    · exact ⟨by rw [List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero], atSt.aged⟩
    · refine ⟨?_, by rw [hq1ag, hs1n]⟩
      rw [show l ++ ([.normal (.age (max (callNow now).val s.host.now.val) k4 k6)] ++ [ev6]) =
        (l ++ [.normal (.age (max (callNow now).val s.host.now.val) k4 k6)]) ++ [ev6] by simp,
        IpLayerTop.latest_append, IpLayerTop.latest_append,
        latest_singleton_some _ _ (max (callNow now).val s.host.now.val) rfl, latest_singleton_none _ _ rfl,
        Nat.max_zero, ← atSt.now_eq, hs1n]
      omega
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨pre ++ [ev6], fun _ => ⟨c, e4, e6, r4, r6, { st with q := q1 }, { atSt with
    places := atSt.places.kept (by keeps_places)
    runs := hRuns1, inv := hinv1, v6_entries := by rw [hq1Reasm]; exact atSt.v6_entries
    kept := hKept1, now_eq := hNowAged.1, aged := hNowAged.2 }⟩,
    hAt1, ipNativeEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv1.heldNone (fun f hf => by rw [← hMtu]; exact hinv1.owedWire f hf) hAt1,
    ⟨(fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩⟩

/-! ## Section 2: Explicit low-MTU seam framing and unified `68..65535` arrival -/

/-- Exact remaining low-MTU (`68 ≤ c₀.mtu.val < 576`) packet-body arrival
obligations on `IpNativeEvolvedAt`. All four link notices (`Failure`,
`Unreachable`, `Parameters`, `Address`), all high-MTU (`576..65535`) arrivals,
low-MTU IPv6 refusals, malformed/unaddressed IPv4 drops, and unaddressed/unicast
IPv6 drops are already proved directly; only these two low-MTU packet-body seams
remain:
1. `v4Addressed`: addressed IPv4 packet delivery/echo/redirect/fragmentation/
   reassembly/held/refusal (or `acquiring4` unaddressed IPv4 delivery) when
   `c₀.mtu.val < 576` (noting `556 ≤ data_max` already holds on
   `IpNativeEvolvedInv`, `v4.echo` truncates to `c.mtu - 28`, and sub-96
   oversize-quote `v4.report` drops match `HandBack4 ... []`);
2. `v6MulticastAccepted`: multicast-addressed IPv6 packet delivery/fragmentation/
   reassembly/held when `c₀.mtu.val < 576` (necessarily multicast since `e6 = []`,
   and `v6.report`/`v6.refused` are already proved silent). -/
structure IpNativeLowMtuPacketObligation (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop) : Prop where
  v4Addressed : ∀ {c e4 e6 r4 r6 s l h st} (now : U64) (p : Slice U8)
      (link : fictionet_interface_packets.LinkCast),
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    c₀.mtu.val < 576 →
    IpEvolvedArriveReady c e4 r4 r6 s st now →
    (Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) ∨ s.host.acquiring4 ≠ .No) →
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link))
  v6MulticastAccepted : ∀ {c e4 e6 r4 r6 s l h st} (now : U64) (p : Slice U8) (mc : Bool),
    IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    c₀.mtu.val < 576 →
    IpEvolvedArriveReady c e4 r4 r6 s st now →
    Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) →
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc))

/-- Unified full-range (`68..65535`) native IP arrival theorem over every
`fictionet_interface_packets.ToIp (Slice U8)` on `IpNativeEvolvedAt`:
- `576..65535`: discharged directly by `ipNativeEvolvedRel_arrive_of_ge_576`
  (preserving `IpEvolvedArriveReady`, zero low-MTU obligation invoked);
- `68..575`: all four link notices (`Failure`, `Unreachable`, `Parameters`,
  `Address`), malformed/unaddressed IPv4 drops, and unaddressed/unicast IPv6
  drops are proved directly; only addressed IPv4 and multicast-accepted IPv6
  are routed to `IpNativeLowMtuPacketObligation`. -/
theorem ipNativeEvolvedRel_arrive_full_range
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (hFit : (match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True))
    (lowOb : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  by_cases h576 : 576 ≤ c₀.mtu.val
  · exact ipNativeEvolvedRel_arrive_of_ge_576 now b atSt h576 ready hFit
  · have hlt : c₀.mtu.val < 576 := by omega
    cases b with
    | Packet pkt =>
      cases pkt with
      | Failure f => exact ipNativeEvolvedRel_notice_failure now f ⟨c, e4, e6, r4, r6, st, atSt⟩
      | Ipv4 p link =>
        by_cases hcase : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) ∨ s.host.acquiring4 ≠ .No
        · exact (lowOb hlt).v4Addressed now p link atSt hlt ready hcase
        · have h1 : ¬ Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) := fun ha => hcase (Or.inl ha)
          have h2 : s.host.acquiring4 = .No := Classical.byContradiction fun hne => hcase (Or.inr hne)
          exact ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576 (plain4 := ready.plain4) now p link atSt hlt h2 h1
      | Ipv6 p mc =>
        by_cases haddr : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)
        · exact (lowOb hlt).v6MulticastAccepted now p mc atSt hlt ready haddr
        · exact ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576 now p mc atSt hlt haddr
    | Unreachable u_ => exact ipNativeEvolvedRel_notice_unreachable now u_ ⟨c, e4, e6, r4, r6, st, atSt⟩
    | Parameters p_ => exact ipNativeEvolvedRel_notice_parameters now p_ (fun _ => hFit) ⟨c, e4, e6, r4, r6, st, atSt⟩
    | Address r_ => exact ipNativeEvolvedRel_notice_address now r_ hFit ⟨c, e4, e6, r4, r6, st, atSt⟩

/-- Unified full-range (`68..65535`) empty-route assembly of
`IpNativeAdmittedOperations`: discharges `576..65535` with zero low-MTU
obligations, and for `68..575` delegates only `IpNativeLowMtuPacketObligation`
while wiring native `header` and `prepare` across the entire `68..65535` range. -/
theorem ipNativeAdmittedOperations_full_range_empty_routes
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (hEmpty : ∀ {s l h}, IpNativeEvolvedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      liveRoutes4 s = [] ∧ liveRoutes6 s = [] ∧ SixFitBounds s)
    (lowOb : c₀.mtu.val < 576 → IpNativeLowMtuPacketObligation R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeAdmittedOperations R MB c₀ e4₀ g4 g6 six₀ ctor where
  expire := fun {s l h} now rel hClk => by
    obtain ⟨h4, _, _⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    exact ipNativeEvolvedRel_expire_of_routes4_empty now ⟨c, e4, e6, r4, r6, st, atSt⟩ hClk
      ((liveRoutes4_eq_nil_iff_len_zero atSt.inv).1 h4)
  arrive := fun {s l h} now b rel _ => by
    obtain ⟨h4, h6, hFitAll⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hr4 : r4 = [] := atSt.inv.routes4Take.symm.trans h4
    have hr6 : r6 = [] := atSt.inv.routes6Take.symm.trans h6
    subst hr4; subst hr6
    have hFit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
      cases b with
      | Parameters _ | Address _ => exact hFitAll
      | Packet _ | Unreachable _ => trivial
    exact ipNativeEvolvedRel_arrive_full_range now b atSt IpEvolvedArriveReady.of_empty_routes hFit lowOb
  header := fun rq rel => by
    obtain ⟨h4, h6, _⟩ := hEmpty rel
    exact ipNativeEvolvedRel_header_of_empty_routes rq rel h4 h6
  prepare := fun {s l h} now rel hClk => by
    obtain ⟨h4, _, _⟩ := hEmpty rel
    obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
    have hr4Len : s.host.routes4_len = 0#usize := (liveRoutes4_eq_nil_iff_len_zero atSt.inv).1 h4
    exact ipNativeEvolvedRel_prepare_spec_of_routes4_empty now ⟨c, e4, e6, r4, r6, st, atSt⟩ hClk hr4Len

end NativeArrivalLowMtu

#print axioms ipNativeEvolvedAt_v4_enter
#print axioms ipNativeEvolved_v4_done_close
#print axioms ipNativeEvolvedAt_v4_entered_untimed
#print axioms ipNativeEvolvedAt_v4_enter_at
#print axioms ipNativeEvolvedAt_arrive_v4_malformed
#print axioms ipNativeEvolvedAt_arrive_v4_unaddressed_of_lt_576
#print axioms ipNativeEvolvedAt_arrive_v6_unaddressed_of_lt_576
#print axioms ipNativeEvolvedRel_arrive_full_range
#print axioms ipNativeAdmittedOperations_full_range_empty_routes

end StackGlue.Poll
