import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Arrive

/-! Actual unaddressed IPv6 arrival with routed state and conditional clock advancement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem dropBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- The actual conditional IPv6 route clock and local model age, with
exact unchanged IPv6 assignment state and IPv4 route freshness readbacks. -/
theorem native_v6_arrival_clock_prelude_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (now : U64)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val) :
    ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpNativeRoutedEv),
      (if s.host.routes6_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) = ok s1.host ∧
      s1 = { s with host := s1.host } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s1 q1 ∧
      q1.reasm = q.reasm ∧ q1.paths.routes = q.paths.routes ∧
      q1.six = q.six ∧ redirOf s1.host = redirOf s.host ∧
      (pre = [] ∧ s1 = s ∧ q1 = q ∨
       ∃ k4 k6, pre = [.evolved (.normal (.age (callNow now).val k4 k6))] ∧
         s1.host.now = callNow now ∧ q1.aged = (callNow now).val ∧
         s.host.now.val ≤ (callNow now).val ∧
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age (callNow now).val k4 k6) q1) := by
    by_cases hr6z : s.host.routes6_len = 0#usize
    · refine ⟨s, q, [], by simp [hr6z], rfl, inv, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have hr6ne : r6 ≠ [] := by
        intro hnil
        have hlen : (liveRoutes6 s).length = s.host.routes6_len.val := by
          unfold liveRoutes6; rw [List.length_take]; have : s.host.routes6.val.length = 8 := by simp
          have := inv.routes6Len; omega
        rw [inv.routes6Take, hnil] at hlen
        exact hr6z (UScalar.eq_of_val_eq (by simpa using hlen.symm))
      have hle : s.host.now.val ≤ (callNow now).val := hMono.resolve_left hr6ne
      have hcn_id : callNow (callNow now) = callNow now :=
        UScalar.eq_of_val_eq (by rw [callNow_val, callNow_val]; omega)
      obtain ⟨h0, hset, h0Now, _, _, redirect, hinv0⟩ := inv.with_set_now (callNow now) (by rw [hcn_id]; exact hle)
      have h0Now' : h0.now = callNow now := h0Now.trans hcn_id
      obtain ⟨k4, k6, q1, hStepA, hInvA, hShapeA⟩ :=
        hinv0.age_step (callNow now).val (by rw [aged]; exact hle) (by rw [h0Now'])
      have hb : (s.host.routes6_len != 0#usize) = true := by simpa using hr6z
      refine ⟨{ s with host := h0 }, q1, [.evolved (.normal (.age (callNow now).val k4 k6))],
        by simp only [hb, ↓reduceIte]; exact hset, rfl, hInvA, by rw [hShapeA], by rw [hShapeA], by rw [hShapeA], redirect,
        Or.inr ⟨k4, k6, rfl, h0Now', by rw [hShapeA], hle, hStepA⟩⟩

/-- The actual conditional IPv6 route clock update, with its exact model
aging step when a native IPv6 route is live. -/
theorem ipNativeRoutedAt_arrive_v6_clock_prelude
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val) :
    ∃ (s1 : StackDriven.IpState R MB) (q1 : Whole.State) (pre : List IpNativeRoutedEv),
      (if s.host.routes6_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now) else ok s.host) = ok s1.host ∧
      s1 = { s with host := s1.host } ∧
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 ∧
      q1.reasm = st.q.reasm ∧ q1.paths.routes = st.q.paths.routes ∧
      (pre = [] ∧ s1 = s ∧ q1 = st.q ∨
       ∃ k4 k6, pre = [.evolved (.normal (.age (callNow now).val k4 k6))] ∧
         s1.host.now = callNow now ∧ q1.aged = (callNow now).val ∧
         s.host.now.val ≤ (callNow now).val ∧
         Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q (.age (callNow now).val k4 k6) q1) := by
  obtain ⟨s1, q1, pre, call, host, inv, reasm, routes, _, _, steps⟩ :=
    native_v6_arrival_clock_prelude_routed now atSt.inv atSt.aged hMono
  exact ⟨s1, q1, pre, call, host, inv, reasm, routes, steps⟩

/-- Close an exact native Done arrival with its optional IPv6 route clock
update and a receive event that leaves the reached IP state in place. -/
theorem ipNativeRoutedAt_arrive_v6_done
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (done : ∀ {s1 : StackDriven.IpState R MB} {q1 : Whole.State},
      IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s1 q1 →
      let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
      v6.arrive (ipMem R MB) s1 (callNow now) link p = ok (.Done, s1) ∧
      Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 (.recv6 (wire p.val) mc .none) q1) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  obtain ⟨s1, q1, pre, hsetOk, hs1Eq, hinv1, hq1Reasm, hq1Routes, hpreCase⟩ :=
    ipNativeRoutedAt_arrive_v6_clock_prelude now atSt hMono
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  obtain ⟨hv6Done, hstep6⟩ := done hinv1
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Done, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let c0 ← cast6 mc
               v6.arrive mem { s with host := h0 } (callNow now) c0 p) = _
    rw [hsetOk, bind_tc_ok, hcast6, bind_tc_ok, ← hs1Eq]; exact hv6Done
  let ev6 : IpNativeRoutedEv := .evolved (.normal (.recv6 (wire p.val) mc .none))
  have hHost1 : ({ st with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six
  have runNormal {qNext : Whole.State} {e : Whole.Ev}
      (ordinary : ¬ e.Reconfig) (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices st.q e qNext) :
      Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
        (l ++ [.evolved (.normal e)]) { st with q := qNext } := by
    refine atSt.runs.snoc ⟨qNext, (Whole.hostStep_iff ordinary).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q e qNext
    rw [atSt.hostConfig_eq]
    exact step
  have hRuns1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ (pre ++ [ev6])) { st with q := q1 } := by
    rcases hpreCase with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, hStepA⟩
    · simpa [ev6] using runNormal (by intro hr; cases hr) hstep6
    · rw [show l ++ ([.evolved (.normal (.age (callNow now).val k4 k6))] ++ [ev6]) =
          (l ++ [.evolved (.normal (.age (callNow now).val k4 k6))]) ++ [ev6] by simp]
      exact .snoc (runNormal (by intro hr; cases hr) hStepA)
        ⟨q1, (Whole.hostStep_iff (by intro hr; cases hr)).2 (by
          change Whole.Step (({ st with q := q1 } : IpEvolvedState).hostConfig c₀) ipChoices q1 _ q1
          rw [hHost1]; exact hstep6), rfl⟩
  have hRunInit1 : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ (pre ++ [ev6])) { st with q := q1 } :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) hRuns1
  have hKept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [ev6]))
      (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer .Done) := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
      exact kept_native_routed_append hRunInit1 atSt.kept
        (by simp [ipNativeRoutedBelow, ipEvolvedBelow, ev6, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by simp [ipNativeRoutedAbove, ipEvolvedAbove, ev6, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipNativeRoutedUp, ipEvolvedUp, ev6, ups, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (by simp [ipNativeRoutedDown, ipEvolvedDown, ev6, downs, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
  have hAt1 : r.At (r.clock l now) (pre ++ [ev6]) := by
    intro x hx tx htx
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, hle, _⟩
    · simp only [List.nil_append, List.mem_singleton] at hx; subst hx; cases htx
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · change some (callNow now).val = some tx at htx; injection htx with htx
        have hclk : r.clock l now = max (min now.val (U64.max - 1)) s.host.now.val := by
          simp only [Machines.Rfc.clock, Machines.callTime, r, atSt.now_eq]
        rw [hclk, ← callNow_val]; omega
      · cases htx
  have hNowAged : s1.host.now.val = r.latest (l ++ (pre ++ [ev6])) ∧ q1.aged = s1.host.now.val := by
    rcases hpreCase with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, hs1n, hq1ag, hle, _⟩
    · exact ⟨by rw [List.nil_append, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero], atSt.aged⟩
    · refine ⟨?_, by rw [hq1ag, hs1n]⟩
      rw [show l ++ ([.evolved (.normal (.age (callNow now).val k4 k6))] ++ [ev6]) =
        (l ++ [.evolved (.normal (.age (callNow now).val k4 k6))]) ++ [ev6] by simp,
        IpLayerTop.latest_append, IpLayerTop.latest_append,
        latest_singleton_some _ _ (callNow now).val rfl, latest_singleton_none _ _ rfl,
        Nat.max_zero, ← atSt.now_eq, hs1n]
      omega
  exact ⟨.Done, s1, harr, trivial, Or.inl ⟨pre ++ [ev6], fun _ => ⟨c, e4, e6, r4, r6, { st with q := q1 }, {
    cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
    runs := hRuns1, inv := hinv1, clean6 := atSt.clean6.of_same_routes hq1Routes, v6_entries := by rw [hq1Reasm]; exact atSt.v6_entries
    kept := hKept1, now_eq := hNowAged.1, aged := hNowAged.2 }⟩,
    hAt1, ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv1.heldNone (fun f hf => by rw [← hMtu]; exact hinv1.owedWire f hf) hAt1,
    ⟨(fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩⟩⟩

/-- Native unaddressed IPv6 receipt leaves the post-clock host and
whole packet state intact. -/
theorem native_v6_arrive_unaddressed_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool)
    (hUnaddr : ¬ Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    v6.arrive (ipMem R MB) s now link p = ok (.Done, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q := by
  dsimp only
  let mem := ipMem R MB
  have cfg1280 := inv.cfgOk.toConfigOkWithMtu1280
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hv6Done : v6.arrive mem s now lc p = ok (.Done, s) := by
    unfold v6.arrive
    obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
    refine dropBind hdec_ok ?_
    cases dec with
    | Err refusal =>
      obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
      have hends : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
        unfold v6.ends; exact dropBind hfix_ok (by cases ofix <;> rfl)
      refine dropBind hends ?_
      cases ofix with
      | none => rfl
      | some f =>
        dsimp only
        obtain ⟨hsok, hsok_ok, hsok_iff⟩ := ok_of_spec (source_ok_spec f.source)
        refine dropBind hsok_ok ?_
        by_cases hst : hsok = true
        · simp only [hst, ↓reduceIte]
          obtain ⟨fus, hfus_ok, hfus_val⟩ := ok_of_spec (for_us6_native_addr_groups inv.addr6 (by rw [inv.cfgEq]; exact inv.anyIpOff)
          inv.groups6Len inv.groups6Take (fun g member => (inv.cfgOk.groups6_ok g member).1) f.destination)
          refine dropBind hfus_ok ?_
          have hfusF : fus = false := by
            by_contra ht
            have hft : fus = true := by cases fus <;> simp at ht ⊢
            rw [hft] at hfus_val
            have h40 : 40 ≤ (wire p.val).length := hfix_spec.1
            have addr1280 : Addressed6 (hostOf { c with mtu := 1280#usize } e4 e6 g4 g6) (wire p.val) := by
              rw [addressed6_iff { c with mtu := 1280#usize } e4 e6 g4 g6 cfg1280 (wire p.val)]
              have hsw : source6 (wire p.val) = natBytes 16 f.source.val := by
                rw [source6_eq _ h40]; exact congrArg (natBytes 16) hfix_spec.2.2.2.2.2.1.symm
              have hdw : destination6 (wire p.val) = natBytes 16 f.destination.val := by
                rw [destination6_eq _ h40]; exact congrArg (natBytes 16) hfix_spec.2.2.2.2.2.2.symm
              rw [hsw, hdw]; exact ⟨hsok_iff.mp hst, hfus_val.symm⟩
            exact hUnaddr ((hostOf_with_mtu_addressed6 c 1280#usize e4 e6 g4 g6 (wire p.val)).mp addr1280)
          simp only [hfusF, Bool.false_eq_true, ↓reduceIte]
        · simp only [hst]; rfl
    | Ok hdr =>
      obtain ⟨m, hmean, _, _, hsrc_eq, hdst_eq⟩ := hdec_spec
      refine dropBind (a := some (hdr.source, hdr.destination)) rfl ?_
      dsimp only
      obtain ⟨hsok, hsok_ok, hsok_iff⟩ := ok_of_spec (source_ok_spec hdr.source)
      refine dropBind hsok_ok ?_
      by_cases hst : hsok = true
      · simp only [hst, ↓reduceIte]
        obtain ⟨fus, hfus_ok, hfus_val⟩ := ok_of_spec (for_us6_native_addr_groups inv.addr6 (by rw [inv.cfgEq]; exact inv.anyIpOff)
          inv.groups6Len inv.groups6Take (fun g member => (inv.cfgOk.groups6_ok g member).1) hdr.destination)
        refine dropBind hfus_ok ?_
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
          have addr1280 : Addressed6 (hostOf { c with mtu := 1280#usize } e4 e6 g4 g6) (wire p.val) := by
            rw [addressed6_iff { c with mtu := 1280#usize } e4 e6 g4 g6 cfg1280 (wire p.val)]
            have hsw : source6 (wire p.val) = natBytes 16 hdr.source.val := by
              rw [source6_eq _ h40]; exact congrArg (natBytes 16) hsrc_eq.symm
            have hdw : destination6 (wire p.val) = natBytes 16 hdr.destination.val := by
              rw [destination6_eq _ h40]; exact congrArg (natBytes 16) hdst_eq.symm
            rw [hsw, hdw]; exact ⟨hsok_iff.mp hst, hfus_val.symm⟩
          exact hUnaddr ((hostOf_with_mtu_addressed6 c 1280#usize e4 e6 g4 g6 (wire p.val)).mp addr1280)
        simp only [hfusF, Bool.false_eq_true, ↓reduceIte]
      · simp only [hst]; rfl
  have hstep6 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q :=
    ⟨Or.inl ⟨fun ⟨_, _, ha, _⟩ => hUnaddr ha.2.1, fun ⟨_, ha⟩ => hUnaddr ha.2.1⟩, rfl⟩
  exact ⟨hv6Done, hstep6⟩

/-- Unaddressed IPv6 packets return native Done after the actual conditional
route clock update and the exact no-output receive observation. -/
theorem ipNativeRoutedAt_arrive_v6_unaddressed
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (hUnaddr : ¬ Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  exact ipNativeRoutedAt_arrive_v6_done now p mc atSt hMono
    (fun inv => native_v6_arrive_unaddressed_routed inv (callNow now) p mc hUnaddr)

end StackGlue.Poll
