import StackProofs.Top.Glue.PollAnyIpV6ArrivalTransport
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Drop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback

/-! Actual ordinary whole IPv6 native transport arrival on the routed relation. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Native IPv6 arrival passes the exact trimmed ordinary transport
datagram up without changing IP after the route clock prelude. -/
theorem native_v6_arrive_transport_routed
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (p : Slice U8) (mc : Bool)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    ∃ u record, v6.arrive (ipMem R MB) s now link p = ok (.Up u, s) ∧
      V6TransportPost { c with mtu := 1280#usize } e4 e6 g4 g6 header pr offset link p u record ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc (.transport pr.val record)) q := by
  have law := native_v6_arrive_handed_up inv now p mc header pr offset decode tail bound
    (by rw [hostTaking6_plain inv]; exact addressed) transport
  have nothing : takenFor6 s.host (wire p.val) = {} :=
    IpAdmissionView.taken_off (by change s.host.config.any_ip = false; rw [inv.cfgEq]; exact inv.anyIpOff) _
  have same : ({ c with mtu := 1280#usize, any_ip := false } : Config) = { c with mtu := 1280#usize } := by
    rw [← inv.anyIpOff]
  have alone : withTaken6 e6 {} = e6 := by simp [withTaken6]
  rwa [hostTaking6_plain inv, nothing, same, alone] at law

/-- Ordinary whole IPv6 transport arrival records the actual optional route
clock age and the returned native upper datagram in the routed history. -/
theorem ipNativeRoutedAt_arrive_v6_transport_up
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hMono : r6 = [] ∨ s.host.now.val ≤ (callNow now).val)
    (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    let rfc := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ u record s1 q1 es,
      (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Up u, s1) ∧
      V6TransportPost { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 header pr offset link p u record ∧
      IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s1 (l ++ es)
        (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up u)) { st with q := q1 } ∧
      rfc.At (rfc.clock l now) es ∧ OnTime rfc l es (rfc.clock l now) (rfc.clock l now) := by
  dsimp only
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  have hMtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  obtain ⟨s1, q1, pre, hsetOk, hs1Eq, hinv1, hq1Reasm, hq1Routes, hpreCase⟩ :=
    ipNativeRoutedAt_arrive_v6_clock_prelude now atSt hMono
  let lc : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have hcast6 : cast6 mc = ok lc := by unfold cast6; dsimp only [lc]; cases mc <;> rfl
  obtain ⟨u, record, hv6Result, delivered, hstep6⟩ :=
    native_v6_arrive_transport_routed hinv1 (callNow now) p mc header pr offset decode tail bound addressed transport
  have harr : (ipTakes R MB).arrive s now (.Packet (.Ipv6 p mc)) = ok (.Up u, s1) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let h0 ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let c0 ← cast6 mc
               v6.arrive mem { s with host := h0 } (callNow now) c0 p) = _
    rw [hsetOk, bind_tc_ok, hcast6, bind_tc_ok, ← hs1Eq]; exact hv6Result
  let ev6 : IpNativeRoutedEv := .evolved (.normal (.recv6 (wire p.val) mc (.transport pr.val record)))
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
      (h ++ .below (.Packet (.Ipv6 p mc)) :: Machines.Calls.answer (.Up u)) := by
    rcases hpreCase with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;>
      exact kept_native_routed_append hRunInit1 atSt.kept
        (by simp [ipNativeRoutedBelow, ipEvolvedBelow, ev6, tookBelow, Machines.Calls.answer, RfcFormIpReading.ipReading, Whole.whole, Machines.Rfc.ofSteps, ipWire_eq_ev])
        (by simp [ipNativeRoutedAbove, ipEvolvedAbove, ev6, tookAbove, Machines.Calls.answer, Whole.whole, Machines.Rfc.ofSteps])
        (.cons (readUp6_to_reading u _ delivered.read_up) .nil)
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
  have reached : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s1
      (l ++ (pre ++ [ev6])) (h ++ .below (.Packet (.Ipv6 p mc)) :: answer (.Up u)) { st with q := q1 } :=
    { cfgBase := atSt.cfgBase, addrs4Eq := atSt.addrs4Eq, routes4Eq := atSt.routes4Eq, routes6Eq := atSt.routes6Eq
      runs := hRuns1, inv := hinv1, clean6 := atSt.clean6.of_same_routes hq1Routes
      v6_entries := by rw [hq1Reasm]; exact atSt.v6_entries
      kept := hKept1, now_eq := hNowAged.1, aged := hNowAged.2 }
  exact ⟨u, record, s1, q1, pre ++ [ev6], harr, delivered, reached, hAt1,
    ipNativeRouted_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hRunInit1
      hinv1.heldNone (fun f hf => by rw [← hMtu]; exact hinv1.owedWire f hf) hAt1⟩

end StackGlue.Poll
