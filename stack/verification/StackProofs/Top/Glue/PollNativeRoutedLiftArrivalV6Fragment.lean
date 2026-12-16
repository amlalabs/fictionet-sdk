import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Held

/-! Addressed IPv6 fragments through native arrival on the routed relation:
dropped, kept, completed, answered, or held for the upper layer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem fragmentBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- Native IPv6 demultiplexing hands an addressed fragment to gathering
before it looks at the owed-frame ring. -/
theorem native_v6_arrive_fragment_dispatch
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val)) :
    v6.arrive (ipMem R MB) s now link p = v6.gather (ipMem R MB) s now link p header offset := by
  let c1280 : Config := { c with mtu := 1280#usize }
  obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
  obtain ⟨valid, sourceRun, validIff⟩ := ok_of_spec (source_ok_spec header.source)
  obtain ⟨ours, destinationRun, oursEq⟩ := ok_of_spec
    (for_us6_native_addr_groups inv.addr6 (by rw [inv.cfgEq]; exact inv.anyIpOff) inv.groups6Len inv.groups6Take
      (fun g member => (inv.cfgOk.groups6_ok g member).1) header.destination)
  have addressed1280 := (hostOf_with_mtu_addressed6 c 1280#usize e4 e6 g4 g6 (wire p.val)).mpr addressed
  rw [addressed6_iff c1280 e4 e6 g4 g6 inv.cfgOk.toConfigOkWithMtu1280 (wire p.val), source6_eq _ wf.1,
    destination6_eq _ wf.1, ← source, ← destination] at addressed1280
  unfold v6.arrive
  refine fragmentBind decode (fragmentBind (a := some (header.source, header.destination)) rfl ?_)
  dsimp only
  refine fragmentBind sourceRun ?_
  rw [ite_eq_left (validIff.mpr addressed1280.1)]
  refine fragmentBind destinationRun ?_
  rw [ite_eq_left (oursEq.trans addressed1280.2), fragment]

/-- Every successfully decoded, addressed IPv6 fragment satisfies the routed
arrival clause: the fragment is recorded with the reassembly it expires,
evicts or ends, a completed reassembly held for the upper layer carries its
release, take and refusals, and live IPv4 routes and Redirect stay. -/
theorem ipNativeRoutedAt_arrive_v6_fragment
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (mc : Bool)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (admitted : s.host.now.val ≤ callTime now)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (addressed : Addressed6 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv6 p mc)) := by
  let mem := ipMem R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let t := callTime now
  let b : fictionet_interface_packets.ToIp (Slice U8) := .Packet (.Ipv6 p mc)
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  have castRead : (castOf link != .unicast) = mc := by cases mc <;> rfl
  have callNowT : (callNow now).val = t := callNow_val now
  have clock : r.clock l now = t := by
    change max (callTime now) (r.latest l) = t
    rw [← atSt.now_eq]; exact Nat.max_eq_left admitted
  have limit : (callNow now).val < U64.max := by
    rw [callNow_val]
    have positive : 0 < U64.max := by rw [U64.max_eq]; decide
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  have admittedNow : s.host.now.val ≤ (callNow now).val := by rw [callNowT]; exact admitted
  obtain ⟨s1, q1, pre, setRun, s1Eq, inv1, reasm1, routes1, prelude⟩ :=
    ipNativeRoutedAt_arrive_v6_clock_prelude now atSt (Or.inr admittedNow)
  let st1 : IpEvolvedState := { st with q := q1 }
  have anyStart {es : List IpNativeRoutedEv} {last : IpEvolvedState}
      (runs : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) es last) :
      IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ es last :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have host1 : st1.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold st1 IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase inv1.six
  have runs1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀) (l ++ pre) st1 := by
    rcases prelude with ⟨rfl, _, rfl⟩ | ⟨k4, k6, rfl, _, _, _, step⟩
    · simpa [st1] using atSt.runs
    · refine atSt.runs.snoc ⟨q1, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
      change Whole.Step (st.hostConfig c₀) ipChoices st.q _ q1
      rw [atSt.hostConfig_eq]; exact step
  have preTimed : ∀ e ∈ pre, r.time e = some t := by
    intro e mem
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩
    · cases mem
    · rw [List.mem_singleton.mp mem]; exact congrArg some callNowT
  have preShows : pre.flatMap (ipNativeRoutedBelow c₀) = [] ∧ pre.flatMap (ipNativeRoutedAbove c₀) = [] ∧
      pre.flatMap (ipNativeRoutedUp c₀) = [] ∧ pre.flatMap (ipNativeRoutedDown c₀) = [] := by
    rcases prelude with ⟨rfl, _, _⟩ | ⟨k4, k6, rfl, _, _, _, _⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have clock1 : s1.host.now.val ≤ (callNow now).val ∧
      ((q1.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ pre)) ∨ s1.host.now.val = t) := by
    rcases prelude with ⟨rfl, rfl, rfl⟩ | ⟨k4, k6, rfl, time1, _, _, _⟩
    · exact ⟨admittedNow, Or.inl ⟨atSt.aged, by rw [List.append_nil]; exact atSt.now_eq⟩⟩
    · rw [time1]; exact ⟨le_rfl, Or.inr callNowT⟩
  have unfinished : ∀ e ∈ st1.q.reasm, ¬ ∃ n z, Finished e.2 n z := by
    rintro ⟨k, entry⟩ mem ⟨n, z, finished⟩
    have holding := (ipNativeRoutedRuns_specInv (anyStart runs1)).2 k entry n z mem finished
    rw [show st1.q.held = none from inv1.heldNone] at holding; cases holding
  obtain ⟨a, s', es, q', gathered, gather⟩ := native_v6_gather_routed (st := st1) inv1
    (by change ReasmV6Inv _ q1.reasm; rw [reasm1]; exact atSt.v6_entries) unfinished host1 atSt.routes6Eq
    (callNow now) limit clock1.1 link p header offset decode fragment addressed
  have native : (ipTakes R MB).arrive s now b = ok (a, s') := by
    dsimp only [ipTakes, b]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    change (do let updated ← (if s.host.routes6_len != 0#usize then Host.set_now mem s.host (callNow now) else ok s.host)
               let cast ← cast6 mc
               v6.arrive mem { s with host := updated } (callNow now) cast p) = _
    have castRun : cast6 mc = ok link := by cases mc <;> rfl
    rw [setRun, bind_tc_ok, castRun, bind_tc_ok, ← s1Eq,
      native_v6_arrive_fragment_dispatch inv1 (callNow now) link p header offset decode fragment addressed]
    exact gathered
  have run := gather.run
  have runs2 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpNativeRoutedStep c₀)
      (l ++ (pre ++ es)) { st with q := q' } := by
    rw [← List.append_assoc]; exact runs_append_list runs1 run.runs
  have timed : r.At t (pre ++ es) := by
    intro x mem time when
    rcases List.mem_append.mp mem with old | new
    · exact (Option.some.inj ((preTimed x old).symm.trans when)).symm
    · rcases run.timed x new with untimed | now_t
      · rw [show r.time x = none from untimed] at when; cases when
      · exact (Option.some.inj ((show r.time x = some (callNow now).val from now_t).symm.trans when)).symm.trans callNowT
  have kept : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ es)) (h ++ [.below b]) := by
    refine kept_native_routed_append (anyStart runs2) atSt.kept ?_ ?_ ?_ ?_
    · rw [List.flatMap_append, preShows.1, run.below, castRead]
      simp [b, tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev]
    · rw [List.flatMap_append, preShows.2.1, run.above]; rfl
    · rw [List.flatMap_append, preShows.2.2.1, run.up]; exact .nil
    · rw [List.flatMap_append, preShows.2.2.2, run.down]; exact .nil
  have clean : IpNativeStaticRoutes6Clean r6 q'.paths := atSt.clean6.of_same_routes (run.routes.trans routes1)
  have sound : ∀ k entry, (k, entry) ∈ st.q.reasm → (¬ ∃ n z, Finished entry n z) → IpLayerRuns.Sound entry :=
    fun k entry mem _ => atSt.inv.sound k entry mem
  have latest_le : r.latest (l ++ (pre ++ es)) ≤ t := by
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r t _ timed⟩
  refine ⟨a, s', native, by rcases gather.outcome with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> trivial, Or.inl ?_⟩
  rcases gather.outcome with ⟨rfl, inv2, entries2, sync⟩ | ⟨rfl, time2, ⟨arrival, within, stamped⟩, ⟨held⟩⟩
  · have settled : r.latest (l ++ (pre ++ es)) ≤ s'.host.now.val ∧
        ((q'.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ es))) ∨ s'.host.now.val = t) := by
      rcases sync with ⟨rfl, rfl, silent⟩ | time2
      · have quiet : r.latest (l ++ (pre ++ es)) = r.latest (l ++ pre) := by
          have none_ : r.latest es = 0 := Nat.le_zero.mp (latest_le_of_at r 0 es fun x mem time when => by
            rw [show r.time x = none from silent x mem] at when; cases when)
          rw [← List.append_assoc, IpLayerTop.latest_append, none_, Nat.max_zero]
        rcases clock1.2 with ⟨aged, now_eq⟩ | now_t
        · rw [quiet]; exact ⟨now_eq.ge, Or.inl ⟨aged, now_eq⟩⟩
        · rw [now_t]; exact ⟨latest_le, Or.inr rfl⟩
      · rw [time2, callNowT]; exact ⟨latest_le, Or.inr rfl⟩
    obtain ⟨more, related, atTime, onTime⟩ := ipNativeRouted_close (st := { st with q := q' }) (xs := [.below b])
      atSt.runsInit sound atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq runs2 inv2 entries2 clean kept
      settled.1 timed settled.2
    exact ⟨more, fun _ => related, by rw [clock]; exact atTime, by rw [clock]; exact onTime,
      (fun impossible => by cases impossible), (fun _ impossible => by cases impossible)⟩
  · have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have host2 : ({ st with q := q' } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      rw [← host1]; unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [run.six]
    have now2 : s'.host.now.val = r.latest (l ++ (pre ++ es)) := by
      refine Nat.le_antisymm ?_ (by rw [time2, callNowT]; exact latest_le)
      rw [time2, callNowT, IpLayerTop.latest_append]
      exact (le_latest_of_mem r t _ ⟨arrival, List.mem_append_right _ within,
        show r.time arrival = some t from stamped.trans (congrArg some callNowT)⟩).trans (Nat.le_max_right _ _)
    refine ⟨pre ++ es, (fun impossible => absurd rfl impossible), by rw [clock]; exact timed, ?_, fun _ => ?_,
      (fun _ impossible => by cases impossible)⟩
    · rw [clock]
      exact ipNativeRouted_held_onTime (st := { st with q := q' }) atSt.runsInit sound (anyStart runs2) mtu host2 held timed
    · exact ipNativeRouted_heldThen_v6 (st := { st with q := q' }) now atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq
        atSt.routes6Eq runs2 clean kept now2 (by rw [time2, callNowT]) held

#print axioms native_v6_arrive_fragment_dispatch
#print axioms ipNativeRoutedAt_arrive_v6_fragment

end StackGlue.Poll
