import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollAnyIpV6ArrivalEvent
import StackProofs.Top.Glue.PollEntryIpTaken
import StackProofs.Top.Glue.PollAnyIpV6ArrivalQuiet
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeRoutedLiftExpire

/-! # Gathering an IPv6 fragment for an address held, joined or taken in, on the live routes

Each event that the accepting host makes names the address taken in. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}

/-- An event that is untimed or at `t` leaves the model aged as it was, or to `t`. -/
theorem takenStep_aged_at {H : Whole.Hosts} {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {t : Nat}
    (step : TakenStep wide cfg ipChoices q ev q')
    (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t) :
    q'.aged = q.aged ∨ q'.aged = t := by
  have plain (step : Whole.Step wide ipChoices q ev q') := IpLayerRuns.step_aged_at step timed
  cases ev with
  | reject6 _ _ _ _ owe => rw [step.2]; cases owe <;> exact .inl rfl
  | handBack6 _ _ _ _ owe => rw [step.2]; cases owe <;> exact .inl rfl
  | completeReasmReject6 _ _ _ _ _ owe =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
    cases owe <;> exact .inl rfl
  | _ => exact plain step

/-- The four events that end a reassembly run the same for the accepting host, with the IPv4 route
entries put back. -/
theorem takenStep_end6_withRoutes {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    {routes : List RouteEntry} (only6 : q.paths.routes = routes.filter (fun e => e.key.ipv6))
    (step : TakenStep wide cfg ipChoices q ev q') (ends : ReasmEnd6 ev) :
    TakenStep wide cfg ipChoices (withRoutes routes q) ev (withRoutes routes q') := by
  have plain (step : Whole.Step wide ipChoices q ev q') := (step_end6_withRoutes only6 step ends).1
  cases ev <;> try exact False.elim ends
  case completeReasm6 => exact plain step
  case dropReasm6 => exact plain step
  case completeReasmIcmp6 => exact plain step
  case completeReasmReject6 now k full group e owe =>
    obtain ⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, whole, same, rejected, rfl⟩ := step
    refine ⟨r, n, z, body, code, mem, key, live, short, finished, bytes, ecn, whole, same, ?_, rfl⟩
    refine rejected.imp id fun ⟨empty, addr, suppressed⟩ => ⟨empty, addr, suppressed.imp id ?_⟩
    rintro ⟨frame, answer, noHop⟩
    refine ⟨frame, answer, fun ⟨hop, found⟩ => noHop ⟨hop, ?_⟩⟩
    have := (firstHop_v6_filter_iff (st := { q.paths with routes := routes }) (k := key6 frame.bytes) rfl).mpr found
    simpa only [← only6] using this

/-- Append one step of the accepting host that shows nothing above, up or down. With an address taken in
the model is aged to the clock at which the routes give it. -/
theorem RoutedRun6.snoc_taking {now : U64} {st : IpEvolvedState} {es : List IpNativeRoutedEv} {q q' : Whole.State}
    {below : List Whole.Below} {H : Whole.Hosts} {address : Option U128} (run : RoutedRun6 c₀ now.val st es q below)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (taken : TakenAt6 st (hostOf c e4 e6 g4 g6) e6 now address)
    (aged : address.isSome = true → q.aged = now.val)
    (ev : Whole.Ev) (sg6 : Option U128) (ordinary : ¬ ev.Reconfig)
    (selected : ∀ gw, sg6 = some gw →
      ∃ dst, LongestPrefixRoute6 (st.routes6.map toSpecRoute6) dst now.val (some gw.bv))
    (routed : sg6 ≠ none → (Whole.whole H ipChoices).time ev = some now.val)
    (step : TakenStep (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) none sg6)
      (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6) ipChoices q ev q')
    (routes : q'.paths.routes = q.paths.routes)
    (above : (Whole.whole H ipChoices).above ev = []) (up : (Whole.whole H ipChoices).up ev = [])
    (down : (Whole.whole H ipChoices).down ev = [])
    (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some now.val)
    (other : endsReasm4 ev = false := by rfl) :
    RoutedRun6 c₀ now.val st (es ++ [arrivalEv6 ev now address sg6]) q'
      (below ++ (Whole.whole H ipChoices).below ev) := by
  cases address with
  | none =>
    rw [hostConfigTaking_none, takenStep_self] at step
    exact run.snoc host ev sg6 ordinary selected routed step routes above up down timed other
  | some d =>
  have here : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6 := by
    rw [← host]; exact IpEvolvedState.hostConfig_of_now run.six run.loopback run.timeout4 run.gateway4
  have keeps := takenStep_keeps_host step (Whole.not_setsHost_of_above_nil above)
  have next : IpNativeRoutedStep c₀ { st with q := q } (arrivalEv6 ev now (some d) sg6) { st with q := q' } :=
    arrivalEv6_step here ordinary (.inl (aged rfl).symm) routed
      (taken.of_same (st' := { st with q := q }) rfl rfl (congrArg Whole.Six.held run.six)).takes selected step other
      (Whole.not_setsHost_of_above_nil above)
  have readBelow : ipNativeRoutedBelow c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).below ev :=
    (arrivalEv6_below ..).trans rfl
  have readAbove : ipNativeRoutedAbove c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).above ev :=
    (arrivalEv6_above ..).trans rfl
  have readUp : ipNativeRoutedUp c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).up ev :=
    (arrivalEv6_up ..).trans rfl
  have readDown : ipNativeRoutedDown c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).down ev :=
    (arrivalEv6_down ..).trans rfl
  have readTime : ipNativeRoutedTime c₀ (arrivalEv6 ev now (some d) sg6) = (Whole.whole H ipChoices).time ev :=
    (arrivalEv6_time ..).trans rfl
  exact {
    runs := run.runs.snoc next
    below := by simp only [List.flatMap_append, run.below, List.flatMap_singleton, readBelow]
    above := by simp only [List.flatMap_append, run.above, List.flatMap_singleton, readAbove, above, List.append_nil]
    up := by simp only [List.flatMap_append, run.up, List.flatMap_singleton, readUp, up, List.append_nil]
    down := by simp only [List.flatMap_append, run.down, List.flatMap_singleton, readDown, down, List.append_nil]
    timed := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.timed e before
      · rw [List.mem_singleton.mp last, readTime]; exact timed
    preservesSix := fun e mem => by
      rcases List.mem_append.mp mem with before | last
      · exact run.preservesSix e before
      · rw [List.mem_singleton.mp last]; exact arrivalEv6_preservesSix ordinary _ _ _
    routes := routes.trans run.routes
    six := (takenStep_six step).trans run.six
    loopback := keeps.1.trans run.loopback
    timeout4 := keeps.2.trans run.timeout4
    gateway4 := (ipEvolved_takenStep_gateway4 step).trans run.gateway4 }

/-- One run after another. -/
theorem RoutedRun6.append {t : Nat} {st : IpEvolvedState} {es es' : List IpNativeRoutedEv} {q q' : Whole.State}
    {below below' : List Whole.Below} (first : RoutedRun6 c₀ t st es q below)
    (second : RoutedRun6 c₀ t { st with q := q } es' q' below') :
    RoutedRun6 c₀ t st (es ++ es') q' (below ++ below') where
  runs := IpLayerTop.runs_append_list first.runs second.runs
  below := by rw [List.flatMap_append, first.below, second.below]
  above := by rw [List.flatMap_append, first.above, second.above]; rfl
  up := by rw [List.flatMap_append, first.up, second.up]; rfl
  down := by rw [List.flatMap_append, first.down, second.down]; rfl
  timed := fun e member => (List.mem_append.mp member).elim (first.timed e) (second.timed e)
  preservesSix := fun e member => (List.mem_append.mp member).elim (first.preservesSix e) (second.preservesSix e)
  routes := second.routes.trans first.routes
  six := second.six.trans first.six
  loopback := second.loopback.trans first.loopback
  timeout4 := second.timeout4.trans first.timeout4
  gateway4 := second.gateway4.trans first.gateway4

/-- Native gathering of a fragment whose destination is held, joined or is `address`, taken in at the
clock `now`: the actual result, the model run that ends at it, and what it keeps. What it completes is held for the host that accepted it. -/
structure RoutedGather6Taking (c₀ c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (address : Option U128)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (a : RoutedV6IcmpArrival) (s' : StackDriven.IpState R MB)
    (es : List IpNativeRoutedEv) (q' : Whole.State) : Prop where
  run : RoutedRun6 c₀ now.val st es q' [.input (.ipv6 (wire p.val) (castOf cast != .unicast))]
  slot : v4SlotOf s'.host = v4SlotOf s.host
  outcome :
    (a = .Done ∧ IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s' q' ∧ ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm ∧
      ((s' = s ∧ q' = st.q ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨ s'.host.now.val = now.val)) ∨
    (a = .Held ∧ s'.host.now.val = now.val ∧ (∃ e ∈ es, ipNativeRoutedTime c₀ e = some now.val) ∧
      (address.isSome = true → q'.aged = now.val) ∧
      Nonempty (RoutedV6Held c e4 e6 r4 r6 g4 g6 s' q'
        (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address })))

/-- Gathering when the datagram has a reassembly, or none is due. -/
private theorem native_v6_gather_routed_alone {s : StackDriven.IpState R MB} {st : IpEvolvedState} {address : Option U128}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (routes6 : st.routes6 = r6)
    (now : U64) (bounded : now.val < U64.max) (admitted : s.host.now.val ≤ now.val)
    (taken : TakenAt6 st (hostOf c e4 e6 g4 g6) e6 now address)
    (aged : address.isSome = true → st.q.aged = now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (alone : (∃ r, (Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) offset.val), r) ∈ st.q.reasm) ∨
      ∀ e ∈ st.q.reasm, now.val < e.2.deadline)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) (wire p.val)) :
    ∃ a s' es q', v6.gather (ipMem R MB) s now cast p header offset = ok (a, s') ∧
      RoutedGather6Taking c₀ c e4 e6 r4 r6 g4 g6 address now cast p s st a s' es q' := by
  let rs := st.q.paths.routes
  let only6 := rs.filter (fun e => e.key.ipv6)
  let W := withRoutes rs
  let wide := hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }
  obtain ⟨a, s', cleared, body⟩ := cleared_gather6_taking taken.fits inv.toEvolvedV6Only entries unfinished now bounded
    admitted cast p header offset alone decode fragment accepted
  obtain ⟨_, table⟩ := inv.reasm
  obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
  have time : max now.val s.host.now.val = now.val := Nat.max_eq_left admitted
  obtain ⟨actual, slot⟩ := v6_gather_clearV4 table
    (fun f read => by
      rw [keyOf_fragmentKey6 (by simpa [wire_length] using wf.1) source destination read, time]; exact alone) cleared
  have restore {x : Whole.State} (checked : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' x) :
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 (restoreV4Ip s s') (W x) := inv.restore_v6 checked slot
  subst routes6
  have plain (cfg : HostConfig) : hostConfigWithStatic cfg none none = cfg := by simp [hostConfigWithStatic]
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 g4 g6)
  have append {es : List IpNativeRoutedEv} {x y : Whole.State} {shown : List Whole.Below} {ev : Whole.Ev}
      (run : RoutedRun6 c₀ now.val st es (W x) shown) (agedX : address.isSome = true → x.aged = now.val)
      (ordinary : ¬ ev.Reconfig)
      (step : TakenStep wide (hostOf c e4 e6 g4 g6) ipChoices (W x) ev (W y))
      (above : (Whole.whole H ipChoices).above ev = []) (up : (Whole.whole H ipChoices).up ev = [])
      (down : (Whole.whole H ipChoices).down ev = [])
      (timed : (Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some now.val)
      (other : endsReasm4 ev = false := by rfl) :
      RoutedRun6 c₀ now.val st (es ++ [arrivalEv6 ev now address none]) (W y)
        (shown ++ (Whole.whole H ipChoices).below ev) :=
    run.snoc_taking host taken agedX ev none ordinary (fun _ none => by cases none) (fun no => absurd rfl no)
      (by rw [plain, plain]; exact step) rfl above up down timed other
  obtain ⟨s1, q0, first, rest⟩ := body
  obtain ⟨pre, run0, routes0, aged0, start⟩ : ∃ pre, RoutedRun6 c₀ now.val st pre (W q0) [] ∧ q0.paths.routes = only6 ∧
      (address.isSome = true → q0.aged = now.val) ∧
      ((s1 = { s with host := clearV4Host s.host } ∧ W q0 = st.q ∧ pre = []) ∨ s1.host.now.val = now.val) := by
    rcases first with ⟨rfl, rfl⟩ | ⟨time1, k, owe, sg6, selected, step⟩
    · exact ⟨[], .nil, rfl, aged, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨lifted, kept⟩ := step_withRoutes rs step (by simp)
      refine ⟨_, RoutedRun6.nil.snoc (H := H) host _ sg6 (by simp [Whole.Ev.Reconfig]) selected (fun _ => rfl)
        lifted rfl rfl rfl rfl (Or.inr rfl), kept, fun some_ => ?_, Or.inr time1⟩
      exact (IpLayerRuns.step_aged_at step (Or.inr rfl)).elim (fun same => same.trans (aged some_)) id
  rcases rest with ⟨rfl, rfl, ⟨kept, entries1⟩, drop⟩ | ⟨rfl, time1, ⟨kept, entries1⟩, full⟩ | ⟨time1, q1, pos, field, step, rest⟩
  · obtain ⟨lifted, _⟩ := step_withRoutes rs drop (by simp)
    have run1 := append (ev := .recv6 (wire p.val) (castOf cast != .unicast) .none) (y := q0) run0 aged0
      (by simp [Whole.Ev.Reconfig]) lifted rfl rfl rfl (Or.inl rfl)
    refine ⟨.Done, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries1, ?_⟩ }⟩
    rcases start with ⟨rfl, same, rfl⟩ | time1
    · refine Or.inl ⟨rfl, same, fun e mem => ?_⟩
      rw [List.nil_append, List.mem_singleton] at mem
      subst e; exact (arrivalEv6_time ..).trans rfl
    · exact Or.inr time1
  · obtain ⟨lifted, _⟩ := step_withRoutes rs full (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
    have run1 := append (ev := .dropFull6 now.val (wire p.val) (castOf cast != .unicast)) (y := q0) run0 aged0
      (by simp [Whole.Ev.Reconfig]) lifted rfl rfl rfl (Or.inr rfl)
    exact ⟨.Done, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries1, Or.inr time1⟩ }⟩
  · obtain ⟨lifted, routes1⟩ := step_withRoutes rs step (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
    have aged1 (some_ : address.isSome = true) : q1.aged = now.val :=
      (takenStep_aged_at (H := H) (wide := wide) (cfg := hostOf c e4 e6 g4 g6)
        (ev := .frag6 now.val (wire p.val) (castOf cast != .unicast) pos field) step (Or.inr rfl)).elim
        (fun same => same.trans (aged0 some_)) id
    have run1 : RoutedRun6 c₀ now.val st _ (W q1) [.input (.ipv6 (wire p.val) (castOf cast != .unicast))] :=
      append (ev := .frag6 now.val (wire p.val) (castOf cast != .unicast) pos field) run0 aged0
        (by simp [Whole.Ev.Reconfig]) lifted rfl rfl rfl (Or.inr rfl)
    rcases rest with ⟨rfl, kept, entries1⟩ | ⟨rfl, ag, qa, ends, sg6, q2, aged, ending, ordinary2, selected, step2,
        below2, above2, up2, down2, timed2, routed2, kept, entries2⟩ | ⟨rfl, ⟨held⟩⟩
    · exact ⟨.Done, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries1, Or.inr time1⟩ }⟩
    · obtain ⟨agedRuns, routesA⟩ := agedRun6_withRoutes rs aged
      have run2 := run1.age host agedRuns (fun e inside =>
        have quiet := aged.silent e inside
        ⟨quiet.1, quiet.2.1, quiet.2.2.1, quiet.2.2.2.1, quiet.2.2.2.2.1⟩) (by exact rfl) (agedRun6_endsReasm4 aged)
      have agedA (some_ : address.isSome = true) : qa.aged = now.val :=
        (IpLayerRuns.runs_aged_at aged.runs (fun e mem => Or.inr (aged.silent e mem).2.2.2.2.1)).elim
          (fun same => same.trans (aged1 some_)) id
      have run3 := run2.snoc_taking (H := H) host taken agedA ends sg6 ordinary2 selected routed2
        (takenStep_end6_withRoutes (routes := rs) (routesA.trans (routes1.trans routes0)) step2 ending)
        rfl above2 up2 down2 timed2 (by cases ends <;> first | rfl | exact ending.elim)
      rw [below2, List.append_nil] at run3
      exact ⟨.Done, _, _, _, actual, { run := run3, slot := slot, outcome := Or.inl ⟨rfl, restore kept, entries2, Or.inr time1⟩ }⟩
    · exact ⟨.Held, _, _, _, actual, { run := run1, slot := slot, outcome := Or.inr ⟨rfl, time1,
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (arrivalEv6_time ..).trans rfl⟩, aged1,
        ⟨.ofCleared inv slot held⟩⟩ }⟩

/-- A fragment first ends the reassembly of its datagram if that is due. When there is none, it ends
every reassembly that is due, unless it is dropped before that. -/
theorem native_v6_gather_routed_taking {s : StackDriven.IpState R MB} {st : IpEvolvedState} {address : Option U128}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (routes6 : st.routes6 = r6)
    (anyIp : st.anyIp = c.any_ip) (addresses4 : st.addrs4 = e4) (routes4 : st.routes4 = r4)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (now : U64) (bounded : now.val < U64.max) (admitted : s.host.now.val ≤ now.val)
    (taken : TakenAt6 st (hostOf c e4 e6 g4 g6) e6 now address)
    (aged : address.isSome = true → st.q.aged = now.val)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (header : fictionet_proto_ip.ipv6.Packet) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header))
    (fragment : header.tail = .Fragment offset)
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) (wire p.val)) :
    ∃ a s' es q', v6.gather (ipMem R MB) s now cast p header offset = ok (a, s') ∧
      RoutedGather6Taking c₀ c e4 e6 r4 r6 g4 g6 address now cast p s st a s' es q' := by
  by_cases alone : (∃ r, (Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) offset.val), r) ∈
      st.q.reasm) ∨ ∀ e ∈ st.q.reasm, now.val < e.2.deadline
  · exact native_v6_gather_routed_alone inv entries unfinished host routes6 now bounded admitted taken aged cast p
      header offset alone decode fragment accepted
  have absent : ∀ r, (Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) offset.val), r) ∉
      st.q.reasm := fun r held => alone (.inl ⟨r, held⟩)
  obtain ⟨s1, st1, pre, all⟩ := ipNativeRoutedInv_expire (c₀ := c₀) now
    (UScalar.eq_of_val_eq (congrArg HostConfig.mtu4 host).symm) anyIp host addresses4 routes4 routes6 inv entries noStale
    unfinished admitted bounded
  have clock1 : s1.host.now.val ≤ now.val := (ip_expire_keeps all.run admitted (Nat.le_refl _)).1
  obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header decode
  obtain ⟨_, table⟩ := inv.reasm
  obtain ⟨_, table1⟩ := all.inv.reasm
  have time {x : U64} (le : x.val ≤ now.val) : (if now > x then now else x) = now := by
    split_ifs with moved
    · rfl
    · exact UScalar.eq_of_val_eq (Nat.le_antisymm le (Nat.le_of_not_lt moved))
  have ends := decode_fragment_props c e4 e6 g4 g6 p header offset decode fragment
  have after := v6_gather_after_expire (mem := ipMem R MB) cast p header offset ends.header_fits ends.end_le ends.end_eq
    (cfg := hostOf c e4 e6 g4 g6) inv.reassemblyData4 (time admitted) (time clock1) all.swept.data_max fun f read => by
      have key := keyOf_fragmentKey6 (by simpa [wire_length] using wf.1) source destination read
      have canonical : KeyCanonical (fragmentKey6 header f) := rfl
      constructor
      · rw [ip_expire_key_run _ _ _ _ _ (reasm_find_absent table canonical (by rw [key]; exact absent)), ite_eq_left rfl]
        exact all.run
      · exact ip_expire_key_none_due table1 all.not_due (reasm_find_absent table1 canonical (by
          rw [key]; exact fun r held => absent r (all.swept.reasm_subset _ held)))
  rcases after with ⟨why, dropped⟩ | same
  · have walk := ends.walk_eq
    rw [← walkFrom_taking (taken := { v6 := address })] at walk
    have step : Whole.Step (hostConfigTaking (hostOf c e4 e6 g4 g6) { v6 := address }) ipChoices st.q
        (.recv6 (wire p.val) (castOf cast != .unicast) .none) st.q :=
      recv6_dropped walk (why.fragDrop6 (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) inv.reassemblyData4 inv.dataRoom.2 ends.at_ge_40)
    have plain (cfg : HostConfig) : hostConfigWithStatic cfg none none = cfg := by simp [hostConfigWithStatic]
    exact ⟨.Done, s, _, st.q, dropped, {
      run := RoutedRun6.nil.snoc_taking (H := .fixed (hostOf c e4 e6 g4 g6)) host taken aged
        (.recv6 (wire p.val) (castOf cast != .unicast) .none) none (by simp [Whole.Ev.Reconfig]) (fun _ none => by cases none) (fun no => absurd rfl no)
        (by rw [plain, plain]; exact step) rfl rfl rfl rfl (Or.inl rfl)
      slot := rfl
      outcome := Or.inl ⟨rfl, inv, entries, Or.inl ⟨rfl, rfl, fun e member => by
        rw [List.nil_append, List.mem_singleton] at member
        subst e; exact (arrivalEv6_time ..).trans rfl⟩⟩ }⟩
  · have settings := ipNativeRoutedRuns_same all.runs fun e member => ⟨_, (all.silent e member).2.2.2.2⟩
    have run0 : RoutedRun6 c₀ now.val st pre st1.q [] := {
      runs := all.swept.settings ▸ all.runs
      below := List.flatMap_eq_nil_iff.mpr fun e member => (all.silent e member).1
      above := List.flatMap_eq_nil_iff.mpr fun e member => (all.silent e member).2.1
      up := List.flatMap_eq_nil_iff.mpr fun e member => (all.silent e member).2.2.1
      down := List.flatMap_eq_nil_iff.mpr fun e member => (all.silent e member).2.2.2.1
      timed := fun e member => .inr (all.silent e member).2.2.2.2
      preservesSix := fun e member => by
        cases e with
        | evolved ev => exact IpEvolvedEv.preservesSix_of_time_some (c₀ := c₀) (all.silent _ member).2.2.2.2
        | _ => trivial
      routes := by rw [all.sameMeta.2.2.2.2.2.2]
      six := all.sameMeta.2.2.2.2.1
      loopback := settings.loopback
      timeout4 := settings.qTimeout4
      gateway4 := settings.qGateway4 }
    obtain ⟨a, s', es, q', gathered, post⟩ := native_v6_gather_routed_alone (st := { st with q := st1.q }) all.inv all.inv6
      (fun e member => unfinished e (all.swept.reasm_subset e member))
      ((IpEvolvedState.hostConfig_of_now run0.six run0.loopback run0.timeout4 run0.gateway4).trans host) routes6 now bounded
      clock1 (taken.of_same rfl rfl (congrArg Whole.Six.held run0.six))
      (fun some_ => all.sameMeta.2.2.2.2.2.1.trans (aged some_)) cast p header offset (.inr all.not_due) decode fragment accepted
    refine ⟨a, s', pre ++ es, q', same _ gathered, {
      run := run0.append post.run, slot := post.slot.trans (ip_expire_keeps all.run admitted (Nat.le_refl _)).2
      outcome := post.outcome.imp (fun ⟨done, inv2, entries2, clock2⟩ => ⟨done, inv2, entries2, ?_⟩)
        fun ⟨held, time, ⟨e, member, at_⟩, rest⟩ => ⟨held, time, ⟨e, List.mem_append_right _ member, at_⟩, rest⟩ }⟩
    rcases clock2 with ⟨rfl, rfl, quiet⟩ | moved
    · by_cases none_ : pre = []
      · obtain ⟨rfl, rfl⟩ := all.none_expired none_
        exact .inl ⟨rfl, rfl, by rw [none_]; exact quiet⟩
      · exact .inr (congrArg UScalar.val (all.now_eq none_))
    · exact .inr moved

#print axioms RoutedRun6.snoc_taking
#print axioms native_v6_gather_routed_taking

end StackGlue.Poll
