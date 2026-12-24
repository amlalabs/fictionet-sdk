import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Gather
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4View
import StackProofs.Top.Glue.PollAnyIpV4HeldAge

/-! Native arrival of an addressed IPv4 fragment on the routed relation, at
every native MTU and over arbitrary reassemblies, static routes and Redirects. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem fragmentBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- The native reading of an addressed IPv4 fragment at a local routed
state, with its exact relative history and reached invariant. The destination is held or taken in
at the clock the host has stored. What the fragment completes is judged again at the call's clock. -/
theorem routed_v4_fragment_arrival
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (parsed : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some parsed))
    (fragment : v4.is_fragment parsed = ok true)
    (addressed : Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 s.host (wire p.val)) (wire p.val) (castOf link)) :
    ∃ a s', v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st (max (callTime now) s.host.now.val) now p link a s' := by
  let t := max (callTime now) s.host.now.val
  have inv := ready.inv
  obtain ⟨parsed', taken', info⟩ := ok_of_spec (taken_ingress_spec p)
  obtain rfl : some parsed = parsed' := Result.ok_injective (taken.symm.trans taken')
  obtain ⟨wf, clean, _, _, head, total, tos, ident, _, more, offset, _, protocol, src, dst⟩ := info.1
  have isFragment : (parsed.more_fragments || (parsed.fragment_offset != 0#u16)) = true :=
    Result.ok_injective fragment
  have notWhole : ¬ Whole4 (wire p.val) := by
    intro whole
    have noneMore := more.trans whole.1
    have zero : parsed.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (offset.trans whole.2)
    simp [noneMore, zero] at isFragment
  have atCall : t = max (callNow now).val s.host.now.val := by simp only [t, callNow_val, callTime]
  have bounded : t < U64.max := by have := inv.nowBelowMax; simp only [t, callTime]; omega
  have le : s.host.now.val ≤ t := Nat.le_max_right _ _
  have called : callTime now ≤ t := Nat.le_max_left _ _
  let w := wire p.val
  obtain ⟨cM, e4M, judged⟩ := acceptedAs4_exists (c := c) (e4 := e4) s.host w
  have hostM := judged.host_eq inv
  have anyIp : st.anyIp = c.any_ip := by rw [base.cfgBase]
  have addressedM : Addressed4 (hostOf cM e4M e6 st.groups4 st.groups6) (wire p.val) (castOf link) := by
    rw [hostM]; exact addressed
  obtain ⟨a, s', post⟩ := v4_fragment_routed (c₀ := c₀) (cM := cM) (e4M := e4M) (base.config (q := st.q) inv.six inv.gateway4 inv.loopback inv.timeout4)
    anyIp base.addrs4Eq base.routes4Eq base.routes6Eq
    inv ready.v6_entries unfinished base.mtu ready.noStale (callNow now) t atCall bounded
    link p parsed taken wf clean addressedM (by cases judged <;> rfl) notWhole
    head total tos ident offset more protocol src dst
  have arrived : v4.arrive (ipMem R MB) s (callNow now) link p = ok (a, s') := by
    obtain ⟨cast, classRun, _, accepts, _⟩ := class4_words inv wf.1 src dst link
    have accepted : cast ≠ .Not := accepts.mpr addressed
    unfold v4.arrive
    rw [taken, bind_ok]
    dsimp only
    rw [classRun, bind_ok]
    refine fragmentBind (match_cast_not cast accepted) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, fragment, bind_ok]
    exact post.run
  refine ⟨a, s', arrived, ?_⟩
  obtain ⟨s1, q0, pre, ends, timer, inv1, v61, _, aged0, paths0, redirect1, body⟩ := post.after_pre
  have before := ends.run
  have works : WorkingRoutes4 st :=
    ⟨inv.paths.failed, s.host.routes4.to_slice, s.host.routes4_len, by
      rw [Array.val_to_slice]; exact inv.routes4Take.trans base.routes4Eq.symm⟩
  have ruled : Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧ ArrivalRule4 c₀ a e) pre
      { st with q := q0 } := runs_step_imp (fun step => ⟨step.1, .inl step.2⟩) ((timer ready.clean6).working works).2
  have noStale1 : r4 = [] ∨ NoStaleRoute4 (redirOf s1.host) q0.paths := by rw [redirect1, paths0]; exact ready.noStale
  have clean1 : IpNativeStaticRoutes6Clean r6 q0.paths := by rw [paths0]; exact ready.clean6
  have preSuffix : RoutedV4Suffix c₀ st s.host.now.val t pre s1.host.now.val q0 ∧
      RoutedV4Obs c₀ pre [] [] [] ∧ (q0.aged = s1.host.now.val ∨ s1.host.now.val = t) := by
    refine ⟨⟨ruled, fun ev member => ?_, fun ev member => .inr (before.quiet ev member).2.2.2.2, ?_⟩,
      ⟨List.flatMap_eq_nil_iff.mpr fun ev member => (before.quiet ev member).1,
        List.flatMap_eq_nil_iff.mpr fun ev member => (before.quiet ev member).2.1,
        List.flatMap_eq_nil_iff.mpr fun ev member => (before.quiet ev member).2.2.1,
        List.flatMap_eq_nil_iff.mpr fun ev member => (before.quiet ev member).2.2.2.1⟩, ?_⟩
    · exact IpNativeRoutedEv.preservesSix_of_time_some (before.quiet _ member).2.2.2.2
    · cases pre with
      | nil => exact .inl ⟨by rw [(before.none_ended rfl).1], fun _ no => nomatch no⟩
      | cons ev rest => exact .inr ⟨before.now_eq (by simp), ev, List.mem_cons_self, (before.quiet ev List.mem_cons_self).2.2.2.2⟩
    · by_cases none_ : pre = []
      · rw [(before.none_ended none_).1, (before.none_ended none_).2]; exact .inl ready.aged
      · exact .inr (before.now_eq none_)
  obtain ⟨suffixE, obsE, sync0⟩ := preSuffix
  -- an event of the fragment, by the host that judged it at the stored clock
  let named (ev : Whole.Ev) : IpNativeRoutedEv := arrivalEv4 ev s.host.now (asTaken4 s.host w) none
  have takingW {ev1 : Whole.Ev} (about : arrivingDatagram ev1 = some w) :
      ({ st with q := q0 } : IpEvolvedState).Taking c₀ s.host.now (asTaken4 s.host w) (arrivingDatagram ev1) := by
    have host0 := base.config (q := q0) inv1.six inv1.gateway4 inv1.loopback inv1.timeout4
    have hostQ := base.config (q := st.q) inv.six inv.gateway4 inv.loopback inv.timeout4
    have all := takenFor4_taking (st := st) inv hostQ anyIp base.addrs4Eq base.routes4Eq (p := w) (some w)
      (fun _ is => ⟨(Option.some.inj is).symm, wf.1⟩)
    rw [about]
    refine ⟨fun d is => ⟨(all.v4 d is).1, ?_⟩, fun _ no => (nomatch no), fun some_ d is => ?_⟩
    · rw [host0, ← hostQ]; exact (all.v4 d is).2
    · rw [host0, ← hostQ]; exact all.source some_ d is
  have stepM {ev1 : Whole.Ev} {q1 : Whole.State} (ordinary : ¬ ev1.Reconfig) (about : arrivingDatagram ev1 = some w)
      (other : endsReasm4 ev1 = false) (quiet : ¬ ev1.SetsHost)
      (step : TakenStep (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6) (asTaken4 s.host w))
        (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q0 ev1 q1) :
      IpNativeRoutedStep c₀ { st with q := q0 } (named ev1) { st with q := q1 } :=
    arrivalEv4_step (base.config (q := q0) inv1.six inv1.gateway4 inv1.loopback inv1.timeout4) ordinary (.inl (ready.aged.symm.trans aged0.symm))
      (fun none_ => by unfold asTaken4 at none_ ⊢; rw [none_]) (takingW about) (fun _ no => by cases no)
      step other quiet
  have input {q1 : Whole.State}
      (step : Whole.Step (hostOf cM e4M e6 st.groups4 st.groups6) ipChoices q0 (.frag4 t (wire p.val) (castOf link)) q1) :
      ∃ es, RoutedV4Suffix c₀ st s.host.now.val t es t q1 ∧
        RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [] := by
    have ordinary : ¬ (Whole.Ev.frag4 t (wire p.val) (castOf link)).Reconfig := by intro no; cases no
    obtain ⟨belowN, aboveN, upN, downN, timeN⟩ := arrivalEv4_reads (c₀ := c₀)
      (.frag4 t w (castOf link)) s.host.now (asTaken4 s.host w) none
    exact ⟨_, suffixE.append (.at_clock (st := { st with q := q0 }) (stepM ordinary rfl rfl id (by rw [hostM] at step; exact step))
        (arrivalEv4_preservesSix ordinary _ _ _) (timeN.trans rfl)),
      obsE.after (.one (belowN.trans rfl) (aboveN.trans rfl) (upN.trans rfl) (downN.trans rfl))⟩
  have lbto {q1 : Whole.State}
      (step : Whole.Step (hostOf cM e4M e6 st.groups4 st.groups6) ipChoices q0 (.frag4 t (wire p.val) (castOf link)) q1) :
      q1.loopback = c.loopback ∧ q1.timeout4 = c.reassembly_timeout_ms.val ∧
        q1.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4 := by
    rw [Whole.step_loopback step, Whole.step_timeout4 step, Whole.step_gateway4 step]
    exact ⟨inv1.loopback, inv1.timeout4, inv1.gateway4⟩
  have finish {es : List IpNativeRoutedEv} {q : Whole.State}
      (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [])
      (inv' : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q) (v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q.reasm)
      (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q.paths) (clean6 : IpNativeStaticRoutes6Clean r6 q.paths)
      (sync : q.aged = s'.host.now.val ∨ s'.host.now.val = t) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link .Done s' := by
    obtain ⟨tail, q', closed, quiet, done, -⟩ := suffix.close base inv' v6 fresh clean6 sync
    exact .done closed (obs.quiet quiet) done
  rcases body with ⟨rfl, rfl, step⟩ | ⟨rfl, clock, q1, step, rest⟩ |
      ⟨rfl, clock, q1, step, ⟨held⟩, v6, _, _, paths1, redirect'⟩ |
      ⟨rfl, clock, q1, step, inv', v6, _, _, paths1, redirect'⟩ | ⟨rfl, clock, step, inv', redirect'⟩
  · have ordinary : ¬ (Whole.Ev.recv4 (wire p.val) (castOf link) .none).Reconfig := by simp [Whole.Ev.Reconfig]
    obtain ⟨belowN, aboveN, upN, downN, timeN⟩ := arrivalEv4_reads (c₀ := c₀) (.recv4 w (castOf link) .none) s.host.now
      (asTaken4 s.host w) none
    exact finish (suffixE.append (.untimed (st := { st with q := q0 }) (stepM ordinary rfl rfl id (by rw [hostM] at step; exact step))
        (arrivalEv4_preservesSix ordinary _ _ _) (timeN.trans rfl)))
      (obsE.after (.one (belowN.trans rfl) (aboveN.trans rfl) (upN.trans rfl) (downN.trans rfl)))
      inv1 v61 noStale1 clean1 sync0
  · obtain ⟨_, suffix1, obs1⟩ := input step
    rcases rest with ⟨inv', v6, _, _, paths1, redirect'⟩ | ⟨drops, left, ev2, q2, room, silent, v6, _, _, paths1⟩
    · exact finish (by rw [clock]; exact suffix1) obs1 inv' v6 (by rw [redirect', paths1]; exact noStale1)
        (by rw [paths1]; exact clean1) (Or.inr clock)
    · have six1 : ConfiguredSix s1.host.six e6 c.gateway6 (min 4 s1.host.address_limits.2.val) q1.six := by
        rw [Whole.step_six step]; exact inv1.six
      have host1 := base.config (q := q1) six1 (lbto step).2.2 (lbto step).1 (lbto step).2.1
      obtain ⟨_, dropped, dropsObs⟩ := RoutedV4Suffix.drops (st := { st with q := q1 }) (t := t) host1 room
      have step2 := silent.step { st with q := { q1 with owed := left } } host1 anyIp base.addrs4Eq base.routes4Eq base.routes6Eq rfl
      refine finish (by
          rw [clock]
          exact (suffix1.append dropped).append
            (.one (st := { st with q := { q1 with owed := left } }) step2 silent.keepsSix silent.time_ok
              (silent.rule { st with q := { q1 with owed := left } } host1 base.routes4Eq base.routes6Eq rfl)))
        ((obs1.quiet dropsObs).quiet (.one silent.below_nil silent.above_nil silent.up_nil silent.down_nil))
        silent.inv v6 (silent.no_stale (by rw [paths1]; exact noStale1)) ?_ (Or.inr clock)
      rw [← paths1] at clean1
      exact clean1.of_subset_routes fun e member => by
        cases family : e.key.ipv6 with
        | false => exact Or.inr rfl
        | true => exact Or.inl (silent.routes6 e member family)
  · obtain ⟨_, suffix1, obs1⟩ := input step
    obtain ⟨_, reasmInv⟩ := inv.reasm
    have specific : IpLayerRuns.SpecInv st.q :=
      ⟨reasmInv.pairwise, fun k r n z member finished => absurd ⟨n, z, finished⟩ (unfinished _ member)⟩
    have specific1 : IpLayerRuns.SpecInv q1 := by
      have all : ∀ {es st'}, Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st' → IpLayerRuns.SpecInv st'.q := by
        intro es st' runs
        induction runs with
        | nil same => rw [same]; exact specific
        | snoc _ step before => exact ipNativeRoutedStep_specInv before step
      exact all suffix1.runs
    -- age the model to the call's clock, at which the datagram was judged
    have le1 : q1.aged ≤ s'.host.now.val := by
      have kept := IpLayerRuns.step_aged_at step (Or.inr rfl)
      rw [clock]
      rcases kept with same | there
      · rw [same, aged0, ready.aged]; exact le
      · rw [there]
    obtain ⟨keep4, keep6, qa, ageStep, ⟨heldA⟩, shape⟩ := held.age le1
    have six1 : ConfiguredSix s1.host.six e6 c.gateway6 (min 4 s1.host.address_limits.2.val) q1.six := by
      rw [Whole.step_six step]; exact inv1.six
    have ageNative : IpNativeRoutedStep c₀ { st with q := q1 }
        (.evolved (.normal (.age s'.host.now.val keep4 keep6))) { st with q := qa } :=
      base.normal six1 (lbto step).2.2 (lbto step).1 (lbto step).2.1 (by simp [Whole.Ev.Reconfig]) ageStep
    have suffixA := suffix1.append (.at_clock (n0 := t) (st := { st with q := q1 }) ageNative
      (by intro no; cases no) (by rw [clock]; rfl))
    have obsA := obs1.quiet (.one (ev := .evolved (.normal (.age s'.host.now.val keep4 keep6))) rfl rfl rfl rfl)
    have reasmA : qa.reasm = q1.reasm := by rw [shape]
    have routesA : qa.paths.routes = q1.paths.routes := by rw [shape]
    obtain ⟨up, read⟩ := routed_v4_held_read base heldA (by rw [reasmA]; exact specific1.1) (by rw [reasmA]; exact v6)
      (by rw [redirect']; unfold NoStaleRoute4 at *; rw [routesA, paths1]; exact noStale1)
      (clean1.of_same_routes (routesA.trans (congrArg _ paths1))) clock (by rw [shape]; exact clock) now called
    exact .held (by rw [clock] at suffixA ⊢; exact suffixA) obsA clock read
  · have ordinary : ¬ (Whole.Ev.discardOverlap4 t w (castOf link)).Reconfig := by intro no; cases no
    obtain ⟨belowN, aboveN, upN, downN, timeN⟩ := arrivalEv4_reads (c₀ := c₀)
      (.discardOverlap4 t w (castOf link)) s.host.now (asTaken4 s.host w) none
    exact finish (by
        rw [clock]
        exact suffixE.append (.at_clock (st := { st with q := q0 }) (stepM ordinary rfl rfl id (by rw [hostM] at step; exact step))
          (arrivalEv4_preservesSix ordinary _ _ _) (timeN.trans rfl)))
      (obsE.after (.one (belowN.trans rfl) (aboveN.trans rfl) (upN.trans rfl) (downN.trans rfl)))
      inv' v6 (by rw [redirect', paths1]; exact noStale1) (by rw [paths1]; exact clean1) (Or.inr clock)
  · have ordinary : ¬ (Whole.Ev.dropFull4 t w (castOf link)).Reconfig := by intro no; cases no
    obtain ⟨belowN, aboveN, upN, downN, timeN⟩ := arrivalEv4_reads (c₀ := c₀)
      (.dropFull4 t w (castOf link)) s.host.now (asTaken4 s.host w) none
    exact finish (by
        rw [clock]
        exact suffixE.append (.at_clock (st := { st with q := q0 }) (stepM ordinary rfl rfl id (by rw [hostM] at step; exact step))
          (arrivalEv4_preservesSix ordinary _ _ _) (timeN.trans rfl)))
      (obsE.after (.one (belowN.trans rfl) (aboveN.trans rfl) (upN.trans rfl) (downN.trans rfl)))
      inv' v61 (by rw [redirect']; exact noStale1) clean1 (Or.inr clock)

/-- The routed relation reads its own state directly. It says nothing of the IPv4 error count. -/
theorem routedV4View_self
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {st : IpEvolvedState} {l₀ : List IpNativeRoutedEv} (base : RoutedV4Base c₀ c e4 r4 r6 st) :
    RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st st.q.six st.q.six False l₀
      (IpNativeRoutedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) (fun a b => a = b ∧ IpPlaces six₀ a) where
  sixHeld := rfl
  sixDefault := rfl
  arrive := fun ⟨same, places⟩ run => by subst same; exact ⟨_, run, rfl, places.kept (by keeps_places)⟩
  refused := fun ⟨same, places⟩ run => by subst same; exact ⟨_, run, rfl, places.kept (by keeps_places)⟩
  held := fun reads run => reads.1 ▸ run
  heldRefused := fun reads run => reads.1 ▸ run
  release := fun ⟨same, places⟩ run => by subst same; exact ⟨_, run, rfl, places.kept (by keeps_places)⟩
  close := fun {a b q l h} ⟨same, places⟩ ready six runs kept latest _ _ _ => by
    subst same
    have state : ({ q with six := st.q.six } : Whole.State) = q := by rw [← six]
    rw [state] at runs
    exact ⟨c, e4, e6, r4, r6, { st with q := q }, { base with
      places := places
      runs := runs, inv := ready.inv, clean6 := ready.clean6, v6_entries := ready.v6_entries
      kept := kept, now_eq := latest, aged := ready.aged }⟩

section

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : StartSix} {ctor : Whole.State → Prop}
  {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- A reached routed state holds no finished reassembly. -/
theorem IpNativeRoutedAt.reasm_unfinished (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z := by
  rintro ⟨k, r⟩ member ⟨n, z, finished⟩
  have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k r n z member finished
  rw [atSt.inv.heldNone] at held
  cases held

/-- The relative receipt of an addressed IPv4 fragment: the actual native
call, its exact suffix of routed events with their boundary readings, IPv6
cursor and clock, and the reached invariant or the held reassembly. The fragment is addressed at
the state the arrival reads it at, after setting the clock. -/
theorem ipNativeRoutedAt_v4_fragment_receipt
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (parsed : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some parsed))
    (fragment : v4.is_fragment parsed = ok true)
    (addressed : ∀ hE, (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
        else ok s.host) = ok hE →
      Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 hE (wire p.val)) (wire p.val) (castOf link)) :
    ∃ a s', (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') ∧
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) now p link a s' := by
  have clock : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, atSt.now_eq]
  rw [clock]
  have base : RoutedV4Base c₀ c e4 r4 r6 st := ⟨atSt.cfgBase, atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq⟩
  obtain ⟨hE, q1, pre, entered, ready1, reasm1, suffix, obs, later, left, _⟩ :=
    routed_v4_enter base ⟨atSt.inv, atSt.v6_entries, noStale, atSt.clean6, atSt.aged⟩ now
  obtain ⟨a, s', run, arrival⟩ := routed_v4_fragment_arrival (st := { st with q := q1 }) (base.at_state q1) ready1
    (fun e member => atSt.reasm_unfinished e (reasm1 ▸ member))
    now p link parsed taken fragment (addressed hE entered)
  rw [later] at arrival
  exact ⟨a, s', routed_v4_call entered run, arrival.entered suffix obs left⟩

/-- Native arrival of an addressed IPv4 fragment refines the routed relation,
through expiry, placement, completion, the held delivery and its refusal. -/
theorem ipNativeRoutedAt_arrive_v4_fragment
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (clock : s.host.now.val ≤ callTime now)
    (parsed : fictionet_proto_ip.ipv4.Header) (taken : v4.taken_ingress p = ok (some parsed))
    (fragment : v4.is_fragment parsed = ok true)
    (addressed : ∀ hE, (if s.host.routes4_len != 0#usize then Host.set_now (ipMem R MB) s.host (callNow now)
        else ok s.host) = ok hE →
      Addressed4 (hostTaking4 c e4 e6 st.groups4 st.groups6 hE (wire p.val)) (wire p.val) (castOf link)) :
    IpNativeRoutedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  have base : RoutedV4Base c₀ c e4 r4 r6 st := ⟨atSt.cfgBase, atSt.addrs4Eq, atSt.routes4Eq, atSt.routes6Eq⟩
  obtain ⟨a, s', run, arrival⟩ := ipNativeRoutedAt_v4_fragment_receipt now p link atSt noStale parsed taken
    fragment addressed
  have at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now = max (callTime now) s.host.now.val := by
    simp only [Machines.Rfc.clock, atSt.now_eq]
  rw [at_] at arrival
  exact RoutedV4Arrival.arrives (routedV4View_self (l₀ := l) base) base ⟨rfl, atSt.places⟩
    { runs := atSt.runs, kept := atSt.kept, latest := atSt.now_eq, six := rfl
      sound := fun k r member _ => atSt.inv.sound k r member, errors := False.elim,
      control := False.elim, tail := .refl }
    (ipNativeRoutedAt_waiting_of_leftOwed now atSt noStale clock) run arrival

end

#print axioms routed_v4_fragment_arrival
#print axioms ipNativeRoutedAt_v4_fragment_receipt
#print axioms ipNativeRoutedAt_arrive_v4_fragment

end StackGlue.Poll
