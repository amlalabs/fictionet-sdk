import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4Gather
import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4View
import StackProofs.Top.Glue.PollAnyIpV4HeldAge
import StackProofs.Top.Glue.PollNativeIpFragmentOwnEvent4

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
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (ready : RoutedV4Ready (times := st.times) c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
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
  obtain ⟨a, s', post⟩ := v4_fragment_routed (c₀ := c₀) (cM := cM) (e4M := e4M) (base.config (q := st.q) inv.six)
    anyIp base.addrs4Eq base.routes4Eq base.routes6Eq
    inv ready.v6_entries unfinished base.mtu ready.noStale (callNow now) t atCall bounded
    link p parsed taken wf clean addressedM notWhole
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
  obtain ⟨s1, q0, pre, before, inv1, v61, _, aged0, paths0, redirect1, body⟩ := post.after_pre
  have noStale1 : r4 = [] ∨ NoStaleRoute4 (redirOf s1.host) q0.paths := by rw [redirect1, paths0]; exact ready.noStale
  have clean1 : IpNativeStaticRoutes6Clean r6 q0.paths := by rw [paths0]; exact ready.clean6
  have preSuffix : RoutedV4Suffix c₀ st s.host.now.val t pre s1.host.now.val q0 ∧
      RoutedV4Obs c₀ pre [] [] [] ∧ (q0.aged = s1.host.now.val ∨ s1.host.now.val = t) := by
    rcases before with ⟨rfl, rfl, rfl⟩ | ⟨ev, rfl, step, ⟨below, above, up, down, time⟩, clock⟩
    · exact ⟨.nil, .nil, Or.inl ready.aged⟩
    · refine ⟨?_, .one below above up down, Or.inr clock⟩
      rw [clock]
      refine .at_clock step ?_ time
      cases ev with
      | evolved ev => exact IpEvolvedEv.preservesSix_of_time_some (c₀ := c₀) time
      | _ => trivial
  obtain ⟨suffixE, obsE, sync0⟩ := preSuffix
  let key := Host.key4 w
  -- a reassembly that opens goes by the timeout set now
  obtain ⟨close_, kept, suffixK, obsK, opens⟩ : ∃ es kept,
      RoutedV4Suffix c₀ { st with q := q0 } s1.host.now.val t es s1.host.now.val q0 kept ∧ RoutedV4Obs c₀ es [] [] [] ∧
      st.times.Opens ({ st with kept4 := kept } : IpEvolvedState).times q0.reasm key t := by
    by_cases isOpen : ∃ r, (key, r) ∈ q0.reasm
    · obtain ⟨r, inside⟩ := isOpen
      exact ⟨[], st.kept4, .nil, .nil, IpEvolvedState.times_opens (st := { st with q := q0 }) inside t⟩
    · have closed : ∀ r, (key, r) ∉ ({ st with q := q0 } : IpEvolvedState).q.reasm := fun r inside => isOpen ⟨r, inside⟩
      exact ⟨_, _, .closed closed, .one rfl rfl rfl rfl,
        IpEvolvedState.forgetTimeout_opens (st := { st with q := q0 }) ⟨_, _, _, _, rfl⟩ closed t⟩
  have suffix0 := suffixE.append suffixK
  have obs0 := obsE.quiet obsK
  let stK : IpEvolvedState := { st with kept4 := kept }
  have baseK : RoutedV4Base c₀ c e4 r4 r6 stK := base.keep kept
  obtain ⟨_, _, _, table0⟩ := inv1.slots
  let limit := ({ stK with q := q0 } : IpEvolvedState).judgedBy c₀ key
  have body := body limit stK.times (fun r inside =>
    (IpEvolvedState.judgedBy_open (st := { stK with q := q0 }) table0.pairwise inside).trans (opens.kept _ r inside)) opens
  have invK := inv1.opens opens
  -- an event of the fragment, by the host that judged it at the stored clock
  let named (ev : Whole.Ev) : IpNativeRoutedEv := arrivalEv4 ev s.host.now (asTaken4 s.host w) none
  let owned (ev : Whole.Ev) : IpNativeRoutedEv := .timed (.own ev s.host.now (asTaken4 s.host w) none none)
  have takingW {ev1 : Whole.Ev} (about : arrivingDatagram ev1 = some w) :
      ({ stK with q := q0 } : IpEvolvedState).Taking c₀ s.host.now (asTaken4 s.host w) (arrivingDatagram ev1) := by
    have host0 := baseK.config (q := q0) inv1.six
    have hostQ := baseK.config (q := st.q) inv.six
    have all := takenFor4_taking (st := stK) inv hostQ anyIp base.addrs4Eq base.routes4Eq (p := w) (some w)
      (fun _ is => ⟨(Option.some.inj is).symm, wf.1⟩)
    rw [about]
    refine ⟨fun d is => ⟨(all.v4 d is).1, ?_⟩, fun _ no => (nomatch no), fun some_ d is => ?_⟩
    · rw [host0, ← hostQ]; exact (all.v4 d is).2
    · rw [host0, ← hostQ]; exact all.source some_ d is
  have stepOwn {ev1 : Whole.Ev} {q1 : Whole.State} (timed : timedKey4 ev1 = some key) (about : arrivingDatagram ev1 = some w)
      (step : TakenStep (hostJudging cM e4M e6 st.groups4 st.groups6 limit)
        { hostOf c e4 e6 st.groups4 st.groups6 with timeout4 := limit } ipChoices q0 ev1 q1) :
      IpNativeRoutedStep c₀ { stK with q := q0 } (owned ev1) { stK with q := q1 } := by
    refine ownEv4_step (st := { stK with q := q0 }) (baseK.config (q := q0) inv1.six) timed
      (.inl (ready.aged.symm.trans aged0.symm))
      (fun _ _ _ is => by rw [is] at about; cases about) (takingW about) ?_
    have wide : hostJudging cM e4M e6 st.groups4 st.groups6 limit = hostConfigTaking
        { hostOf c e4 e6 st.groups4 st.groups6 with timeout4 := limit } (asTaken4 s.host w) := by
      unfold hostJudging; rw [hostM]; rfl
    rw [wide] at step; exact step
  have stepM {ev1 : Whole.Ev} {q1 : Whole.State} (ordinary : ¬ ev1.Reconfig) (about : arrivingDatagram ev1 = some w)
      (step : TakenStep (hostOf cM e4M e6 st.groups4 st.groups6) (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q0 ev1 q1)
      (other : timedKey4 ev1 = none := by rfl) :
      IpNativeRoutedStep c₀ { stK with q := q0 } (named ev1) { stK with q := q1 } :=
    arrivalEv4_step (baseK.config (q := q0) inv1.six) ordinary (.inl (ready.aged.symm.trans aged0.symm))
      (fun none_ => by unfold asTaken4 at none_ ⊢; rw [none_]) (takingW about) (fun _ no => by cases no)
      (by rw [hostM] at step; exact step) other
  have input {ev1 : Whole.Ev} {q1 : Whole.State} (kind : Whole.Frag4Ev t (wire p.val) (castOf link) ev1)
      (step : Whole.Step (hostJudging cM e4M e6 st.groups4 st.groups6 limit) ipChoices q0 ev1 q1) :
      ∃ es, RoutedV4Suffix c₀ st s.host.now.val t es t q1 kept ∧
        RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [] := by
    rcases kind with rfl | ⟨old, rfl⟩
    · exact ⟨_, suffix0.append (.at_clock (st := { stK with q := q0 }) (stepOwn
          (ev1 := .frag4 t w (castOf link)) rfl rfl step) trivial rfl), obs0.after (.one rfl rfl rfl rfl)⟩
    · have ordinary : ¬ (Whole.Ev.evictReasm4 t (wire p.val) (castOf link) old).Reconfig := by intro no; cases no
      obtain ⟨belowN, aboveN, upN, downN, timeN⟩ := arrivalEv4_reads (c₀ := c₀)
        (.evictReasm4 t w (castOf link) old) s.host.now (asTaken4 s.host w) none
      exact ⟨_, suffix0.append (.at_clock (st := { stK with q := q0 }) (stepM ordinary rfl step)
          (arrivalEv4_preservesSix ordinary _ _ _) (timeN.trans rfl)),
        obs0.after (.one (belowN.trans rfl) (aboveN.trans rfl) (upN.trans rfl) (downN.trans rfl))⟩
  have finish {es : List IpNativeRoutedEv} {q : Whole.State}
      (suffix : RoutedV4Suffix c₀ st s.host.now.val t es s'.host.now.val q kept)
      (obs : RoutedV4Obs c₀ es [.input (.ipv4 (wire p.val) (castOf link))] [] [])
      (inv' : IpNativeRoutedInv (times := stK.times) c e4 e6 r4 r6 st.groups4 st.groups6 s' q) (v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q.reasm)
      (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q.paths) (clean6 : IpNativeStaticRoutes6Clean r6 q.paths)
      (sync : q.aged = s'.host.now.val ∨ s'.host.now.val = t) :
      RoutedV4Arrival c₀ c e4 e6 r4 r6 st.groups4 st.groups6 s st t now p link .Done s' := by
    obtain ⟨tail, q', closed, quiet, done⟩ := suffix.close base inv' v6 fresh clean6 sync
    exact .done closed (obs.quiet quiet) done
  rcases body with ⟨rfl, rfl, step⟩ | ⟨rfl, clock, ev1, q1, kind, step, rest⟩ |
      ⟨rfl, clock, ev1, q1, kind, step, ⟨held⟩, v6, _, _, paths1, redirect'⟩ |
      ⟨rfl, clock, q1, step, inv', v6, _, _, paths1, redirect'⟩
  · have ordinary : ¬ (Whole.Ev.recv4 (wire p.val) (castOf link) .none).Reconfig := by simp [Whole.Ev.Reconfig]
    obtain ⟨belowN, aboveN, upN, downN, timeN⟩ := arrivalEv4_reads (c₀ := c₀) (.recv4 w (castOf link) .none) s.host.now
      (asTaken4 s.host w) none
    exact finish (suffix0.append (.untimed (st := { stK with q := q0 }) (stepM ordinary rfl step)
        (arrivalEv4_preservesSix ordinary _ _ _) (timeN.trans rfl)))
      (obs0.after (.one (belowN.trans rfl) (aboveN.trans rfl) (upN.trans rfl) (downN.trans rfl)))
      invK v61 noStale1 clean1 sync0
  · obtain ⟨_, suffix1, obs1⟩ := input kind step
    rcases rest with ⟨inv', v6, _, _, paths1, redirect'⟩ | ⟨ev2, q2, silent, v6, _, _, paths1⟩
    · exact finish (by rw [clock]; exact suffix1) obs1 inv' v6 (by rw [redirect', paths1]; exact noStale1)
        (by rw [paths1]; exact clean1) (Or.inr clock)
    · have six1 : ConfiguredSix s1.host.six e6 c.gateway6 (min 4 s1.host.address_limits.2.val) q1.six := by
        rw [Whole.step_six step]; exact inv1.six
      have step2 := silent.step { stK with q := q1 } (baseK.config six1) anyIp base.addrs4Eq base.routes4Eq base.routes6Eq rfl
      refine finish (by rw [clock]; exact suffix1.append (.one (st := { stK with q := q1 }) step2 silent.keepsSix silent.time_ok))
        (obs1.quiet (.one silent.below_nil silent.above_nil silent.up_nil silent.down_nil))
        silent.inv v6 (silent.no_stale (by rw [paths1]; exact noStale1)) ?_ (Or.inr clock)
      rw [← paths1] at clean1
      exact clean1.of_subset_routes fun e member => by
        cases family : e.key.ipv6 with
        | false => exact Or.inr rfl
        | true => exact Or.inl (silent.routes6 e member family)
  · obtain ⟨_, suffix1, obs1⟩ := input kind step
    obtain ⟨_, _, _, reasmInv⟩ := inv.slots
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
      have kept := IpLayerRuns.step_aged_at step (Or.inr (Whole.Frag4Ev.io
        (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) kind).2.2.2.2)
      rw [clock]
      rcases kept with same | there
      · rw [same, aged0, ready.aged]; exact le
      · rw [there]
    obtain ⟨keep4, keep6, qa, ageStep, ⟨heldA⟩, shape⟩ := held.age le1
    have six1 : ConfiguredSix s1.host.six e6 c.gateway6 (min 4 s1.host.address_limits.2.val) q1.six := by
      rw [Whole.step_six step]; exact inv1.six
    have ageNative : IpNativeRoutedStep c₀ { stK with q := q1 }
        (.evolved (.normal (.age s'.host.now.val keep4 keep6))) { stK with q := qa } :=
      baseK.normal six1 (by simp [Whole.Ev.Reconfig]) ageStep
    have suffixA := suffix1.append (.at_clock (n0 := t) (st := { stK with q := q1 }) ageNative
      (by intro no; cases no) (by rw [clock]; rfl))
    have obsA := obs1.quiet (.one (ev := .evolved (.normal (.age s'.host.now.val keep4 keep6))) rfl rfl rfl rfl)
    have reasmA : qa.reasm = q1.reasm := by rw [shape]
    have routesA : qa.paths.routes = q1.paths.routes := by rw [shape]
    obtain ⟨up, read⟩ := routed_v4_held_read baseK heldA (by rw [reasmA]; exact specific1.1) (by rw [reasmA]; exact v6)
      (by rw [redirect']; unfold NoStaleRoute4 at *; rw [routesA, paths1]; exact noStale1)
      (clean1.of_same_routes (routesA.trans (congrArg _ paths1))) clock (by rw [shape]; exact clock) now called
    exact .held (by rw [clock] at suffixA ⊢; exact suffixA) obsA clock read
  · exact finish (by
        rw [clock]
        exact suffix0.append (.at_clock (st := { stK with q := q0 }) (stepOwn
          (ev1 := .discardOverlap4 t w (castOf link)) rfl rfl step) trivial rfl))
      (obs0.after (.one rfl rfl rfl rfl))
      inv' v6 (by rw [redirect', paths1]; exact noStale1) (by rw [paths1]; exact clean1) (Or.inr clock)

/-- The routed relation reads its own state directly. -/
theorem routedV4View_self
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {st : IpEvolvedState} (base : RoutedV4Base c₀ c e4 r4 r6 st) :
    RoutedV4View c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor st st.q.six st.q.six
      (IpNativeRoutedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) (fun a b => a = b) where
  sixHeld := rfl
  sixDefault := rfl
  arrive := fun same run => ⟨_, same ▸ run, rfl⟩
  refused := fun same run => ⟨_, same ▸ run, rfl⟩
  held := fun same run => same ▸ run
  heldRefused := fun same run => same ▸ run
  release := fun same run => ⟨_, same ▸ run, rfl⟩
  close := fun {a b q l h kept4} same ready six runs kept latest => by
    subst same
    have state : ({ q with six := st.q.six } : Whole.State) = q := by rw [← six]
    rw [state] at runs
    exact ⟨c, e4, e6, r4, r6, { st with q := q, kept4 := kept4 }, {
      cfgBase := base.cfgBase, addrs4Eq := base.addrs4Eq, routes4Eq := base.routes4Eq, routes6Eq := base.routes6Eq
      runs := runs, inv := ready.inv, clean6 := ready.clean6, v6_entries := ready.v6_entries
      kept := kept, now_eq := latest, aged := ready.aged }⟩

section

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
  {six₀ : Whole.Six} {ctor : Whole.State → Prop}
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
  obtain ⟨hE, q1, pre, entered, ready1, reasm1, suffix, obs, later, left⟩ :=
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
  exact RoutedV4Arrival.arrives (routedV4View_self base) base rfl
    { runs := atSt.runs, kept := atSt.kept, latest := atSt.now_eq, six := rfl
      sound := fun k r member _ => atSt.inv.sound k r member }
    (ipNativeRoutedAt_waiting_of_leftOwed now atSt noStale clock) run arrival

end

#print axioms routed_v4_fragment_arrival
#print axioms ipNativeRoutedAt_v4_fragment_receipt
#print axioms ipNativeRoutedAt_arrive_v4_fragment

end StackGlue.Poll
