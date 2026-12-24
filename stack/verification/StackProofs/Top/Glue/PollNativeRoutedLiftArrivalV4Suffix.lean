import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import StackProofs.Top.Glue.PollNativeRoutedLiftArrival
import StackProofs.Top.Glue.PollNativeUnifiedIpSteps
import IpLayer.Top.Join.RoomMade
import StackProofs.Top.Glue.PollNativeArrivalKinds4
import IpLayer.Top.Form.RunsBeside
import StackProofs.Top.Glue.PollNativeErrorsCounted4

/-! The routed events one native IPv4 call adds, relative to the state it
starts from, with their boundary readings and clock. The routed and the
capacity-bearing relations both read a call through this suffix. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerSix IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The complete routed native invariant a call leaves behind. -/
structure RoutedV4Ready
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q
  v6_entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm
  noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths
  clean6 : IpNativeStaticRoutes6Clean r6 q.paths
  aged : q.aged = s.host.now.val

/-- The configuration and route tables every state of one call shares. -/
structure RoutedV4Base
    (c₀ c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (st : IpEvolvedState) : Prop where
  cfgBase : c = { st.settings c₀ with gateway4 := st.gateway4, gateway6 := c.gateway6 }
  addrs4Eq : st.addrs4 = e4
  routes4Eq : st.routes4 = r4
  routes6Eq : st.routes6 = r6

theorem RoutedV4Base.at_state
    {c₀ c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (q : Whole.State) : RoutedV4Base c₀ c e4 r4 r6 { st with q := q } :=
  ⟨base.cfgBase, base.addrs4Eq, base.routes4Eq, base.routes6Eq⟩

theorem RoutedV4Base.mtu
    {c₀ c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) : c.mtu = c₀.mtu := by rw [base.cfgBase]

/-- The host configuration at any reached state with the same IPv6 relation. -/
theorem RoutedV4Base.config
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {six6 : Configured6} {room : Nat} {st : IpEvolvedState} {q : Whole.State}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (six : ConfiguredSix six6 e6 c.gateway6 room q.six)
    (gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4)
    (loopback : q.loopback = c.loopback) (timeout : q.timeout4 = c.reassembly_timeout_ms.val) :
    ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
  rw [base.addrs4Eq]
  exact hostsOfConfig_now base.cfgBase six
    (gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 base.cfgBase))) loopback timeout

/-- An ordinary specification step is one routed event. -/
theorem RoutedV4Base.normal
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {six6 : Configured6} {room : Nat} {st : IpEvolvedState} {q q' : Whole.State} {ev : Whole.Ev}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (six : ConfiguredSix six6 e6 c.gateway6 room q.six)
    (gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4)
    (loopback : q.loopback = c.loopback) (timeout : q.timeout4 = c.reassembly_timeout_ms.val)
    (ordinary : ¬ ev.Reconfig) (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q ev q')
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host) :
    IpNativeRoutedStep c₀ { st with q := q } (.evolved (.normal ev)) { st with q := q' } := by
  refine ⟨(IpEvolvedStep.normal quiet q' ordinary ?_), IpEvolvedEv.noEnd4 other⟩
  change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q ev q'
  rw [base.config six gateway4 loopback timeout]
  exact step

/-- The exact events a call adds after `st`, all at the call clock `t`, each answer on its own path. -/
structure RoutedV4Suffix (c₀ : Config)
    (st : IpEvolvedState) (before t : Nat) (es : List IpNativeRoutedEv) (after : Nat) (q : Whole.State) : Prop where
  answered : Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧ ArrivalRule4 c₀ a e) es
    { st with q := q }
  keepsSix : ∀ e ∈ es, e.PreservesSix
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t
  clock : (after = before ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
    (after = t ∧ ∃ e ∈ es, ipNativeRoutedTime c₀ e = some t)

theorem RoutedV4Suffix.runs {c₀ : Config} {st : IpEvolvedState} {before t after : Nat}
    {es : List IpNativeRoutedEv} {q : Whole.State} (suffix : RoutedV4Suffix c₀ st before t es after q) :
    Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es { st with q := q } :=
  runs_step_imp And.left suffix.answered

/-- What a suffix shows at the two layer boundaries. -/
structure RoutedV4Obs (c₀ : Config) (es : List IpNativeRoutedEv)
    (below : List Whole.Below) (above : List Whole.FromTransport) (up : List Whole.Up) : Prop where
  below : es.flatMap (ipNativeRoutedBelow c₀) = below
  above : es.flatMap (ipNativeRoutedAbove c₀) = above
  up : es.flatMap (ipNativeRoutedUp c₀) = up
  down : es.flatMap (ipNativeRoutedDown c₀) = []

section Suffix

variable {c₀ : Config} {g4 : List U32} {g6 : List U128} {st : IpEvolvedState} {n0 n1 n2 t : Nat}
  {es es' : List IpNativeRoutedEv} {q1 q2 : Whole.State} {ev : IpNativeRoutedEv}

theorem RoutedV4Suffix.nil : RoutedV4Suffix c₀ st n0 t [] n0 st.q :=
  ⟨.nil rfl, fun _ no => absurd no List.not_mem_nil, fun _ no => absurd no List.not_mem_nil,
    Or.inl ⟨rfl, fun _ no => absurd no List.not_mem_nil⟩⟩

theorem RoutedV4Suffix.append (first : RoutedV4Suffix c₀ st n0 t es n1 q1)
    (second : RoutedV4Suffix c₀ { st with q := q1 } n1 t es' n2 q2) :
    RoutedV4Suffix c₀ st n0 t (es ++ es') n2 q2 where
  answered := runs_append_list first.answered second.answered
  keepsSix := fun e member => (List.mem_append.mp member).elim (first.keepsSix e) (second.keepsSix e)
  timed := fun e member => (List.mem_append.mp member).elim (first.timed e) (second.timed e)
  clock := by
    rcases second.clock with ⟨same, quiet⟩ | ⟨at_, e, member, time⟩
    · rcases first.clock with ⟨same0, quiet0⟩ | ⟨at0, e, member, time⟩
      · exact Or.inl ⟨same.trans same0, fun e member => (List.mem_append.mp member).elim (quiet0 e) (quiet e)⟩
      · exact Or.inr ⟨same.trans at0, e, List.mem_append_left _ member, time⟩
    · exact Or.inr ⟨at_, e, List.mem_append_right _ member, time⟩

/-- One event with no model clock. -/
theorem RoutedV4Suffix.untimed (step : IpNativeRoutedStep c₀ st ev { st with q := q1 })
    (six : ev.PreservesSix) (time : ipNativeRoutedTime c₀ ev = none)
    (rule : ArrivalRule4 c₀ st ev := by first | exact arrivalRule4_quiet trivial rfl | exact arrivalRule4_normal trivial rfl) :
    RoutedV4Suffix c₀ st n0 t [ev] n0 q1 where
  answered := by simpa using (Machines.Rfc.Runs.nil rfl :
    Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧ ArrivalRule4 c₀ a e) [] st).snoc ⟨step, rule⟩
  keepsSix := fun e member => by rw [List.mem_singleton.mp member]; exact six
  timed := fun e member => by rw [List.mem_singleton.mp member]; exact Or.inl time
  clock := Or.inl ⟨rfl, fun e member => by rw [List.mem_singleton.mp member]; exact time⟩

/-- One event at the call clock. -/
theorem RoutedV4Suffix.at_clock (step : IpNativeRoutedStep c₀ st ev { st with q := q1 })
    (six : ev.PreservesSix) (time : ipNativeRoutedTime c₀ ev = some t)
    (rule : ArrivalRule4 c₀ st ev := by first | exact arrivalRule4_quiet trivial rfl | exact arrivalRule4_normal trivial rfl) :
    RoutedV4Suffix c₀ st n0 t [ev] t q1 where
  answered := by simpa using (Machines.Rfc.Runs.nil rfl :
    Machines.Rfc.Runs (· = st) (fun a e b => IpNativeRoutedStep c₀ a e b ∧ ArrivalRule4 c₀ a e) [] st).snoc ⟨step, rule⟩
  keepsSix := fun e member => by rw [List.mem_singleton.mp member]; exact six
  timed := fun e member => by rw [List.mem_singleton.mp member]; exact Or.inr time
  clock := Or.inr ⟨rfl, ev, List.mem_singleton.mpr rfl, time⟩

/-- One event with no model clock or the call clock, once the host clock is there. -/
theorem RoutedV4Suffix.one (step : IpNativeRoutedStep c₀ st ev { st with q := q1 })
    (six : ev.PreservesSix) (time : ipNativeRoutedTime c₀ ev = none ∨ ipNativeRoutedTime c₀ ev = some t)
    (rule : ArrivalRule4 c₀ st ev) : RoutedV4Suffix c₀ st t t [ev] t q1 :=
  time.elim (.untimed step six · rule) (.at_clock step six · rule)

/-- The messages that make room in a full ring go at the call clock, with no boundary observation. -/
theorem RoutedV4Suffix.drops {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {drops left : List StackBoundary.Frame}
    {at_ : Nat} {expiry : U64} {unanswered : Prop}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (room : IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) at_ expiry st.q drops left unanswered) :
    ∃ es, RoutedV4Suffix c₀ st t t es t { st.q with owed := left } ∧ RoutedV4Obs c₀ es [] [] [] := by
  have shape : ∀ e ∈ (drops.map (Whole.Ev.outTooBig t)).map (fun e => IpNativeRoutedEv.evolved (.normal e)),
      ∃ f, e = .evolved (.normal (.outTooBig t f)) := by
    intro e inside
    obtain ⟨_, dropped, rfl⟩ := List.mem_map.mp inside
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp dropped
    exact ⟨f, rfl⟩
  refine ⟨_, {
    answered := runs_step_mem (runs_native_normal_to_routed host (room.run t) ?_ ?_ ?_) fun e inside _ _ one =>
      ⟨one, by obtain ⟨f, rfl⟩ := shape e inside; exact arrivalRule4_normal trivial rfl⟩
    keepsSix := fun e inside => by obtain ⟨f, rfl⟩ := shape e inside; intro no; cases no
    timed := fun e inside => by obtain ⟨f, rfl⟩ := shape e inside; exact Or.inr rfl
    clock := ?_ }, ?_⟩
  · intro e inside no
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    cases no
  · intro e inside no
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    cases no
  · intro e inside
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    rfl
  · cases drops with
    | nil => exact Or.inl ⟨rfl, fun _ no => absurd no List.not_mem_nil⟩
    | cons f _ => exact Or.inr ⟨rfl, _, List.mem_cons_self, rfl⟩
  · constructor <;> refine List.flatMap_eq_nil_iff.mpr fun e inside => ?_
    all_goals
      obtain ⟨f, rfl⟩ := shape e inside
      rfl

theorem RoutedV4Suffix.after_le (suffix : RoutedV4Suffix c₀ st n0 t es n1 q1) (le : n0 ≤ t) : n1 ≤ t := by
  rcases suffix.clock with ⟨same, _⟩ | ⟨same, _⟩ <;> omega

theorem RoutedV4Obs.append {b b' : List Whole.Below} {a a' : List Whole.FromTransport} {u u' : List Whole.Up}
    (first : RoutedV4Obs c₀ es b a u) (second : RoutedV4Obs c₀ es' b' a' u') :
    RoutedV4Obs c₀ (es ++ es') (b ++ b') (a ++ a') (u ++ u') := by
  constructor <;> rw [List.flatMap_append]
  · rw [first.below, second.below]
  · rw [first.above, second.above]
  · rw [first.up, second.up]
  · rw [first.down, second.down]; rfl

/-- Events with no observation leave the readings unchanged. -/
theorem RoutedV4Obs.quiet {b : List Whole.Below} {a : List Whole.FromTransport} {u : List Whole.Up}
    (first : RoutedV4Obs c₀ es b a u) (second : RoutedV4Obs c₀ es' [] [] []) : RoutedV4Obs c₀ (es ++ es') b a u := by
  simpa using first.append second

/-- Readings of one call after events with no observation. -/
theorem RoutedV4Obs.after {b : List Whole.Below} {a : List Whole.FromTransport} {u : List Whole.Up}
    (first : RoutedV4Obs c₀ es [] [] []) (second : RoutedV4Obs c₀ es' b a u) : RoutedV4Obs c₀ (es ++ es') b a u := by
  simpa using first.append second

theorem RoutedV4Obs.nil : RoutedV4Obs c₀ [] [] [] [] := ⟨rfl, rfl, rfl, rfl⟩

theorem RoutedV4Obs.one {b : List Whole.Below} {a : List Whole.FromTransport} {u : List Whole.Up}
    (below : ipNativeRoutedBelow c₀ ev = b) (above : ipNativeRoutedAbove c₀ ev = a)
    (up : ipNativeRoutedUp c₀ ev = u) (down : ipNativeRoutedDown c₀ ev = []) :
    RoutedV4Obs c₀ [ev] b a u := by
  constructor <;> simpa

theorem RoutedV4Obs.none_back {b : List Whole.Below} {u : List Whole.Up} (obs : RoutedV4Obs c₀ es b [] u) :
    ∀ e ∈ es, HandsNoneBack c₀ e := fun e member p link why shown => by
  rw [List.flatMap_eq_nil_iff.mp obs.above e member] at shown; cases shown

/-- A call that hands no datagram back, and leaves the limit on the rate of IPv4 errors, keeps the count. -/
theorem RoutedV4Suffix.counts_none {b : List Whole.Below} {a : List Whole.FromTransport} {u : List Whole.Up}
    {limit limit' : icmp.Limit} (suffix : RoutedV4Suffix c₀ st n0 t es n1 q1) (obs : RoutedV4Obs c₀ es b a u)
    (le : n0 ≤ t) (same : limit' = limit) (none_ : ∀ p link why, .handBack p link why ∉ a) (past : List Nat)
    (counted : ErrorsCounted limit n0 past) : ErrorsCounted limit' n1 (past ++ errorTimes4 es) := by
  rw [same, errorTimes4_none suffix.runs (List.Subset.refl _) (by rw [obs.above]; exact none_), List.append_nil]
  exact counted.later (by rcases suffix.clock with ⟨same, _⟩ | ⟨same, _⟩ <;> omega)

/-- The last event time of a log extended by a suffix is the reached clock. -/
theorem RoutedV4Suffix.latest {e4₀ : List Cidr4} {six₀ : StartSix} {l : List IpNativeRoutedEv}
    (suffix : RoutedV4Suffix c₀ st n0 t es n1 q1)
    (start : n0 = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l) (le : n0 ≤ t) :
    n1 = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  rw [IpLayerTop.latest_append, ← start]
  have bound : ∀ xs : List IpNativeRoutedEv,
      (∀ e ∈ xs, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t) →
      r.latest xs ≤ t ∧ ((∃ e ∈ xs, ipNativeRoutedTime c₀ e = some t) → t ≤ r.latest xs) ∧
        ((∀ e ∈ xs, ipNativeRoutedTime c₀ e = none) → r.latest xs = 0) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨Nat.zero_le _, fun ⟨_, no, _⟩ => absurd no List.not_mem_nil, fun _ => rfl⟩
    | cons x xs ih =>
      intro all
      obtain ⟨upper, lower, zero⟩ := ih fun e member => all e (List.mem_cons_of_mem _ member)
      have head : r.latest (x :: xs) = max ((ipNativeRoutedTime c₀ x).getD 0) (r.latest xs) := rfl
      rw [head]
      rcases all x List.mem_cons_self with none | some
      · rw [none]
        refine ⟨by simpa using upper, fun ⟨e, member, time⟩ => ?_, fun quiet => ?_⟩
        · rcases List.mem_cons.mp member with rfl | rest
          · rw [none] at time; cases time
          · exact (lower ⟨e, rest, time⟩).trans (Nat.le_max_right _ _)
        · simpa using zero fun e member => quiet e (List.mem_cons_of_mem _ member)
      · rw [some]
        refine ⟨by simpa using upper, fun _ => by simp, fun quiet => ?_⟩
        rw [quiet x List.mem_cons_self] at some; cases some
  obtain ⟨upper, lower, zero⟩ := bound es suffix.timed
  change n1 = max n0 (r.latest es)
  rcases suffix.clock with ⟨same, quiet⟩ | ⟨same, e, member, time⟩
  · rw [zero quiet, Nat.max_zero, same]
  · have := lower ⟨e, member, time⟩
    omega

end Suffix

/-- Bring the model age to the host clock, with no boundary observation and no other
events. -/
theorem RoutedV4Suffix.close
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState R MB} {st : IpEvolvedState} {q : Whole.State} {n0 t : Nat} {es : List IpNativeRoutedEv}
    (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (suffix : RoutedV4Suffix c₀ st n0 t es s'.host.now.val q)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q)
    (v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q.reasm)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q.paths)
    (clean6 : IpNativeStaticRoutes6Clean r6 q.paths)
    (sync : q.aged = s'.host.now.val ∨ s'.host.now.val = t) :
    ∃ tail q', RoutedV4Suffix c₀ st n0 t (es ++ tail) s'.host.now.val q' ∧
      RoutedV4Obs c₀ tail [] [] [] ∧ RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧
      RoutedV4Suffix c₀ { st with q := q } s'.host.now.val t tail s'.host.now.val q' := by
  rcases sync with aged | atClock
  · exact ⟨[], q, by simpa using suffix, .nil, ⟨inv, v6, noStale, clean6, aged⟩, .nil (st := { st with q := q })⟩
  · obtain ⟨k4, k6, qa, step, agedInv, shape⟩ := inv.age_step s'.host.now.val inv.agedLe (le_refl _)
    have routes : qa.paths.routes = q.paths.routes := by rw [shape]
    have aging : RoutedV4Suffix c₀ { st with q := q } s'.host.now.val t [.evolved (.normal (.age s'.host.now.val k4 k6))]
        s'.host.now.val qa := by
      have native : IpNativeRoutedStep c₀ { st with q := q }
          (.evolved (.normal (.age s'.host.now.val k4 k6))) { st with q := qa } :=
        base.normal inv.six inv.gateway4 inv.loopback inv.timeout4 (by simp [Whole.Ev.Reconfig]) step
      have suffixAge := RoutedV4Suffix.at_clock (st := { st with q := q }) (n0 := s'.host.now.val) (t := t) native
        (by intro no; cases no) (by rw [← atClock]; rfl)
      rw [← atClock] at suffixAge ⊢
      exact suffixAge
    refine ⟨_, qa, suffix.append aging, .one rfl rfl rfl rfl,
      ⟨agedInv, by rw [shape]; exact v6, noStale.imp id fun fresh => ?_, clean6.of_same_routes routes, by rw [shape]⟩,
      aging⟩
    unfold NoStaleRoute4 at *
    rw [routes]
    exact fresh

#print axioms RoutedV4Base.at_state
#print axioms RoutedV4Base.mtu
#print axioms RoutedV4Base.config
#print axioms RoutedV4Base.normal
#print axioms RoutedV4Suffix.runs
#print axioms RoutedV4Suffix.nil
#print axioms RoutedV4Suffix.append
#print axioms RoutedV4Suffix.untimed
#print axioms RoutedV4Suffix.at_clock
#print axioms RoutedV4Suffix.one
#print axioms RoutedV4Suffix.drops
#print axioms RoutedV4Suffix.after_le
#print axioms RoutedV4Obs.append
#print axioms RoutedV4Obs.quiet
#print axioms RoutedV4Obs.after
#print axioms RoutedV4Obs.nil
#print axioms RoutedV4Obs.one
#print axioms RoutedV4Obs.none_back
#print axioms RoutedV4Suffix.counts_none
#print axioms RoutedV4Suffix.latest
#print axioms RoutedV4Suffix.close

end StackGlue.Poll
