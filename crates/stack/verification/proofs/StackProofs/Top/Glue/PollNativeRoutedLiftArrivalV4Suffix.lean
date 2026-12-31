import IpLayer.Top.Form.Stays
import StackProofs.Top.Glue.PollNativeRoutedLiftRuns
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import IpLayer.Top.Join.RoomMade
import StackProofs.Top.Glue.PollNativeArrivalKinds4
import IpLayer.Top.Form.RunsBeside
import StackProofs.Top.Glue.PollNativeErrorsCounted4

/-! The routed events one native IPv4 call adds, relative to the state it
starts from, with their boundary readings and clock. The routed and the
unified relations both read a call through this suffix. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerV6 IpLayerSix IpLayerSend IpLayerFrontFitting IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The complete routed native invariant a call leaves behind. -/
structure RoutedV4Ready
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State) : Prop where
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
  routes4Eq : st.tried4 = r4
  routes6Eq : st.tried6 = r6
  /-- The report of a group is as long for any address it leaves from. -/
  dueFits : ∀ call ∈ st.due, ∀ addrs6, (call.frameFrom st.addrs4 addrs6).bytes.length ≤ c₀.mtu.val

theorem RoutedV4Base.at_state
    {c₀ c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (q : Whole.State) : RoutedV4Base c₀ c e4 r4 r6 { st with q := q } :=
  ⟨base.cfgBase, base.addrs4Eq, base.routes4Eq, base.routes6Eq, base.dueFits⟩

theorem RoutedV4Base.reportsGo
    {c₀ c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) {q : Whole.State} {addrs6 : List Cidr6} (held : q.six.held = addrs6.map cidr6Of) :
    ({ st with q := q } : IpEvolvedState).ReportsGo c₀ :=
  ⟨addrs6, held, fun call inside => base.dueFits call inside addrs6⟩

theorem RoutedV4Base.mtu
    {c₀ c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) : c.mtu = c₀.mtu := by rw [base.cfgBase]

theorem RoutedV4Base.idKey
    {c₀ c : Config} {e4 : List Cidr4} {r4 : List routes.Route4} {r6 : List routes.Route6} {st : IpEvolvedState}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) : c.ipv4_id_key = c₀.ipv4_id_key := by rw [base.cfgBase]

/-- The host configuration at any reached state with the same IPv6 relation. -/
theorem RoutedV4Base.config
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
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
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {six6 : Configured6} {room : Nat} {st : IpEvolvedState} {q q' : Whole.State} {ev : Whole.Ev}
    (base : RoutedV4Base c₀ c e4 r4 r6 st) (six : ConfiguredSix six6 e6 c.gateway6 room q.six)
    (gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4)
    (loopback : q.loopback = c.loopback) (timeout : q.timeout4 = c.reassembly_timeout_ms.val)
    (ordinary : ¬ ev.Reconfig) (step : Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q ev q')
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (stays : ({ st with q := q } : IpEvolvedState).after ev q' = { st with q := q' } := by rfl) :
    IpNativeRoutedStep c₀ { st with q := q } (.evolved (.normal ev)) { st with q := q' } := by
  refine ⟨(IpEvolvedStep.normal_stays quiet q' ordinary ?_ stays), IpEvolvedEv.noEnd4 other⟩
  change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q ev q'
  rw [base.config six gateway4 loopback timeout]
  exact step

/-- The exact events a call adds after `st`, all at the call clock `t`, each answer on its own path. They take the
Identification counters, with the clock, from `before` to `after`. -/
structure RoutedV4Suffix (c₀ : Config)
    (st : IpEvolvedState) (before : Whole.Ids4) (t : Nat) (es : List IpNativeRoutedEv) (after : Whole.Ids4)
    (q : Whole.State) : Prop where
  answered : RunsAnswered4 c₀ st es { st with q := q }
  ids : RoutedIdsRun c₀ st before es { st with q := q } after
  keepsSix : ∀ e ∈ es, e.PreservesSix
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some t
  clock : (after.now = before.now ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
    (after.now = t ∧ ∃ e ∈ es, ipNativeRoutedTime c₀ e = some t)

theorem RoutedV4Suffix.runs {c₀ : Config} {st : IpEvolvedState} {before after : Whole.Ids4} {t : Nat}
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

variable {c₀ : Config} {g4 : List U32} {g6 : List U128} {st : IpEvolvedState}
  {i0 i1 i2 : Whole.Ids4} {t : Nat}
  {es es' : List IpNativeRoutedEv} {q1 q2 : Whole.State} {ev : IpNativeRoutedEv}

theorem RoutedV4Suffix.nil : RoutedV4Suffix c₀ st i0 t [] i0 st.q :=
  ⟨.nil rfl, .nil, fun _ no => absurd no List.not_mem_nil, fun _ no => absurd no List.not_mem_nil,
    Or.inl ⟨rfl, fun _ no => absurd no List.not_mem_nil⟩⟩

theorem RoutedV4Suffix.append (first : RoutedV4Suffix c₀ st i0 t es i1 q1)
    (second : RoutedV4Suffix c₀ { st with q := q1 } i1 t es' i2 q2) :
    RoutedV4Suffix c₀ st i0 t (es ++ es') i2 q2 where
  answered := runs_append_list first.answered second.answered
  ids := first.ids.append second.ids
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
    (ids : RoutedIds c₀ st i0 ev { st with q := q1 } i1) (now : i1.now = i0.now)
    (six : ev.PreservesSix) (time : ipNativeRoutedTime c₀ ev = none)
    (rule : AnswerRule4 c₀ st ev { st with q := q1 } := by first | exact answerRule4_quiet trivial rfl | exact answerRule4_normal trivial rfl) :
    RoutedV4Suffix c₀ st i0 t [ev] i1 q1 where
  answered := by simpa using (Machines.Rfc.Runs.nil rfl : RunsAnswered4 c₀ st [] st).snoc ⟨step, .inr rule⟩
  ids := CountedRun.one step ids
  keepsSix := fun e member => by rw [List.mem_singleton.mp member]; exact six
  timed := fun e member => by rw [List.mem_singleton.mp member]; exact Or.inl time
  clock := Or.inl ⟨now, fun e member => by rw [List.mem_singleton.mp member]; exact time⟩

/-- One event at the call clock. -/
theorem RoutedV4Suffix.at_clock (step : IpNativeRoutedStep c₀ st ev { st with q := q1 })
    (ids : RoutedIds c₀ st i0 ev { st with q := q1 } i1) (now : i1.now = t)
    (six : ev.PreservesSix) (time : ipNativeRoutedTime c₀ ev = some t)
    (rule : AnswerRule4 c₀ st ev { st with q := q1 } := by first | exact answerRule4_quiet trivial rfl | exact answerRule4_normal trivial rfl) :
    RoutedV4Suffix c₀ st i0 t [ev] i1 q1 where
  answered := by simpa using (Machines.Rfc.Runs.nil rfl : RunsAnswered4 c₀ st [] st).snoc ⟨step, .inr rule⟩
  ids := CountedRun.one step ids
  keepsSix := fun e member => by rw [List.mem_singleton.mp member]; exact six
  timed := fun e member => by rw [List.mem_singleton.mp member]; exact Or.inr time
  clock := Or.inr ⟨now, ev, List.mem_singleton.mpr rfl, time⟩

/-- One event with no model clock or the call clock, once the host clock is there. -/
theorem RoutedV4Suffix.one (step : IpNativeRoutedStep c₀ st ev { st with q := q1 })
    (ids : RoutedIds c₀ st i0 ev { st with q := q1 } i1) (before : i0.now = t) (now : i1.now = t)
    (six : ev.PreservesSix) (time : ipNativeRoutedTime c₀ ev = none ∨ ipNativeRoutedTime c₀ ev = some t)
    (rule : AnswerRule4 c₀ st ev { st with q := q1 }) : RoutedV4Suffix c₀ st i0 t [ev] i1 q1 :=
  time.elim (.untimed step ids (now.trans before.symm) six · rule) (.at_clock step ids now six · rule)

/-- The messages `drops` at the head of the queue go at the call clock, with no boundary observation. -/
theorem RoutedV4Suffix.drops {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {drops left : List StackBoundary.Frame}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (went : WholeDrops (outgrown (st.q.cfg6 (hostOf c e4 e6 g4 g6)) st.q.paths ·) st.q.owed drops left)
    (idle : i0.Idle i1) (still : drops = [] → i1.now = i0.now) (moved : drops ≠ [] → i1.now = t) :
    ∃ es, RoutedV4Suffix c₀ st i0 t es i1 { st.q with owed := left } ∧ RoutedV4Obs c₀ es [] [] [] := by
  have shape : ∀ e ∈ drops.map (fun f => IpNativeRoutedEv.evolved (.normal (.outTooBig t f))),
      ∃ f, e = .evolved (.normal (.outTooBig t f)) := fun e inside => by
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp inside
    exact ⟨f, rfl⟩
  have run := went.run (S := AnsweredStep4 c₀) (fun owed => { st with q := { st.q with owed } })
    (fun f => .evolved (.normal (.outTooBig t f))) fun f long rest => by
      have step : Whole.Step (st.hostConfig c₀) ipChoices { st.q with owed := f :: rest } (.outTooBig t f)
          { st.q with owed := rest.dropWhile Whole.laterFragment } := outTooBig_step rfl (by rw [host]; exact long) t
      exact ⟨⟨IpEvolvedStep.normal (st := { st with q := { st.q with owed := f :: rest } }) (by not_sets_host) _ id step,
        IpEvolvedEv.noEnd4 rfl⟩, .inr (answerRule4_normal trivial rfl)⟩
  refine ⟨_, {
    answered := run
    ids := (CountedRun.still (runs_step_imp And.left run) fun e inside _ _ => by
      obtain ⟨f, rfl⟩ := shape e inside; exact .still rfl).idle idle
    keepsSix := fun e inside => by obtain ⟨f, rfl⟩ := shape e inside; intro no; cases no
    timed := fun e inside => by obtain ⟨f, rfl⟩ := shape e inside; exact Or.inr rfl
    clock := ?_ }, ?_⟩
  · cases drops with
    | nil => exact Or.inl ⟨still rfl, fun _ no => absurd no List.not_mem_nil⟩
    | cons f _ => exact Or.inr ⟨moved (List.cons_ne_nil _ _), _, List.mem_cons_self, rfl⟩
  · constructor <;> refine List.flatMap_eq_nil_iff.mpr fun e inside => ?_
    all_goals
      obtain ⟨f, rfl⟩ := shape e inside
      rfl

/-- An event that ages the path estimates, once the host clock is at the call. -/
theorem RoutedV4Suffix.aged {q : Whole.State} {keep4 : Nat → Bool} {keep6 : PathEntry → Bool} (now : i0.now = t)
    (step : ∀ cfg ch, Whole.Step cfg ch st.q (.age t keep4 keep6) q) :
    RoutedV4Suffix c₀ st i0 t [.evolved (.normal (.age t keep4 keep6))] i0 q :=
  .at_clock ⟨IpEvolvedStep.normal (by not_sets_host) _ (by simp [Whole.Ev.Reconfig]) (step _ _), IpEvolvedEv.noEnd4 rfl⟩
    (.still rfl) now nofun rfl

theorem RoutedV4Suffix.after_le (suffix : RoutedV4Suffix c₀ st i0 t es i1 q1) (le : i0.now ≤ t) : i1.now ≤ t := by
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
    {limit limit' : icmp.Limit} (suffix : RoutedV4Suffix c₀ st i0 t es i1 q1) (obs : RoutedV4Obs c₀ es b a u)
    (le : i0.now ≤ t) (same : limit' = limit) (none_ : ∀ p link why, .handBack p link why ∉ a) (past : List Nat)
    (counted : ErrorsCounted limit i0.now past) : ErrorsCounted limit' i1.now (past ++ errorTimes4 es) := by
  rw [same, errorTimes4_none suffix.runs (List.Subset.refl _) (by rw [obs.above]; exact none_), List.append_nil]
  exact counted.kept (by rcases suffix.clock with ⟨same, _⟩ | ⟨same, _⟩ <;> omega)

/-- The last event time of a log extended by a suffix is the reached clock. -/
theorem RoutedV4Suffix.latest {e4₀ : List Cidr4} {six₀ : StartSix} {l : List IpNativeRoutedEv}
    (suffix : RoutedV4Suffix c₀ st i0 t es i1 q1)
    (start : i0.now = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest l) (le : i0.now ≤ t) :
    i1.now = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) := by
  let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
  rw [IpLayerTop.latest_append, ← start]
  have moves : ∀ e ∈ es, ipMovesTo c₀ e = ipNativeRoutedTime c₀ e := fun e member =>
    ipMovesTo_outside (taken_of_outside (by simpa using List.any_eq_false.mp suffix.answered.outside e member))
  have bound : ∀ xs : List IpNativeRoutedEv,
      (∀ e ∈ xs, ipMovesTo c₀ e = none ∨ ipMovesTo c₀ e = some t) →
      r.latest xs ≤ t ∧ ((∃ e ∈ xs, ipMovesTo c₀ e = some t) → t ≤ r.latest xs) ∧
        ((∀ e ∈ xs, ipMovesTo c₀ e = none) → r.latest xs = 0) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨Nat.zero_le _, fun ⟨_, no, _⟩ => absurd no List.not_mem_nil, fun _ => rfl⟩
    | cons x xs ih =>
      intro all
      obtain ⟨upper, lower, zero⟩ := ih fun e member => all e (List.mem_cons_of_mem _ member)
      have head : r.latest (x :: xs) = max ((ipMovesTo c₀ x).getD 0) (r.latest xs) := rfl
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
  obtain ⟨upper, lower, zero⟩ := bound es fun e member => by rw [moves e member]; exact suffix.timed e member
  change i1.now = max i0.now (r.latest es)
  rcases suffix.clock with ⟨same, quiet⟩ | ⟨same, e, member, time⟩
  · rw [zero fun e member => (moves e member).trans (quiet e member), Nat.max_zero, same]
  · have := lower ⟨e, member, (moves e member).trans time⟩
    omega

end Suffix

/-- Bring the model age to the host clock, with no boundary observation and no other
events. -/
theorem RoutedV4Suffix.close
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s' : StackDriven.IpState im} {st : IpEvolvedState} {q : Whole.State} {i0 : Whole.Ids4} {t : Nat}
    {es : List IpNativeRoutedEv} (base : RoutedV4Base c₀ c e4 r4 r6 st)
    (suffix : RoutedV4Suffix c₀ st i0 t es (IpLayerId4.hostIds s'.host) q)
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q)
    (v6 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q.reasm)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s'.host) q.paths)
    (clean6 : IpNativeStaticRoutes6Clean r6 q.paths)
    (sync : q.aged = s'.host.now.val ∨ s'.host.now.val = t) :
    ∃ tail q', RoutedV4Suffix c₀ st i0 t (es ++ tail) (IpLayerId4.hostIds s'.host) q' ∧
      RoutedV4Obs c₀ tail [] [] [] ∧ RoutedV4Ready c e4 e6 r4 r6 st.groups4 st.groups6 s' q' ∧
      RoutedV4Suffix c₀ { st with q := q } (IpLayerId4.hostIds s'.host) t tail (IpLayerId4.hostIds s'.host) q' ∧
      (s'.host.now.val = t → ∃ e ∈ es ++ tail, ipNativeRoutedTime c₀ e = some t) := by
  by_cases atClock : s'.host.now.val = t
  swap
  · exact ⟨[], q, by simpa using suffix, .nil, ⟨inv, v6, noStale, clean6, sync.resolve_right atClock⟩,
        .nil (st := { st with q := q }),
      (absurd · atClock)⟩
  · obtain ⟨k4, k6, qa, step, agedInv, shape⟩ := inv.age_step s'.host.now.val inv.agedLe (le_refl _)
    have routes : qa.paths.routes = q.paths.routes := by rw [shape]
    have aging : RoutedV4Suffix c₀ { st with q := q } (IpLayerId4.hostIds s'.host) t
        [.evolved (.normal (.age s'.host.now.val k4 k6))] (IpLayerId4.hostIds s'.host) qa := by
      have native : IpNativeRoutedStep c₀ { st with q := q }
          (.evolved (.normal (.age s'.host.now.val k4 k6))) { st with q := qa } :=
        base.normal inv.six inv.gateway4 inv.loopback inv.timeout4 (by simp [Whole.Ev.Reconfig]) step
      exact .at_clock native (.still rfl) atClock (by intro no; cases no) (congrArg some atClock)
    refine ⟨_, qa, suffix.append aging, .one rfl rfl rfl rfl,
      ⟨agedInv, by rw [shape]; exact v6, noStale.imp id fun fresh => ?_, clean6.of_same_routes routes, by rw [shape]⟩,
      aging, fun is => ⟨.evolved (.normal (.age s'.host.now.val k4 k6)), by simp, congrArg some is⟩⟩
    unfold NoStaleRoute4 at *
    rw [routes]
    exact fresh

end StackGlue.Poll
