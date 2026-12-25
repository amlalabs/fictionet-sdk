import IpLayer.Top.Routed.Aged
import StackProofs.Top.Control.Reasoned6
import StackProofs.Top.Glue.PollNativeArrived6
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeFragment6
import StackProofs.Top.Glue.PollNativeTells
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! # The steps of an IPv6 fragment go on the record

`UnifiedFragmentSuffix` is what steps show for the calls that made them. `close_v6_fragment` puts them on the record,
with the step of the clock when the call moved it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ : Config}

/-- No event of an arrival writes the IPv6 table. -/
theorem Arrived6.preservesSix (c₀ : Config) {now : U64} {e : IpNativeRoutedEv} (event : Arrived6 now e) : e.PreservesSix := by
  rcases event with between | ⟨ev, address, router, ordinary, rfl⟩
  · exact IpNativeRoutedEv.preservesSix_of_time_some (between.timed (c₀ := c₀))
  · exact routedEv_preservesSix ordinary.1 _ _ _

/-- An event of an arrival is one of the host's own. -/
theorem Arrived6.ruled {now : U64} {e : IpNativeRoutedEv} (event : Arrived6 now e) : HostRuled e := by
  rcases event with between | ⟨ev, address, router, ordinary, rfl⟩
  · exact .of_between between
  · exact .inl ⟨ev, by unfold routedEv; split <;> [rfl; (cases router <;> rfl)], ordinary.2⟩

/-- The steps `es` show what the calls `xs` say, after the calls `h`, and leave the IPv6 table alone. -/
structure UnifiedFragmentSuffix (c₀ : Config) (h xs : List IpEv) (es : List IpNativeRoutedEv) : Prop
    extends Tells c₀ h xs es where
  events : ∀ e ∈ es, ∃ now, Arrived6 now e
  quiet4 : errorTimes4 es = []
  taken : ∀ b, .offered b ∉ xs

theorem UnifiedFragmentSuffix.append {h xs ys : List IpEv} {es fs : List IpNativeRoutedEv}
    (one : UnifiedFragmentSuffix c₀ h xs es) (two : UnifiedFragmentSuffix c₀ (h ++ xs) ys fs) :
    UnifiedFragmentSuffix c₀ h (xs ++ ys) (es ++ fs) where
  events := fun e member => (List.mem_append.mp member).elim (one.events e) (two.events e)
  below := by rw [List.flatMap_append, one.below, two.below, tookBelow_append]
  above := by rw [List.flatMap_append, one.above, two.above, tookAbove_append]
  up := by rw [List.flatMap_append, ups_append]; exact List.rel_append one.up two.up
  down := by rw [List.flatMap_append, downs_append]; exact List.rel_append one.down two.down
  quiet4 := by rw [errorTimes4_append, one.quiet4, two.quiet4]; rfl
  taken := by simp [one.taken, two.taken]

/-- Steps that show the packets `below` and nothing else, for calls that say no more. -/
theorem UnifiedFragmentSuffix.of_shows {st st' : IpEvolvedState} {now : Nat} {below : List Whole.Below}
    {h xs : List IpEv} {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (shows : Shows6 c₀ now es below) (events : ∀ e ∈ es, ∃ now, Arrived6 now e)
    (reads : below = tookBelow RfcFormIpReading.ipReading h xs)
    (above : tookAbove RfcFormIpReading.ipReading h xs = []) (up : ups xs = []) (down : downs xs = [])
    (taken : ∀ b, .offered b ∉ xs := by simp) :
    UnifiedFragmentSuffix c₀ h xs es where
  events
  below := shows.below.trans reads
  above := (List.flatMap_eq_nil_iff.mpr shows.above).trans above.symm
  up := by rw [up, List.flatMap_eq_nil_iff.mpr shows.up]; exact .nil
  down := by rw [down, List.flatMap_eq_nil_iff.mpr shows.down]; exact .nil
  quiet4 := errorTimes4_silent run (List.Subset.refl _) (List.flatMap_eq_nil_iff.mpr shows.above)
  taken

variable {c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState R MB}
  {l₀ l es : List IpNativeRoutedEv} {h xs : List IpEv} {st : IpEvolvedState} {q' : Whole.State} {t : Nat} {now : U64}

/-- The stack's invariant of IP, from IP's own, when the IPv6 table and its limits are as they were. -/
theorem IpNativeUnifiedAt.native (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (left : RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six) (limits : tableLimits s'.host = tableLimits s.host) :
    IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
  .of_routed left.inv (by rw [table, address_limits_eq limits]; exact atSt.inv.toRoutedInv.six.held_assigned)

/-- **The steps `es` go on the record**, and the clock's own after them when the call moved it to `t`. Without that no
step has a time (`sync`). -/
theorem IpNativeUnifiedAt.close_v6_fragment
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom IpEvQuiet l₀ l)
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' }) (shows : UnifiedFragmentSuffix c₀ h xs es)
    (left : RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six) (six : s'.host.six = s.host.six)
    (limits : tableLimits s'.host = tableLimits s.host) (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (admitted : s.host.now.val ≤ t) (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (sync : (q'.aged = s'.host.now.val ∧ s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ extra q, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ (es ++ extra)) (h ++ xs) { st with q } ∧
      q.six = st.q.six ∧ EventTailFrom IpEvQuiet l₀ (l ++ (es ++ extra)) ∧ r.At t (es ++ extra) ∧
      OnTime r l (es ++ extra) t t := by
  intro r
  have close {q : Whole.State} {log : List IpNativeRoutedEv}
      (ran : Machines.Rfc.Runs (· = st) (JudgedStep c₀) log { st with q }) (obs : UnifiedFragmentSuffix c₀ h xs log)
      (here : RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q })
      (table : q.six = st.q.six) (routes : q.paths.routes = st.q.paths.routes)
      (clock : s'.host.now.val = r.latest (l ++ log)) (aged : q.aged = s'.host.now.val) (atTime : r.At t log) :
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ log) (h ++ xs) { st with q } ∧
        q.six = st.q.six ∧ EventTailFrom IpEvQuiet l₀ (l ++ log) ∧ r.At t log ∧ OnTime r l log t t := by
    have live := atSt.native here table limits
    have hops := fun plain : ∀ ev ∈ l ++ log, TakesNoRedirect c₀ ev =>
      (JudgedStep.hops4 ran (fun e inside => let ⟨_, event⟩ := obs.events e inside; event.ruled)
        (fun e inside => plain e (List.mem_append_right _ inside)) (fitsClock_of_at atTime (callNow_val now ▸ (callNow now).hBounds))
        (atSt.defaultHops fun e inside => plain e (List.mem_append_left _ inside))).hops
    have result := atSt.of_routed_suffix (steps_of_judged ran) hops live six limits limit4 redirect routes here.stored
      clock aged obs.below obs.above obs.up obs.down obs.quiet4 (.inr ran) obs.taken
    exact ⟨result, table, quiet.append (fun e he => let ⟨_, event⟩ := obs.events e he; ipEvQuiet_of_preservesSix (event.preservesSix c₀)), atTime,
      ipNativeRouted_onTime_of_runs atSt.runsInit (fun k entry member _ => atSt.inv.toRoutedInv.sound k entry member)
        result.runsInit live.heldNone (live.owedFits atSt.mtu_eq_base) atTime⟩
  rcases sync with ⟨aged, clock⟩ | nowT
  · exact ⟨[], q', by rw [List.append_nil]; exact close run shows left table routes clock aged timed⟩
  · obtain ⟨age, q, step, between, here, same⟩ := left.ages
    have shown := between.shows (c₀ := c₀)
    have stamped : r.time age = some s'.host.now.val := between.timed
    have judged := run.snoc (JudgedStep.of_reasoned step (shown.above age List.mem_cons_self))
    have obs : UnifiedFragmentSuffix c₀ (h ++ xs) [] [age] :=
      .of_shows (.snoc (log := []) (.nil rfl) step.1) shown (fun e member => by
        rw [List.mem_singleton.mp member]; exact ⟨_, .inl between⟩) rfl rfl rfl rfl
    refine ⟨[age], q, close judged (by simpa only [List.append_nil] using shows.append obs) here
      ((congrArg (·.six) same).trans table) ((congrArg (·.paths.routes) same).trans routes) ?_
      (congrArg (·.aged) same) (at_append timed fun e member time when => ?_)⟩
    · have before : r.latest (l ++ es) ≤ t := by
        rw [IpLayerTop.latest_append, ← atSt.now_eq]
        exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r t _ timed⟩
      rw [← List.append_assoc, IpLayerTop.latest_append, latest_singleton_some _ _ _ stamped, nowT]
      exact (Nat.max_eq_right before).symm
    · rw [List.mem_singleton.mp member, stamped] at when
      exact (Option.some.inj when).symm.trans nowT

/-- After a call at `now` the clock is that of the record, or the one of the call. -/
theorem IpNativeUnifiedAt.in_time (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clock : (s'.host.now = s.host.now ∧ q' = st.q ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
      s'.host.now = callNow now) :
    (q'.aged = s'.host.now.val ∧ s'.host.now.val = (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = callTime now := by
  rcases clock with ⟨same, still, untimed⟩ | atNow
  · have none_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest es = 0 :=
      Nat.le_zero.mp (latest_le_of_at _ 0 es fun e inside stamp when => by cases (untimed e inside).symm.trans when)
    refine .inl ⟨by rw [still, same]; exact atSt.aged, ?_⟩
    rw [IpLayerTop.latest_append, none_, Nat.max_zero, same]
    exact atSt.now_eq
  · exact .inr (by rw [atNow]; exact callNow_val now)

/-- Steps with the time of the call, or none, are at that time. -/
theorem at_callTime
    (timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some (callNow now).val) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (callTime now) es := fun e inside stamp when => by
  rcases timed e inside with none_ | some_
  · cases none_.symm.trans when
  · exact (Option.some.inj (some_.symm.trans when)).symm.trans (callNow_val now)

#print axioms IpNativeUnifiedAt.close_v6_fragment

end StackGlue.Poll
