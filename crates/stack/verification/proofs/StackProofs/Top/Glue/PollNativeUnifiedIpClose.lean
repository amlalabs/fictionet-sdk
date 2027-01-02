import IpLayer.Top.Routed.Aged
import StackProofs.Top.Control.Reasoned6
import StackProofs.Top.Glue.PollNativeDefaultHops4
import StackProofs.Top.Glue.PollNativeFragment6
import StackProofs.Top.Glue.PollNativeTells
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! # Steps of IP go on the record

`UnifiedSuffix` is what steps show for the calls that made them. `IpNativeUnifiedAt.close` puts them on the record,
with the step of the clock when the call moved it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory} {c₀ : Config}

/-- The steps `es` show what the calls `xs` say, after the calls `h`, and are quiet. -/
structure UnifiedSuffix (apart : Prop) (c₀ : Config) (h xs : List IpEv) (es : List IpNativeRoutedEv) : Prop
    extends Tells c₀ h xs es where
  quiet : ∀ e ∈ es, IpEvQuiet apart e
  quiet4 : errorTimes4 es = []
  crosses : ∀ e ∈ xs, IpCrosses e

theorem UnifiedSuffix.append {h xs ys : List IpEv} {es fs : List IpNativeRoutedEv}
    (one : UnifiedSuffix apart c₀ h xs es) (two : UnifiedSuffix apart c₀ (h ++ xs) ys fs) :
    UnifiedSuffix apart c₀ h (xs ++ ys) (es ++ fs) where
  quiet := fun e member => (List.mem_append.mp member).elim (one.quiet e) (two.quiet e)
  below := by rw [List.flatMap_append, one.below, two.below, tookBelow_append]
  above := by rw [List.flatMap_append, one.above, two.above, tookAbove_append]
  up := by rw [List.flatMap_append, ups_append]; exact List.rel_append one.up two.up
  down := by rw [List.flatMap_append, downs_append]; exact List.rel_append one.down two.down
  quiet4 := by rw [errorTimes4_append, one.quiet4, two.quiet4]; rfl
  crosses e member := (List.mem_append.mp member).elim (one.crosses e) (two.crosses e)

/-- Steps that show the packets `below` and nothing else, for calls that say no more. -/
theorem UnifiedSuffix.of_shows {st st' : IpEvolvedState} {now : Nat} {below : List Whole.Below}
    {h xs : List IpEv} {es : List IpNativeRoutedEv} (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st')
    (shows : Shows6 c₀ now es below) (quiet : ∀ e ∈ es, IpEvQuiet apart e)
    (reads : below = tookBelow RfcFormIpReading.ipReading h xs)
    (above : tookAbove RfcFormIpReading.ipReading h xs = []) (up : ups xs = []) (down : downs xs = [])
    (crosses : ∀ e ∈ xs, IpCrosses e := by simp) :
    UnifiedSuffix apart c₀ h xs es where
  quiet
  below := shows.below.trans reads
  above := (List.flatMap_eq_nil_iff.mpr shows.above).trans above.symm
  up := by rw [up, List.flatMap_eq_nil_iff.mpr shows.up]; exact .nil
  down := by rw [down, List.flatMap_eq_nil_iff.mpr shows.down]; exact .nil
  quiet4 := errorTimes4_silent run (List.Subset.refl _) (List.flatMap_eq_nil_iff.mpr shows.above)
  crosses

/-- Steps for a call that brought an IPv6 packet say that a packet came. -/
theorem UnifiedSuffix.came6 {h xs : List IpEv} {l es : List IpNativeRoutedEv} {p : Slice U8} {group : Bool}
    (shows : UnifiedSuffix apart c₀ h (.below (.Packet (.Ipv6 p group)) :: xs) es) : Came c₀ (l ++ es) :=
  .behind ⟨_, by rw [shows.below]; exact List.mem_append_left _ (.head _)⟩

variable {c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState im}
  {l₀ l es : List IpNativeRoutedEv} {h xs : List IpEv} {st : IpEvolvedState} {q' : Whole.State} {t : Nat} {now : U64}
  {was next : StackAccept.Turning} {but : List UInt8 → Prop}

/-- The stack's invariant of IP, from IP's own, when the IPv6 table and its limits are as they were. -/
theorem IpNativeUnifiedAt.native (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (left : RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six) (settled : SameSettled s s') :
    IpNativeRoutedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q' :=
  .of_routed left.inv (by rw [table, address_limits_eq settled.limits]; exact atSt.inv.six.held_assigned)

/-- **The steps `es` go on the record**, when the clock of IP is that of the last of them. `hops`: the owed IPv4 messages have
hops chosen at an event. -/
theorem IpNativeUnifiedAt.on_record
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet apart) l₀ l)
    (crossed : Crossed c₀ (l ++ es) next) (own : OwnUntilCame c₀ (l ++ es) q' but)
    (ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) es { st with q := q' } (IpLayerId4.hostIds s'.host))
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' }) (shows : UnifiedSuffix apart c₀ h xs es)
    (left : RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six)
    (same : SameHeld s s') (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (clock : s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) (aged : q'.aged = s'.host.now.val)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → (∀ e ∈ es, FitsClock c₀ e) →
      DefaultHops4 c₀ (l ++ es) { st with q := q' } but) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) (h ++ xs) { st with q := q' } next but ∧
      EventTailFrom (IpEvQuiet apart) l₀ (l ++ es) ∧ OnTime (ipOwnClockRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  have live := atSt.native left table same.settled
  have result := atSt.of_routed_suffix crossed own ids
    (fun plain => (hops plain (fitsClock_of_latest clock fun e inside => (shows.quiet e inside).2.1)).hops) live same.settled limit4
        redirect routes left.stored
    clock aged shows.below shows.above shows.up shows.down shows.quiet4 (.inr run) (·.append shows.crosses)
    (atSt.reports.kept same.groups)
  exact ⟨result, quiet.append shows.quiet,
    atSt.onTime result timed⟩

/-- **The steps `es` go on the record, and the clock's own after them**, for a call that moved the clock to `t`. That ends the way
of what arrived inside the host. `hops`: the owed IPv4 messages have hops chosen at an event. -/
theorem IpNativeUnifiedAt.close_aged
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (quiet : EventTailFrom (IpEvQuiet apart) l₀ l)
    (crossed : Crossed c₀ (l ++ es) next) (free : ∀ now f rest, next ≠ .sent now f rest)
    (own : OwnUntilCame c₀ (l ++ es) q' but)
    (ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) es { st with q := q' } (IpLayerId4.hostIds s'.host))
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' }) (shows : UnifiedSuffix apart c₀ h xs es)
    (left : RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six)
    (same : SameHeld s s') (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (admitted : s.host.now.val ≤ t) (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) (nowT : s'.host.now.val = t)
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → (∀ e ∈ es, FitsClock c₀ e) →
      DefaultHops4 c₀ (l ++ es) { st with q := q' } but) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ age q, Between t age ∧ q.owed = q'.owed ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ (es ++ [age])) (h ++ xs) { st with q } .none but ∧
      q.six = st.q.six ∧ EventTailFrom (IpEvQuiet apart) l₀ (l ++ (es ++ [age])) ∧ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t
          (es ++ [age]) ∧
      OnTime r l (es ++ [age]) t t := by
  intro r
  obtain ⟨age, q, step, aging, between, here, aged⟩ := left.ages
  have shown := between.shows (c₀ := c₀)
  have stamped : ipNativeRoutedTime c₀ age = some s'.host.now.val := between.timed
  have one := JudgedStep.of_reasoned step (shown.above age List.mem_cons_self) (whole_of_outside (outside_of_between between))
    (HostRuled.of_between between).quiet.2
  have obs : UnifiedSuffix apart c₀ (h ++ xs) [] [age] :=
    .of_shows (.snoc (log := []) (.nil rfl) step.1) shown (fun e member => by
      rw [List.mem_singleton.mp member]; exact ipEvQuiet_of_between c₀ between) rfl rfl rfl rfl
  have still : q.six = st.q.six := (congrArg (·.six) aged).trans table
  have moves : r.time age = some s'.host.now.val := (ipMovesTo_outside (taken_of_outside (outside_of_between between))).trans
      stamped
  have atTime : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t (es ++ [age]) :=
    at_append timed fun e member time when => by
      rw [List.mem_singleton.mp member] at when
      exact (Option.some.inj (stamped.symm.trans when)).symm.trans nowT
  have crossed := crossed.between free between
  have clock : s'.host.now.val = r.latest (l ++ es ++ [age]) := by
    have before : r.latest (l ++ es) ≤ t := by
      rw [IpLayerTop.latest_append, ← atSt.now_eq]
      exact Nat.max_le.mpr ⟨admitted, latest_le_of_at r t _ (ipOwnClock_at timed)⟩
    rw [IpLayerTop.latest_append, latest_singleton_some _ _ _ moves, nowT]
    exact (Nat.max_eq_right before).symm
  have owed : q.owed = q'.owed := congrArg (·.owed) aged
  replace own := own.still (es := [age]) (congrArg (·.reasm) aged) (by rw [owed]) (by rw [owed]; exact id)
  rw [List.append_assoc] at crossed clock own
  obtain ⟨here, tail, onTime⟩ := atSt.on_record quiet crossed own (ids.snoc step.1 (aging _)) (run.snoc one)
    (by simpa only [List.append_nil] using shows.append obs) here still same limit4 redirect
    ((congrArg (·.paths.routes) aged).trans routes) clock (congrArg (·.aged) aged) atTime fun plain fits => by
    rw [← List.append_assoc] at plain ⊢
    obtain ⟨plain, plainAge⟩ := List.forall_mem_append.mp plain
    obtain ⟨fits, fitsAge⟩ := List.forall_mem_append.mp fits
    exact JudgedStep.hops4 (.snoc (log := []) (.nil rfl) one)
      (fun e member => by rw [List.mem_singleton.mp member]; exact .of_between between)
      (exempt_of_outside (outside_of_each fun e member => by rw [List.mem_singleton.mp member]; exact outside_of_between between))
      plainAge fitsAge (hops plain fits)
  exact ⟨age, q, nowT ▸ between, owed, here, still, tail, atTime, onTime⟩

/-- **The steps `es` outside the host go on the record**, and the clock's own after them when the call moved it to `t`. Without that
no step has a time (`sync`). `back`: no datagram is handed back before a packet came. `hops`: the owed IPv4 messages have hops
chosen at an event. -/
theorem IpNativeUnifiedAt.close
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom (IpEvQuiet apart) l₀ l)
    (outside : es.any StackAccept.insideOnly = false) (back : (∀ e ∈ es, HandsNoneBack c₀ e) ∨ Came c₀ (l ++ es))
    (ids : RoutedIdsRun c₀ st (IpLayerId4.hostIds s.host) es { st with q := q' } (IpLayerId4.hostIds s'.host))
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' }) (shows : UnifiedSuffix apart c₀ h xs es)
    (left : RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six)
    (same : SameHeld s s') (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (admitted : s.host.now.val ≤ t) (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (sync : (q'.aged = s'.host.now.val ∧ s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t)
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → (∀ e ∈ es, FitsClock c₀ e) →
      DefaultHops4 c₀ (l ++ es) { st with q := q' }) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ extra q, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ (es ++ extra)) (h ++ xs) { st with q } ∧
      q.six = st.q.six ∧ EventTailFrom (IpEvQuiet apart) l₀ (l ++ (es ++ extra)) ∧ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t
          (es ++ extra) ∧
      OnTime r l (es ++ extra) t t ∧
      (s'.host.now.val = t → ∃ e ∈ es ++ extra, ipNativeRoutedTime c₀ e = some t) := by
  intro r
  have own := atSt.control.own.run (steps_of_judged run)
    (fun _ inside _ _ _ is => by subst is; exact List.any_eq_false.mp outside _ inside rfl) back
  by_cases nowT : s'.host.now.val = t
  · obtain ⟨age, q, between, -, here, table, tail, timed, onTime⟩ := atSt.close_aged quiet (atSt.control.crossed.outside outside)
        nofun own
      ids run shows left table same limit4 redirect routes admitted timed nowT hops
    exact ⟨[age], q, here, table, tail, timed, onTime, fun _ => ⟨age, by simp, between.timed⟩⟩
  · obtain ⟨aged, clock⟩ := sync.resolve_right nowT
    obtain ⟨here, tail, onTime⟩ := atSt.on_record quiet (atSt.control.crossed.outside outside) own ids run shows left table same
        limit4
      redirect routes clock aged timed hops
    exact ⟨[], q', by rw [List.append_nil]; exact ⟨here, table, tail, timed, onTime, (absurd · nowT)⟩⟩

/-- After a call at `now` the clock is that of the record, or the one of the call. -/
theorem IpNativeUnifiedAt.in_time (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clock : (s'.host.now = s.host.now ∧ q'.aged = st.q.aged ∧ ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) ∨
      s'.host.now = callNow now) :
    (q'.aged = s'.host.now.val ∧ s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = callTime now := by
  rcases clock with ⟨same, still, untimed⟩ | atNow
  · have none_ : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest es = 0 :=
      Nat.le_zero.mp (latest_le_of_at _ 0 es fun e inside stamp when => by
        cases (untimed e inside).symm.trans (ipMovesTo_some when))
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

#print axioms IpNativeUnifiedAt.close

end StackGlue.Poll
