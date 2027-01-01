import IpLayer.Top.Settings.CallsAt
import StackProofs.Top.Glue.PollNativeTells
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted

/-! # The stack's IP between two calls, and its log

`IpNativeUnifiedAt` says of the stack's IP what `CallsAt` says between two calls, and that a log of events leads the rules
there. So a call goes on with the log by what IP says of the call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerTop IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s s' : StackDriven.IpState im} {l es : List IpNativeRoutedEv} {h xs : List IpEv} {st st' : IpEvolvedState}
  {was next : StackAccept.Turning} {but but' : List UInt8 → Prop} {limits : memory.Limits} {hosted hosted' : Hosted}
  {k k' : Carried}

/-- The stack's IP is between two calls. -/
theorem IpNativeUnifiedAt.calls (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) :
    ∃ limits k, CallsAt (ipMem im) c₀ limits ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ k s st ∧ k.errors4 = errorTimes4 l := by
  have addresses : s.host.address_limits = (4#usize, 4#usize) := congrArg Prod.fst atSt.places.1
  have loopback : st.q.loopback = (st.settings c₀).loopback := atSt.inv.loopback.trans (by rw [atSt.cfgBase])
  refine ⟨⟨4#usize, 4#usize, 8#usize, 8#usize, (0#usize, 0#usize), 0#usize, 0#usize, 0#usize⟩,
    ⟨hostIds s.host, redirOf s.host, errorTimes4 l, none, waitOf s⟩, {
      at_ := atSt.routedAt
      settings := by unfold Hosted.SettingsOf; rw [loopback]; exact atSt.cfgBase
      aged := atSt.aged, groups4 := rfl, groups6 := rfl, reports := atSt.reports
      addresses, routes := congrArg Prod.snd atSt.places.1
      room4 := ⟨_, rfl, by simp⟩, room6 := ⟨_, rfl, by simp⟩
      rows4 := ⟨_, rfl, by simp, by simpa [liveTables, liveRoutes4] using (congrArg Prod.fst atSt.tables).symm⟩
      rows6 := ⟨_, rfl, by simp, by simpa [liveTables, liveRoutes6] using (congrArg Prod.snd atSt.tables).symm⟩
      places6 := (ipNativeRoutedRuns_places6 atSt.runs.runs).trans atSt.places.2
      held := by rw [atSt.inv.six.held_assigned, addresses]; rfl
      ids := rfl, redirect := rfl, offered := nofun, wait := rfl
      errors4 := by rw [atSt.aged, atSt.now_eq]; exact atSt.errors }, rfl⟩

/-- **A call goes on with the log**: the rules run the events `es` of the call, which show what it says, and IP is between two
calls again. -/
theorem IpNativeUnifiedAt.goes_on (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (here : CallsAt (ipMem im) c₀ limits hosted k s st) (after : CallsAt (ipMem im) c₀ limits hosted' k' s' st')
    (run : RoutedIdsRun c₀ st k.ids es st' k'.ids) (tells : Tells c₀ h xs es)
    (now : st'.q.aged = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) (errors : k'.errors4 = errorTimes4 (l ++ es))
    (redirects : Redirects4 c₀ (l ++ es) k'.redirect)
    (hops : (∀ ev ∈ l ++ es, TakesNoRedirect c₀ ev) → OwedHops4 c₀ (l ++ es) st' but')
    (control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es) st' next but')
    (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ es) (h ++ xs)) (loopback : st'.q.loopback = st.q.loopback := by rfl) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor hosted'.config hosted'.addresses4 hosted'.addresses6 hosted'.routes4 hosted'.routes6
      s' (l ++ es) (h ++ xs) st' next but' := by
  have runs := atSt.runs.append (here.ids ▸ run)
  obtain ⟨_, read4, _, rows4⟩ := after.rows4
  obtain ⟨_, read6, _, rows6⟩ := after.rows6
  cases Library.ok_inj read4
  cases Library.ok_inj read6
  have same : tableLimits s'.host = tableLimits s.host := by
    rw [tableLimits, tableLimits, after.addresses, after.routes, here.addresses, here.routes]
  have loopback : st'.q.loopback = (st'.settings c₀).loopback :=
    loopback.trans (atSt.inv.loopback.trans (by rw [atSt.cfgBase]))
  have settings := after.settings
  rw [Hosted.SettingsOf, loopback] at settings
  exact {
    cfgBase := settings
    addrs4Eq := after.at_.addresses4, routes4Eq := after.at_.routes4, routes6Eq := after.at_.routes6
    tables := Prod.ext (by simpa [liveTables, liveRoutes4] using rows4.symm) (by simpa [liveTables, liveRoutes6] using rows6.symm)
    places := atSt.places.kept same
    runs := after.ids ▸ runs
    inv := by rw [after.groups4, after.groups6]; exact after.native
    noStale4 := or_iff_not_imp_left.mpr after.at_.entries4, clean6 := after.at_.entries6
    redirects := after.redirect ▸ redirects
    hops
    v6_entries := by rw [after.groups4, after.groups6]; exact after.at_.stored
    kept := kept_native_routed_append runs atSt.kept tells.below tells.above tells.up tells.down
    now_eq := after.aged.symm.trans now
    errors := by rw [← now, ← errors]; exact after.errors4
    aged := after.aged, reports := after.reports, control, passed }

/-- A call after which no other Redirect is in force than before puts none on the log. -/
theorem IpNativeUnifiedAt.redirects_on (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (here : CallsAt (ipMem im) c₀ limits hosted k s st) (keeps : ∀ r, k'.redirect = some r → k.redirect = some r) :
    Redirects4 c₀ (l ++ es) k'.redirect :=
  atSt.redirects_after fun r is => here.redirect.trans (keeps r is)

/-- The same of a call that puts no error and no Redirect on the log and makes no IPv4 message. -/
theorem IpNativeUnifiedAt.goes_quietly (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (here : CallsAt (ipMem im) c₀ limits hosted k s st) (counted : k.errors4 = errorTimes4 l)
    (after : CallsAt (ipMem im) c₀ limits hosted' k' s' st') (run : RoutedIdsRun c₀ st k.ids es st' k'.ids)
    (tells : Tells c₀ h xs es)
    (now : st'.q.aged = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es))
    (control : Controlled c₀ (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (l ++ es) st')
    (passed : IpPassed c₀ e4₀ g4 g6 six₀ ctor (l ++ es) (h ++ xs)) (quiet4 : errorTimes4 es = [] := by rfl)
    (still : es.any (·.touchesHops4) = false := by rfl) (errors : k'.errors4 = k.errors4 := by rfl)
    (redirect : k'.redirect = k.redirect := by rfl) (loopback : st'.q.loopback = st.q.loopback := by rfl) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor hosted'.config hosted'.addresses4 hosted'.addresses6 hosted'.routes4 hosted'.routes6
      s' (l ++ es) (h ++ xs) st' :=
  atSt.goes_on here after run tells now (by rw [errors, counted, errorTimes4_append, quiet4, List.append_nil])
    (atSt.redirects_on here fun _ => redirect.symm.trans) (atSt.hops_after run.runs still) control passed loopback

/-- The time of a call is that of the log. -/
theorem IpNativeUnifiedAt.clock (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) (now : U64) :
    st.clock now = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now := by
  rw [IpEvolvedState.clock, atSt.aged, callNow_val, atSt.now_eq]; rfl

/-- Events without a time leave the clock. -/
theorem IpNativeUnifiedAt.untimed (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (none_ : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest es = 0) : st.q.aged = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) := by
  rw [IpLayerTop.latest_append, none_, Nat.max_zero, atSt.aged, atSt.now_eq]

/-- Events at the time of a call bring the clock there. -/
theorem IpNativeUnifiedAt.timed (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) {now : U64}
    (some_ : es ≠ []) (each : ∀ e ∈ es, ipMovesTo c₀ e = some (st.clock now)) :
    st.clock now = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) := by
  have all : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest es = st.clock now := by
    clear atSt
    induction es with
    | nil => exact absurd rfl some_
    | cons e es ih =>
      have first : (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).time e = some (st.clock now) := each e List.mem_cons_self
      rw [Machines.Rfc.latest, first]
      cases es with
      | nil => exact Nat.max_zero _
      | cons => rw [ih nofun fun x inside => each x (List.mem_cons_of_mem _ inside)]; exact Nat.max_self _
  rw [IpLayerTop.latest_append, all, ← atSt.now_eq, ← atSt.aged]
  exact (Nat.max_eq_right (Nat.le_max_right _ _)).symm

/-- So they are at that time. -/
theorem IpNativeUnifiedAt.at_time (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but) {now : U64}
    (each : ∀ e ∈ es, ipMovesTo c₀ e = some (st.clock now)) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipOwnClockRfc c₀ e4₀ g4 g6 six₀).clock l now) es := fun e inside t time => by
  rw [← atSt.clock]
  exact Option.some.inj (time.symm.trans (ipMovesTo_some (each e inside)))

/-- A call without an event goes on with the log and the history as they are. -/
theorem IpNativeUnifiedAt.stays (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st was but)
    (here : CallsAt (ipMem im) c₀ limits hosted k s st) (counted : k.errors4 = errorTimes4 l)
    (after : CallsAt (ipMem im) c₀ limits hosted k' s' st) (ids : k'.ids = k.ids := by rfl)
    (redirect : k'.redirect = k.redirect := by rfl) (errors : k'.errors4 = k.errors4 := by rfl) :
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor hosted.config hosted.addresses4 hosted.addresses6 hosted.routes4 hosted.routes6
      s' l h st was but := by
  have gone := atSt.goes_on (es := []) (xs := []) here after (ids ▸ .nil) ⟨rfl, rfl, .nil, .nil⟩
    (by rw [List.append_nil, here.aged]; exact atSt.now_eq) (by rw [List.append_nil, errors, counted])
    (by rw [List.append_nil, redirect, ← here.redirect]; exact atSt.redirects)
    (by rw [List.append_nil]; exact atSt.hops) (by rw [List.append_nil]; exact atSt.control)
    (by rw [List.append_nil, List.append_nil]; exact atSt.passed)
  rwa [List.append_nil, List.append_nil] at gone

#print axioms IpNativeUnifiedAt.goes_on

end StackGlue.Poll
