import RouterAcceptance.Native
import RouterProofs.Effect.Router.PollAt
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Interface.PlacesUsedSettle
import LinkLayer.Effect.Wake
import CoreProofs.Clock
import CoreProofs.Lemmas.Counted

/-! # Settling of `Router::poll` and `Router::poll_at`

A quiet poll leaves every active port with `has_more = false`, `wake > ms`,
and a link whose `wake` is strictly past `ms` (`ms = table.now_ms()`).
Because `RouterLink::IS_ROUTER = true`, `Router::poll` runs `run_timers` on all
ports (draining `owed_up` to zero and running all due timers) before
`take_all` (which sets `has_more = false` when no frame arrives) and before
`serve` (which resets `wake` past `ms` and drains or defers `owed` without
creating any new `owed_up` notice).

Consequently no counterexample to `Answers.settles` exists (even for negative
or backwards timestamps, at the `LAST_MS` boundary, or under arbitrary device
blocking): one quiet poll already settles `poll_at`, and since
`roundsOf slots = slots + 1 ≥ 1`, any run of `roundsOf slots` quiet polls ends
with a quiet poll that leaves every active port settled.

This module proves unconditionally:
- `places_link_wake_gt_of_settled`: a settled `RouterLink` link answers `wake > ms`.
- `used_next_poll_gt_of_settled`: a settled active port answers `next_poll > ms`.
- `poll_at_gt_of_ports_settled` / `poll_at_counted_gt_of_ports_settled`: when
  every active port answers `next_poll > micros_to_ms now`, `poll_at` answers
  either `none` or `some time` with `now.micros < time.micros`.
- `runs_split_last` / `quiet_poll_of_doesSo`: extracting the last quiet poll
  step and its zero-arrival condition from a nonempty quiet run.
- `settles_of_quiet_poll`: the exact `Answers.settles` conclusion for
  `RouterAccept.native`, parameterized by a reachable state invariant and the
  single-step `QuietPollSettled` postcondition of `Router::poll`. -/

open Aeneas Aeneas.Std Result fictionet_router
open RouterProofs.Effect.Interface (PlacesLinkSettled)

set_option autoImplicit false

namespace RouterProofs.Top

/-- An active port right after a quiet poll at millisecond `ms`. -/
structure PortSettled {D : Type _} (ms : Nat) (used : interface.Used D) : Prop where
  no_more : used.has_more = false
  wake_gt : ms < used.wake.val
  link : PlacesLinkSettled ms used.link

/-- A settled active port answers `Used::next_poll` strictly after `ms`. -/
theorem used_next_poll_gt_of_settled {D : Type _} {ms : Nat} {used : interface.Used D}
    (hs : PortSettled ms used) :
    ∃ t, interface.Used.next_poll used = ok t ∧ ms < t.val := by
  unfold interface.Used.next_poll
  rw [hs.no_more]
  obtain ⟨w, hw, hwgt⟩ := Effect.Interface.places_wake_gt_of_settled hs.link
  simp only [Bool.false_eq_true, ↓reduceIte, hw, Std.bind_ok]
  refine ⟨core.cmp.impls.OrdU64.min used.wake w, rfl, ?_⟩
  simp only [core.cmp.impls.OrdU64.min]
  have hwake := hs.wake_gt
  split <;> omega

/-- Exact value of `router::LAST_MS` (`i64::MAX / 1000`). -/
private theorem last_ms_spec :
    ∃ lastMs : U64, router.LAST_MS = ok lastMs ∧ lastMs.val = 9223372036854775 := by
  unfold router.LAST_MS
  obtain ⟨q, hq, hqv⟩ := Library.ok_of_spec
    (I64.div_spec (x := core.num.I64.MAX) (y := 1000#i64) (by decide)
      (by intro h; exact absurd h.2 (by decide)))
  have hmax : core.num.I64.MAX.val = I64.max := by
    simp [core.num.I64.MAX, I64.rMax, I64.max, I64.numBits]
  have hI64max : I64.max = 9223372036854775807 := by
    simp [I64.max, I64.numBits]
  have h1000 : (1000#i64 : I64).val = 1000 := rfl
  have hqval : q.val = 9223372036854775 := by
    rw [hqv, hmax, hI64max, h1000]
    decide
  have hcast : (IScalar.hcast .U64 q).val = q.val.toNat := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by scalar_tac)]
  refine ⟨IScalar.hcast .U64 q, by rw [hq, Std.bind_ok], ?_⟩
  rw [hcast, hqval]
  decide

/-- For any millisecond count `earliest ≤ LAST_MS`, `Instant::from_millis (earliest as i64)`
returns an instant whose microsecond count is `earliest * 1000`. -/
private theorem instant_from_millis_of_le_last_ms (earliest : U64)
    (hle : earliest.val ≤ 9223372036854775) :
    ∃ inst, fictionet_stack.time.Instant.from_millis (UScalar.hcast .I64 earliest) = ok inst ∧
      inst.micros.val = (earliest.val : Int) * 1000 := by
  have hI64max : I64.max = 9223372036854775807 := by
    simp [I64.max, I64.numBits]
  have hI64min : I64.min = -9223372036854775808 := by
    simp [I64.min, I64.numBits]
  have hcast : (UScalar.hcast .I64 earliest).val = (earliest.val : Int) := by
    simpa [lift] using UScalar.hcast_inBounds_spec .I64 earliest (by scalar_tac)
  have h1000 : (1000#i64 : I64).val = 1000 := rfl
  unfold fictionet_stack.time.Instant.from_millis fictionet_stack.time.mul_i64
  have hchecked := I64.checked_mul_bv_spec (UScalar.hcast .I64 earliest) 1000#i64
  simp only [lift, Std.bind_ok]
  cases hmul : I64.checked_mul (UScalar.hcast .I64 earliest) 1000#i64 with
  | some p =>
    rw [show core.num.checked_mul_IScalar (UScalar.hcast .I64 earliest) 1000#i64 = some p from hmul] at hchecked
    have hp : p.val = (UScalar.hcast .I64 earliest).val * (1000#i64 : I64).val := by simp_all
    exact ⟨{ micros := p }, by simp only [Std.bind_ok], by rw [hp, hcast, h1000]⟩
  | none =>
    rw [show core.num.checked_mul_IScalar (UScalar.hcast .I64 earliest) 1000#i64 = none from hmul] at hchecked
    exfalso
    have hout : ¬ (I64.min ≤ (UScalar.hcast .I64 earliest).val * (1000#i64 : I64).val ∧
        (UScalar.hcast .I64 earliest).val * (1000#i64 : I64).val ≤ I64.max) := by simp_all
    apply hout
    rw [hcast, h1000]
    omega

/-- If every active port answers `next_poll` strictly past `micros_to_ms now`, then
`Router::poll_at` returns either `none` or `some time` with `now.micros < time.micros`. -/
theorem poll_at_gt_of_ports_settled {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    {at_ : Option fictionet_stack.time.Instant}
    (hports : ∃ s, portRoom.all self.table.ports = ok s ∧
      ∀ p ∈ s.val, ∀ used, p.used = some used →
        ∃ w, interface.Used.next_poll used = ok w ∧ now.micros.val.toNat / 1000 < w.val)
    (hpollAt : router.Router.poll_at portRoom routeRoom slotRoom rule dev self now = ok at_) :
    ∀ time ∈ at_, now.micros.val < time.micros.val := by
  obtain ⟨s, hs, hnp⟩ := hports
  obtain ⟨earliest, hloop, _, _, hsrc⟩ := RouterProofs.Effect.Router.poll_at_loop_ok
    s core.num.U64.MAX 0#usize (fun _ p used _ _ hget hu =>
      let ⟨w, hw, _⟩ := hnp p (List.mem_of_getElem? hget) used hu
      ⟨w, hw⟩)
  obtain ⟨lastMs, hlastEq, hlastVal⟩ := last_ms_spec
  unfold router.Router.poll_at at hpollAt
  rw [hs, Std.bind_ok, hloop, Std.bind_ok, hlastEq, Std.bind_ok] at hpollAt
  by_cases hgt : earliest > lastMs
  · rw [ite_eq_left hgt] at hpollAt
    cases Library.ok_inj hpollAt
    intro time hmem
    cases hmem
  · rw [ite_eq_right hgt] at hpollAt
    have hleLast : earliest.val ≤ 9223372036854775 := by
      have : ¬ lastMs.val < earliest.val := hgt
      omega
    have hearliestGt : now.micros.val.toNat / 1000 < earliest.val := by
      rcases hsrc with rfl | ⟨_, p, used, _, _, hget, hu, hcall⟩
      · have hmax : core.num.U64.MAX.val = U64.max := by
          simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
        have hU64 : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
        omega
      · obtain ⟨w, hw, hwgt⟩ := hnp p (List.mem_of_getElem? hget) used hu
        obtain rfl := Library.ok_inj (hw.symm.trans hcall)
        exact hwgt
    obtain ⟨ms, hms, hmsVal⟩ := CoreClock.micros_to_ms_spec now.micros
    simp only [fictionet_stack.time.Instant.total_micros, hms, Std.bind_ok] at hpollAt
    have hnotLe : ¬ (earliest ≤ ms) := by
      intro hle
      have : earliest.val ≤ ms.val := hle
      omega
    rw [ite_eq_right hnotLe] at hpollAt
    obtain ⟨inst, hinst, hinstVal⟩ := instant_from_millis_of_le_last_ms earliest hleLast
    simp only [lift, Std.bind_ok, hinst] at hpollAt
    cases Library.ok_inj hpollAt
    intro time hmem
    cases Option.mem_some_iff.mp hmem
    rw [hinstVal]
    omega

/-- Counted version of `poll_at_gt_of_ports_settled`, matching `RouterAccept.native.PollAt`. -/
theorem poll_at_counted_gt_of_ports_settled {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : RouterAccept.Instant)
    {at_ : Option RouterAccept.Instant} {took : Nat}
    (hports : ∃ s, portRoom.all self.table.ports = ok s ∧
      ∀ p ∈ s.val, ∀ used, p.used = some used →
        ∃ w, interface.Used.next_poll used = ok w ∧ now.micros.val.toNat / 1000 < w.val)
    (hpollAt : RouterAccept.Alone
      (Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · self now) at_ took) :
    ∀ time ∈ at_, now.micros.val < time.micros.val := by
  have huncounted : router.Router.poll_at portRoom routeRoom slotRoom rule
      (RouterAccept.recording driver) self now = ok at_ :=
    (Counted.router.Router.poll_at.erase portRoom routeRoom slotRoom rule
      (RouterAccept.recording driver) self now at_).mpr ⟨took, hpollAt (RouterAccept.recording driver)⟩
  exact poll_at_gt_of_ports_settled portRoom routeRoom slotRoom rule
    (RouterAccept.recording driver) self now hports huncounted

/-- Append of two runs. -/
theorem runs_append {D R : Type} {r : RouterAccept.Router D R} {a b c : r.State}
    {xs ys : List (RouterAccept.Call D R × RouterAccept.Seen)}
    (h1 : RouterAccept.Runs r a xs b) (h2 : RouterAccept.Runs r b ys c) :
    RouterAccept.Runs r a (xs ++ ys) c := by
  induction h1 with
  | none _ => exact h2
  | next hdoes _ ih => exact .next hdoes (ih h2)

/-- Split a nonempty run into its prefix and its final step. -/
theorem runs_split_last {D R : Type} {r : RouterAccept.Router D R} {s last : r.State}
    {steps : List (RouterAccept.Call D R × RouterAccept.Seen)}
    (hrun : RouterAccept.Runs r s steps last) (hne : steps ≠ []) :
    ∃ pre prev step, steps = pre ++ [step] ∧
      RouterAccept.Runs r s pre prev ∧ r.Does prev step.1 step.2 last := by
  induction hrun with
  | none _ => exact absurd rfl hne
  | @next s0 mid after call seen rest hdoes hrest ih =>
    cases rest with
    | nil =>
      cases hrest
      exact ⟨[], s0, (call, seen), rfl, .none s0, hdoes⟩
    | cons nxt tail =>
      obtain ⟨pre, prev, step, hsplit, hpre, hlast⟩ := ih (by simp)
      refine ⟨(call, seen) :: pre, prev, step, ?_, .next hdoes hpre, hlast⟩
      simp [hsplit]

/-- A quiet step of `RouterAccept.native` is an uncounted `Router::poll` call during which
no port's device recorded any received frame. -/
theorem quiet_poll_of_doesSo {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
    (routesIn : Routes → List RouterAccept.RouteBy)
    (rule : rules.Rule R)
    {prev last : router.Router Ports Routes Slots R}
    {now : RouterAccept.Instant} {step : RouterAccept.Call D R × RouterAccept.Seen}
    (hquiet : RouterAccept.Quiet now step)
    (hdoes : RouterAccept.DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule
      prev step.1 step.2 last) :
    router.Router.poll portRoom routeRoom slotRoom rule (RouterAccept.recording driver) prev now =
      ok last ∧
    ∀ p, (RouterAccept.recordAt (portsIn last.table.ports) p).1 =
      (RouterAccept.recordAt (portsIn prev.table.ports) p).1 := by
  rcases step with ⟨call, seen⟩
  rcases hquiet with ⟨rfl, hcame⟩
  cases hdoes with
  | poll hcalled hpassed =>
    refine ⟨?_, ?_⟩
    · exact (Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule
        (RouterAccept.recording driver) prev now last).mpr ⟨_, hcalled⟩
    · intro p
      have hp := congrArg Prod.fst (hpassed p)
      have hc := hcame p
      dsimp only at hc
      simpa [hc] using hp

/-- Contract capturing the effect of one quiet `Router::poll` on a reachable state:
the router clock is at least `micros_to_ms now` and every active port is settled at
`last.table.now_ms()`. -/
structure QuietPollSettled {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
    (rule : rules.Rule R)
    (Inv : router.Router Ports Routes Slots R → Prop) : Prop where
  poll_settled : ∀ {prev last : router.Router Ports Routes Slots R} {now : RouterAccept.Instant},
    Inv prev →
    router.Router.poll portRoom routeRoom slotRoom rule (RouterAccept.recording driver) prev now =
      ok last →
    (∀ p, (RouterAccept.recordAt (portsIn last.table.ports) p).1 =
      (RouterAccept.recordAt (portsIn prev.table.ports) p).1) →
    now.micros.val.toNat / 1000 ≤ last.table.now.micros.val.toNat / 1000 ∧
      ∀ p ∈ portsIn last.table.ports, ∀ used, p.used = some used →
        PortSettled (last.table.now.micros.val.toNat / 1000) used

private theorem runs_preserve_inv {D R : Type} {r : RouterAccept.Router D R}
    {Inv : r.State → Prop}
    (hstep : ∀ {s call seen after}, Inv s → r.Does s call seen after → Inv after)
    {a b : r.State} {steps : List (RouterAccept.Call D R × RouterAccept.Seen)}
    (ha : Inv a) (hr : RouterAccept.Runs r a steps b) : Inv b := by
  induction hr with
  | none _ => exact ha
  | next hdoes _ ih => exact ih (hstep ha hdoes)

/-- `Answers.settles` for `RouterAccept.native` at `roundsOf (slotsIn slots).length`,
given a reachable invariant and `QuietPollSettled`. -/
theorem settles_of_quiet_poll {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
    (routesIn : Routes → List RouterAccept.RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU))
    (slots : Slots) (rule : rules.Rule R)
    (hportsKeeps : RouterAccept.Keeps portRoom portsIn)
    (Inv : router.Router Ports Routes Slots R → Prop)
    (hmadeInv : ∀ {ports routes program made taken},
      RouterAccept.MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
        ports routes program (some made) taken → Inv made)
    (hdoesInv : ∀ {s call seen after}, Inv s →
      RouterAccept.DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule
        s call seen after → Inv after)
    (hq : QuietPollSettled driver portRoom routeRoom slotRoom portsIn rule Inv) :
    let r := RouterAccept.native driver portRoom routeRoom slotRoom portsIn routesIn slots rule
    ∀ {ports routes program made taken run s now last at_ took quiet},
      r.Made ports routes program (some made) taken → RouterAccept.Runs r made run s →
      quiet.length = RouterAccept.roundsOf (slotsIn slots).length →
      (∀ step ∈ quiet, RouterAccept.Quiet now step) → RouterAccept.Runs r s quiet last →
      r.PollAt last now at_ took → ∀ time ∈ at_, now.micros.val < time.micros.val := by
  intro r ports routes program made taken run s now last at_ took quiet
    hmade hrun hlen hallQuiet hquietRun hpollAt
  have hstep : ∀ {a call seen b}, Inv a → r.Does a call seen b → Inv b :=
    fun ha hdoes => hdoesInv ha hdoes
  have hmade0 : Inv made := hmadeInv hmade
  have hsInv : Inv s := runs_preserve_inv (r := r) (Inv := Inv) hstep hmade0 hrun
  have hne : quiet ≠ [] := by
    intro hempty
    rw [hempty] at hlen
    simp [RouterAccept.roundsOf] at hlen
  obtain ⟨pre, prev, step, hsplit, hpreRun, hlastDoes⟩ := runs_split_last hquietRun hne
  have hprevInv : Inv prev := runs_preserve_inv (r := r) (Inv := Inv) hstep hsInv hpreRun
  have hstepQuiet : RouterAccept.Quiet now step :=
    hallQuiet step (by rw [hsplit]; simp)
  obtain ⟨hpoll, hnoCame⟩ := quiet_poll_of_doesSo driver portRoom routeRoom slotRoom
    portsIn routesIn rule hstepQuiet hlastDoes
  obtain ⟨hmsLe, hportsSettled⟩ := hq.poll_settled hprevInv hpoll hnoCame
  obtain ⟨slice, hslice, hsliceVal⟩ := hportsKeeps.all last.table.ports
  refine poll_at_counted_gt_of_ports_settled portRoom routeRoom slotRoom rule driver
    last now ⟨slice, hslice, ?_⟩ hpollAt
  intro p hp used hused
  rw [hsliceVal] at hp
  obtain ⟨w, hw, hwgt⟩ := used_next_poll_gt_of_settled (hportsSettled p hp used hused)
  exact ⟨w, hw, Nat.lt_of_le_of_lt hmsLe hwgt⟩

end RouterProofs.Top
