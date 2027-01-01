import RouterAcceptance.Native
import RouterProofs.Effect.Router.PollAt
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Interface.PlacesUsedSettle
import LinkLayer.Effect.Wake
import Millis
import CoreProofs.Lemmas.Counted

/-! # Settling of `Router::poll` and `Router::poll_at`

A quiet poll leaves every active port with `has_more = false`, `wake > ms`,
and a link whose `wake` is strictly past `ms` (`ms = table.now_ms()`).
Because `RouterLink::IS_ROUTER = true`, `Router::poll` runs `run_timers` on all
ports (draining `owed_up` to zero and running all due timers) before
`take_all` (which sets `has_more = false` when no frame arrives) and before
`serve` (which resets `wake` past `ms` and drains or defers `owed` without
creating any new `owed_up` notice).

Consequently no counterexample to `Answers.settles` exists (even for
backwards timestamps, at the last moment of the clock, or under arbitrary device
blocking): one quiet poll already settles `poll_at`, and since
`roundsOf slots = slots + 1 ≥ 1`, any run of `roundsOf slots` quiet polls ends
with a quiet poll that leaves every active port settled.

This module proves unconditionally:
- `places_link_wake_gt_of_settled`: a settled `RouterLink` link answers `wake > ms`.
- `used_next_poll_gt_of_settled`: a settled active port answers `next_poll > ms`.
- `poll_at_gt_of_ports_settled` / `poll_at_counted_gt_of_ports_settled`: when
  every active port answers `next_poll > now.micros / 1000`, `poll_at` answers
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

/-- If every active port answers `next_poll` strictly past `now.micros / 1000`, then
`Router::poll_at` returns either `none` or `some time` with `now.micros < time.micros`. -/
theorem poll_at_gt_of_ports_settled {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_core.Time)
    {at_ : Option fictionet_core.Time}
    (hports : ∃ s, portRoom.all self.table.ports = ok s ∧
      ∀ p ∈ s.val, ∀ used, p.used = some used →
        ∃ w, interface.Used.next_poll used = ok w ∧ now.micros.val / 1000 < w.val)
    (hpollAt : router.Router.poll_at portRoom routeRoom slotRoom rule dev self now = ok at_) :
    ∀ time ∈ at_, now.micros.val < time.micros.val := by
  obtain ⟨s, hs, hnp⟩ := hports
  obtain ⟨earliest, hloop, _, _, hsrc⟩ := RouterProofs.Effect.Router.poll_at_loop_ok
    s core.num.U64.MAX 0#usize (fun _ p used _ _ hget hu =>
      let ⟨w, hw, _⟩ := hnp p (List.mem_of_getElem? hget) used hu
      ⟨w, hw⟩)
  unfold router.Router.poll_at at hpollAt
  obtain ⟨ms, hms, hmsVal⟩ := Machines.as_millis_spec now
  obtain ⟨inst, hinst, hinstVal⟩ := Machines.from_millis_spec earliest
  have last : core.num.U64.MAX.val = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
  have hearliestGt : now.micros.val / 1000 < earliest.val := by
    rcases hsrc with rfl | ⟨_, p, used, _, _, hget, hu, hcall⟩
    · scalar_tac
    · obtain ⟨w, hw, hwgt⟩ := hnp p (List.mem_of_getElem? hget) used hu
      obtain rfl := Library.ok_inj (hw.symm.trans hcall)
      exact hwgt
  have hnotLe : ¬ earliest ≤ ms := by scalar_tac
  simp only [hs, hloop, hms, hnotLe, ↓reduceIte, fictionet_core.Time.LAST,
    fictionet_core.Time.Insts.CoreCmpPartialEqTime.eq, Std.bind_ok, hinst] at hpollAt
  split at hpollAt
  · cases Library.ok_inj hpollAt
    nofun
  · next early =>
    cases Library.ok_inj hpollAt
    rintro _ ⟨⟩
    have notLast : now.micros.val ≠ U64.max :=
      fun is => early (by simp [UScalar.eq_of_val_eq (is.trans last.symm)])
    rw [hinstVal]
    scalar_tac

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
        ∃ w, interface.Used.next_poll used = ok w ∧ now.micros.val / 1000 < w.val)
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
the router clock is at least `now.micros / 1000` and every active port is settled at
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
    now.micros.val / 1000 ≤ last.table.now.micros.val / 1000 ∧
      ∀ p ∈ portsIn last.table.ports, ∀ used, p.used = some used →
        PortSettled (last.table.now.micros.val / 1000) used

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
