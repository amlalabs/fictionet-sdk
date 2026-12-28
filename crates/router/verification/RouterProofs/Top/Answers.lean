import RouterAcceptance.Native
import CoreProofs.Lemmas.CountedBound
import FictionetRouterCounted.interface_Port_new
import FictionetRouterCounted.router_Router_new
import FictionetRouterCounted.router_Router_set_port
import FictionetRouterCounted.router_Router_set_ip_addrs
import FictionetRouterCounted.router_Router_set_routes
import FictionetRouterCounted.router_Router_set_rule_loop
import FictionetRouterCounted.router_Router_device_mut
import FictionetRouterCounted.router_Router_poll_loop0
import FictionetRouterCounted.router_Router_poll_at_loop
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_receive
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_release
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_transmit
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_send
import FictionetRouterCounted.router_Router_counts
import FictionetRouterCounted.host_Router_addresses_loop0

/-! # Top-level assembly for `RouterAcceptance.router_answers`

Connects the uncounted effect proofs (`RouterProofs.Effect.*`), the counted
step bounds (`RouterProofs.Work.*`), device recording/independence, state
invariants, and quiet-poll settling into `RouterAccept.Answers`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## Counted-to-effect bridge helpers -/

/-- Lift an uncounted `ok` result to a counted run through `Erases`. -/
theorem counted_of_ok {α : Type} {f : Result α} {t : _root_.Counted.C α}
    (he : _root_.Counted.Erases f t) {r : α} (hf : f = ok r) :
    ∃ c, t.run = ok (r, c) :=
  (he r).mp hf

/-- Erase a counted `ok` run back to the uncounted result through `Erases`. -/
theorem ok_of_counted {α : Type} {f : Result α} {t : _root_.Counted.C α}
    (he : _root_.Counted.Erases f t) {r : α} {c : Nat} (ht : t.run = ok (r, c)) :
    f = ok r :=
  (he r).mpr ⟨c, ht⟩

/-- Combine an uncounted `ok` result with a counted `Bounded` step bound. -/
theorem counted_bounded_of_ok {α : Type} {f : Result α} {t : _root_.Counted.C α} {K : Nat}
    (he : _root_.Counted.Erases f t) (hb : _root_.Counted.Bounded t K) {r : α} (hf : f = ok r) :
    ∃ c, t.run = ok (r, c) ∧ c ≤ K := by
  obtain ⟨c, hc⟩ := counted_of_ok he hf
  exact ⟨c, hc, hb.run_le hc⟩

/-- Build a slice from any list whose length fits in `Usize`. -/
theorem slice_of_canBe {T : Type} (xs : List T) (h : CanBe xs.length) :
    ∃ s : Slice T, s.val = xs := by
  unfold CanBe at h
  exact ⟨Slice.from xs h, by simp [Slice.from_val]⟩

/-! ## `PortMade` and `PortsMade` induction helpers -/

theorem portMade_of_can {D : Type} (driver : fictionet_stack.device.Device D)
    (hnew : ∀ (device : D) (set : PortSet) (addrs : Slice IpCidr),
      driver.capabilities device = ok set.device → addrs.val = set.addrs →
      ∃ res, interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok res)
    (new : NewPort D) (hcan : PortCan driver new) :
    ∃ port steps, PortMade driver new port steps := by
  cases new with
  | none => exact ⟨some ⟨none⟩, 0, .unused⟩
  | some p =>
    rcases p with ⟨device, set⟩
    obtain ⟨hcap, hlen⟩ := hcan
    obtain ⟨addrs, haddrs⟩ := slice_of_canBe set.addrs hlen
    obtain ⟨res, hres⟩ := hnew device set addrs hcap haddrs
    obtain ⟨steps, hrun⟩ := counted_of_ok
      (fictionet_router.Counted.interface.Port.new.erase (recording driver) (.new device) set.hardware set.random addrs)
      hres
    cases res with
    | Ok port => exact ⟨some port, steps, .used hcap haddrs hrun⟩
    | Err _ => exact ⟨none, steps, .used hcap haddrs hrun⟩

theorem portsMade_of_all {D : Type} (driver : fictionet_stack.device.Device D)
    (hnew : ∀ (device : D) (set : PortSet) (addrs : Slice IpCidr),
      driver.capabilities device = ok set.device → addrs.val = set.addrs →
      ∃ res, interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok res)
    (newPorts : List (NewPort D)) (hcan : ∀ p ∈ newPorts, PortCan driver p) :
    ∃ made steps, PortsMade driver newPorts made steps := by
  induction newPorts with
  | nil => exact ⟨some [], 0, .none⟩
  | cons p ps ih =>
    obtain ⟨port, c1, h1⟩ := portMade_of_can driver hnew p (hcan p List.mem_cons_self)
    obtain ⟨ports, c2, h2⟩ := ih (fun q hq => hcan q (List.mem_cons_of_mem _ hq))
    exact ⟨port.bind fun x => ports.map (x :: ·), c1 + c2, .next h1 h2⟩

theorem portsMade_length {D : Type} {driver : fictionet_stack.device.Device D}
    {newPorts : List (NewPort D)} {made : List (Port (Recorded D))} {steps : Nat}
    (h : PortsMade driver newPorts (some made) steps) :
    made.length = newPorts.length := by
  generalize ho : (some made : Option (List (Port (Recorded D)))) = o at h
  induction h generalizing made with
  | none =>
    cases ho
    rfl
  | @next _ _ port ports _ _ _ _ ih =>
    cases port with
    | none => simp at ho
    | some p =>
      cases ports with
      | none => simp at ho
      | some ps =>
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at ho
        subst ho
        simp [ih rfl]

theorem portsMade_steps_le {D : Type} {driver : fictionet_stack.device.Device D}
    {newPorts : List (NewPort D)} {made : Option (List (Port (Recorded D)))} {steps K : Nat}
    (h : PortsMade driver newPorts made steps)
    (hbound : ∀ new p c, new ∈ newPorts → PortMade driver new p c → c ≤ K) :
    steps ≤ newPorts.length * K := by
  induction h with
  | none => simp
  | @next new others _ _ first rest one _ ih =>
    have h1 : first ≤ K := hbound new _ first List.mem_cons_self one
    have h2 : rest ≤ others.length * K :=
      ih (fun x p c hx hm => hbound x p c (List.mem_cons_of_mem _ hx) hm)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-! ## `Within` and `Runs` helpers -/

theorem within_cons_head {D R : Type} {n : Sizes} {step : Call D R × Seen}
    {rest : List (Call D R × Seen)} (h : Within n (step :: rest)) :
    Within n [step] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact h x List.mem_cons_self

theorem within_cons_tail {D R : Type} {n : Sizes} {step : Call D R × Seen}
    {rest : List (Call D R × Seen)} (h : Within n (step :: rest)) :
    Within n rest := by
  intro x hx
  exact h x (List.mem_cons_of_mem _ hx)

theorem runs_preserve {D R : Type} {r : Router D R} {Inv : r.State → Prop}
    (hstep : ∀ s call seen s', Inv s → r.Does s call seen s' → Inv s')
    {s s' : r.State} {run : List (Call D R × Seen)}
    (hrun : Runs r s run s') (hinv : Inv s) :
    Inv s' := by
  induction hrun with
  | none _ => exact hinv
  | next hdoes _ ih => exact ih (hstep _ _ _ _ hinv hdoes)

theorem runs_preserve_within {D R : Type} {r : Router D R} {n : Sizes} {Inv : r.State → Prop}
    (hstep : ∀ s call seen s', Inv s → r.Does s call seen s' → Within n [(call, seen)] → Inv s')
    {s s' : r.State} {run : List (Call D R × Seen)}
    (hrun : Runs r s run s') (hinv : Inv s) (hw : Within n run) :
    Inv s' := by
  induction hrun with
  | none _ => exact hinv
  | next hdoes _ ih =>
    exact ih (hstep _ _ _ _ hinv hdoes (within_cons_head hw)) (within_cons_tail hw)

/-! ## Modular contracts for `RouterAcceptance.router_answers`

Each structure below captures the exact obligation of one top-layer module:
- `CallTotality`: effect totality, device independence (`Alone`), and `poll`
  recording monotonicity across all 15 public calls.
- `ReachableInv`: size-independent and size-indexed state invariants across
  `MadeSo` and `DoesSo`.
- `StepBoundSuite`: worst-case step bounds against `stepsOf`.
- `SettleContract`: quiet-poll settling after `roundsOf` polls. -/

section Assembly

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (slots : Slots)
  (rule : rules.Rule R)

/-- Uncounted totality, `Alone` device-independence, and `poll` recording
monotonicity for all 15 public calls on states satisfying `Inv`. -/
structure CallTotality (Inv : router.Router Ports Routes Slots R → Prop) : Prop where
  portNew : ∀ (device : D) (set : PortSet) (addrs : Slice IpCidr),
    driver.capabilities device = ok set.device → addrs.val = set.addrs →
    ∃ res, interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok res
  routerNew : ∀ (held : Ports) (listed : Routes) (program : R) (ports : List (NewPort D)) (steps : Nat),
    PortsMade driver ports (some (portsIn held)) steps →
    ∃ res, router.Router.new portRoom routeRoom slotRoom rule (recording driver) held listed program slots = ok res
  setPort : ∀ s p port, Inv s →
    ∃ res after,
      router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port = ok (res, after) ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port).run =
          ok ((res, after), steps) →
        Alone (fictionet_router.Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port) (res, after) steps
  setIpAddrs : ∀ s p (addrs : Slice IpCidr), Inv s →
    ∃ res after,
      router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs = ok (res, after) ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs).run =
          ok ((res, after), steps) →
        Alone (fictionet_router.Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs) (res, after) steps
  setRoutes : ∀ s (listed : Routes), Inv s →
    ∃ res after,
      router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed = ok (res, after) ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed).run =
          ok ((res, after), steps) →
        Alone (fictionet_router.Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed) (res, after) steps
  setRule : ∀ s program, Inv s →
    ∃ after,
      router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program = ok after ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program).run =
          ok (after, steps) →
        Alone (fictionet_router.Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps
  deviceMut : ∀ s p, Inv s →
    ∃ lent back,
      router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p = ok (lent, back) ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p).run =
          ok ((lent, back), steps) →
        Alone (fictionet_router.Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · s p) (lent, back) steps
  poll : ∀ s now, Inv s →
    ∃ (after : router.Router Ports Routes Slots R) (came went : Nat → List Octets),
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after ∧
      ∀ p, recordAt (portsIn after.table.ports) p =
        ((recordAt (portsIn s.table.ports) p).1 ++ came p, (recordAt (portsIn s.table.ports) p).2 ++ went p)
  receive : ∀ s now, Inv s →
    ∃ pkt after,
      router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule
        (recording driver) s now = ok (pkt, after) ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule
          (recording driver) s now).run = ok ((pkt, after), steps) →
        Alone (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom
          rule · s now) (pkt, after) steps
  release : ∀ s, Inv s →
    ∃ after,
      router.Router.Insts.Fictionet_stackDeviceDevice.release portRoom routeRoom slotRoom rule
        (recording driver) s = ok after ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release portRoom routeRoom slotRoom rule
          (recording driver) s).run = ok (after, steps) →
        Alone (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release portRoom routeRoom slotRoom
          rule · s) after steps
  transmit : ∀ s now (packet : Slice U8), Inv s →
    ∃ lent back,
      router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule
        (recording driver) s now packet.len = ok (lent, back) ∧
      (∀ l, lent = some l → l.len = packet.len) ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule
          (recording driver) s now packet.len).run = ok ((lent, back), steps) →
        Alone (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom
          rule · s now packet.len) (lent, back) steps
  send : ∀ s, Inv s →
    ∃ after,
      router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule
        (recording driver) s = ok after ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule
          (recording driver) s).run = ok (after, steps) →
        Alone (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom
          rule · s) after steps
  counts : ∀ s p, Inv s →
    ∃ res,
      router.Router.counts portRoom routeRoom slotRoom rule (recording driver) s p = ok res ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.counts portRoom routeRoom slotRoom rule (recording driver) s p).run =
          ok (res, steps) →
        Alone (fictionet_router.Counted.router.Router.counts portRoom routeRoom slotRoom rule · s p) res steps
  addresses : ∀ s, Inv s →
    ∃ res,
      host.Router.addresses portRoom routeRoom slotRoom rule (recording driver) s = ok res ∧
      ∀ steps,
        (fictionet_router.Counted.host.Router.addresses portRoom routeRoom slotRoom rule (recording driver) s).run =
          ok (res, steps) →
        Alone (fictionet_router.Counted.host.Router.addresses portRoom routeRoom slotRoom rule · s) res steps
  pollAt : ∀ s now, Inv s →
    ∃ res,
      router.Router.poll_at portRoom routeRoom slotRoom rule (recording driver) s now = ok res ∧
      ∀ steps,
        (fictionet_router.Counted.router.Router.poll_at portRoom routeRoom slotRoom rule (recording driver) s now).run =
          ok (res, steps) →
        Alone (fictionet_router.Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · s now) res steps

/-- Size-independent reachable invariant `Inv` and size-indexed invariant `SizedInv`. -/
structure ReachableInv
    (Inv : router.Router Ports Routes Slots R → Prop)
    (SizedInv : Sizes → router.Router Ports Routes Slots R → Prop) : Prop where
  madeInv : ∀ {ports routes program made taken},
    MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      ports routes program (some made) taken → Inv made
  doesInv : ∀ {s call seen s'},
    Inv s →
    DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen s' →
    Inv s'
  madeSized : ∀ {ports routes program made taken n},
    MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      ports routes program (some made) taken →
    Small n ports routes → SizedInv n made
  doesSized : ∀ {s call seen s' n},
    Inv s → SizedInv n s →
    DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen s' →
    Within n [(call, seen)] → SizedInv n s'

/-- Step bounds against a configurable step budget `budget : Sizes → Nat` for
`MadeSo`, `DoesSo`, and `PollAt`. -/
structure StepBoundSuiteWith
    (budget : Sizes → Nat)
    (Inv : router.Router Ports Routes Slots R → Prop)
    (SizedInv : Sizes → router.Router Ports Routes Slots R → Prop) : Prop where
  madeLe : ∀ {ports routes program made taken n},
    MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      ports routes program made taken →
    Small n ports routes →
    taken ≤ budget n
  doesLe : ∀ {s call seen after n},
    Inv s → SizedInv n s →
    DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen after →
    Within n [(call, seen)] →
    seen.steps ≤ budget n
  pollAtLe : ∀ {s now at_ took n},
    Inv s → SizedInv n s →
    Alone (fictionet_router.Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · s now) at_ took →
    took ≤ budget n

/-- Step bounds against `stepsOf (slotsIn slots).length MTU.val n` for `MadeSo`,
`DoesSo`, and `PollAt`. -/
abbrev StepBoundSuite
    (Inv : router.Router Ports Routes Slots R → Prop)
    (SizedInv : Sizes → router.Router Ports Routes Slots R → Prop) : Prop :=
  StepBoundSuiteWith driver portRoom routeRoom slotRoom portsIn routesIn slots rule
    (stepsOf (slotsIn slots).length MTU.val) Inv SizedInv

/-- Settling contract: `roundsOf (slotsIn slots).length` quiet polls leave the
router with no immediate wakeup at `now`. -/
structure SettleContract (Inv : router.Router Ports Routes Slots R → Prop) : Prop where
  settles : ∀ {s now last at_ took quiet},
    Inv s →
    quiet.length = roundsOf (slotsIn slots).length →
    (∀ step ∈ quiet, Quiet now step) →
    Runs (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule) s quiet last →
    Alone (fictionet_router.Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · last now) at_ took →
    ∀ time ∈ at_, now.micros.val < time.micros.val

/-! ## Top-level `Answers` theorem from modular contracts -/

/-- Top-level `Answers` theorem parameterized over an arbitrary step budget
`budget : Sizes → Nat`. -/
theorem router_answers_of_contracts_budget
    {budget : Sizes → Nat}
    {Inv : router.Router Ports Routes Slots R → Prop}
    {SizedInv : Sizes → router.Router Ports Routes Slots R → Prop}
    (htot : CallTotality driver portRoom routeRoom slotRoom portsIn slots rule Inv)
    (hinv : ReachableInv driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv SizedInv)
    (hbnd : StepBoundSuiteWith driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      budget Inv SizedInv)
    (hset : SettleContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule Inv) :
    Answers (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
      budget (roundsOf (slotsIn slots).length) where
  makes := by
    intro ports routes hfits program
    refine ⟨?_, fun made taken n hmade hsmall => hbnd.madeLe hmade hsmall⟩
    obtain ⟨hportsFit, ⟨listed, hlisted⟩, hcanPorts⟩ := hfits
    obtain ⟨madePorts, steps, hpm⟩ := portsMade_of_all driver htot.portNew ports hcanPorts
    cases madePorts with
    | none => exact ⟨none, steps, .noPort hpm⟩
    | some madeList =>
      obtain ⟨held, hheld⟩ := hportsFit madeList (portsMade_length hpm)
      rw [← hheld] at hpm
      obtain ⟨res, hres⟩ := htot.routerNew held listed program ports steps hpm
      obtain ⟨more, hrun⟩ := counted_of_ok
        (fictionet_router.Counted.router.Router.new.erase portRoom routeRoom slotRoom rule (recording driver)
          held listed program slots)
        hres
      cases res with
      | Ok r => exact ⟨some r, steps + more, .new hpm hlisted hrun⟩
      | Err _ => exact ⟨none, steps + more, .new hpm hlisted hrun⟩
  returns := by
    intro ports routes program made taken run s hmade hrun call hcan
    have hsInv : Inv s :=
      runs_preserve (Inv := Inv) (fun _ _ _ _ hi hd => hinv.doesInv hi hd) hrun (hinv.madeInv hmade)
    refine ⟨?_, fun seen after n hdoes hsmall hwinRun hwinOne => ?_⟩
    · cases call with
      | setPort p new =>
        obtain ⟨portOpt, steps, hpm⟩ := portMade_of_can driver htot.portNew new hcan
        cases portOpt with
        | none => exact ⟨.of false steps, s, .noPort hpm⟩
        | some port =>
          obtain ⟨res, after, hok, halone⟩ := htot.setPort s p port hsInv
          obtain ⟨more, hc⟩ := counted_of_ok
            (fictionet_router.Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule
              (recording driver) s p port)
            hok
          exact ⟨.of (wasTaken res) (steps + more), after, .setPort hpm (halone more hc)⟩
      | setIpAddrs p addrs =>
        obtain ⟨sl, hsl⟩ := slice_of_canBe addrs hcan
        obtain ⟨res, after, hok, halone⟩ := htot.setIpAddrs s p sl hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule
            (recording driver) s p sl)
          hok
        rw [← hsl]
        exact ⟨.of (wasTaken res) steps, after, .setIpAddrs (halone steps hc)⟩
      | setRoutes routes' =>
        obtain ⟨listed, hlisted⟩ := hcan
        obtain ⟨res, after, hok, halone⟩ := htot.setRoutes s listed hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule
            (recording driver) s listed)
          hok
        rw [← hlisted]
        exact ⟨.of (wasTaken res) steps, after, .setRoutes (halone steps hc)⟩
      | setRule program' =>
        obtain ⟨after, hok, halone⟩ := htot.setRule s program' hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule
            (recording driver) s program')
          hok
        exact ⟨.of true steps, after, .setRule (halone steps hc)⟩
      | deviceMut p device =>
        obtain ⟨lent, back, hok, halone⟩ := htot.deviceMut s p hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule
            (recording driver) s p)
          hok
        exact ⟨.of lent.isSome steps,
          back (lent.map fun (r : Recorded D) => { r with device }),
          DoesSo.deviceMut (device := device) (halone steps hc)⟩
      | poll now =>
        obtain ⟨after, came, went, hok, hpassed⟩ := htot.poll s now hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule
            (recording driver) s now)
          hok
        exact ⟨_, after, .poll hc hpassed⟩
      | receive now =>
        obtain ⟨pkt, after, hok, halone⟩ := htot.receive s now hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase portRoom routeRoom
            slotRoom rule (recording driver) s now)
          hok
        exact ⟨{ Seen.of true steps with handed := pkt.map (·.val) }, after, .receive (halone steps hc)⟩
      | release =>
        obtain ⟨after, hok, halone⟩ := htot.release s hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase portRoom routeRoom
            slotRoom rule (recording driver) s)
          hok
        exact ⟨.of true steps, after, .release (halone steps hc)⟩
      | transmit now packet =>
        obtain ⟨ps, hps⟩ := slice_of_canBe packet hcan
        obtain ⟨lent, back, hok, hlong, halone⟩ := htot.transmit s now ps hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom
            slotRoom rule (recording driver) s now ps.len)
          hok
        rw [← hps]
        cases lent with
        | none => exact ⟨.of true steps, back none, .noRoom (halone steps hc)⟩
        | some l =>
          exact ⟨{ Seen.of true steps with room := true }, back (some ps),
            .transmit (hlong l rfl) (halone steps hc)⟩
      | send =>
        obtain ⟨after, hok, halone⟩ := htot.send s hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send.erase portRoom routeRoom
            slotRoom rule (recording driver) s)
          hok
        exact ⟨.of true steps, after, .send (halone steps hc)⟩
      | counts p =>
        obtain ⟨res, hok, halone⟩ := htot.counts s p hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.router.Router.counts.erase portRoom routeRoom slotRoom rule
            (recording driver) s p)
          hok
        exact ⟨.of res.isSome steps, s, .counts (halone steps hc)⟩
      | addresses =>
        obtain ⟨res, hok, halone⟩ := htot.addresses s hsInv
        obtain ⟨steps, hc⟩ := counted_of_ok
          (fictionet_router.Counted.host.Router.addresses.erase portRoom routeRoom slotRoom rule
            (recording driver) s)
          hok
        exact ⟨.of (wasTaken res) steps, s, .addresses (halone steps hc)⟩
    · have hmInv : Inv made := hinv.madeInv hmade
      have hmSized : SizedInv n made := hinv.madeSized hmade hsmall
      have hsBoth : Inv s ∧ SizedInv n s :=
        runs_preserve_within (Inv := fun st => Inv st ∧ SizedInv n st)
          (fun _ _ _ _ hpair hd hw => ⟨hinv.doesInv hpair.1 hd, hinv.doesSized hpair.1 hpair.2 hd hw⟩)
          hrun ⟨hmInv, hmSized⟩ hwinRun
      exact hbnd.doesLe hsBoth.1 hsBoth.2 hdoes hwinOne
  asked := by
    intro ports routes program made taken run s hmade hrun now
    have hsInv : Inv s :=
      runs_preserve (Inv := Inv) (fun _ _ _ _ hi hd => hinv.doesInv hi hd) hrun (hinv.madeInv hmade)
    refine ⟨?_, fun at_ took n halone hsmall hwinRun => ?_⟩
    · obtain ⟨res, hok, halone⟩ := htot.pollAt s now hsInv
      obtain ⟨steps, hc⟩ := counted_of_ok
        (fictionet_router.Counted.router.Router.poll_at.erase portRoom routeRoom slotRoom rule
          (recording driver) s now)
        hok
      exact ⟨res, steps, halone steps hc⟩
    · have hmInv : Inv made := hinv.madeInv hmade
      have hmSized : SizedInv n made := hinv.madeSized hmade hsmall
      have hsBoth : Inv s ∧ SizedInv n s :=
        runs_preserve_within (Inv := fun st => Inv st ∧ SizedInv n st)
          (fun _ _ _ _ hpair hd hw => ⟨hinv.doesInv hpair.1 hd, hinv.doesSized hpair.1 hpair.2 hd hw⟩)
          hrun ⟨hmInv, hmSized⟩ hwinRun
      exact hbnd.pollAtLe hsBoth.1 hsBoth.2 halone
  settles := by
    intro ports routes program made taken run s now last at_ took quiet hmade hrun hlen hq hquiet halone
    have hsInv : Inv s :=
      runs_preserve (Inv := Inv) (fun _ _ _ _ hi hd => hinv.doesInv hi hd) hrun (hinv.madeInv hmade)
    exact hset.settles hsInv hlen hq hquiet halone

theorem router_answers_of_contracts
    {Inv : router.Router Ports Routes Slots R → Prop}
    {SizedInv : Sizes → router.Router Ports Routes Slots R → Prop}
    (htot : CallTotality driver portRoom routeRoom slotRoom portsIn slots rule Inv)
    (hinv : ReachableInv driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv SizedInv)
    (hbnd : StepBoundSuite driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule Inv SizedInv)
    (hset : SettleContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule Inv) :
    Answers (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
      (stepsOf (slotsIn slots).length MTU.val) (roundsOf (slotsIn slots).length) :=
  router_answers_of_contracts_budget driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    htot hinv hbnd hset

end Assembly

end RouterProofs.Top
