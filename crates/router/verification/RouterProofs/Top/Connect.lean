import RouterProofs.Top.Recording
import RouterProofs.Top.Invariant
import RouterProofs.Top.Settles
import RouterProofs.Top.Bounds
import RouterProofs.Top.Answers
import RouterProofs.Work.TableRouteForIndexed
import RouterProofs.Effect.Host.Addresses
import RouterProofs.Effect.Router.QueueLoops

/-! # Top-level integration of Recording, Invariant, Settles, Bounds, and Answers

Wires the five top-layer modules together:
- `callTotality_of_uncounted`: turns plain uncounted totality + `RecordingTableContract`
  into `CallTotality`, automatically discharging all 12 `Alone` proofs,
  `transmit_some_len`, and `poll` recording monotonicity via `Top/Recording`.
- `RouterBaseInv` / `RouterSizedInv` / `toRouterInv`: cleanly splits `Invariant.lean`'s
  `RouterInv` into size-independent `Inv` (for totality and settling) and size-indexed
  `SizedInv` (for step bounds).
- `settleContract_of_quiet_poll`: connects `Top/Settles` (`QuietPollSettled`) directly
  into `Top/Answers` (`SettleContract`).
- `stepBoundSuiteWith_of_bounds`: discharges the step bounds for `device_mut`, `counts`,
  `release`, `noPort`, and every remaining call into `StepBoundSuiteWith` parameterized
  by `(pCoeff, cConst)` via `Top/Bounds`.
- `router_answers_connected`: single assembled theorem producing `RouterAccept.Answers`
  at `stepsOfWith pCoeff cConst` (and `router_answers_connected_default` at `stepsOf`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface Counted RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Connecting `Top/Recording` to `CallTotality` -/

/-- Pure uncounted totality for all 15 public calls (all `Alone`, `transmit_some_len`,
and `poll` recording monotonicity obligations are discharged automatically). -/
structure UncountedTotality
    {D R Ports Routes Slots : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D)
    (portRoom : room.Room Ports (Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (portsIn : Ports → List (Port (Recorded D)))
    (_routesIn : Routes → List RouteBy)
    (slots : Slots)
    (rule : rules.Rule R)
    (Inv : router.Router Ports Routes Slots R → Prop) : Prop where
  portNew : ∀ (device : D) (set : PortSet) (addrs : Slice IpCidr),
    driver.capabilities device = ok set.device → addrs.val = set.addrs →
    ∃ res, fictionet_router.interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok res
  routerNew : ∀ (held : Ports) (listed : Routes) (program : R) (ports : List (NewPort D)) (steps : Nat),
    PortsMade driver ports (some (portsIn held)) steps →
    ∃ res, fictionet_router.router.Router.new portRoom routeRoom slotRoom rule (recording driver) held listed program slots = ok res
  setPort : ∀ s p port, Inv s →
    ∃ res after,
      fictionet_router.router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port = ok (res, after)
  setIpAddrs : ∀ s p (addrs : Slice IpCidr), Inv s →
    ∃ res after,
      fictionet_router.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs = ok (res, after)
  setRoutes : ∀ s (listed : Routes), Inv s →
    ∃ res after,
      fictionet_router.router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed = ok (res, after)
  setRule : ∀ s program, Inv s →
    ∃ after,
      fictionet_router.router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program = ok after
  deviceMut : ∀ s p, Inv s →
    ∃ lent back,
      fictionet_router.router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p = ok (lent, back)
  poll : ∀ s now, Inv s →
    ∃ after,
      fictionet_router.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after
  receive : ∀ s now, Inv s →
    ∃ pkt after,
      fictionet_router.router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule
        (recording driver) s now = ok (pkt, after)
  release : ∀ s, Inv s →
    ∃ after,
      fictionet_router.router.Router.Insts.Fictionet_stackDeviceDevice.release portRoom routeRoom slotRoom rule
        (recording driver) s = ok after
  transmit : ∀ s now (packet : Slice U8), Inv s →
    ∃ lent back,
      fictionet_router.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule
        (recording driver) s now packet.len = ok (lent, back)
  send : ∀ s, Inv s →
    ∃ after,
      fictionet_router.router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule
        (recording driver) s = ok after
  counts : ∀ s p, Inv s →
    ∃ res,
      fictionet_router.router.Router.counts portRoom routeRoom slotRoom rule (recording driver) s p = ok res
  addresses : ∀ s, Inv s →
    ∃ res,
      fictionet_router.host.Router.addresses portRoom routeRoom slotRoom rule (recording driver) s = ok res
  pollAt : ∀ s now, Inv s →
    ∃ res,
      fictionet_router.router.Router.poll_at portRoom routeRoom slotRoom rule (recording driver) s now = ok res

section Integration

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

/-- Build `CallTotality` from pure `UncountedTotality` + `RecordingTableContract`
using `Top/Alone` and `Top/RecordingPoll`. -/
theorem callTotality_of_uncounted
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hu : UncountedTotality driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv) :
    CallTotality driver portRoom routeRoom slotRoom portsIn slots rule Inv where
  portNew := hu.portNew
  routerNew := hu.routerNew
  setPort := fun s p port hs => by
    obtain ⟨res, after, hok⟩ := hu.setPort s p port hs
    exact ⟨res, after, hok, fun steps hc =>
      Recording.set_port_alone portRoom routeRoom slotRoom rule s p port (recording driver) hc⟩
  setIpAddrs := fun s p addrs hs => by
    obtain ⟨res, after, hok⟩ := hu.setIpAddrs s p addrs hs
    exact ⟨res, after, hok, fun steps hc =>
      Recording.set_ip_addrs_alone portRoom routeRoom slotRoom rule s p addrs (recording driver) hc⟩
  setRoutes := fun s listed hs => by
    obtain ⟨res, after, hok⟩ := hu.setRoutes s listed hs
    exact ⟨res, after, hok, fun steps hc =>
      Recording.set_routes_alone portRoom routeRoom slotRoom rule s listed (recording driver) hc⟩
  setRule := fun s program hs => by
    obtain ⟨after, hok⟩ := hu.setRule s program hs
    exact ⟨after, hok, fun steps hc =>
      Effect.Router.set_rule_alone portRoom routeRoom slotRoom rule s program (recording driver) hc⟩
  deviceMut := fun s p hs => by
    obtain ⟨lent, back, hok⟩ := hu.deviceMut s p hs
    exact ⟨lent, back, hok, fun steps hc =>
      Effect.Router.device_mut_alone portRoom routeRoom slotRoom rule s p (recording driver) hc⟩
  poll := fun s now hs => by
    obtain ⟨after, hok⟩ := hu.poll s now hs
    have hext := Recording.poll_extends portRoom routeRoom slotRoom rule driver portsIn hrec hok
    obtain ⟨came, went, hpass⟩ := Recording.exists_passed_of_portsExtends hext
    exact ⟨after, came, went, hok, hpass⟩
  receive := fun s now hs => by
    obtain ⟨pkt, after, hok⟩ := hu.receive s now hs
    exact ⟨pkt, after, hok, fun steps hc =>
      Recording.receive_alone portRoom routeRoom slotRoom rule s now (recording driver) hc⟩
  release := fun s hs => by
    obtain ⟨after, hok⟩ := hu.release s hs
    exact ⟨after, hok, fun steps hc =>
      Effect.Router.release_alone portRoom routeRoom slotRoom rule s (recording driver) hc⟩
  transmit := fun s now packet hs => by
    obtain ⟨lent, back, hok⟩ := hu.transmit s now packet hs
    refine ⟨lent, back, hok, ?_, fun steps hc =>
      Recording.transmit_alone portRoom routeRoom slotRoom rule s now packet.len (recording driver) hc⟩
    intro l hl
    subst hl
    obtain ⟨steps, hc⟩ := counted_of_ok
      (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule (recording driver) s now packet.len)
      hok
    exact Recording.transmit_some_len portRoom routeRoom slotRoom rule (recording driver)
      s now packet.len hc
  send := fun s hs => by
    obtain ⟨after, hok⟩ := hu.send s hs
    exact ⟨after, hok, fun steps hc =>
      Recording.send_alone portRoom routeRoom slotRoom rule s (recording driver) hc⟩
  counts := fun s p hs => by
    obtain ⟨res, hok⟩ := hu.counts s p hs
    exact ⟨res, hok, fun steps hc =>
      Effect.Router.counts_alone portRoom routeRoom slotRoom rule s p (recording driver) hc⟩
  addresses := fun s hs => by
    obtain ⟨res, hok⟩ := hu.addresses s hs
    exact ⟨res, hok, fun steps hc =>
      Effect.Host.addresses_alone portRoom routeRoom slotRoom rule s (recording driver) hc⟩
  pollAt := fun s now hs => by
    obtain ⟨res, hok⟩ := hu.pollAt s now hs
    exact ⟨res, hok, fun steps hc =>
      Effect.Router.poll_at_alone portRoom routeRoom slotRoom rule s now (recording driver) hc⟩

/-! ## 2. Connecting `Top/Invariant` to size-independent `Inv` + `SizedInv` -/

/-- Size-independent reachable-state invariant of a router (all `RouterInv`
fields that do not depend on `n : Sizes`). -/
structure RouterBaseInv (s : router.Router Ports Routes Slots R) : Prop where
  slots_len : (slotsIn s.queue.slots).length = (slotsIn slots).length
  ports_inv : ∀ p ∈ portsIn s.table.ports, PortInv MTU p
  queue_valid : ∃ waiting free,
    Queue.Valid slotsIn s.queue s.read_by_net waiting free ∧
    LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net waiting

/-- Size-indexed caps and route-index bit-count invariant carried whenever
`Small n` and `Within n` hold. -/
def RouterSizedInv (n : Sizes) (s : router.Router Ports Routes Slots R) : Prop :=
  (portsIn s.table.ports).length ≤ n.ports ∧
  (routesIn s.table.routes).length ≤ n.routes ∧
  Work.IndexBitsLe (routesIn s.table.routes).length s.table.index

/-- Combine `RouterBaseInv` and `RouterSizedInv n` into `RouterInv`. -/
theorem toRouterInv {s : router.Router Ports Routes Slots R} {n : Sizes}
    (hb : RouterBaseInv portsIn slotsIn slots s)
    (hs : RouterSizedInv portsIn routesIn n s) :
    RouterInv portsIn routesIn slotsIn (portsIn s.table.ports).length (slotsIn slots).length n s where
  ports_len := rfl
  ports_le := hs.1
  routes_le := hs.2.1
  slots_len := hb.slots_len
  ports_inv := hb.ports_inv
  queue_valid := hb.queue_valid

/-- Extract `RouterBaseInv` from `RouterInv`. -/
theorem ofRouterInvBase {numPorts : Nat} {n : Sizes} {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts (slotsIn slots).length n s) :
    RouterBaseInv portsIn slotsIn slots s where
  slots_len := h.slots_len
  ports_inv := h.ports_inv
  queue_valid := h.queue_valid

/-- Extract `RouterSizedInv n` from `RouterInv` and `IndexBitsLe`. -/
theorem ofRouterInvSized {numPorts : Nat} {n : Sizes} {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts (slotsIn slots).length n s)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index) :
    RouterSizedInv portsIn routesIn n s :=
  ⟨h.ports_len ▸ h.ports_le, h.routes_le, hidx⟩

/-! ## 3. Connecting `Top/Settles` to `SettleContract` -/

/-- Build `SettleContract` directly from `QuietPollSettled` + `Inv` preservation. -/
theorem settleContract_of_quiet_poll
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hportsKeeps : Keeps portRoom portsIn)
    (hdoesInv : ∀ {s call seen after}, Inv s →
      DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen after → Inv after)
    (hq : QuietPollSettled driver portRoom routeRoom slotRoom portsIn rule Inv) :
    SettleContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule Inv where
  settles := by
    intro s now last at_ took quiet hsInv hlen hallQuiet hquietRun hpollAt
    have hne : quiet ≠ [] := by
      intro hempty
      rw [hempty] at hlen
      simp [roundsOf] at hlen
    obtain ⟨pre, prev, step, hsplit, hpreRun, hlastDoes⟩ := runs_split_last hquietRun hne
    have hprevInv : Inv prev :=
      runs_preserve (Inv := Inv) (fun _ _ _ _ hi hd => hdoesInv hi hd) hpreRun hsInv
    have hstepQuiet : Quiet now step := hallQuiet step (by rw [hsplit]; simp)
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

/-! ## 4. Connecting `Top/Bounds` (parameterized by `pCoeff`, `oCoeff`, `cConst`) -/

/-- Remaining concrete lane work-bound obligations not already closed by
generated `.bounded` lemmas (`device_mut`, `counts`, `release`). -/
structure RemainingStepBounds
    (pCoeff oCoeff cConst : Nat)
    (Inv : router.Router Ports Routes Slots R → Prop)
    (SizedInv : Sizes → router.Router Ports Routes Slots R → Prop) : Prop where
  portNew : ∀ {new port steps n},
    addressesOf new ≤ n.length →
    PortMade driver new port steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  routerNew : ∀ {ports routes program made taken n},
    MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      ports routes program made taken →
    Small n ports routes →
    taken ≤ routeStepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  setPort : ∀ {s p new port res after steps more n},
    Inv s → SizedInv n s →
    addressesOf new ≤ n.length →
    PortMade driver new (some port) steps →
    Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port) (res, after) more →
    steps + more ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  setIpAddrs : ∀ {s p addrs res after steps n},
    Inv s → SizedInv n s →
    addrs.length ≤ n.length →
    Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs) (res, after) steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  setRoutes : ∀ {s listed res after steps n},
    Inv s → SizedInv n s →
    (routesIn listed).length ≤ n.routes →
    Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed) (res, after) steps →
    steps ≤ routeStepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  setRule : ∀ {s program after steps n},
    Inv s → SizedInv n s →
    Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  poll : ∀ {s now after steps n},
    Inv s → SizedInv n s →
    (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
      ok (after, steps) →
    (∃ came went : Nat → List Octets,
      (∀ p, recordAt (portsIn after.table.ports) p =
        ((recordAt (portsIn s.table.ports) p).1 ++ came p,
         (recordAt (portsIn s.table.ports) p).2 ++ went p)) ∧
      (∀ p frame, frame ∈ came p → frame.length ≤ n.length)) →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  receive : ∀ {s now pkt after steps n},
    Inv s → SizedInv n s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule · s now) (pkt, after) steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  transmit : ∀ {s now len lent back steps n},
    Inv s → SizedInv n s →
    len.val ≤ n.length →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule · s now len) (lent, back) steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  send : ∀ {s after steps n},
    Inv s → SizedInv n s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule · s) after steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  addresses : ∀ {s res steps n},
    Inv s → SizedInv n s →
    Alone (Counted.host.Router.addresses portRoom routeRoom slotRoom rule · s) res steps →
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n
  pollAt : ∀ {s now at_ took n},
    Inv s → SizedInv n s →
    Alone (Counted.router.Router.poll_at portRoom routeRoom slotRoom rule · s now) at_ took →
    took ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n

/-- Assemble `StepBoundSuiteWith` at `(pCoeff, oCoeff, cConst)`, automatically closing
`noPort`, `deviceMut`, `release`, and `counts` via `Top/Bounds`. -/
theorem stepBoundSuiteWith_of_bounds
    {pCoeff oCoeff cConst : Nat}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    {Inv : router.Router Ports Routes Slots R → Prop}
    {SizedInv : Sizes → router.Router Ports Routes Slots R → Prop}
    (hb : RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      pCoeff oCoeff cConst Inv SizedInv) :
    StepBoundSuiteWith driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      (stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val)
      (routeStepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val) Inv SizedInv where
  madeLe := fun hmade hsmall => hb.routerNew hmade hsmall
  doesLe := by
    intro s call seen after n hInv hSized hdoes hwin
    have hhead := hwin (call, seen) List.mem_cons_self
    cases hdoes with
    | noPort hpm =>
      exact hb.portNew hhead.1 hpm
    | setPort hpm halone => exact hb.setPort hInv hSized hhead.1 hpm halone
    | setIpAddrs halone => exact hb.setIpAddrs hInv hSized hhead.1 halone
    | setRoutes halone => exact hb.setRoutes hInv hSized hhead.1 halone
    | setRule halone => exact hb.setRule hInv hSized halone
    | deviceMut halone =>
      have h1 := (Counted.router.Router.device_mut.bounded
        portRoom routeRoom slotRoom rule (recording driver) s _).run_le (halone (recording driver))
      exact Nat.le_trans h1
        (Nat.le_trans (device_mut_steps_le (slotsIn slots).length MTU.val n)
          (stepsOf_le_stepsOfWith hp ho hc))
    | poll hcalled hpassed =>
      exact hb.poll hInv hSized hcalled ⟨_, _, hpassed, hhead.2⟩
    | receive halone => exact hb.receive hInv hSized halone
    | release halone =>
      have h1 := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.bounded
        portRoom routeRoom slotRoom rule (recording driver) s).run_le (halone (recording driver))
      exact Nat.le_trans h1
        (Nat.le_trans (release_steps_le (slotsIn slots).length MTU.val n)
          (stepsOf_le_stepsOfWith hp ho hc))
    | noRoom halone =>
      exact hb.transmit hInv hSized (by rw [Slice.len_val]; exact hhead.1) halone
    | transmit _ halone =>
      exact hb.transmit hInv hSized (by rw [Slice.len_val]; exact hhead.1) halone
    | send halone => exact hb.send hInv hSized halone
    | counts halone =>
      have h1 := (Counted.router.Router.counts.bounded
        portRoom routeRoom slotRoom rule (recording driver) s _).run_le (halone (recording driver))
      exact Nat.le_trans h1
        (Nat.le_trans (counts_steps_le (slotsIn slots).length MTU.val n)
          (stepsOf_le_stepsOfWith hp ho hc))
    | addresses halone => exact hb.addresses hInv hSized halone
  pollAtLe := fun hInv hSized halone => hb.pollAt hInv hSized halone

/-! ## 5. Single assembled top-level theorem connecting all 5 Top modules -/

/-- Full `RouterAccept.Answers` at `stepsOfWith pCoeff oCoeff cConst` wired directly from
`Top/Recording`, `Top/Invariant`, `Top/Settles`, `Top/Bounds`, and `Top/Answers`. -/
theorem router_answers_connected
    {pCoeff oCoeff cConst : Nat}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hportsKeeps : Keeps portRoom portsIn)
    (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {Inv : router.Router Ports Routes Slots R → Prop}
    {SizedInv : Sizes → router.Router Ports Routes Slots R → Prop}
    (hu : UncountedTotality driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv)
    (hinv : ReachableInv driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv SizedInv)
    (hb : RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      pCoeff oCoeff cConst Inv SizedInv)
    (hq : QuietPollSettled driver portRoom routeRoom slotRoom portsIn rule Inv) :
    Answers (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
      (stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val)
      (routeStepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val)
      (roundsOf (slotsIn slots).length) :=
  router_answers_of_contracts_budget driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (callTotality_of_uncounted driver portRoom routeRoom slotRoom portsIn routesIn slots rule hrec hu)
    hinv
    (stepBoundSuiteWith_of_bounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hp ho hc hb)
    (settleContract_of_quiet_poll driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hportsKeeps (fun hi hd => hinv.doesInv hi hd) hq)

/-- Specialization of `router_answers_connected` at the `(4096, 128, 131072)`
constants of `RouterAccept.stepsOf` and `RouterAccept.routeStepsOf`. -/
theorem router_answers_connected_default
    (hportsKeeps : Keeps portRoom portsIn)
    (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {Inv : router.Router Ports Routes Slots R → Prop}
    {SizedInv : Sizes → router.Router Ports Routes Slots R → Prop}
    (hu : UncountedTotality driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv)
    (hinv : ReachableInv driver portRoom routeRoom slotRoom portsIn routesIn slots rule Inv SizedInv)
    (hb : RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      4096 128 131072 Inv SizedInv)
    (hq : QuietPollSettled driver portRoom routeRoom slotRoom portsIn rule Inv) :
    Answers (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
      (stepsOf (slotsIn slots).length MTU.val)
      (routeStepsOf (slotsIn slots).length MTU.val)
      (roundsOf (slotsIn slots).length) := by
  have h := router_answers_connected driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (Nat.le_refl 4096) (Nat.le_refl 128) (Nat.le_refl 131072) hportsKeeps hrec hu hinv hb hq
  have heq : stepsOfWith 4096 128 131072 (slotsIn slots).length MTU.val =
      stepsOf (slotsIn slots).length MTU.val :=
    funext fun n => stepsOfWith_default (slotsIn slots).length MTU.val n
  have hreq : routeStepsOfWith 4096 128 131072 (slotsIn slots).length MTU.val =
      routeStepsOf (slotsIn slots).length MTU.val :=
    funext fun n => routeStepsOfWith_default (slotsIn slots).length MTU.val n
  rwa [heq, hreq] at h

end Integration

end RouterProofs.Top
