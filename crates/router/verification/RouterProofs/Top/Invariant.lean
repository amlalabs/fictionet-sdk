import RouterAcceptance.Answers
import RouterAcceptance.Native
import RouterProofs.Inv.Room
import RouterProofs.Inv.Queue
import RouterProofs.Inv.QueuePreserve
import RouterProofs.Inv.QueueRemove
import RouterProofs.Effect.Queue.Free
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Table.FindExpiry
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Interface.Mutate
import RouterProofs.Effect.Interface.PlacesInv
import RouterProofs.Effect.Router.Simple
import Library

/-! # Reachable-state invariant for `router::Router`

Defines `RouterInv`, the invariant carried across every reachable router state
from `MadeSo` through `Runs`, together with:
- field and table frame preservation helpers,
- live-slot length preservation helpers over `Queue.Valid` transitions,
- unconditional preservation proofs for `noPort`, `counts`, `addresses`,
  `release`, and `deviceMut` (modulo the element-at-index postcondition of
  `interface.at_mut`), and
- compositional `MadeSo` / `DoesSo` / `Runs` preservation parameterized by the
  remaining lane postconditions. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-- Per-port invariant: each active port's device MTU fits in a router slot and
its link satisfies `PlacesLinkInv`. Independent of `used.device`. -/
def PortInv {D : Type} (MTU : Usize) (p : interface.Port D) : Prop :=
  ∀ used, p.used = some used → used.device_mtu.val ≤ MTU.val ∧ PlacesLinkInv used.link

/-- Updating only the `device` field of an active port preserves `PortInv`. -/
theorem portInv_with_device {D : Type} {MTU : Usize} {used : interface.Used D} {d : D}
    (h : PortInv MTU ⟨some used⟩) :
    PortInv MTU ⟨some { used with device := d }⟩ := by
  intro u hu
  have heq : u = { used with device := d } := Option.some.inj hu.symm
  subst heq
  exact h used rfl

/-- An unused port trivially satisfies `PortInv`. -/
theorem portInv_none {D : Type} (MTU : Usize) : PortInv (D := D) MTU ⟨none⟩ := by
  intro _ h
  cases h

/-- Every live slot (waiting, lent to the host for reading, or lent to the host
for writing) has byte length at most `MTU`. -/
structure LiveSlotsFit {Slots : Type} {MTU : Usize}
    (slotsIn : Slots → List (memory.Slot MTU))
    (q : queue.Queue Slots) (isLent : Bool) (readByNet : Option Usize)
    (waiting : List Nat) : Prop where
  waiting_fit : ∀ i ∈ waiting, ∀ (h : i < (slotsIn q.slots).length),
    ((slotsIn q.slots)[i]'h).len.val ≤ MTU.val
  read_fit : ∀ r, readByNet = some r → ∀ (h : r.val < (slotsIn q.slots).length),
    ((slotsIn q.slots)[r.val]'h).len.val ≤ MTU.val
  lent_fit : isLent = true → ∀ (h : q.at_hand.val < (slotsIn q.slots).length),
    ((slotsIn q.slots)[q.at_hand.val]'h).len.val ≤ MTU.val

/-- Reachable-state invariant of `router.Router Ports Routes Slots R` for fixed
initial port/slot counts and size cap `n`. -/
structure RouterInv {Ports Routes Slots R D : Type} {MTU : Usize}
    (portsIn : Ports → List (interface.Port D))
    (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU))
    (numPorts numSlots : Nat) (n : Sizes)
    (s : router.Router Ports Routes Slots R) : Prop where
  ports_len : (portsIn s.table.ports).length = numPorts
  ports_le : numPorts ≤ n.ports
  routes_le : (routesIn s.table.routes).length ≤ n.routes
  slots_len : (slotsIn s.queue.slots).length = numSlots
  ports_inv : ∀ p ∈ portsIn s.table.ports, PortInv MTU p
  queue_valid : ∃ waiting free,
    Queue.Valid slotsIn s.queue s.read_by_net waiting free ∧
    LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net waiting

namespace RouterInv

section Basic

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {portsIn : Ports → List (interface.Port D)}
  {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}
  {numPorts numSlots : Nat} {n : Sizes}

/-- Any reachable router has at least two slots. -/
theorem slots_ge_two {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    2 ≤ numSlots := by
  obtain ⟨_, _, hv, _⟩ := h.queue_valid
  rw [← h.slots_len]
  exact hv.len_ge_two

/-- Any reachable router has `at_hand < numSlots`. -/
theorem at_hand_lt {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    s.queue.at_hand.val < numSlots := by
  obtain ⟨_, _, hv, _⟩ := h.queue_valid
  rw [← h.slots_len]
  exact hv.at_hand_lt

/-- Any reachable router satisfies `Queue.Bounds`. -/
theorem toQueueBounds {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    Queue.Bounds slotsIn s.queue := by
  obtain ⟨_, _, hv, _⟩ := h.queue_valid
  exact hv.toBounds

/-- Strictly fewer packets wait than the router has slots. -/
theorem waiting_length_lt {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    ∃ waiting free,
      Queue.Valid slotsIn s.queue s.read_by_net waiting free ∧
      waiting.length < numSlots := by
  obtain ⟨waiting, free, hv, _⟩ := h.queue_valid
  exact ⟨waiting, free, hv, by rw [← h.slots_len]; exact hv.waiting_length_lt⟩

/-- Replacing `rule` preserves `RouterInv`. -/
theorem with_rule {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) (newRule : R) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n { s with rule := newRule } :=
  { ports_len := h.ports_len
    ports_le := h.ports_le
    routes_le := h.routes_le
    slots_len := h.slots_len
    ports_inv := h.ports_inv
    queue_valid := h.queue_valid }

/-- Clearing `is_lent := false` preserves `RouterInv`. -/
theorem with_is_lent_false {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n { s with is_lent := false } := by
  obtain ⟨waiting, free, hv, hfit⟩ := h.queue_valid
  exact
    { ports_len := h.ports_len
      ports_le := h.ports_le
      routes_le := h.routes_le
      slots_len := h.slots_len
      ports_inv := h.ports_inv
      queue_valid := ⟨waiting, free, hv,
        { waiting_fit := hfit.waiting_fit
          read_fit := hfit.read_fit
          lent_fit := fun hc => by cases hc }⟩ }

/-- Updating `table.has_net` preserves `RouterInv`. -/
theorem with_has_net {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) (b : Bool) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n
      { s with table := { s.table with has_net := b } } :=
  { ports_len := h.ports_len
    ports_le := h.ports_le
    routes_le := h.routes_le
    slots_len := h.slots_len
    ports_inv := h.ports_inv
    queue_valid := h.queue_valid }

/-- Replacing `table.routes` with a route container within `n.routes` preserves `RouterInv`. -/
theorem with_routes {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (listed : Routes) (hle : (routesIn listed).length ≤ n.routes) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n
      { s with table := { s.table with routes := listed } } :=
  { ports_len := h.ports_len
    ports_le := h.ports_le
    routes_le := hle
    slots_len := h.slots_len
    ports_inv := h.ports_inv
    queue_valid := h.queue_valid }

/-- `Table::find_expiry` preserves `RouterInv`. -/
theorem table_find_expiry
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes RouteBy}
    (hRoutes : Keeps routeRoom routesIn)
    {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    ∃ t', table.Table.find_expiry portRoom routeRoom s.table = ok t' ∧
      RouterInv portsIn routesIn slotsIn numPorts numSlots n { s with table := t' } := by
  obtain ⟨first, hfe⟩ := Table.find_expiry_spec portRoom hRoutes s.table
  exact ⟨{ s.table with expiry := first }, hfe,
    { ports_len := h.ports_len
      ports_le := h.ports_le
      routes_le := h.routes_le
      slots_len := h.slots_len
      ports_inv := h.ports_inv
      queue_valid := h.queue_valid }⟩

/-- `Table::advance` preserves `RouterInv`. -/
theorem table_advance
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (now : Instant) :
    ∃ b t', table.Table.advance portRoom routeRoom s.table now = ok (b, t') ∧
      RouterInv portsIn routesIn slotsIn numPorts numSlots n { s with table := t' } := by
  have hadv := Table.advance_spec portRoom routeRoom s.table now
  refine ⟨_, _, hadv,
    { ports_len := h.ports_len
      ports_le := h.ports_le
      routes_le := h.routes_le
      slots_len := h.slots_len
      ports_inv := h.ports_inv
      queue_valid := h.queue_valid }⟩

/-- Updating a single port slot to a port satisfying `PortInv` preserves `RouterInv`. -/
theorem with_ports_set {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    {ports' : Ports} {idx : Nat}
    (hlen : (portsIn ports').length = (portsIn s.table.ports).length)
    (hother : ∀ j, j ≠ idx → (portsIn ports')[j]? = (portsIn s.table.ports)[j]?)
    (hat : ∀ p, (portsIn ports')[idx]? = some p → PortInv MTU p) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n
      { s with table := { s.table with ports := ports' } } := by
  refine
    { ports_len := hlen.trans h.ports_len
      ports_le := h.ports_le
      routes_le := h.routes_le
      slots_len := h.slots_len
      ports_inv := fun p hp => ?_
      queue_valid := h.queue_valid }
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  by_cases heq : j = idx
  · subst heq
    exact hat p hj
  · rw [hother j heq] at hj
    exact h.ports_inv p (List.mem_of_getElem? hj)

end Basic

section LiveSlots

variable {Slots : Type} {MTU : Usize}
  {slotsIn : Slots → List (memory.Slot MTU)}

/-- Mutating only a slot outside `waiting`, `read_by_net`, and `at_hand`
preserves `LiveSlotsFit`. -/
theorem liveSlotsFit_set_outside {q q' : queue.Queue Slots}
    {isLent : Bool} {readByNet : Option Usize} {waiting : List Nat}
    {k : Nat} {v : memory.Slot MTU}
    (hfit : LiveSlotsFit slotsIn q isLent readByNet waiting)
    (hslots : slotsIn q'.slots = (slotsIn q.slots).set k v)
    (hah : q'.at_hand = q.at_hand)
    (hnw : k ∉ waiting)
    (hnr : ∀ r, readByNet = some r → r.val ≠ k)
    (hna : isLent = true → q.at_hand.val ≠ k) :
    LiveSlotsFit slotsIn q' isLent readByNet waiting := by
  have hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  refine
    { waiting_fit := fun i hi hlt => ?_
      read_fit := fun r hr hlt => ?_
      lent_fit := fun hl hlt => ?_ }
  · have hne : k ≠ i := fun eq => hnw (eq ▸ hi)
    have hlt' : i < (slotsIn q.slots).length := by omega
    have hget : (slotsIn q'.slots)[i]'hlt = (slotsIn q.slots)[i]'hlt' := by
      simp only [hslots]
      exact List.getElem_set_ne hne (by simpa only [hslots] using hlt)
    rw [hget]
    exact hfit.waiting_fit i hi hlt'
  · have hne : k ≠ r.val := (hnr r hr).symm
    have hlt' : r.val < (slotsIn q.slots).length := by omega
    have hget : (slotsIn q'.slots)[r.val]'hlt = (slotsIn q.slots)[r.val]'hlt' := by
      simp only [hslots]
      exact List.getElem_set_ne hne (by simpa only [hslots] using hlt)
    rw [hget]
    exact hfit.read_fit r hr hlt'
  · have hne : k ≠ q.at_hand.val := (hna hl).symm
    have hlt' : q.at_hand.val < (slotsIn q.slots).length := by rw [hah] at hlt; omega
    have hget : (slotsIn q'.slots)[q'.at_hand.val]'hlt = (slotsIn q.slots)[q.at_hand.val]'hlt' := by
      simp only [hslots, hah]
      exact List.getElem_set_ne hne (by simpa only [hslots, hah] using hlt)
    rw [hget]
    exact hfit.lent_fit hl hlt'

/-- Updating a slot's `next` pointer only (without changing `len`) preserves
`LiveSlotsFit` for any subset of `waiting`. -/
theorem liveSlotsFit_set_same_len {q q' : queue.Queue Slots}
    {isLent : Bool} {readByNet : Option Usize} {waiting waiting' : List Nat}
    {k : Nat} (hk : k < (slotsIn q.slots).length) {v : memory.Slot MTU}
    (hfit : LiveSlotsFit slotsIn q isLent readByNet waiting)
    (hslots : slotsIn q'.slots = (slotsIn q.slots).set k v)
    (hah : q'.at_hand = q.at_hand)
    (hlenv : v.len = ((slotsIn q.slots)[k]'hk).len)
    (hsub : ∀ i ∈ waiting', i ∈ waiting) :
    LiveSlotsFit slotsIn q' isLent readByNet waiting' := by
  have hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  have hslot_len : ∀ (j : Nat) (hj : j < (slotsIn q'.slots).length),
      ((slotsIn q'.slots)[j]'hj).len = ((slotsIn q.slots)[j]'(by omega)).len := by
    intro j hj
    by_cases heq : k = j
    · subst heq
      have hget : (slotsIn q'.slots)[k]'hj = v := by
        simp only [hslots]
        exact List.getElem_set_self (by simpa only [hslots] using hj)
      rw [hget, hlenv]
    · have hget : (slotsIn q'.slots)[j]'hj = (slotsIn q.slots)[j]'(by omega) := by
        simp only [hslots]
        exact List.getElem_set_ne heq (by simpa only [hslots] using hj)
      rw [hget]
  refine
    { waiting_fit := fun i hi hlt => by
        rw [hslot_len i hlt]
        exact hfit.waiting_fit i (hsub i hi) (by omega)
      read_fit := fun r hr hlt => by
        rw [hslot_len r.val hlt]
        exact hfit.read_fit r hr (by omega)
      lent_fit := fun hl hlt => by
        rw [hslot_len q'.at_hand.val hlt]
        simpa only [hah] using hfit.lent_fit hl (by rw [hah] at hlt; omega) }

/-- Giving back `read_by_net` clears `read_by_net` and preserves `LiveSlotsFit`. -/
theorem liveSlotsFit_give_back_read {q q' : queue.Queue Slots}
    {isLent : Bool} {r : Usize} {waiting free : List Nat}
    (hv : Queue.Valid slotsIn q (some r) waiting free)
    (hfit : LiveSlotsFit slotsIn q isLent (some r) waiting)
    {v : memory.Slot MTU}
    (hslots : slotsIn q'.slots = (slotsIn q.slots).set r.val v)
    (hah : q'.at_hand = q.at_hand) :
    LiveSlotsFit slotsIn q' isLent none waiting := by
  have hlen : (slotsIn q'.slots).length = (slotsIn q.slots).length := by
    rw [hslots, List.length_set]
  refine
    { waiting_fit := fun i hi hlt => ?_
      read_fit := fun _ h => nomatch h
      lent_fit := fun hl hlt => ?_ }
  · have hne : r.val ≠ i := fun eq => hv.read_not_wait r rfl (eq ▸ hi)
    have hlt' : i < (slotsIn q.slots).length := by omega
    have hget : (slotsIn q'.slots)[i]'hlt = (slotsIn q.slots)[i]'hlt' := by
      simp only [hslots]
      exact List.getElem_set_ne hne (by simpa only [hslots] using hlt)
    rw [hget]
    exact hfit.waiting_fit i hi hlt'
  · have hne : r.val ≠ q.at_hand.val := hv.read_ne_at_hand r rfl
    have hlt' : q.at_hand.val < (slotsIn q.slots).length := by rw [hah] at hlt; omega
    have hget : (slotsIn q'.slots)[q'.at_hand.val]'hlt = (slotsIn q.slots)[q.at_hand.val]'hlt' := by
      simp only [hslots, hah]
      exact List.getElem_set_ne hne (by simpa only [hslots, hah] using hlt)
    rw [hget]
    exact hfit.lent_fit hl hlt'

end LiveSlots

section UnconditionalDoesSo

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (interface.Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (rule : rules.Rule R)
  {numPorts numSlots : Nat} {n : Sizes}

/-- `DoesSo.noPort` preserves `RouterInv`. -/
theorem preserves_noPort {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s :=
  h

/-- `DoesSo.counts` preserves `RouterInv`. -/
theorem preserves_counts {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s :=
  h

/-- `DoesSo.addresses` preserves `RouterInv`. -/
theorem preserves_addresses {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s :=
  h

/-- `Router::free_read` preserves `RouterInv` unconditionally. -/
theorem preserves_free_read
    (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (hrun : router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after := by
  obtain ⟨waiting, free, hv, hfit⟩ := h.queue_valid
  cases hread : s.read_by_net with
  | none =>
    obtain ⟨q1, hfr1, hnone, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun at_ hc => by rw [hread] at hc; cases hc)
    have hafter : after = { s with queue := s.queue, read_by_net := none } := by
      have := Library.ok_inj (hrun.symm.trans hfr1)
      simpa only [hnone hread] using this
    rw [hafter]
    have hs_eq : ({ s with queue := s.queue, read_by_net := none } : router.Router Ports Routes Slots R) = s := by
      cases s
      simp only [router.Router.mk.injEq, true_and] at hread ⊢
      exact hread.symm
    rw [hs_eq]
    exact h
  | some r =>
    have hv' : Queue.Valid slotsIn s.queue (some r) waiting free := by rwa [hread] at hv
    have hfit' : LiveSlotsFit slotsIn s.queue s.is_lent (some r) waiting := by rwa [hread] at hfit
    obtain ⟨q', hgb, hlen', hv_after⟩ := Queue.valid_free_read hSlots s.queue r hv'
    obtain ⟨q1, hgb1, hslots1, _, _, _, hah1⟩ := Queue.give_back_spec hSlots s.queue r (hv'.read_lt r rfl)
    have hq1 : q' = q1 := Library.ok_inj (hgb.symm.trans hgb1)
    obtain ⟨q2, hfr2, _, hsome⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun at_ hc => by
        rw [hread] at hc
        obtain rfl := Option.some.inj hc
        exact ⟨q', hgb⟩)
    have hq2 : q2 = q' := Library.ok_inj ((hsome r hread).symm.trans hgb)
    have hafter : after = { s with queue := q', read_by_net := none } := by
      have := Library.ok_inj (hrun.symm.trans hfr2)
      simpa only [hq2] using this
    rw [hafter]
    refine
      { ports_len := h.ports_len
        ports_le := h.ports_le
        routes_le := h.routes_le
        slots_len := hlen'.trans h.slots_len
        ports_inv := h.ports_inv
        queue_valid := ⟨waiting, r.val :: free, hv_after,
          liveSlotsFit_give_back_read hv' hfit' (hq1 ▸ hslots1) (hq1 ▸ hah1)⟩ }

/-- `DoesSo.release` preserves `RouterInv` via `preserves_free_read`. -/
theorem preserves_release
    (hSlots : Keeps slotRoom slotsIn)
    {s after : router.Router Ports Routes Slots R} {steps : Nat}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (hrelEq : router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule (recording driver) s =
      router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s)
    (called : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule · s) after steps) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after := by
  have hnat : router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule (recording driver) s = ok after :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase
      portRoom routeRoom slotRoom rule (recording driver) s after).mpr ⟨steps, called (recording driver)⟩
  rw [hrelEq] at hnat
  exact preserves_free_read driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
    hSlots h hnat

include driver in
/-- `DoesSo.deviceMut` preserves `RouterInv`, given the at-index write-back
clause of `interface.at_mut`. -/
theorem preserves_deviceMut
    (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R}
    {p : Usize} {device : D} {steps : Nat}
    {lent : Option (Recorded D)}
    {back : Option (Recorded D) → router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (hAtVal : ∀ (sl : Slice (interface.Port (Recorded D)))
      (cur : Option (interface.Used (Recorded D)))
      (at_back : Option (interface.Used (Recorded D)) → Slice (interface.Port (Recorded D))),
      interface.at_mut sl p = ok (cur, at_back) →
      ∀ next : Option (interface.Used (Recorded D)),
        (at_back next).val[p.val]? =
          (sl.val[p.val]?).map fun port =>
            match port.used with
            | none => ⟨none⟩
            | some u => ⟨some (next.getD u)⟩)
    (called : Alone (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · s p)
      (lent, back) steps) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n
      (back (lent.map ({ · with device }))) := by
  have hnat : router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p =
      ok (lent, back) :=
    (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule (recording driver) s p
      (lent, back)).mpr ⟨steps, called (recording driver)⟩
  obtain ⟨sl, all_back, cur, at_back, _, hsl_val, hat_ok, hpmut, hpm_back⟩ :=
    Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => by
      obtain ⟨c, b, hok, _, hrest⟩ := Effect.Interface.at_mut_ok sl' p
      exact ⟨c, b, hok, fun o' => (hrest o').1⟩)
  obtain ⟨rback, hdm, hrback⟩ :=
    Effect.Router.device_mut_ok portRoom routeRoom slotRoom rule (recording driver) s p hpmut
  have hpair := Library.ok_pair_inj (hnat.symm.trans hdm)
  have hlent_eq : lent = cur.map (·.device) := hpair.1
  have hback_eq : back = rback := hpair.2
  have hcur_eq : cur = ((portsIn s.table.ports)[p.val]?).bind (·.used) := by
    obtain ⟨c1, b1, hok1, hc1, _⟩ := Effect.Interface.at_mut_ok sl p
    have hc := (Library.ok_pair_inj (hat_ok.symm.trans hok1)).1
    rw [hc, hc1, hsl_val]
  have hother_at : ∀ next j, j ≠ p.val → (at_back next).val[j]? = sl.val[j]? := by
    obtain ⟨c1, b1, hok1, _, hrest1⟩ := Effect.Interface.at_mut_ok sl p
    have hb := (Library.ok_pair_inj (hat_ok.symm.trans hok1)).2
    intro next j hne
    rw [hb]
    exact (hrest1 next).2.2 j hne
  have hval_at := hAtVal sl cur at_back hat_ok
  cases hcur : cur with
  | none =>
    have hnone : lent.map ({ · with device }) = none := by rw [hlent_eq, hcur]; rfl
    have heq : back (lent.map ({ · with device })) =
        { s with table := { s.table with ports := all_back (at_back none) } } := by
      rw [hback_eq, hnone]
      have h1 := hrback (Recorded.new device)
      rw [hcur] at h1
      simpa only [Option.map_none] using h1
    rw [heq]
    refine with_ports_set h (idx := p.val) (hpm_back none).2
      (fun j hne => by rw [(hpm_back none).1, hother_at none j hne, hsl_val]) ?_
    intro port hget
    rw [(hpm_back none).1, hval_at none, hsl_val] at hget
    cases horig : (portsIn s.table.ports)[p.val]? with
    | none => rw [horig] at hget; cases hget
    | some orig =>
      rw [horig, Option.map_some] at hget
      cases hused : orig.used with
      | none =>
        rw [hused] at hget
        obtain rfl := Option.some.inj hget
        exact portInv_none MTU
      | some u =>
        rw [horig, Option.bind_some, hused] at hcur_eq
        rw [hcur] at hcur_eq
        cases hcur_eq
  | some used =>
    let d' : Recorded D := { used.device with device }
    have hsome : lent.map ({ · with device }) = some d' := by rw [hlent_eq, hcur]; rfl
    have heq : back (lent.map ({ · with device })) =
        { s with table := { s.table with ports := all_back (at_back (some { used with device := d' })) } } := by
      rw [hback_eq, hsome]
      have h1 := hrback d'
      rw [hcur] at h1
      simpa only [Option.map_some] using h1
    rw [heq]
    let nextUsed : interface.Used (Recorded D) := { used with device := d' }
    refine with_ports_set h (idx := p.val) (hpm_back (some nextUsed)).2
      (fun j hne => by rw [(hpm_back (some nextUsed)).1, hother_at (some nextUsed) j hne, hsl_val]) ?_
    intro port hget
    rw [(hpm_back (some nextUsed)).1, hval_at (some nextUsed), hsl_val] at hget
    cases horig : (portsIn s.table.ports)[p.val]? with
    | none => rw [horig] at hget; cases hget
    | some orig =>
      rw [horig, Option.map_some] at hget
      cases hused : orig.used with
      | none =>
        rw [hused] at hget
        obtain rfl := Option.some.inj hget
        exact portInv_none MTU
      | some u =>
        rw [hused] at hget
        obtain rfl := Option.some.inj hget
        have hu_eq : u = used := by
          rw [horig, Option.bind_some, hused] at hcur_eq
          exact Option.some.inj (hcur_eq.symm.trans hcur)
        subst hu_eq
        have horig_inv : PortInv MTU ⟨some u⟩ := by
          have := h.ports_inv orig (List.mem_of_getElem? horig)
          cases orig
          simp only at hused
          subst hused
          exact this
        exact portInv_with_device horig_inv

end UnconditionalDoesSo

section Reachable

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (interface.Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (initSlots : Slots)
  (rule : rules.Rule R)

/-- Lane preservation obligations needed to close `RouterInv` across every
remaining `MadeSo` / `DoesSo` constructor. -/
structure StepPreserves (numPorts numSlots : Nat) (n : Sizes) : Prop where
  made_new : ∀ {ports routes program made taken},
    MadeSo driver portRoom routeRoom slotRoom portsIn routesIn initSlots rule
      ports routes program (some made) taken →
    Small n ports routes →
    ports.length = numPorts →
    (slotsIn initSlots).length = numSlots →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n made
  at_mut_val : ∀ (sl : Slice (interface.Port (Recorded D))) (p : Usize)
    (cur : Option (interface.Used (Recorded D)))
    (at_back : Option (interface.Used (Recorded D)) → Slice (interface.Port (Recorded D))),
    interface.at_mut sl p = ok (cur, at_back) →
    ∀ next : Option (interface.Used (Recorded D)),
      (at_back next).val[p.val]? =
        (sl.val[p.val]?).map fun port =>
          match port.used with
          | none => ⟨none⟩
          | some u => ⟨some (next.getD u)⟩
  release_eq_free_read : ∀ (s : router.Router Ports Routes Slots R),
    router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule (recording driver) s =
    router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s
  set_port : ∀ {s after : router.Router Ports Routes Slots R} {p : Usize} {new : NewPort D}
    {port : interface.Port (Recorded D)} {steps more : Nat} {res : Answer Unit},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    PortMade driver new (some port) steps →
    Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port) (res, after) more →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after
  set_ip_addrs : ∀ {s after : router.Router Ports Routes Slots R} {p : Usize}
    {addrs : Slice IpCidr} {steps : Nat} {res : Answer Unit},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs) (res, after) steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after
  set_routes : ∀ {s after : router.Router Ports Routes Slots R} {listed : Routes}
    {steps : Nat} {res : Answer Unit},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    (routesIn listed).length ≤ n.routes →
    Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed) (res, after) steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after
  set_rule : ∀ {s after : router.Router Ports Routes Slots R} {program : R} {steps : Nat},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after
  poll : ∀ {s after : router.Router Ports Routes Slots R} {now : Instant} {steps : Nat},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
      ok (after, steps) →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after
  receive : ∀ {s after : router.Router Ports Routes Slots R} {now : Instant}
    {packet : Option (Slice U8)} {steps : Nat},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule · s now) (packet, after) steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after
  no_room : ∀ {s : router.Router Ports Routes Slots R} {now : Instant}
    {packet : Slice U8} {steps : Nat}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule · s now packet.len) (none, back) steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n (back none)
  transmit : ∀ {s : router.Router Ports Routes Slots R} {now : Instant}
    {packet lent : Slice U8} {steps : Nat}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    lent.len = packet.len →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule · s now packet.len) (some lent, back) steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n (back (some packet))
  send : ∀ {s after : router.Router Ports Routes Slots R} {steps : Nat},
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule · s) after steps →
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after

/-- Every `DoesSo` step preserves `RouterInv`. -/
theorem preserves_doesSo
    (hPorts : Keeps portRoom portsIn)
    (hSlots : Keeps slotRoom slotsIn)
    {numPorts numSlots : Nat} {n : Sizes}
    (hp : StepPreserves driver portRoom routeRoom slotRoom portsIn routesIn slotsIn initSlots rule
      numPorts numSlots n)
    {s after : router.Router Ports Routes Slots R} {call : Call D R} {seen : Seen}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (hsmall : call.Small n)
    (hdoes : DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen after) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n after := by
  cases hdoes with
  | noPort _ => exact preserves_noPort portsIn routesIn slotsIn h
  | setPort made called => exact hp.set_port h made called
  | setIpAddrs called => exact hp.set_ip_addrs h called
  | setRoutes called => exact hp.set_routes h hsmall called
  | setRule called => exact hp.set_rule h called
  | deviceMut called =>
    exact preserves_deviceMut driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts h (fun sl cur at_back hok => hp.at_mut_val sl _ cur at_back hok) called
  | poll called _ => exact hp.poll h called
  | receive called => exact hp.receive h called
  | release called =>
    exact preserves_release driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hSlots h (hp.release_eq_free_read s) called
  | noRoom called => exact hp.no_room h called
  | transmit long called => exact hp.transmit h long called
  | send called => exact hp.send h called
  | counts _ => exact preserves_counts portsIn routesIn slotsIn h
  | addresses _ => exact preserves_addresses portsIn routesIn slotsIn h

/-- Every reachable state after `MadeSo` and `Runs` under `Small` and `Within`
satisfies `RouterInv`. -/
theorem preserves_runs
    (hPorts : Keeps portRoom portsIn)
    (hSlots : Keeps slotRoom slotsIn)
    {numPorts numSlots : Nat} {n : Sizes}
    (hp : StepPreserves driver portRoom routeRoom slotRoom portsIn routesIn slotsIn initSlots rule
      numPorts numSlots n)
    {s last : router.Router Ports Routes Slots R} {run : List (Call D R × Seen)}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (hwithin : Within n run)
    (hruns : Runs (native driver portRoom routeRoom slotRoom portsIn routesIn initSlots rule) s run last) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n last := by
  match hruns with
  | .none _ => exact h
  | .next does rest =>
    have hhead := hwithin _ (List.mem_cons_self ..)
    have hmid := preserves_doesSo driver portRoom routeRoom slotRoom portsIn routesIn slotsIn
      initSlots rule hPorts hSlots hp h hhead.1 does
    exact preserves_runs hPorts hSlots hp hmid
      (fun step hmem => hwithin step (List.mem_cons_of_mem _ hmem)) rest

/-- Every state reachable from `MadeSo` via `Runs` satisfies `RouterInv`. -/
theorem reachable_inv
    (hPorts : Keeps portRoom portsIn)
    (hSlots : Keeps slotRoom slotsIn)
    {ports : List (NewPort D)} {routes : List RouteBy} {program : R}
    {made last : router.Router Ports Routes Slots R} {taken : Nat}
    {run : List (Call D R × Seen)} {n : Sizes}
    (hp : StepPreserves driver portRoom routeRoom slotRoom portsIn routesIn slotsIn initSlots rule
      ports.length (slotsIn initSlots).length n)
    (hsmall : Small n ports routes)
    (hwithin : Within n run)
    (hmade : MadeSo driver portRoom routeRoom slotRoom portsIn routesIn initSlots rule
      ports routes program (some made) taken)
    (hruns : Runs (native driver portRoom routeRoom slotRoom portsIn routesIn initSlots rule)
      made run last) :
    RouterInv portsIn routesIn slotsIn ports.length (slotsIn initSlots).length n last :=
  preserves_runs driver portRoom routeRoom slotRoom portsIn routesIn slotsIn initSlots rule
    hPorts hSlots hp (hp.made_new hmade hsmall rfl rfl) hwithin hruns

end Reachable

end RouterInv

end RouterProofs.Top
