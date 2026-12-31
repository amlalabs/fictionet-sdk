import FictionetRouterCounted.router_Router_may_ask
import FictionetRouterCounted.router_Router_no_source6
import FictionetRouterCounted.router_Router_unanswered
import FictionetRouterCounted.router_Router_is_for_many
import FictionetRouterCounted.router_Router_better_hop
import FictionetRouterCounted.router_Router_report
import FictionetRouterCounted.router_Router_change
import FictionetRouterCounted.router_Router_ask_received
import FictionetRouterCounted.router_Router_ask_routed
import FictionetRouterCounted.router_Router_judge
import FictionetRouterCounted.router_Router_go_a_hop
import FictionetRouterCounted.router_Router_go
import FictionetRouterCounted.router_Router_leave
import FictionetRouterCounted.router_Router_leave_and_tell
import FictionetRouterCounted.router_Router_send_made
import FictionetRouterCounted.router_Router_pass_made
import FictionetRouterCounted.router_Router_pass
import FictionetRouterCounted.router_Router_fail
import FictionetRouterCounted.router_Router_end_waits_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Step bounds for forwarding, rule queries, and failure helpers of `router.rs`

Counted bounds for `may_ask`, `unanswered`, `is_for_many`, `better_hop`,
`report`, `change`, `ask_received`, `ask_routed`, `judge`, `go_a_hop`, `leave`,
`leave_and_tell`, `send_made`, `pass_made`, `pass`, `fail`, and `end_waits`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

theorem router.Router.may_ask.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    (hop : fictionet_core.addresses.Address) {Kask : Nat}
    (hask : ∀ used : interface.Used D, Bounded (interface.Used.may_ask used hop) Kask) :
    Bounded (router.Router.may_ask portRoom routeRoom slotRoom rule dev self port hop)
      (1 + table.Table.port.cost + Kask) := by
  unfold router.Router.may_ask
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.port.bounded portRoom routeRoom self.table port)
    (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used => exact (hask used).mono (by omega)

theorem router.Router.no_source6.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) {Kns : Nat}
    (hns : ∀ used : interface.Used D, Bounded (interface.Used.no_source6 used) Kns) :
    Bounded (router.Router.no_source6 portRoom routeRoom slotRoom rule dev self port)
      (1 + table.Table.port.cost + Kns) := by
  unfold router.Router.no_source6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.port.bounded portRoom routeRoom self.table port)
    (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used => exact (hns used).mono (by omega)

theorem router.Router.unanswered.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) (ms : U64) {Kun : Nat}
    (hun : ∀ used : interface.Used D, Bounded (interface.Used.unanswered used ms) Kun) :
    Bounded (router.Router.unanswered portRoom routeRoom slotRoom rule dev self port ms)
      (1 + table.Table.port_mut.cost + Kun) := by
  unfold router.Router.unanswered
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self.table port)
    (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, _⟩ := pair
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used => exact Bounded.bind_sub (hun used) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.is_for_many.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {Kread Kmany : Nat}
    (hread : ∀ s : Slice U8, Bounded (header.read s) Kread)
    (hmany : ∀ seen, Bounded (table.Table.is_for_many portRoom routeRoom self.table seen) Kmany) :
    Bounded (router.Router.is_for_many portRoom routeRoom slotRoom rule dev self)
      (1 + queue.Queue.impl.at_hand.cost + memory.Slot.impl.octets.cost + Kread + Kmany) := by
  unfold router.Router.is_for_many
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub (memory.Slot.impl.octets.bounded s) (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hread s1) (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some seen => exact (hmany seen).mono (by omega)

theorem router.Router.better_hop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hop : rules.Hop)
    {Kread Kbet : Nat}
    (hread : ∀ s : Slice U8, Bounded (header.read s) Kread)
    (hbet : ∀ seen, Bounded (table.Table.better_hop portRoom routeRoom self.table «from» seen hop) Kbet) :
    Bounded (router.Router.better_hop portRoom routeRoom slotRoom rule dev self «from» hop)
      (1 + queue.Queue.impl.at_hand.cost + memory.Slot.impl.octets.cost + Kread + Kbet) := by
  unfold router.Router.better_hop
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub (memory.Slot.impl.octets.bounded s) (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hread s1) (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some seen => exact (hbet seen).mono (by omega)

theorem router.Router.report.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin)
    (rep : message.Report) (out : Array U8 1280#usize) {Kread Krep : Nat}
    (hread : ∀ s : Slice U8, Bounded (header.read s) Kread)
    (hrep : ∀ seen, Bounded (table.Table.report portRoom routeRoom self.table «from» seen rep MTU out) Krep) :
    Bounded (router.Router.report portRoom routeRoom slotRoom rule dev self «from» rep out)
      (1 + queue.Queue.impl.at_hand.cost + memory.Slot.impl.octets.cost + Kread + Krep) := by
  unfold router.Router.report
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  cases s.is_silent with
  | true =>
    simp only [↓reduceIte]
    exact Bounded.pure_le _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub (memory.Slot.impl.octets.bounded s) (fun s1 _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hread s1) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some seen => exact Bounded.bind_sub (hrep seen) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.change.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (flow : flows.Flow) {Kread Ktold Kflow : Nat}
    (hread : ∀ s : Slice U8, Bounded (header.read s) Kread)
    (htold : ∀ seen, Bounded (table.Table.may_be_told portRoom routeRoom self.table seen) Ktold)
    (hflow : ∀ sl : memory.Slot MTU, Bounded (memory.Slot.set_flow sl flow) Kflow) :
    Bounded (router.Router.change portRoom routeRoom slotRoom rule dev self flow)
      (1 + queue.Queue.impl.at_hand.cost + memory.Slot.impl.octets.cost + Kread + Ktold +
        queue.Queue.at_hand_mut.cost + Kflow) := by
  unfold router.Router.change
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub (memory.Slot.impl.octets.bounded s) (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hread s1) (fun o _ _ => ?_) (by omega)
  refine Bounded.bind_sub (K₁ := Ktold) ?_ (fun mb _ _ => ?_) (by omega)
  · cases o with
    | none => exact Bounded.pure_le _ _
    | some s2 => exact htold s2
  refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair _ _ => ?_) (by omega)
  obtain ⟨slot, _⟩ := pair
  exact Bounded.bind_sub (hflow _) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.ask_received.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {Kchg : Nat}
    (hchg : ∀ r1 flow, Bounded (router.Router.change portRoom routeRoom slotRoom rule dev
      { self with rule := r1 } flow) Kchg) :
    Bounded (router.Router.ask_received portRoom routeRoom slotRoom rule dev self)
      (2 + queue.Queue.impl.at_hand.cost + view.Packet.of.cost + view.Packet.impl.changed.cost + Kchg) := by
  unfold router.Router.ask_received
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub (view.Packet.of.bounded s) (fun pkt _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun triple _ => ?_) (by omega)
  obtain ⟨r, t, pkt1⟩ := triple
  refine Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  | Continue _ =>
    refine Bounded.bind_sub (view.Packet.impl.changed.bounded pkt1) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some flow => exact (hchg t flow).mono (by omega)

theorem router.Router.ask_routed.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (hop : rules.Hop) {Kchg : Nat}
    (hchg : ∀ r1 flow, Bounded (router.Router.change portRoom routeRoom slotRoom rule dev
      { self with rule := r1 } flow) Kchg) :
    Bounded (router.Router.ask_routed portRoom routeRoom slotRoom rule dev self hop)
      (2 + queue.Queue.impl.at_hand.cost + view.Packet.of.cost + view.Packet.impl.changed.cost + Kchg) := by
  unfold router.Router.ask_routed
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub (view.Packet.of.bounded s) (fun pkt _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun quad _ => ?_) (by omega)
  obtain ⟨r, t, pkt1, hop1⟩ := quad
  refine Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  | Continue _ =>
    refine Bounded.bind_sub (view.Packet.impl.changed.bounded pkt1) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some flow => exact Bounded.bind_sub (hchg t flow) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.judge.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (isMade : Bool)
    {Krec Kread Kfind Krout Kset : Nat}
    (hrec : Bounded (router.Router.ask_received portRoom routeRoom slotRoom rule dev self) Krec)
    (hread : ∀ s : Slice U8, Bounded (header.read s) Kread)
    (hfind : ∀ (s1 : router.Router Ports Routes Slots R) orig seen,
      Bounded (table.Table.find portRoom routeRoom s1.table orig isMade seen) Kfind)
    (hrout : ∀ (s1 : router.Router Ports Routes Slots R) hop,
      Bounded (router.Router.ask_routed portRoom routeRoom slotRoom rule dev s1 hop) Krout)
    (hset : ∀ (s2 : router.Router Ports Routes Slots R) orig seen found hop,
      Bounded (table.Table.settle portRoom routeRoom s2.table orig isMade seen found hop) Kset) :
    Bounded (router.Router.judge portRoom routeRoom slotRoom rule dev self isMade)
      (1 + 3 * queue.Queue.impl.at_hand.cost + 2 * memory.Slot.impl.octets.cost +
        Krec + 2 * Kread + Kfind + Krout + Kset + router.refused.cost) := by
  unfold router.Router.judge
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub hrec (fun pair _ _ => ?_) (by omega)
  obtain ⟨r, self1⟩ := pair
  cases r with
  | Err ref =>
    exact Bounded.bind_sub (router.refused.bounded ref) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | Ok _ =>
    refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self1.queue) (fun s1 _ _ => ?_) (by omega)
    refine Bounded.bind_sub (memory.Slot.impl.octets.bounded s1) (fun s2 _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hread s2) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some seen1 =>
      refine Bounded.bind_sub (hfind self1 s.origin seen1) (fun r1 _ _ => ?_) (by omega)
      cases r1 with
      | Err _ => exact Bounded.pure_le _ _
      | Ok found =>
        refine Bounded.bind_sub (hrout self1 found.hop) (fun triple _ _ => ?_) (by omega)
        obtain ⟨r2, self2, hop⟩ := triple
        cases r2 with
        | Err ref =>
          exact Bounded.bind_sub (router.refused.bounded ref) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
        | Ok _ =>
          refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self2.queue) (fun s4 _ _ => ?_) (by omega)
          refine Bounded.bind_sub (memory.Slot.impl.octets.bounded s4) (fun s5 _ _ => ?_) (by omega)
          refine Bounded.bind_sub (hread s5) (fun o1 _ _ => ?_) (by omega)
          cases o1 with
          | none => exact Bounded.pure_le _ _
          | some seen2 =>
            exact Bounded.bind_sub (hset self2 s.origin seen2 found hop)
              (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.go_a_hop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hop : rules.Hop)
    {Kopts Kseal : Nat}
    (hopts : ∀ s1, Bounded (table.Table.write_options portRoom routeRoom self.table s1 «from» hop) Kopts)
    (hseal : ∀ s1, Bounded (cuts.seal s1) Kseal) :
    Bounded (router.Router.go_a_hop portRoom routeRoom slotRoom rule dev self «from» hop)
      (1 + queue.Queue.at_hand_mut.cost + memory.Slot.octets_mut.cost +
        header.ipv4_header_len.cost + Kopts + Kseal) := by
  unfold router.Router.go_a_hop
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair _ _ => ?_) (by omega)
  obtain ⟨s, _⟩ := pair
  refine Bounded.bind_sub (memory.Slot.octets_mut.bounded s) (fun pair1 _ _ => ?_) (by omega)
  obtain ⟨octets, _⟩ := pair1
  refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
  bound_ite
  · exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  · refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.bind_lift fun octets1 _ => ?_
    refine Bounded.bind_sub (header.ipv4_header_len.bounded octets1) (fun len _ _ => ?_) (by omega)
    refine Bounded.bind_sub (K₁ := Kopts) ?_ (fun octets2 _ _ => ?_) (by omega)
    · bound_ite
      · refine Bounded.bind_lift fun pair2 _ => ?_
        obtain ⟨s1, _⟩ := pair2
        exact Bounded.bind_sub (hopts s1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      · exact Bounded.pure_le _ _
    · refine Bounded.bind_lift fun pair3 _ => ?_
      obtain ⟨s1, _⟩ := pair3
      exact Bounded.bind_sub (hseal s1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.go.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (held : memory.Held) (at_once : Bool)
    {Kent Kfrom KwaitFor Kwait : Nat}
    (hent : ∀ s1, Bounded (router.Router.enter portRoom routeRoom slotRoom rule dev s1) Kent)
    (hfrom : ∀ allowFresh s1 at_, Bounded (router.Router.send_from portRoom routeRoom slotRoom rule dev s1 at_ held allowFresh) Kfrom)
    (hwaitFor : ∀ s1 port asked, Bounded (router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev s1 port asked) KwaitFor)
    (hwait : ∀ s1 port, Bounded (router.Router.send_waiting portRoom routeRoom slotRoom rule dev s1 port) Kwait) :
    Bounded (router.Router.go portRoom routeRoom slotRoom rule dev self held at_once)
      (1 + queue.Queue.at_hand_mut.cost + router.Router.turn.cost +
        2 * Kfrom + KwaitFor + queue.Queue.impl.at_hand.cost + table.Table.count.cost +
        Kent + Kwait + router.Router.may_go.cost) := by
  unfold router.Router.go
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair _ _ => ?_) (by omega)
  obtain ⟨s, back⟩ := pair
  cases held.hop with
  | Host => exact (hent { self with queue := back { s with held } }).mono (by omega)
  | Port port _ =>
    let q := back { s with held }
    refine Bounded.bind_sub (router.Router.turn.bounded portRoom routeRoom slotRoom rule dev
      { self with queue := q } port at_once) (fun t _ _ => ?_) (by omega)
    cases t with
    | Now =>
      refine Bounded.bind_sub (hfrom false { self with queue := q } q.at_hand) (fun pair1 _ _ => ?_) (by omega)
      obtain ⟨s1, self1⟩ := pair1
      cases s1 with
      | Ended «end» =>
        cases held.is_made with
        | true =>
          simp only [↓reduceIte]
          exact Bounded.pure_le _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self1.queue)
            (fun s2 _ _ => ?_) (by omega)
          exact Bounded.bind_sub (table.Table.count.bounded portRoom routeRoom self1.table s2.origin «end»)
            (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | Waits => exact (hent self1).mono (by omega)
      | Ask =>
        refine Bounded.bind_sub (hwaitFor self1 port true) (fun pair2 _ _ => ?_) (by omega)
        obtain ⟨b, self2⟩ := pair2
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hent self2).mono (by omega)
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (hfrom true self2 self2.queue.at_hand) (fun pair3 _ _ => ?_) (by omega)
          obtain ⟨s2, self3⟩ := pair3
          cases s2 with
          | Ended «end» =>
            cases held.is_made with
            | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self3.queue)
                (fun s3 _ _ => ?_) (by omega)
              exact Bounded.bind_sub (table.Table.count.bounded portRoom routeRoom self3.table s3.origin «end»)
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          | Waits | Ask | Blocked => exact (hent self3).mono (by omega)
      | Blocked => exact (hent self1).mono (by omega)
    | AfterOthers =>
      refine Bounded.bind_sub (hent { self with queue := q }) (fun self1 _ _ => ?_) (by omega)
      exact (hwait self1 port).mono (by omega)
    | Later =>
      refine Bounded.bind_sub (hent { self with queue := q }) (fun self1 _ _ => ?_) (by omega)
      exact (router.Router.may_go.bounded portRoom routeRoom slotRoom rule dev self1 port).mono (by omega)

theorem router.Router.go.work_le_false {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (held : memory.Held) {Kent : Nat}
    (hent : ∀ s1, Bounded (router.Router.enter portRoom routeRoom slotRoom rule dev s1) Kent) :
    Bounded (router.Router.go portRoom routeRoom slotRoom rule dev self held false)
      (1 + queue.Queue.at_hand_mut.cost + router.Router.turn.cost + Kent + router.Router.may_go.cost) := by
  unfold router.Router.go
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair _ _ => ?_) (by omega)
  obtain ⟨s, back⟩ := pair
  cases held.hop with
  | Host => exact (hent { self with queue := back { s with held } }).mono (by omega)
  | Port port _ =>
    let q := back { s with held }
    have hturn : ∀ t c, (router.Router.turn portRoom routeRoom slotRoom rule dev
        { self with queue := q } port false).run = ok (t, c) → t = router.Turn.Later := by
      intro t c hr
      have hnat := (router.Router.turn.erase portRoom routeRoom slotRoom rule dev
        { self with queue := q } port false t).2 ⟨c, hr⟩
      unfold fictionet_router.router.Router.turn at hnat
      obtain ⟨o, _, hnat⟩ := Counted.bind_ok_inv hnat
      cases o with
      | none => exact (ok.injEq.mp hnat).symm
      | some used =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnat
        exact (ok.injEq.mp hnat).symm
    refine Bounded.bind_sub (router.Router.turn.bounded portRoom routeRoom slotRoom rule dev
      { self with queue := q } port false) (fun t c hr => ?_) (by omega)
    rw [hturn t c hr]
    dsimp only
    refine Bounded.bind_sub (hent { self with queue := q }) (fun self1 _ _ => ?_) (by omega)
    exact (router.Router.may_go.bounded portRoom routeRoom slotRoom rule dev self1 port).mono (by omega)

theorem router.Router.leave.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (held : memory.Held)
    (at_once : Bool) {KgoHop Kgo : Nat}
    (hgoHop : Bounded (router.Router.go_a_hop portRoom routeRoom slotRoom rule dev self «from» held.hop) KgoHop)
    (hgo : ∀ s1, Bounded (router.Router.go portRoom routeRoom slotRoom rule dev s1 held at_once) Kgo) :
    Bounded (router.Router.leave portRoom routeRoom slotRoom rule dev self «from» held at_once)
      (1 + KgoHop + Kgo) := by
  unfold router.Router.leave
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (K₁ := 0) ?_ (fun b _ _ => ?_) (by omega)
  · cases «from» <;> try exact Bounded.pure _
    cases held.hop <;> exact Bounded.pure _
  · refine Bounded.bind_sub (K₁ := KgoHop) ?_ (fun s1 _ _ => ?_) (by omega)
    · cases b with
      | true =>
        simp only [↓reduceIte]
        exact hgoHop
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bounded.pure_le _ _
    · exact (hgo s1).mono (by omega)

theorem router.Router.send_made.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (at_once : Bool) {Kjudge Kgo : Nat}
    (hjudge : ∀ q, Bounded (router.Router.judge portRoom routeRoom slotRoom rule dev { self with queue := q } true) Kjudge)
    (hgo : ∀ s1 held, Bounded (router.Router.go portRoom routeRoom slotRoom rule dev s1 held at_once) Kgo) :
    Bounded (router.Router.send_made portRoom routeRoom slotRoom rule dev self at_once)
      (1 + queue.Queue.at_hand_mut.cost + Kjudge + Kgo) := by
  unfold router.Router.send_made
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair _ _ => ?_) (by omega)
  obtain ⟨s, back⟩ := pair
  refine Bounded.bind_sub (hjudge (back { s with time := self.table.now })) (fun pair1 _ _ => ?_) (by omega)
  obtain ⟨f, s1⟩ := pair1
  cases f with
  | Answer _ | Tell _ _ | Drop _ => exact Bounded.pure_le _ _
  | Pass held => exact (hgo s1 held).mono (by omega)

theorem router.Router.pass_made.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (octets : Slice U8)
    (at_once : Bool) {Kfill Ksm : Nat}
    (hfill : ∀ sl : memory.Slot MTU, Bounded (memory.Slot.fill sl octets) Kfill)
    (hsm : ∀ q, Bounded (router.Router.send_made portRoom routeRoom slotRoom rule dev
      { self with queue := q } at_once) Ksm) :
    Bounded (router.Router.pass_made portRoom routeRoom slotRoom rule dev self «from» octets at_once)
      (1 + queue.Queue.at_hand_mut.cost + Kfill + Ksm) := by
  unfold router.Router.pass_made
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair _ _ => ?_) (by omega)
  obtain ⟨slot, back⟩ := pair
  refine Bounded.bind_sub (hfill slot) (fun slot1 _ _ => ?_) (by omega)
  exact (hsm (back { slot1 with origin := «from» })).mono (by omega)

theorem router.Router.leave_and_tell.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (held : memory.Held)
    (better : message.Neighbor) (at_once : Bool) {Krep Kleave Kpm : Nat}
    (hrep : Bounded (router.Router.report portRoom routeRoom slotRoom rule dev self «from»
      (message.Report.Redirect better) message.NOTHING) Krep)
    (hleave : ∀ s1, Bounded (router.Router.leave portRoom routeRoom slotRoom rule dev s1 «from» held at_once) Kleave)
    (hpm : ∀ s2 octets, Bounded (router.Router.pass_made portRoom routeRoom slotRoom rule dev s2 «from» octets at_once) Kpm) :
    Bounded (router.Router.leave_and_tell portRoom routeRoom slotRoom rule dev self «from» held better at_once)
      (1 + Krep + Kleave + Kpm) := by
  unfold router.Router.leave_and_tell
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hrep (fun triple _ _ => ?_) (by omega)
  obtain ⟨told, s1, out⟩ := triple
  refine Bounded.bind_sub (hleave s1) (fun s2 _ _ => ?_) (by omega)
  cases told with
  | none => exact Bounded.pure_le _ _
  | some len =>
    refine Bounded.bind_lift fun s _ => ?_
    exact (hpm s2 s).mono (by omega)

theorem router.Router.fail.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (place : queue.Place) (wasAsked : Bool)
    {Kread Krep Kpm : Nat}
    (hread : ∀ s : Slice U8, Bounded (header.read s) Kread)
    (hrep : ∀ orig seen, Bounded (table.Table.report portRoom routeRoom self.table orig seen
      message.Report.NoAnswer MTU message.NOTHING) Krep)
    (hpm : ∀ s1 orig octets, Bounded (router.Router.pass_made portRoom routeRoom slotRoom rule dev s1 orig octets false) Kpm) :
    Bounded (router.Router.fail portRoom routeRoom slotRoom rule dev self place wasAsked)
      (1 + queue.Queue.slot.cost + memory.Slot.impl.octets.cost + Kread + Krep +
        router.Router.drop_for.cost + Kpm) := by
  unfold router.Router.fail
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom self.queue place.at) (fun slot _ _ => ?_) (by omega)
  refine Bounded.bind_sub (memory.Slot.impl.octets.bounded slot) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hread s) (fun o _ _ => ?_) (by omega)
  refine Bounded.bind_sub (K₁ := Krep) ?_ (fun triple _ _ => ?_) (by omega)
  · cases o with
    | none => exact Bounded.pure_le _ _
    | some s1 =>
      dsimp only
      bound_ite
      · exact Bounded.bind_sub (hrep slot.origin s1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      · exact Bounded.pure_le _ _
  · obtain ⟨t, out, told⟩ := triple
    refine Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
      { self with table := t } place table.End.NoAnswer) (fun pair _ _ => ?_) (by omega)
    obtain ⟨next, s1⟩ := pair
    cases told with
    | none => exact Bounded.pure_le _ _
    | some len =>
      refine Bounded.bind_lift fun s1' _ => ?_
      exact Bounded.bind_sub (hpm s1 slot.origin s1') (fun _ _ _ => Bounded.pure_le _ _) (by omega)

/-- Extra cost per round of `end_waits_loop` beyond `fail`. -/
noncomputable abbrev endWaitsExtraCost : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + router.leaves_by.cost +
    table.leads_to.cost + queue.Queue.after.cost

theorem router.Router.end_waits_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R)
    (port : Usize) (lost : fictionet_core.addresses.Address) (wasAsked : Bool) (steps : Usize)
    {S Kfail : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hfail : ∀ s place, Bounded (router.Router.fail portRoom routeRoom slotRoom rule dev s place wasAsked) Kfail) :
    Bounded (router.Router.end_waits_loop portRoom routeRoom slotRoom rule dev next self port lost wasAsked steps)
      ((S - steps.val) * (Kfail + endWaitsExtraCost) + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.end_waits_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom self.queue) (fun i c hrun => ?_) (by omega)
      have hi : i.val ≤ S := hlen self i c hrun
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        have IH : ∀ n1 s1, Bounded (router.Router.end_waits_loop portRoom routeRoom slotRoom rule dev
            n1 s1 port lost wasAsked nxt)
            ((S - nxt.val) * (Kfail + endWaitsExtraCost) + (1 + queue.Queue.len.cost)) :=
          fun n1 s1 => ih _ (by omega) n1 s1 nxt rfl
        refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom self.queue place.at)
          (fun sl _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold endWaitsExtraCost; omega)
        refine Bounded.bind_sub (router.leaves_by.bounded sl.held.hop port)
          (fun b _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold endWaitsExtraCost; omega)
        refine Bounded.bind_sub (K₁ := table.leads_to.cost + Kfail + queue.Queue.after.cost)
          ?_ (fun pair _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold endWaitsExtraCost; omega)
        · bound_ite
          · refine Bounded.bind_sub (table.leads_to.bounded sl.held.hop lost) (fun b1 _ _ => ?_) (by omega)
            cases b1 with
            | true =>
              simp only [↓reduceIte]
              exact Bounded.bind_sub (hfail self place) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact Bounded.bind_sub (queue.Queue.after.bounded slotRoom self.queue place)
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          · exact Bounded.bind_sub (queue.Queue.after.bounded slotRoom self.queue place)
              (fun _ _ _ => Bounded.pure_le _ _) (by omega)
        · obtain ⟨self1, next1⟩ := pair
          refine Bounded.lift_known hnxt ?_
          exact (IH next1 self1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold endWaitsExtraCost; omega)
      · exact Bounded.pure_le _ _

theorem router.Router.end_waits.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    (lost : fictionet_core.addresses.Address)
    (reason : fictionet_interface_packets.UnreachableReason) {S Kmay Kfail : Nat}
    (hmay : Bounded (router.Router.may_ask portRoom routeRoom slotRoom rule dev self port lost) Kmay)
    (hns : Bounded (router.Router.no_source6 portRoom routeRoom slotRoom rule dev self port) Kmay)
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hfail : ∀ s place wa, Bounded (router.Router.fail portRoom routeRoom slotRoom rule dev s place wa) Kfail) :
    Bounded (router.Router.end_waits portRoom routeRoom slotRoom rule dev self port lost reason)
      (1 + Kmay + queue.Queue.impl.first.cost + S * (Kfail + endWaitsExtraCost) + (1 + queue.Queue.len.cost)) := by
  unfold router.Router.end_waits
  refine Bounded.bind_tick_sub ?_ (by omega)
  have hwa : Bounded
      (match reason with
       | .NoAnswer => router.Router.may_ask portRoom routeRoom slotRoom rule dev self port lost
       | .NoSource => router.Router.no_source6 portRoom routeRoom slotRoom rule dev self port
       | .PlaceNeeded => pure false) Kmay := by
    cases reason with
    | NoAnswer => exact hmay
    | NoSource => exact hns
    | PlaceNeeded => exact Bounded.pure_le _ _
  refine Bounded.bind_sub hwa (fun wa _ _ => ?_) (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom self.queue) (fun next _ _ => ?_) (by omega)
  exact (router.Router.end_waits_loop.work_le portRoom routeRoom slotRoom rule dev next self port lost wa 0#usize
    hlen (fun s p => hfail s p wa)).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

theorem router.Router.pass.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (at_once : Bool)
    {Kjudge Kbet Kleave Klt Ksm Krep Kpm Kecho : Nat}
    (hjudge : Bounded (router.Router.judge portRoom routeRoom slotRoom rule dev self false) Kjudge)
    (hbet : ∀ s1 orig hop, Bounded (router.Router.better_hop portRoom routeRoom slotRoom rule dev s1 orig hop) Kbet)
    (hleave : ∀ s1 orig held, Bounded (router.Router.leave portRoom routeRoom slotRoom rule dev s1 orig held at_once) Kleave)
    (hlt : ∀ s1 orig held better,
      Bounded (router.Router.leave_and_tell portRoom routeRoom slotRoom rule dev s1 orig held better at_once) Klt)
    (hecho : ∀ s2 me id, Bounded (message.answer_echo s2 me id) Kecho)
    (hsm : ∀ s1, Bounded (router.Router.send_made portRoom routeRoom slotRoom rule dev s1 at_once) Ksm)
    (hrep : ∀ s1 orig rep, Bounded (router.Router.report portRoom routeRoom slotRoom rule dev s1 orig rep message.NOTHING) Krep)
    (hpm : ∀ s2 orig octets, Bounded (router.Router.pass_made portRoom routeRoom slotRoom rule dev s2 orig octets at_once) Kpm) :
    Bounded (router.Router.pass portRoom routeRoom slotRoom rule dev self at_once)
      (1 + queue.Queue.impl.at_hand.cost + Kjudge +
        Kbet + Kleave + Klt +
        queue.Queue.at_hand_mut.cost + memory.Slot.octets_mut.cost + Kecho + Ksm +
        table.Table.count.cost + Krep + Kpm) := by
  unfold router.Router.pass
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun s _ _ => ?_) (by omega)
  refine Bounded.bind_sub hjudge (fun pair _ _ => ?_) (by omega)
  obtain ⟨f, self1⟩ := pair
  cases f with
  | Pass held =>
    refine Bounded.bind_sub (hbet self1 s.origin held.hop) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact (hleave self1 s.origin held).mono (by omega)
    | some better => exact (hlt self1 s.origin held better).mono (by omega)
  | Answer me =>
    refine Bounded.bind_lift fun id _ => ?_
    refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self1.queue) (fun pair1 _ _ => ?_) (by omega)
    obtain ⟨s1, _⟩ := pair1
    refine Bounded.bind_sub (memory.Slot.octets_mut.bounded s1) (fun pair2 _ _ => ?_) (by omega)
    obtain ⟨s2, _⟩ := pair2
    refine Bounded.bind_sub (hecho s2 me id) (fun _ _ _ => ?_) (by omega)
    exact (hsm _).mono (by omega)
  | Tell «end» rep =>
    refine Bounded.bind_sub (table.Table.count.bounded portRoom routeRoom self1.table s.origin «end»)
      (fun t _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hrep { self1 with table := t } s.origin rep) (fun triple _ _ => ?_) (by omega)
    obtain ⟨o, self2, out⟩ := triple
    cases o with
    | none => exact Bounded.pure_le _ _
    | some len =>
      refine Bounded.bind_lift fun s1 _ => ?_
      exact (hpm self2 s.origin s1).mono (by omega)
  | Drop «end» =>
    exact Bounded.bind_sub (table.Table.count.bounded portRoom routeRoom self1.table s.origin «end»)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)

end fictionet_router.Counted
