import FictionetRouterCounted.router_Router_poll_loop0
import FictionetRouterCounted.router_Router_take_all_loop
import FictionetRouterCounted.router_Router_take
import FictionetRouterCounted.router_Router_may_go
import FictionetRouterCounted.router_Router_receive_frame
import FictionetRouterCounted.router_Router_serve
import FictionetRouterCounted.router_Router_send_waiting
import FictionetRouterCounted.router_Router_send_waiting_for_loop
import FictionetRouterCounted.router_Router_enter
import FictionetRouterCounted.router_Router_judge
import FictionetRouterCounted.router_Router_pass
import RouterProofs.Work.Router
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Step bounds for `router::Router::poll` and forwarding loops

Counted bounds for `receive_frame`, `take`, `take_all`, `send_waiting`,
`serve`, `enter`, `poll_loop0`, `poll_loop1`, `poll_loop2`, and `poll`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

theorem router.Router.enter.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {Kroom : Nat}
    (hroom : ∀ from_, Bounded (router.Router.make_room portRoom routeRoom slotRoom rule dev self from_) Kroom) :
    Bounded (router.Router.enter portRoom routeRoom slotRoom rule dev self)
      (1 + queue.Queue.impl.at_hand.cost + Kroom + queue.Queue.append.cost +
        table.Table.one_waits.cost) := by
  unfold router.Router.enter
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.at_hand.bounded slotRoom self.queue) (fun sl _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hroom sl.origin) (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, self1⟩ := pair
  cases o with
  | none => exact Bounded.pure_le _ _
  | some at_ =>
    refine Bounded.bind_sub (queue.Queue.append.bounded slotRoom self1.queue at_) (fun q _ _ => ?_) (by omega)
    exact Bounded.bind_sub (table.Table.one_waits.bounded portRoom routeRoom self1.table sl.origin)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.receive_frame.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) {L Klink Kkeep : Nat}
    (hdev : ∀ (used : interface.Used D) o1 d1,
      dev.receive used.device self.table.now = ok (o1, d1) →
      ∀ bytes, o1 = some bytes → bytes.length ≤ L)
    (hlink : ∀ (used : interface.Used D) ms (bytes : Slice U8),
      bytes.length ≤ L →
      Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        used.link ms { bytes }) Klink)
    (hkeep : ∀ (sl : memory.Slot MTU)
      (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_frames.Device),
      Bounded (router.keep sl a) Kkeep) :
    Bounded (router.Router.receive_frame portRoom routeRoom slotRoom rule dev self port)
      (3 + table.Table.now_ms.cost + table.Table.port_mut.cost + queue.Queue.at_hand_mut.cost +
        Klink + Kkeep + memory.Slot.begin.cost) := by
  unfold router.Router.receive_frame
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.now_ms.bounded portRoom routeRoom self.table) (fun ms _ _ => ?_) (by omega)
  refine Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self.table port) (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, _⟩ := pair
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used =>
    refine Bounded.bind_storage_sub (fun pair1 hpair1 => ?_) (by omega)
    obtain ⟨o1, d1⟩ := pair1
    cases o1 with
    | none => exact Bounded.pure_le _ _
    | some bytes =>
      have hlen : bytes.length ≤ L := hdev used (some bytes) d1 hpair1 bytes rfl
      refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue) (fun pair2 _ _ => ?_) (by omega)
      obtain ⟨sl, _⟩ := pair2
      refine Bounded.bind_sub (hlink used ms bytes hlen) (fun pair3 _ _ => ?_) (by omega)
      obtain ⟨a, _⟩ := pair3
      refine Bounded.bind_sub (hkeep sl a) (fun pair4 _ _ => ?_) (by omega)
      obtain ⟨_, sl1⟩ := pair4
      refine Bounded.bind_storage_sub (fun _ _ => ?_) (by omega)
      exact Bounded.bind_sub (memory.Slot.begin.bounded sl1 (rules.Origin.Port port) self.table.now)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.take.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    {Krecv Kmany Kpass : Nat}
    (hrecv : Bounded (router.Router.receive_frame portRoom routeRoom slotRoom rule dev self port) Krecv)
    (hmany : ∀ s1, Bounded (router.Router.is_for_many portRoom routeRoom slotRoom rule dev s1) Kmany)
    (hpass : ∀ s1, Bounded (router.Router.pass portRoom routeRoom slotRoom rule dev s1 true) Kpass) :
    Bounded (router.Router.take portRoom routeRoom slotRoom rule dev self port)
      (1 + Krecv + router.Router.may_go.cost + table.Table.count.cost + Kmany + Kpass) := by
  unfold router.Router.take
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hrecv (fun pair _ _ => ?_) (by omega)
  obtain ⟨c, self1⟩ := pair
  cases c with
  | NoFrame => exact Bounded.pure_le _ _
  | Nothing =>
    exact Bounded.bind_sub (router.Router.may_go.bounded portRoom routeRoom slotRoom rule dev self1 port)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | Malformed =>
    exact Bounded.bind_sub (table.Table.count.bounded portRoom routeRoom self1.table
      (rules.Origin.Port port) table.End.Malformed) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | Packet isForOne =>
    cases isForOne with
    | true =>
      simp only [↓reduceIte]
      exact Bounded.bind_sub (hpass self1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.bind_sub (hmany self1) (fun b _ _ => ?_) (by omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact Bounded.bind_sub (hpass self1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bounded.bind_sub (table.Table.count.bounded portRoom routeRoom self1.table
          (rules.Origin.Port port) table.End.Unrouted) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.take_all_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port most taken : Usize) (hasMore : Bool) {Ktake : Nat}
    (htake : ∀ s, Bounded (router.Router.take portRoom routeRoom slotRoom rule dev s port) Ktake) :
    Bounded (router.Router.take_all_loop portRoom routeRoom slotRoom rule dev self port most taken hasMore)
      ((most.val - taken.val) * (1 + Ktake)) := by
  generalize hk : most.val - taken.val = k
  induction k using Nat.strong_induction_on generalizing self taken hasMore with
  | _ k ih =>
    subst hk
    rw [router.Router.take_all_loop.eq_def]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next taken most (by scalar_tac)
      have hstep : most.val - taken.val = (most.val - nxt.val) + 1 := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      cases hasMore with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bounded.pure_le _ _
      | true =>
        simp only [↓reduceIte]
        refine Bounded.bind_sub (htake self) (fun pair _ _ => ?_)
          (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
        obtain ⟨hm1, self1⟩ := pair
        refine Bounded.lift_known hnxt ?_
        exact (ih _ (by omega) self1 nxt hm1 rfl).mono (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
    · exact Bounded.pure_le _ _

theorem router.Router.take_all.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) {S Ktake : Nat}
    (hlen : ∀ i c, (queue.Queue.len slotRoom self.queue).run = ok (i, c) → i.val ≤ S)
    (htake : ∀ s, Bounded (router.Router.take portRoom routeRoom slotRoom rule dev s port) Ktake) :
    Bounded (router.Router.take_all portRoom routeRoom slotRoom rule dev self port)
      (1 + queue.Queue.len.cost + S * (1 + Ktake) + table.Table.port_mut.cost) := by
  unfold router.Router.take_all
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom self.queue) (fun most c hrun => ?_) (by omega)
  have hmost : most.val ≤ S := hlen most c hrun
  have hloop : Bounded (router.Router.take_all_loop portRoom routeRoom slotRoom rule dev self port most 0#usize true)
      (S * (1 + Ktake)) :=
    (router.Router.take_all_loop.work_le portRoom routeRoom slotRoom rule dev self port most 0#usize true htake).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      rw [h0, Nat.sub_zero]
      exact Nat.mul_le_mul_right (1 + Ktake) hmost)
  refine Bounded.bind_sub hloop (fun pair _ _ => ?_) (by omega)
  obtain ⟨self1, _⟩ := pair
  exact Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self1.table port) (fun pair2 _ _ => by
    obtain ⟨o, _⟩ := pair2
    cases o <;> exact Bounded.pure_le _ _) (by omega)

/-- Extra cost per round of `send_waiting_loop` beyond `send_from`. -/
noncomputable abbrev sendWaitingExtraCost : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + router.leaves_by.cost +
    router.Router.drop_for.cost + queue.Queue.after.cost

theorem router.Router.send_waiting_for_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R)
    (port : Usize) (asked : Bool) (steps : Usize) {S Kfrom : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hfrom : ∀ s at_ held, Bounded (router.Router.send_from portRoom routeRoom slotRoom rule dev s at_ held (!asked)) Kfrom) :
    Bounded (router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule dev next self port asked steps)
      ((S - steps.val) * (Kfrom + sendWaitingExtraCost) + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.send_waiting_for_loop.eq_def]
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
        have IH : ∀ n1 s1, Bounded (router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule dev
            n1 s1 port asked nxt)
            ((S - nxt.val) * (Kfrom + sendWaitingExtraCost) + (1 + queue.Queue.len.cost)) :=
          fun n1 s1 => ih _ (by omega) n1 s1 nxt rfl
        refine Bounded.lift_known hnxt ?_
        refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom self.queue place.at)
          (fun sl _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
        by_cases hneq : (sl.held.is_asked != asked) = true
        · rw [ite_eq_left hneq]
          refine Bounded.bind_sub (queue.Queue.after.bounded slotRoom self.queue place)
            (fun next1 _ _ => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
          exact (IH next1 self).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
        · rw [ite_eq_right hneq]
          refine Bounded.bind_sub (router.leaves_by.bounded sl.held.hop port)
            (fun b _ _ => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Bounded.bind_sub (queue.Queue.after.bounded slotRoom self.queue place)
              (fun next1 _ _ => ?_) (by
                rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
            exact (IH next1 self).mono (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
          | true =>
            simp only [↓reduceIte]
            refine Bounded.bind_sub (hfrom self place.at sl.held)
              (fun pair _ _ => ?_) (by
                rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
            obtain ⟨s1, self1⟩ := pair
            cases s1 with
            | Ended «end» =>
              refine Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
                self1 place «end») (fun pair2 _ _ => ?_) (by
                  rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
              obtain ⟨next1, self2⟩ := pair2
              exact (IH next1 self2).mono (by
                rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
            | Waits | Ask =>
              refine Bounded.bind_sub (queue.Queue.after.bounded slotRoom self1.queue place)
                (fun next1 _ _ => ?_) (by
                  rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
              exact (IH next1 self1).mono (by
                rw [hstep, Nat.add_mul, Nat.one_mul]; unfold sendWaitingExtraCost; omega)
            | Blocked =>
              exact Bounded.pure_le _ _
      · exact Bounded.pure_le _ _

theorem router.Router.send_waiting_for.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) (asked : Bool) {S Kfrom : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hfrom : ∀ s at_ held, Bounded (router.Router.send_from portRoom routeRoom slotRoom rule dev s at_ held (!asked)) Kfrom) :
    Bounded (router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev self port asked)
      (1 + queue.Queue.impl.first.cost + S * (Kfrom + sendWaitingExtraCost) + (1 + queue.Queue.len.cost)) := by
  unfold router.Router.send_waiting_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom self.queue) (fun next _ _ => ?_) (by omega)
  exact (router.Router.send_waiting_for_loop.work_le portRoom routeRoom slotRoom rule dev next
    self port asked 0#usize hlen hfrom).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

theorem router.Router.send_waiting.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) {S Kfrom : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hfrom : ∀ allowFresh s at_ held, Bounded (router.Router.send_from portRoom routeRoom slotRoom rule dev s at_ held allowFresh) Kfrom) :
    Bounded (router.Router.send_waiting portRoom routeRoom slotRoom rule dev self port)
      (1 + table.Table.port_mut.cost +
        2 * (1 + queue.Queue.impl.first.cost + S * (Kfrom + sendWaitingExtraCost) + (1 + queue.Queue.len.cost))) := by
  unfold router.Router.send_waiting
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self.table port) (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, back⟩ := pair
  refine Bounded.bind_sub (K₁ := 0) ?_ (fun t _ _ => ?_) (by omega)
  · cases o <;> exact Bounded.pure _
  · refine Bounded.bind_sub (router.Router.send_waiting_for.work_le portRoom routeRoom slotRoom rule dev
        { self with table := t } port true hlen (hfrom false)) (fun pair1 _ _ => ?_) (by omega)
    obtain ⟨b, s1⟩ := pair1
    cases b with
    | false => exact Bounded.pure_le _ _
    | true =>
      refine Bounded.bind_sub (router.Router.send_waiting_for.work_le portRoom routeRoom slotRoom rule dev
          s1 port false hlen (hfrom true)) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.serve.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) {Kwait Kown : Nat}
    (hwait : ∀ s, Bounded (router.Router.send_waiting portRoom routeRoom slotRoom rule dev s port) Kwait)
    (hown : ∀ s, Bounded (router.Router.send_own portRoom routeRoom slotRoom rule dev s port) Kown) :
    Bounded (router.Router.serve portRoom routeRoom slotRoom rule dev self port)
      (1 + table.Table.port_mut.cost +
        fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked.cost +
        Kwait + Kown) := by
  unfold router.Router.serve
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self.table port) (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, back⟩ := pair
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used =>
    refine Bounded.bind_sub
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked.bounded
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        used.link)
      (fun l _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hwait { self with table := back (some { used with link := l }) })
      (fun s1 _ _ => ?_) (by omega)
    exact (hown s1).mono (by omega)

theorem router.Router.poll_loop0.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (ports port : Usize) {Ktimers : Nat}
    (htimers : ∀ s p, Bounded (router.Router.run_timers portRoom routeRoom slotRoom rule dev s p) Ktimers) :
    Bounded (router.Router.poll_loop0 portRoom routeRoom slotRoom rule dev self ports port)
      ((ports.val - port.val) * (1 + Ktimers)) := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing self port with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_loop0.eq_def]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port ports (by scalar_tac)
      have hstep : ports.val - port.val = (ports.val - nxt.val) + 1 := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.bind_sub (htimers self port) (fun s1 _ _ => ?_)
        (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.lift_known hnxt ?_
      exact (ih _ (by omega) s1 nxt rfl).mono (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
    · exact Bounded.pure_le _ _

theorem router.Router.poll_loop1.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (ports port : Usize) {KtakeAll : Nat}
    (htakeAll : ∀ s p, Bounded (router.Router.take_all portRoom routeRoom slotRoom rule dev s p) KtakeAll) :
    Bounded (router.Router.poll_loop1 portRoom routeRoom slotRoom rule dev self ports port)
      ((ports.val - port.val) * (1 + KtakeAll)) := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing self port with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_loop1.eq_def]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port ports (by scalar_tac)
      have hstep : ports.val - port.val = (ports.val - nxt.val) + 1 := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.bind_sub (htakeAll self port) (fun s1 _ _ => ?_)
        (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.lift_known hnxt ?_
      exact (ih _ (by omega) s1 nxt rfl).mono (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
    · exact Bounded.pure_le _ _

theorem router.Router.poll_loop2.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (ports port : Usize) {Kserve : Nat}
    (hserve : ∀ s p, Bounded (router.Router.serve portRoom routeRoom slotRoom rule dev s p) Kserve) :
    Bounded (router.Router.poll_loop2 portRoom routeRoom slotRoom rule dev self ports port)
      ((ports.val - port.val) * (1 + Kserve)) := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing self port with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_loop2.eq_def]
    bound_ite
    · rename_i hlt
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port ports (by scalar_tac)
      have hstep : ports.val - port.val = (ports.val - nxt.val) + 1 := by scalar_tac
      refine Bounded.bind_tick_sub ?_ (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.bind_sub (hserve self port) (fun s1 _ _ => ?_)
        (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
      refine Bounded.lift_known hnxt ?_
      exact (ih _ (by omega) s1 nxt rfl).mono (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
    · exact Bounded.pure_le _ _

theorem router.Router.poll.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    {P Kadv Ktimers KtakeAll Kserve : Nat}
    (hadv : ∀ s1, Bounded (router.Router.advance portRoom routeRoom slotRoom rule dev s1 now) Kadv)
    (hports : ∀ (s2 : router.Router Ports Routes Slots R) sp, portRoom.all s2.table.ports = ok sp → sp.length ≤ P)
    (htimers : ∀ s p, Bounded (router.Router.run_timers portRoom routeRoom slotRoom rule dev s p) Ktimers)
    (htakeAll : ∀ s p, Bounded (router.Router.take_all portRoom routeRoom slotRoom rule dev s p) KtakeAll)
    (hserve : ∀ s p, Bounded (router.Router.serve portRoom routeRoom slotRoom rule dev s p) Kserve) :
    Bounded (router.Router.poll portRoom routeRoom slotRoom rule dev self now)
      (2 + router.Router.free_read.cost + Kadv +
        P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve)) := by
  unfold router.Router.poll
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (router.Router.free_read.bounded portRoom routeRoom slotRoom rule dev _)
    (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hadv s1) (fun s2 _ _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun sp hsp => ?_) (by omega)
  have hps : (Slice.len sp).val ≤ P := by
    have hlen : (Slice.len sp).val = sp.length := by simp [Slice.len]
    have := hports s2 sp hsp
    omega
  have h0 : (0#usize : Usize).val = 0 := rfl
  have hl0 : Bounded (router.Router.poll_loop0 portRoom routeRoom slotRoom rule dev s2 (Slice.len sp) 0#usize)
      (P * (1 + Ktimers)) :=
    (router.Router.poll_loop0.work_le portRoom routeRoom slotRoom rule dev s2 (Slice.len sp) 0#usize htimers).mono (by
      rw [h0, Nat.sub_zero]; exact Nat.mul_le_mul_right _ hps)
  refine Bounded.bind_sub hl0 (fun s3 _ _ => ?_) (by omega)
  have hl1 : Bounded (router.Router.poll_loop1 portRoom routeRoom slotRoom rule dev s3 (Slice.len sp) 0#usize)
      (P * (1 + KtakeAll)) :=
    (router.Router.poll_loop1.work_le portRoom routeRoom slotRoom rule dev s3 (Slice.len sp) 0#usize htakeAll).mono (by
      rw [h0, Nat.sub_zero]; exact Nat.mul_le_mul_right _ hps)
  refine Bounded.bind_sub hl1 (fun s4 _ _ => ?_) (by omega)
  exact (router.Router.poll_loop2.work_le portRoom routeRoom slotRoom rule dev s4 (Slice.len sp) 0#usize hserve).mono (by
    rw [h0, Nat.sub_zero]
    have := Nat.mul_le_mul_right (1 + Kserve) hps
    omega)

end fictionet_router.Counted
