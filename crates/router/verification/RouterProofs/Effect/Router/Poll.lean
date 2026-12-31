import FictionetRouter.Groups.router_Router_poll_loop0
import FictionetRouter.Groups.router_Router_take_all_loop
import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_receive_frame
import FictionetRouter.Groups.router_Router_serve
import FictionetRouter.Groups.router_Router_send_waiting
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import RouterProofs.Effect.Router.Basic
import RouterProofs.Effect.Router.QueueLoops
import CoreProofs.Lemmas.Loop.For

/-! # Polling loops of `router::Router`

Totality and invariant preservation for `receive_frame`, `take`, `take_all`,
`send_waiting`, `serve`, `poll_loop0`, `poll_loop1`, `poll_loop2`, and `poll`,
parameterized by a state invariant `Inv` and place validity `Valid`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section Poll

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

theorem receive_frame_ok (self : router.Router Ports Routes Slots R) (port : Usize)
    (hnow : ∃ ms, table.Table.now_ms portRoom routeRoom self.table = ok ms)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back))
    (hrecv : ∀ used : interface.Used D, ∃ o1 d1, dev.receive used.device self.table.now = ok (o1, d1))
    (hrel : ∀ d1 : D, ∃ d2, dev.release d1 = ok d2)
    (hhand : ∃ sl back, queue.Queue.at_hand_mut slotRoom self.queue = ok (sl, back))
    (hlink : ∀ (used : interface.Used D) ms bytes,
      ∃ a l, fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        used.link ms { bytes } = ok (a, l))
    (hkeep : ∀ (sl : memory.Slot MTU)
      (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_frames.Device),
      ∃ came sl1, router.keep sl a = ok (came, sl1))
    (hbeg : ∀ (sl1 : memory.Slot MTU), ∃ sl2, memory.Slot.begin sl1 (rules.Origin.Port port) self.table.now = ok sl2) :
    ∃ came after, router.Router.receive_frame portRoom routeRoom slotRoom rule dev self port = ok (came, after) := by
  unfold router.Router.receive_frame
  obtain ⟨ms, hms⟩ := hnow
  obtain ⟨o, pback, hpmut⟩ := hpmut
  cases o with
  | none => exact ⟨.NoFrame, { self with table := pback none }, by simp [hms, hpmut]⟩
  | some used =>
    obtain ⟨o1, d1, hrecv1⟩ := hrecv used
    cases o1 with
    | none => exact ⟨.NoFrame, { self with table := pback (some { used with device := d1 }) }, by simp [hms, hpmut, hrecv1]⟩
    | some bytes =>
      obtain ⟨sl, qback, hqmut⟩ := hhand
      obtain ⟨a, l, hlink1⟩ := hlink used ms bytes
      obtain ⟨came, sl1, hkeep1⟩ := hkeep sl a
      obtain ⟨d2, hrel1⟩ := hrel d1
      obtain ⟨sl2, hbeg1⟩ := hbeg sl1
      exact ⟨came, { self with table := pback (some { used with device := d2, link := l }), queue := qback sl2 },
        by simp [hms, hpmut, hrecv1, hqmut, hlink1, hkeep1, hrel1, hbeg1]⟩

theorem take_all_loop_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (htake : ∀ s port, Inv s → ∃ hm s1, router.Router.take portRoom routeRoom slotRoom rule dev s port = ok (hm, s1) ∧ Inv s1)
    (self : router.Router Ports Routes Slots R) (port most taken : Usize) (hasMore : Bool)
    (hinv : Inv self) :
    ∃ after hm, router.Router.take_all_loop portRoom routeRoom slotRoom rule dev self port most taken hasMore =
      ok (after, hm) ∧ Inv after := by
  generalize hk : most.val - taken.val = k
  induction k using Nat.strong_induction_on generalizing self taken hasMore with
  | _ k ih =>
    subst hk
    rw [router.Router.take_all_loop.eq_def]
    by_cases hlt : taken < most
    · rw [ite_eq_left hlt]
      cases hasMore with
      | false => exact ⟨self, false, rfl, hinv⟩
      | true =>
        obtain ⟨hm1, self1, htake1, hinv1⟩ := htake self port hinv
        obtain ⟨taken1, htaken1, htaken1v⟩ := Loop.loopIndex_next taken most hlt
        obtain ⟨after, hm, hih, hinvA⟩ := ih (most.val - taken1.val) (by scalar_tac) self1 taken1 hm1 hinv1 rfl
        exact ⟨after, hm, by simp [htake1, htaken1, hih], hinvA⟩
    · rw [ite_eq_right hlt]
      exact ⟨self, hasMore, rfl, hinv⟩

theorem take_all_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (hlen : ∀ s, Inv s → ∃ n, queue.Queue.len slotRoom s.queue = ok n)
    (htake : ∀ s port, Inv s → ∃ hm s1, router.Router.take portRoom routeRoom slotRoom rule dev s port = ok (hm, s1) ∧ Inv s1)
    (hpmut : ∀ s port, Inv s → ∃ o back, table.Table.port_mut portRoom routeRoom s.table port = ok (o, back) ∧
      (o = none → Inv { s with table := back none }) ∧
      (∀ used hm, o = some used → Inv { s with table := back (some { used with has_more := hm }) }))
    (self : router.Router Ports Routes Slots R) (port : Usize) (hinv : Inv self) :
    ∃ after, router.Router.take_all portRoom routeRoom slotRoom rule dev self port = ok after ∧ Inv after := by
  unfold router.Router.take_all
  obtain ⟨most, hmost⟩ := hlen self hinv
  obtain ⟨self1, hm, hloop, hinv1⟩ := take_all_loop_ok portRoom routeRoom slotRoom rule dev htake self port most 0#usize true hinv
  obtain ⟨o, back, hpm, hnone, hsome⟩ := hpmut self1 port hinv1
  cases o with
  | none => exact ⟨{ self1 with table := back none }, by simp [hmost, hloop, hpm], hnone rfl⟩
  | some used => exact ⟨{ self1 with table := back (some { used with has_more := hm }) }, by simp [hmost, hloop, hpm], hsome used hm rfl⟩

theorem poll_loop0_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (htimers : ∀ s port, Inv s → ∃ s1, router.Router.run_timers portRoom routeRoom slotRoom rule dev s port = ok s1 ∧ Inv s1)
    (self : router.Router Ports Routes Slots R) (ports port : Usize) (hinv : Inv self) :
    ∃ after, router.Router.poll_loop0 portRoom routeRoom slotRoom rule dev self ports port = ok after ∧ Inv after := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing self port with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_loop0.eq_def]
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt]
      obtain ⟨self1, hrun, hinv1⟩ := htimers self port hinv
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port ports hlt
      simp only [hrun, hport1, Std.bind_ok]
      exact ih (ports.val - port1.val) (by scalar_tac) self1 port1 hinv1 rfl
    · rw [ite_eq_right hlt]
      exact ⟨self, rfl, hinv⟩

theorem poll_loop1_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (htakeAll : ∀ s port, Inv s → ∃ s1, router.Router.take_all portRoom routeRoom slotRoom rule dev s port = ok s1 ∧ Inv s1)
    (self : router.Router Ports Routes Slots R) (ports port : Usize) (hinv : Inv self) :
    ∃ after, router.Router.poll_loop1 portRoom routeRoom slotRoom rule dev self ports port = ok after ∧ Inv after := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing self port with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_loop1.eq_def]
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt]
      obtain ⟨self1, hrun, hinv1⟩ := htakeAll self port hinv
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port ports hlt
      simp only [hrun, hport1, Std.bind_ok]
      exact ih (ports.val - port1.val) (by scalar_tac) self1 port1 hinv1 rfl
    · rw [ite_eq_right hlt]
      exact ⟨self, rfl, hinv⟩

theorem poll_loop2_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (hserve : ∀ s port, Inv s → ∃ s1, router.Router.serve portRoom routeRoom slotRoom rule dev s port = ok s1 ∧ Inv s1)
    (self : router.Router Ports Routes Slots R) (ports port : Usize) (hinv : Inv self) :
    ∃ after, router.Router.poll_loop2 portRoom routeRoom slotRoom rule dev self ports port = ok after ∧ Inv after := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing self port with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_loop2.eq_def]
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt]
      obtain ⟨self1, hrun, hinv1⟩ := hserve self port hinv
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port ports hlt
      simp only [hrun, hport1, Std.bind_ok]
      exact ih (ports.val - port1.val) (by scalar_tac) self1 port1 hinv1 rfl
    · rw [ite_eq_right hlt]
      exact ⟨self, rfl, hinv⟩

theorem poll_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (hfree : ∀ s, Inv s → ∃ s1, router.Router.free_read portRoom routeRoom slotRoom rule dev
      { s with is_lent := false } = ok s1 ∧ Inv s1)
    (hadv : ∀ s now, Inv s → ∃ s2, router.Router.advance portRoom routeRoom slotRoom rule dev s now = ok s2 ∧ Inv s2)
    (hports : ∀ s, Inv s → ∃ sp, portRoom.all s.table.ports = ok sp)
    (htimers : ∀ s port, Inv s → ∃ s1, router.Router.run_timers portRoom routeRoom slotRoom rule dev s port = ok s1 ∧ Inv s1)
    (htakeAll : ∀ s port, Inv s → ∃ s1, router.Router.take_all portRoom routeRoom slotRoom rule dev s port = ok s1 ∧ Inv s1)
    (hserve : ∀ s port, Inv s → ∃ s1, router.Router.serve portRoom routeRoom slotRoom rule dev s port = ok s1 ∧ Inv s1)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant) (hinv : Inv self) :
    ∃ after, router.Router.poll portRoom routeRoom slotRoom rule dev self now = ok after ∧ Inv after := by
  unfold router.Router.poll
  obtain ⟨s1, hs1, hinv1⟩ := hfree self hinv
  obtain ⟨s2, hs2, hinv2⟩ := hadv s1 now hinv1
  obtain ⟨sp, hsp⟩ := hports s2 hinv2
  obtain ⟨s3, hs3, hinv3⟩ := poll_loop0_ok portRoom routeRoom slotRoom rule dev htimers s2 (Slice.len sp) 0#usize hinv2
  obtain ⟨s4, hs4, hinv4⟩ := poll_loop1_ok portRoom routeRoom slotRoom rule dev htakeAll s3 (Slice.len sp) 0#usize hinv3
  obtain ⟨s5, hs5, hinv5⟩ := poll_loop2_ok portRoom routeRoom slotRoom rule dev hserve s4 (Slice.len sp) 0#usize hinv4
  exact ⟨s5, by simp [hs1, hs2, hsp, hs3, hs4, hs5], hinv5⟩

end Poll

end RouterProofs.Effect.Router
