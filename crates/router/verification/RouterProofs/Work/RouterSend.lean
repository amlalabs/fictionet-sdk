import FictionetRouterCounted.router_Router_send_from_loop
import FictionetRouterCounted.router_Router_send_own_loop
import RouterProofs.Work.RouterPoll
import RouterProofs.Work.Common
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Step bounds for `send_from`, amortized `send_waiting`, and `send_own`

Potential-based counted bounds for `send_from_loop` and `send_from` (telescoping
fragment transmission and separating constant-cost non-sending exits), amortized
`send_waiting_loop` and `send_waiting`, and `send_own_loop` and `send_own`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

open RouterProofs.Work.Common

/-! ## 1. Potential-based `send_from` -/

/-- Steps of one non-sending round of `send_from_loop` (returns `Blocked`/`Waits`/non-forwarded `Ended`). -/
noncomputable abbrev sendFromNoSendCost
    (Kpiece Kadv Khdr Kwant Kres Krf : Nat) : Nat :=
  2 + queue.Queue.slot.cost + memory.Slot.impl.octets.cost + table.Table.port_mut.cost +
    interface.Used.mtu.cost + Kpiece + Kadv + Khdr +
    fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.cost +
    Kwant + Kres + queue.Queue.is_asked.cost + Krf

/-- Fixed overhead per transmitted fragment in `send_from_loop` (beyond linear `cuts.write` bytes). -/
noncomputable abbrev sendFromFragFixedCost
    (Kpiece Kadv Khdr Kwrap KwriteBase Kpad : Nat) : Nat :=
  3 + queue.Queue.slot.cost + memory.Slot.impl.octets.cost + table.Table.port_mut.cost +
    interface.Used.mtu.cost + Kpiece + Kadv + Khdr + Kwrap + KwriteBase + (1 + Kpad) +
    queue.Queue.has_sent.cost

/-- Remaining transmission potential of a slot with `rem` unsent octets. -/
noncomputable abbrev fragPot (Dmin F KwriteByte rem : Nat) : Nat :=
  (rem / Dmin + 1) * F + rem * KwriteByte

private theorem send_from_nosend_le {p c ns : Nat} (h : c ≤ ns) : c + p ≤ p + ns := by omega

private theorem send_from_nosend_none_le {c0 c2 c4 c5 a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h5 : c5 = 0) :
    c0 + (c2 + (c4 + c5)) ≤ 2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf := by omega

private theorem send_from_nosend_def_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 c20 c22 c24 c26 ca cc cd
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr) (h20 : c20 = 0)
    (h22 : c22 = 0) (h24 : c24 = 0) (h26 : c26 = 1) (ha : ca = 0) (hc : cc ≤ adef) (hd : cd = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (c20 + (c22 + (c24 + (c26 + (ca + (cc + cd))))))))))))))) ≤
      2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf := by omega

private theorem send_from_nosend_later_f_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 cpre c22 c23
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr) (hpre : cpre ≤ Kwant + Kres)
    (h22 : c22 ≤ Kres) (h23 : c23 = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (cpre + (c22 + c23))))))))))) ≤
      (2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf) + Kres := by omega

private theorem send_from_nosend_later_t_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 cpre c22 ca cb
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr) (hpre : cpre ≤ Kwant + Kres)
    (h22 : c22 ≤ Kres) (ha : ca ≤ aask) (hb : cb = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (cpre + (c22 + (ca + cb)))))))))))) ≤
      (2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf) + Kres := by omega

private theorem send_from_nosend_never_b_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 c20
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr) (h20 : c20 = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + c20))))))))) ≤
      2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf := by omega

private theorem send_from_nosend_never_old_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 ct cm cs ce
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr)
    (ht : ct + cm ≤ aask) (hs : cs = 0) (he : ce = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (ct + (cm + (cs + ce)))))))))))) ≤
      2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf := by omega

private theorem send_from_nosend_never_f_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 ct cm cs c20 c21
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr)
    (ht : ct + cm ≤ aask) (hs : cs = 0) (h20 : c20 ≤ Krf) (h21 : c21 = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (ct + (cm + (cs + (c20 + c21))))))))))))) ≤
      2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf := by omega

private theorem send_from_nosend_never_t_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 ct cm cs c20 ca cb
    a0 a2 a4 a8 Kpiece Kadv Khdr adef Kwant Kres aask Krf : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr)
    (ht : ct + cm ≤ aask) (hs : cs = 0) (h20 : c20 ≤ Krf) (ha : ca = 0) (hb : cb = 0) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (ct + (cm + (cs + (c20 + (ca + cb)))))))))))))) ≤
      2 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + adef + Kwant + Kres + aask + Krf := by omega

private theorem add_le_right5 {a b c d e a' b' c' d' e' : Nat}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') :
    a + (b + (c + (d + e))) ≤ a' + (b' + (c' + (d' + e'))) :=
  Nat.add_le_add ha (Nat.add_le_add hb (Nat.add_le_add hc (Nat.add_le_add hd he)))

private theorem send_from_last_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 c20 c22 c24 c26 c28 c30 c32 c34 c36 c38 c39
    a0 a2 a4 a8 Kpiece Kadv Khdr Kwrap KwriteBase KwriteByte Kpad ahs rem q F NS : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr) (h20 : c20 = 0)
    (h22 : c22 = 0) (h24 : c24 = 0) (h26 : c26 = 1) (h28 : c28 ≤ Kwrap) (h30 : c30 = 0)
    (h32 : c32 ≤ KwriteBase + rem * KwriteByte) (h34 : c34 = 0) (h36 : c36 ≤ 1 + Kpad)
    (h38 : c38 = 1) (h39 : c39 = 0)
    (hF : F = 3 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + Kwrap + KwriteBase + (1 + Kpad) + ahs)
    (h1F : F ≤ (q + 1) * F) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (c20 + (c22 + (c24 + (c26 +
      (c28 + (c30 + (c32 + (c34 + (c36 + (c38 + c39))))))))))))))))))) ≤
      (q + 1) * F + rem * KwriteByte + NS := by
  subst h6 h12 h14 h20 h22 h24 h26 h30 h34 h38 h39
  simp only [Nat.zero_add, Nat.add_zero]
  refine Nat.le_trans (add_le_right5 h0 h2 h4 (Nat.le_refl 1) (add_le_right5 h8 h10 h16 h18
    (add_le_right5 (Nat.le_refl 1) h28 h32 h36 (Nat.le_refl 1)))) ?_
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.add_le_add_right h1F _) (Nat.le_add_right _ NS))
  rw [hF]; generalize rem * KwriteByte = b; clear h0 h2 h4 h8 h10 h16 h18 h28 h32 h36 h1F; omega

private theorem send_from_more_le {c0 c2 c4 c6 c8 c10 c12 c14 c16 c18 c20 c22 c24 c26 c28 c30 c32 c34 c36 c38 c40 c42 c43
    a0 a2 a4 a8 Kpiece Kadv Khdr Kwrap KwriteBase KwriteByte Kpad ahs
    d rem0 rem1 q0 q1 F NS tail : Nat}
    (h0 : c0 ≤ a0) (h2 : c2 ≤ a2) (h4 : c4 ≤ a4) (h6 : c6 = 1) (h8 : c8 ≤ a8) (h10 : c10 ≤ Kpiece)
    (h12 : c12 = 0) (h14 : c14 = 0) (h16 : c16 ≤ Kadv) (h18 : c18 ≤ Khdr) (h20 : c20 = 0)
    (h22 : c22 = 0) (h24 : c24 = 0) (h26 : c26 = 1) (h28 : c28 ≤ Kwrap) (h30 : c30 = 0)
    (h32 : c32 ≤ KwriteBase + d * KwriteByte) (h34 : c34 = 0) (h36 : c36 ≤ 1 + Kpad)
    (h38 : c38 = 1) (h40 : c40 = 0) (h42 : c42 ≤ ahs)
    (hF : F = 3 + a0 + a2 + a4 + a8 + Kpiece + Kadv + Khdr + Kwrap + KwriteBase + (1 + Kpad) + ahs)
    (hih : c43 + tail ≤ (q1 + 1) * F + rem1 * KwriteByte + NS)
    (hmulQ : (q1 + 1) * F + F ≤ (q0 + 1) * F)
    (hmulB : d * KwriteByte + rem1 * KwriteByte = rem0 * KwriteByte) :
    c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (c20 + (c22 + (c24 + (c26 +
      (c28 + (c30 + (c32 + (c34 + (c36 + (c38 + (c40 + (c42 + c43))))))))))))))))))))) + tail ≤
      (q0 + 1) * F + rem0 * KwriteByte + NS := by
  subst h6 h12 h14 h20 h22 h24 h26 h30 h34 h38 h40
  simp only [Nat.zero_add]
  refine Nat.le_trans (Nat.add_le_add_right (add_le_right5 h0 h2 h4 (Nat.le_refl 1)
    (add_le_right5 h8 h10 h16 h18 (add_le_right5 (Nat.le_refl 1) h28 h32 h36
    (Nat.add_le_add (Nat.le_refl 1) (Nat.add_le_add h42 (Nat.le_refl c43)))))) tail) ?_
  have s3 : F + d * KwriteByte + (c43 + tail) ≤ (q0 + 1) * F + rem0 * KwriteByte + NS := by
    have s3a := Nat.add_le_add_left hih (F + d * KwriteByte)
    clear h0 h2 h4 h8 h10 h16 h18 h28 h32 h36 h42 hF hih
    omega
  refine Nat.le_trans ?_ s3
  rw [hF]; generalize d * KwriteByte = b
  clear h0 h2 h4 h8 h10 h16 h18 h28 h32 h36 h42 hih hmulQ hmulB s3; omega

theorem router.Router.send_from_loop.work_amortized {Ports Routes Slots D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (dev : fictionet_stack.device.Device D)
    (slotSent : queue.Queue Slots → Nat)
    (t : table.Table Ports Routes) (q : queue.Queue Slots)
    («at» : Usize) (b allowFresh : Bool) (now : fictionet_stack.time.Instant) (ms : U64)
    (port : Usize) (nextHop : fictionet_core.addresses.Address) (sent : Usize)
    {L Dmin Kpiece Kadv Khdr Kwrap KwriteBase KwriteByte Kpad Kwant Kres Krf : Nat}
    (hDpos : 0 < Dmin)
    (hSent0 : slotSent q = sent.val)
    (hHasSent : ∀ q0 sent1 q1 c,
      (queue.Queue.has_sent slotRoom q0 «at» sent1).run = ok (q1, c) → slotSent q1 = sent1.val)
    (hIsAsked : ∀ q0 q1 c,
      (queue.Queue.is_asked slotRoom q0 «at»).run = ok (q1, c) → slotSent q1 = slotSent q0)
    (hoctsLen : ∀ q' sl octs c1 c2,
      (queue.Queue.slot slotRoom q' «at»).run = ok (sl, c1) →
      (memory.Slot.impl.octets sl).run = ok (octs, c2) → octs.length ≤ L)
    (hpiece : ∀ octs s mtu, Bounded (cuts.piece octs s mtu) Kpiece)
    (hpieceProg : ∀ octs s mtu piece c,
      (cuts.piece octs s mtu).run = ok (piece, c) →
      piece.more = true → Dmin ≤ piece.data.val ∧ s.val + piece.data.val ≤ octs.length)
    (hadv : ∀ l, Bounded (fictionet_layer_link.Counted.Link.advance
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms) Kadv)
    (hhdr : ∀ l i2, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l { next_hop := nextHop, bytes := i2, tos := 0#u8 }) Khdr)
    (hwrap : ∀ l i2 out, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms { next_hop := nextHop, bytes := i2, tos := 0#u8 } out) Kwrap)
    (hwrite : ∀ octs piece s2, Bounded (cuts.write octs piece s2)
      (KwriteBase + piece.data.val * KwriteByte))
    (hwriteLast : ∀ octs (s : Usize) piece s2, piece.more = false →
      Bounded (cuts.write octs piece s2) (KwriteBase + (L - s.val) * KwriteByte))
    (hpad : ∀ (link : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (end_ len : Usize) (s4 : Slice U8),
      len = core.cmp.impls.OrdUsize.max end_ link.least →
      s4.length ≤ len.val - end_.val → s4.length ≤ Kpad)
    (hwant : ∀ l i2, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms { next_hop := nextHop, bytes := i2, tos := 0#u8 }) Kwant)
    (hres : ∀ l, Bounded (fictionet_layer_link.Counted.Link.resolving
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l nextHop) Kres)
    (hrf : ∀ l, Bounded (fictionet_layer_link.Counted.Link.resolution_failed
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l nextHop) Krf)
    {res : router.Sent} {t' : table.Table Ports Routes} {q' : queue.Queue Slots} {c : Nat}
    (hrun : (router.Router.send_from_loop portRoom routeRoom slotRoom dev
      t q «at» b allowFresh now ms port nextHop sent).run = ok ((res, t', q'), c)) :
    sent.val ≤ slotSent q' ∧
    c + (match res with
      | .Ended .Forwarded => 0
      | _ => fragPot Dmin (sendFromFragFixedCost Kpiece Kadv Khdr Kwrap KwriteBase Kpad)
          KwriteByte (L - slotSent q')) ≤
      fragPot Dmin (sendFromFragFixedCost Kpiece Kadv Khdr Kwrap KwriteBase Kpad) KwriteByte (L - sent.val) +
      (sendFromNoSendCost Kpiece Kadv Khdr Kwant Kres Krf + Kres) := by
  generalize hk : L - sent.val = k
  induction k using Nat.strong_induction_on generalizing t q sent res t' q' c with
  | _ k ih =>
    subst hk
    set F := sendFromFragFixedCost Kpiece Kadv Khdr Kwrap KwriteBase Kpad
    set NS := sendFromNoSendCost Kpiece Kadv Khdr Kwant Kres Krf + Kres
    rw [router.Router.send_from_loop.eq_def] at hrun
    obtain ⟨s, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hrun
    have hc0 : c0 ≤ queue.Queue.slot.cost := (queue.Queue.slot.bounded slotRoom q «at»).run_le h0
    obtain ⟨octs, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
    have hc2 : c2 ≤ memory.Slot.impl.octets.cost := (memory.Slot.impl.octets.bounded s).run_le h2
    have hoLen : octs.length ≤ L := hoctsLen q s octs c0 c2 h0 h2
    obtain ⟨⟨o, back⟩, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
    have hc4 : c4 ≤ table.Table.port_mut.cost := (table.Table.port_mut.bounded portRoom routeRoom t port).run_le h4
    cases o with
    | none =>
      obtain ⟨heq, hc5⟩ := run_pure_inv h5
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, _, rfl⟩ := heq
      dsimp only
      rw [hSent0]
      refine ⟨Nat.le_refl _, send_from_nosend_le (Nat.le_trans (send_from_nosend_none_le hc0 hc2 hc4 hc5) (Nat.le_add_right _ _))⟩
    | some used =>
      obtain ⟨_, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
      have hc6 : c6 = 1 := run_tick_inv h6
      obtain ⟨mtu, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
      have hc8 : c8 ≤ interface.Used.mtu.cost := (interface.Used.mtu.bounded used nextHop).run_le h8
      obtain ⟨piece, c10, c11, h10, h11, rfl⟩ := Counted.run_bind_inv_explicit h9
      have hc10 : c10 ≤ Kpiece := (hpiece octs sent mtu).run_le h10
      obtain ⟨i1, c12, c13, h12, h13, rfl⟩ := Counted.run_bind_inv_explicit h11
      have hc12 : c12 = 0 := (run_lift_inv h12).2
      obtain ⟨i2, c14, c15, h14, h15, rfl⟩ := Counted.run_bind_inv_explicit h13
      have hc14 : c14 = 0 := (run_lift_inv h14).2
      obtain ⟨l, c16, c17, h16, h17, rfl⟩ := Counted.run_bind_inv_explicit h15
      have hc16 : c16 ≤ Kadv := (hadv used.link).run_le h16
      obtain ⟨⟨s1, l1⟩, c18, c19, h18, h19, rfl⟩ := Counted.run_bind_inv_explicit h17
      have hc18 : c18 ≤ Khdr := (hhdr l i2).run_le h18
      cases s1 with
      | Now link =>
        obtain ⟨i3, c20, c21, h20, h21, rfl⟩ := Counted.run_bind_inv_explicit h19
        have hc20 : c20 = 0 := (run_lift_inv h20).2
        obtain ⟨«end», c22, c23, h22, h23, rfl⟩ := Counted.run_bind_inv_explicit h21
        have hc22 : c22 = 0 := (run_lift_inv h22).2
        obtain ⟨len, c24, c25, h24, h25, rfl⟩ := Counted.run_bind_inv_explicit h23
        obtain ⟨hlenEq, hc24⟩ := run_lift_inv h24
        have hlenVal : len = core.cmp.impls.OrdUsize.max «end» link.least :=
          (Library.ok_inj hlenEq).symm
        obtain ⟨⟨o1, tback⟩, c26, c27, h26, h27, rfl⟩ := Counted.run_bind_inv_explicit h25
        have hc26 : c26 = 1 := (run_storage_inv h26).2
        cases o1 with
        | none =>
          obtain ⟨_, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h27
          have hca := (run_lift_inv ha).2
          obtain ⟨l2, cc, cd, hc, hd, rfl⟩ := Counted.run_bind_inv_explicit hb
          have hcc := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.bounded
            fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            l1 ms).run_le hc
          obtain ⟨heq, hcd⟩ := run_pure_inv hd
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, _, rfl⟩ := heq
          dsimp only
          rw [hSent0]
          refine ⟨Nat.le_refl _, send_from_nosend_le
            (Nat.le_trans (send_from_nosend_def_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hc20 hc22 hc24 hc26 hca hcc hcd) (Nat.le_add_right _ _))⟩
        | some out =>
          dsimp only at h27
          split at h27
          · obtain ⟨⟨l2, out1⟩, c28, c29, h28, h29, rfl⟩ := Counted.run_bind_inv_explicit h27
            have hc28 : c28 ≤ Kwrap := (hwrap l1 i2 out).run_le h28
            obtain ⟨⟨s2, ib1⟩, c30, c31, h30, h31, rfl⟩ := Counted.run_bind_inv_explicit h29
            have hc30 : c30 = 0 := (run_lift_inv h30).2
            obtain ⟨s3, c32, c33, h32, h33, rfl⟩ := Counted.run_bind_inv_explicit h31
            obtain ⟨⟨s4, ib2⟩, c34, c35, h34, h35, rfl⟩ := Counted.run_bind_inv_explicit h33
            obtain ⟨hs4ok, hc34⟩ := run_lift_inv h34
            have hs4len : s4.length ≤ Kpad :=
              hpad link «end» len s4 hlenVal
                (Nat.le_of_eq (Nat.eq_sub_of_add_eq (Counted.len_index_mut_range hs4ok).1))
            obtain ⟨s5, c36, c37, h36, h37, rfl⟩ := Counted.run_bind_inv_explicit h35
            have hc36 : c36 ≤ 1 + Kpad := by
              have hfill := (Bounded.fill core.clone.CloneU8 s4 0#u8).run_le h36
              exact Nat.le_trans hfill (Nat.add_le_add_left hs4len 1)
            obtain ⟨t2, c38, c39, h38, h39, rfl⟩ := Counted.run_bind_inv_explicit h37
            have hc38 : c38 = 1 := (run_storage_inv h38).2
            cases hm : piece.more with
            | false =>
              rw [hm] at h39
              simp only [Bool.false_eq_true, ↓reduceIte] at h39
              obtain ⟨heq, hc39⟩ := run_pure_inv h39
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, _, rfl⟩ := heq
              simp only [Nat.add_zero]
              have hc32 : c32 ≤ KwriteBase + (L - sent.val) * KwriteByte :=
                (hwriteLast octs sent piece s2 hm).run_le h32
              have h1F : F ≤ ((L - sent.val) / Dmin + 1) * F := by
                have := Nat.mul_le_mul_right F (Nat.succ_le_succ (Nat.zero_le ((L - sent.val) / Dmin)))
                rwa [Nat.one_mul] at this
              refine ⟨by rw [hSent0], send_from_last_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18
                hc20 hc22 hc24 hc26 hc28 hc30 hc32 hc34 hc36 hc38 hc39 rfl h1F⟩
            | true =>
              rw [hm] at h39
              simp only [↓reduceIte] at h39
              have hc32 : c32 ≤ KwriteBase + piece.data.val * KwriteByte :=
                (hwrite octs piece s2).run_le h32
              obtain ⟨hDle, hsumLe⟩ := hpieceProg octs sent mtu piece c10 h10 hm
              obtain ⟨sent1, c40, c41, h40, h41, rfl⟩ := Counted.run_bind_inv_explicit h39
              obtain ⟨hsent1ok, hc40⟩ := run_lift_inv h40
              have hsent1v : sent1.val = sent.val + piece.data.val := Library.add_val hsent1ok
              obtain ⟨q1, c42, c43, h42, h43, rfl⟩ := Counted.run_bind_inv_explicit h41
              have hc42 : c42 ≤ queue.Queue.has_sent.cost :=
                (queue.Queue.has_sent.bounded slotRoom q «at» sent1).run_le h42
              have hSent1 : slotSent q1 = sent1.val := hHasSent q sent1 q1 c42 h42
              have hlt : L - sent1.val < L - sent.val := by
                have : sent.val + piece.data.val ≤ L := Nat.le_trans hsumLe hoLen
                have : 0 < piece.data.val := Nat.lt_of_lt_of_le hDpos hDle
                clear hrun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
                  h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39
                  h40 h41 h42 h43 hadv hhdr hwrap hwant hres hrf hpiece hpieceProg hwrite hwriteLast hpad
                omega
              have hqStep : (L - sent1.val) / Dmin + 1 ≤ (L - sent.val) / Dmin := by
                have hle : L - sent1.val + Dmin ≤ L - sent.val := by
                  have : sent.val + piece.data.val ≤ L := Nat.le_trans hsumLe hoLen
                  clear hrun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
                    h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39
                    h40 h41 h42 h43 hadv hhdr hwrap hwant hres hrf hpiece hpieceProg hwrite hwriteLast hpad
                  omega
                have h1 := Nat.div_le_div_right (c := Dmin) hle
                rw [Nat.add_div_right _ hDpos] at h1
                exact h1
              obtain ⟨hSentIh, hih⟩ := ih (L - sent1.val) hlt _ q1 sent1 hSent1 h43 rfl
              have hmulQ : ((L - sent1.val) / Dmin + 1) * F + F ≤ ((L - sent.val) / Dmin + 1) * F := by
                have := Nat.mul_le_mul_right F (Nat.add_le_add_right hqStep 1)
                rwa [Nat.add_mul, Nat.one_mul] at this
              have hmulB : piece.data.val * KwriteByte + (L - sent1.val) * KwriteByte =
                  (L - sent.val) * KwriteByte := by
                rw [← Nat.add_mul]; congr 1
                have : sent.val + piece.data.val ≤ L := Nat.le_trans hsumLe hoLen
                clear hrun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
                  h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39
                  h40 h41 h42 h43 hadv hhdr hwrap hwant hres hrf hpiece hpieceProg hwrite hwriteLast hpad hih hmulQ
                omega
              refine ⟨Nat.le_trans (by rw [hsent1v]; exact Nat.le_add_right _ _) hSentIh, ?_⟩
              cases res with
              | Ended e =>
                cases e <;> (dsimp only [fragPot] at hih ⊢; exact send_from_more_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hc20 hc22 hc24 hc26 hc28 hc30 hc32 hc34 hc36 hc38 hc40 hc42 rfl hih hmulQ hmulB)
              | Waits | Ask | Blocked =>
                dsimp only [fragPot] at hih ⊢
                exact send_from_more_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hc20 hc22 hc24 hc26 hc28 hc30 hc32 hc34 hc36 hc38 hc40 hc42 rfl hih hmulQ hmulB
          · obtain ⟨_, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h27
            have hca := (run_lift_inv ha).2
            obtain ⟨l2, cc, cd, hc, hd, rfl⟩ := Counted.run_bind_inv_explicit hb
            have hcc := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.bounded
              fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
              l1 ms).run_le hc
            obtain ⟨heq, hcd⟩ := run_pure_inv hd
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, _, rfl⟩ := heq
            dsimp only
            rw [hSent0]
            refine ⟨Nat.le_refl _, send_from_nosend_le
              (Nat.le_trans (send_from_nosend_def_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hc20 hc22 hc24 hc26 hca hcc hcd) (Nat.le_add_right _ _))⟩
      | Later =>
        clear ih hrun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
        have htail : ∀ l2 cpre, cpre ≤ Kwant + Kres →
            ∀ ctail, (counted_do
              let b1 ← fictionet_layer_link.Counted.Link.resolving
                fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                l2 nextHop
              if b1 then
                let q1 ← queue.Queue.is_asked slotRoom q «at»
                let t1 := back (some { used with link := l2 })
                _root_.Counted.C.pure (router.Sent.Waits, t1, q1)
              else
                let t1 := back (some { used with link := l2 })
                _root_.Counted.C.pure (router.Sent.Ended table.End.Full, t1, q)).run = ok ((res, t', q'), ctail) →
            (res = .Waits ∨ res = .Ended .Full) ∧
            sent.val ≤ slotSent q' ∧
            (c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (cpre + ctail))))))))))) +
              fragPot Dmin F KwriteByte (L - slotSent q') ≤
              fragPot Dmin F KwriteByte (L - sent.val) + NS := fun l2 cpre hcpre ctail htailRun => by
          obtain ⟨b1, c22, c23, h22, h23, rfl⟩ := Counted.run_bind_inv_explicit htailRun
          have hc22 : c22 ≤ Kres := (hres l2).run_le h22
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h23
            obtain ⟨heq, hc23⟩ := run_pure_inv h23
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, _, rfl⟩ := heq
            rw [hSent0]
            exact ⟨Or.inr rfl, Nat.le_refl _, send_from_nosend_le
              (send_from_nosend_later_f_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hcpre hc22 hc23)⟩
          | true =>
            simp only [↓reduceIte] at h23
            obtain ⟨q1, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h23
            have hca := (queue.Queue.is_asked.bounded slotRoom q «at»).run_le ha
            have hsq1 : slotSent q1 = sent.val := (hIsAsked q q1 ca ha).trans hSent0
            obtain ⟨heq, hcb⟩ := run_pure_inv hb
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, _, rfl⟩ := heq
            rw [hsq1]
            exact ⟨Or.inl rfl, Nat.le_refl _, send_from_nosend_le
              (send_from_nosend_later_t_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hcpre hc22 hca hcb)⟩
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte] at h19
          obtain ⟨hr, h1, h2⟩ := htail l1 0 (Nat.zero_le _) c19 h19
          rw [Nat.zero_add] at h2
          rcases hr with rfl | rfl <;> exact ⟨h1, h2⟩
        · simp only [ite_eq_right hb] at h19
          by_cases haf : allowFresh = true
          · simp only [haf, ↓reduceIte] at h19
            obtain ⟨l2, c20, c21, h20, h21, rfl⟩ := Counted.run_bind_inv_explicit h19
            have hc20 : c20 ≤ Kwant := (hwant l1 i2).run_le h20
            obtain ⟨hr, h1, h2⟩ := htail l2 c20 (Nat.le_trans hc20 (Nat.le_add_right _ _)) c21 h21
            rcases hr with rfl | rfl <;> exact ⟨h1, h2⟩
          · simp only [ite_eq_right haf] at h19
            by_cases hsent0 : sent = 0#usize
            · simp only [ite_eq_left hsent0] at h19
              obtain ⟨b0, c20a, c20b, h20a, h20b, rfl⟩ := Counted.run_bind_inv_explicit h19
              have hc20a : c20a ≤ Kres := (hres l1).run_le h20a
              cases b0 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h20b
                obtain ⟨heq, hc20b⟩ := run_pure_inv h20b
                simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, _, rfl⟩ := heq
                dsimp only; rw [hSent0]
                have hle : c0 + (c2 + (c4 + (c6 + (c8 + (c10 + (c12 + (c14 + (c16 + (c18 + (0 + (c20a + c20b))))))))))) ≤ NS :=
                  send_from_nosend_later_f_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18
                    (Nat.zero_le (Kwant + Kres)) hc20a hc20b
                rw [Nat.zero_add] at hle
                exact ⟨Nat.le_refl _, send_from_nosend_le hle⟩
              | true =>
                simp only [↓reduceIte] at h20b
                obtain ⟨l2, c20, c21, h20, h21, rfl⟩ := Counted.run_bind_inv_explicit h20b
                have hc20 : c20 ≤ Kwant := (hwant l1 i2).run_le h20
                obtain ⟨hr, h1, h2⟩ := htail l2 (c20a + c20) (by rw [Nat.add_comm]; exact Nat.add_le_add hc20 hc20a) c21 h21
                rw [Nat.add_assoc c20a c20 c21] at h2
                rcases hr with rfl | rfl <;> exact ⟨h1, h2⟩
            · simp only [ite_eq_right hsent0] at h19
              obtain ⟨l2, c20, c21, h20, h21, rfl⟩ := Counted.run_bind_inv_explicit h19
              have hc20 : c20 ≤ Kwant := (hwant l1 i2).run_le h20
              obtain ⟨hr, h1, h2⟩ := htail l2 c20 (Nat.le_trans hc20 (Nat.le_add_right _ _)) c21 h21
              rcases hr with rfl | rfl <;> exact ⟨h1, h2⟩
      | Never _ =>
        clear ih hrun h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
        by_cases hb : b = true
        · simp only [hb, ↓reduceIte] at h19
          obtain ⟨heq, hc19⟩ := run_pure_inv h19
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, _, rfl⟩ := heq
          dsimp only
          rw [hSent0]
          refine ⟨Nat.le_refl _, send_from_nosend_le
            (Nat.le_trans (send_from_nosend_never_b_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 hc19) (Nat.le_add_right _ _))⟩
        · simp only [ite_eq_right hb] at h19
          obtain ⟨i3, ct, c19a, ht, h19a, rfl⟩ := Counted.run_bind_inv_explicit h19
          have hct := (fictionet_stack.Counted.time.Instant.total_micros.bounded s.time).run_le ht
          obtain ⟨i4, cm, c19b, hm, h19b, rfl⟩ := Counted.run_bind_inv_explicit h19a
          have hcm := (fictionet_core.Counted.clock.micros_to_ms.bounded i3).run_le hm
          obtain ⟨i5, cs, c19c, hs, h19c, rfl⟩ := Counted.run_bind_inv_explicit h19b
          have hcs := (run_lift_inv hs).2
          have htm_le : ct + cm ≤ queue.Queue.is_asked.cost := by
            have h1 : fictionet_stack.Counted.time.Instant.total_micros.cost = 1 := rfl
            have h2 : fictionet_core.Counted.clock.micros_to_ms.cost = 1 := rfl
            have h3 : queue.Queue.is_asked.cost = 2 := rfl
            omega
          by_cases hlt : ms < i5
          · rw [ite_eq_left hlt] at h19c
            obtain ⟨b1, c20, c21, h20, h21, rfl⟩ := Counted.run_bind_inv_explicit h19c
            have hc20 : c20 ≤ Krf := (hrf l1).run_le h20
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h21
              obtain ⟨heq, hc21⟩ := run_pure_inv h21
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, _, rfl⟩ := heq
              dsimp only
              rw [hSent0]
              refine ⟨Nat.le_refl _, send_from_nosend_le
                (Nat.le_trans (send_from_nosend_never_f_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 htm_le hcs hc20 hc21) (Nat.le_add_right _ _))⟩
            | true =>
              simp only [↓reduceIte] at h21
              obtain ⟨_, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h21
              have hca := (run_lift_inv ha).2
              obtain ⟨heq, hcb⟩ := run_pure_inv hb
              simp only [Prod.mk.injEq] at heq
              obtain ⟨rfl, _, rfl⟩ := heq
              dsimp only
              rw [hSent0]
              refine ⟨Nat.le_refl _, send_from_nosend_le
                (Nat.le_trans (send_from_nosend_never_t_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 htm_le hcs hc20 hca hcb) (Nat.le_add_right _ _))⟩
          · rw [ite_eq_right hlt] at h19c
            obtain ⟨heq, hce⟩ := run_pure_inv h19c
            simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, _, rfl⟩ := heq
            dsimp only
            rw [hSent0]
            refine ⟨Nat.le_refl _, send_from_nosend_le
              (Nat.le_trans (send_from_nosend_never_old_le hc0 hc2 hc4 hc6 hc8 hc10 hc12 hc14 hc16 hc18 htm_le hcs hce) (Nat.le_add_right _ _))⟩

theorem router.Router.send_from.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (slotSent : queue.Queue Slots → Nat)
    (self : router.Router Ports Routes Slots R) («at» : Usize) (held : memory.Held) (allowFresh : Bool)
    {L Dmin Kpiece Kadv Khdr Kwrap KwriteBase KwriteByte Kpad Kwant Kres Krf : Nat}
    (hDpos : 0 < Dmin)
    (hSent0 : slotSent self.queue = held.sent.val)
    (hHasSent : ∀ q0 sent1 q1 c,
      (queue.Queue.has_sent slotRoom q0 «at» sent1).run = ok (q1, c) → slotSent q1 = sent1.val)
    (hIsAsked : ∀ q0 q1 c,
      (queue.Queue.is_asked slotRoom q0 «at»).run = ok (q1, c) → slotSent q1 = slotSent q0)
    (hoctsLen : ∀ q' sl octs c1 c2,
      (queue.Queue.slot slotRoom q' «at»).run = ok (sl, c1) →
      (memory.Slot.impl.octets sl).run = ok (octs, c2) → octs.length ≤ L)
    (hpiece : ∀ octs s mtu, Bounded (cuts.piece octs s mtu) Kpiece)
    (hpieceProg : ∀ octs s mtu piece c,
      (cuts.piece octs s mtu).run = ok (piece, c) →
      piece.more = true → Dmin ≤ piece.data.val ∧ s.val + piece.data.val ≤ octs.length)
    (hadv : ∀ l ms, Bounded (fictionet_layer_link.Counted.Link.advance
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms) Kadv)
    (hhdr : ∀ l nh i2, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l { next_hop := nh, bytes := i2, tos := 0#u8 }) Khdr)
    (hwrap : ∀ l ms nh i2 out, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms { next_hop := nh, bytes := i2, tos := 0#u8 } out) Kwrap)
    (hwrite : ∀ octs piece s2, Bounded (cuts.write octs piece s2)
      (KwriteBase + piece.data.val * KwriteByte))
    (hwriteLast : ∀ octs (s : Usize) piece s2, piece.more = false →
      Bounded (cuts.write octs piece s2) (KwriteBase + (L - s.val) * KwriteByte))
    (hpad : ∀ (link : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (end_ len : Usize) (s4 : Slice U8),
      len = core.cmp.impls.OrdUsize.max end_ link.least →
      s4.length ≤ len.val - end_.val → s4.length ≤ Kpad)
    (hwant : ∀ l ms nh i2, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms { next_hop := nh, bytes := i2, tos := 0#u8 }) Kwant)
    (hres : ∀ l nh, Bounded (fictionet_layer_link.Counted.Link.resolving
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l nh) Kres)
    (hrf : ∀ l nh, Bounded (fictionet_layer_link.Counted.Link.resolution_failed
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l nh) Krf) :
    Bounded (router.Router.send_from portRoom routeRoom slotRoom rule dev self «at» held allowFresh)
      (1 + table.Table.now_ms.cost +
        fragPot Dmin (sendFromFragFixedCost Kpiece Kadv Khdr Kwrap KwriteBase Kpad) KwriteByte (L - held.sent.val) +
        (sendFromNoSendCost Kpiece Kadv Khdr Kwant Kres Krf + Kres)) := by
  unfold router.Router.send_from
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.now_ms.bounded portRoom routeRoom self.table) (fun ms _ _ => ?_) (by omega)
  cases held.hop with
  | Host => exact Bounded.pure_le _ _
  | Port port nh =>
    refine Bounded.bind_sub (K₁ := fragPot Dmin (sendFromFragFixedCost Kpiece Kadv Khdr Kwrap KwriteBase Kpad)
      KwriteByte (L - held.sent.val) + (sendFromNoSendCost Kpiece Kadv Khdr Kwant Kres Krf + Kres))
      ?_ (fun ⟨_, _, _⟩ _ _ => Bounded.pure_le _ _) (by omega)
    apply bounded_of_run
    intro ⟨res, t', q'⟩ c hrun
    have h := (router.Router.send_from_loop.work_amortized portRoom routeRoom slotRoom dev
      slotSent self.table self.queue «at» held.is_asked allowFresh self.table.now ms port nh held.sent
      hDpos hSent0 hHasSent hIsAsked hoctsLen hpiece hpieceProg (fun l => hadv l ms) (fun l i2 => hhdr l nh i2)
      (fun l i2 out => hwrap l ms nh i2 out) hwrite hwriteLast hpad (fun l i2 => hwant l ms nh i2)
      (fun l => hres l nh) (fun l => hrf l nh) hrun).2
    exact Nat.le_trans (Nat.le_add_right c _) h

/-! ## 2. Amortized `send_waiting` -/

/-- Per-round overhead of `send_waiting_for_loop` when not dropping. -/
noncomputable abbrev sendWaitingAmortizedStepCost (Kns : Nat) : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + router.leaves_by.cost +
    Kns + queue.Queue.after.cost

/-- Cost paid from potential when a slot is dropped in `send_waiting_for_loop`. -/
noncomputable abbrev sendWaitingDropCost : Nat :=
  router.Router.drop_for.cost

theorem router.Router.send_waiting_for_loop.work_amortized {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (pot : router.Router Ports Routes Slots R → Nat)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R)
    (port : Usize) (asked : Bool) (steps : Usize) {S Kns : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hsendPot : ∀ s at_ held res s1 c,
      (router.Router.send_from portRoom routeRoom slotRoom rule dev s at_ held (!asked)).run = ok ((res, s1), c) →
      pot s1 ≤ pot s ∧ c + pot s1 ≤ pot s + Kns)
    (hdropForPot : ∀ s1 place e next1 s2 c,
      (router.Router.drop_for portRoom routeRoom slotRoom rule dev s1 place e).run = ok ((next1, s2), c) →
      pot s2 + sendWaitingDropCost ≤ pot s1)
    {bOut : Bool} {after : router.Router Ports Routes Slots R} {c : Nat}
    (hrun : (router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule dev
      next self port asked steps).run = ok ((bOut, after), c)) :
    pot after ≤ pot self ∧
    c + pot after ≤
      pot self + (S - steps.val) * sendWaitingAmortizedStepCost Kns + (1 + queue.Queue.len.cost) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps bOut after c with
  | _ k ih =>
    subst hk
    rw [router.Router.send_waiting_for_loop.eq_def] at hrun
    cases next with
    | none =>
      dsimp only at hrun
      obtain ⟨heq, rfl⟩ := run_pure_inv hrun
      obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨Nat.le_refl _, by omega⟩
    | some place =>
      dsimp only at hrun
      obtain ⟨_, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hrun
      have hc0 : c0 = 1 := run_tick_inv h0
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
      have hc2 : c2 ≤ queue.Queue.len.cost := (queue.Queue.len.bounded slotRoom self.queue).run_le h2
      have hi : i.val ≤ S := hlen self i c2 h2
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        obtain ⟨steps1, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
        obtain ⟨hs1eq, hc4⟩ := run_lift_inv h4
        obtain rfl := Library.ok_inj (hnxt.symm.trans hs1eq)
        obtain ⟨sl, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
        have hc6 : c6 ≤ queue.Queue.slot.cost := (queue.Queue.slot.bounded slotRoom self.queue place.at).run_le h6
        by_cases hneq : (sl.held.is_asked != asked) = true
        · rw [ite_eq_left hneq] at h7
          obtain ⟨next1, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h7
          have hca : ca ≤ queue.Queue.after.cost := (queue.Queue.after.bounded slotRoom self.queue place).run_le ha
          obtain ⟨hpotIh, hcostIh⟩ := ih (S - nxt.val) (by omega) next1 self nxt hb rfl
          refine ⟨hpotIh, ?_⟩
          rw [hstep, Nat.add_mul, Nat.one_mul]
          unfold sendWaitingAmortizedStepCost at hcostIh ⊢; omega
        · rw [ite_eq_right hneq] at h7
          obtain ⟨b, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
          have hc8 : c8 ≤ router.leaves_by.cost := (router.leaves_by.bounded sl.held.hop port).run_le h8
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9
            obtain ⟨next1, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h9
            have hca : ca ≤ queue.Queue.after.cost := (queue.Queue.after.bounded slotRoom self.queue place).run_le ha
            obtain ⟨hpotIh, hcostIh⟩ := ih (S - nxt.val) (by omega) next1 self nxt hb rfl
            refine ⟨hpotIh, ?_⟩
            rw [hstep, Nat.add_mul, Nat.one_mul]
            unfold sendWaitingAmortizedStepCost at hcostIh ⊢; omega
          | true =>
            simp only [↓reduceIte] at h9
            obtain ⟨⟨s1, self1⟩, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h9
            obtain ⟨hpot1, hcost1⟩ := hsendPot self place.at sl.held s1 self1 ca ha
            cases s1 with
            | Ended «end» =>
              obtain ⟨⟨next1, self2⟩, cc, cd, hc, hd, rfl⟩ := Counted.run_bind_inv_explicit hb
              have hcc := (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
                self1 place «end»).run_le hc
              have hdfPot := hdropForPot self1 place «end» next1 self2 cc hc
              obtain ⟨hpotIh, hcostIh⟩ := ih (S - nxt.val) (by omega) next1 self2 nxt hd rfl
              refine ⟨by omega, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]
              unfold sendWaitingAmortizedStepCost sendWaitingDropCost at *
              omega
            | Waits | Ask =>
              obtain ⟨next1, cc, cd, hc, hd, rfl⟩ := Counted.run_bind_inv_explicit hb
              have hcc := (queue.Queue.after.bounded slotRoom self1.queue place).run_le hc
              obtain ⟨hpotIh, hcostIh⟩ := ih (S - nxt.val) (by omega) next1 self1 nxt hd rfl
              refine ⟨Nat.le_trans hpotIh hpot1, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]
              unfold sendWaitingAmortizedStepCost at hcostIh ⊢; omega
            | Blocked =>
              obtain ⟨heq, hcb⟩ := run_pure_inv hb
              obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              refine ⟨hpot1, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]
              unfold sendWaitingAmortizedStepCost; omega
      · rw [ite_eq_right hlt] at h3
        obtain ⟨heq, rfl⟩ := run_pure_inv h3
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact ⟨Nat.le_refl _, by omega⟩

theorem router.Router.send_waiting.work_amortized {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (pot : router.Router Ports Routes Slots R → Nat)
    (self : router.Router Ports Routes Slots R) (port : Usize) {S Kns : Nat}
    (hpmutPot : ∀ t,
      (∃ o back, fictionet_router.table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
        (t = back none ∨ ∃ used, o = some used ∧
          t = back (some { used with wake := core.num.U64.MAX, is_blocked := false }))) →
      pot { self with table := t } ≤ pot self)
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hsendPot : ∀ allowFresh s at_ held res s1 c,
      (router.Router.send_from portRoom routeRoom slotRoom rule dev s at_ held allowFresh).run = ok ((res, s1), c) →
      pot s1 ≤ pot s ∧ c + pot s1 ≤ pot s + Kns)
    (hdropForPot : ∀ s1 place e next1 s2 c,
      (router.Router.drop_for portRoom routeRoom slotRoom rule dev s1 place e).run = ok ((next1, s2), c) →
      pot s2 + sendWaitingDropCost ≤ pot s1)
    {after : router.Router Ports Routes Slots R} {c : Nat}
    (hrun : (router.Router.send_waiting portRoom routeRoom slotRoom rule dev self port).run = ok (after, c)) :
    pot after ≤ pot self ∧
    c + pot after ≤
      pot self + (1 + table.Table.port_mut.cost +
        2 * (1 + queue.Queue.impl.first.cost + S * sendWaitingAmortizedStepCost Kns + (1 + queue.Queue.len.cost))) := by
  unfold router.Router.send_waiting at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hrun
  have hc0 : c0 = 1 := run_tick_inv h0
  obtain ⟨⟨o, back⟩, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h1
  have hc4 := (table.Table.port_mut.bounded portRoom routeRoom self.table port).run_le h4
  have hpmRaw := (table.Table.port_mut.erase portRoom routeRoom self.table port (o, back)).mpr ⟨c4, h4⟩
  obtain ⟨t, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
  have ⟨hpotT, hc6⟩ : pot { self with table := t } ≤ pot self ∧ c6 = 0 := by
    cases o with
    | none =>
      obtain ⟨rfl, hc6⟩ := run_pure_inv h6
      exact ⟨hpmutPot (back none) ⟨none, back, hpmRaw, Or.inl rfl⟩, hc6⟩
    | some used =>
      obtain ⟨rfl, hc6⟩ := run_pure_inv h6
      exact ⟨hpmutPot _ ⟨some used, back, hpmRaw, Or.inr ⟨used, rfl, rfl⟩⟩, hc6⟩
  have hfor : ∀ s0 asked bOut sOut cf,
      (router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev s0 port asked).run = ok ((bOut, sOut), cf) →
      pot sOut ≤ pot s0 ∧
      cf + pot sOut ≤ pot s0 + (1 + queue.Queue.impl.first.cost + S * sendWaitingAmortizedStepCost Kns + (1 + queue.Queue.len.cost)) := by
    intro s0 asked bOut sOut cf hforRun
    unfold router.Router.send_waiting_for at hforRun
    obtain ⟨_, fa, fb, hfa, hfb, rfl⟩ := Counted.run_bind_inv_explicit hforRun
    have hfa1 : fa = 1 := run_tick_inv hfa
    obtain ⟨next, fc, fd, hfc, hfd, rfl⟩ := Counted.run_bind_inv_explicit hfb
    have hfc1 := (queue.Queue.impl.first.bounded slotRoom s0.queue).run_le hfc
    obtain ⟨hpL, hcL⟩ :=
      router.Router.send_waiting_for_loop.work_amortized portRoom routeRoom slotRoom rule dev
        pot next s0 port asked 0#usize hlen (hsendPot (!asked)) hdropForPot hfd
    have h0v : (0#usize : Usize).val = 0 := rfl
    rw [h0v, Nat.sub_zero] at hcL
    exact ⟨hpL, by omega⟩
  obtain ⟨⟨b1, s1⟩, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
  obtain ⟨hpot1, hcost1⟩ := hfor { self with table := t } true b1 s1 c8 h8
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h9
    obtain ⟨rfl, hc9⟩ := run_pure_inv h9
    exact ⟨Nat.le_trans hpot1 hpotT, by omega⟩
  | true =>
    simp only [↓reduceIte] at h9
    obtain ⟨⟨b2, s2⟩, c10, c11, h10, h11, rfl⟩ := Counted.run_bind_inv_explicit h9
    obtain ⟨hpot2, hcost2⟩ := hfor s1 false b2 s2 c10 h10
    obtain ⟨rfl, hc11⟩ := run_pure_inv h11
    exact ⟨Nat.le_trans hpot2 (Nat.le_trans hpot1 hpotT), by omega⟩

/-! ## 3. `send_own_loop` and `send_own` -/

/-- Fixed cost per round of `send_own_loop`. -/
noncomputable abbrev sendOwnStepCost (Kprep Kemit : Nat) : Nat :=
  3 + Kprep + Kemit

/-- Exit cost of `send_own_loop` when stopping without emitting. -/
noncomputable abbrev sendOwnExitCost (Kprep : Nat) : Nat :=
  2 + Kprep +
    fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.cost

theorem router.Router.send_own_loop.work_le {Ports Routes D : Type}
    (dev : fictionet_stack.device.Device D)
    (portMutBack : Option (interface.Used D) → table.Table Ports Routes)
    (owed : interface.Used D → Nat)
    (ms : U64) (now : fictionet_stack.time.Instant) (used : interface.Used D)
    {Kprep Kemit : Nat}
    (hprep : ∀ l, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms) Kprep)
    (hemit : ∀ l s, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms s) Kemit)
    (hemitDec : ∀ (u : interface.Used D) own l c1 s l1 s1 c2 d1,
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        u.link ms).run = ok ((some own, l), c1) →
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l ms s).run = ok ((l1, s1), c2) →
      owed { u with device := d1, link := l1 } < owed u) :
    Bounded (router.Router.send_own_loop dev portMutBack ms now used)
      (owed used * sendOwnStepCost Kprep Kemit + sendOwnExitCost Kprep) := by
  apply bounded_of_run
  intro t' c hrun
  generalize hk : owed used = k
  induction k using Nat.strong_induction_on generalizing used t' c with
  | _ k ih =>
    subst hk
    rw [router.Router.send_own_loop.eq_def] at hrun
    obtain ⟨⟨o, l⟩, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hrun
    have hc0 : c0 ≤ Kprep := (hprep used.link).run_le h0
    cases o with
    | none =>
      obtain ⟨_, hc1⟩ := run_pure_inv h1
      unfold sendOwnExitCost; omega
    | some own =>
      obtain ⟨_, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
      have hc2 : c2 = 1 := run_tick_inv h2
      obtain ⟨⟨o1, tback⟩, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
      have hc4 : c4 = 1 := (run_storage_inv h4).2
      cases o1 with
      | none =>
        obtain ⟨l1, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
        have hc6 := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.bounded
          fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          l ms).run_le h6
        obtain ⟨_, hc7⟩ := run_pure_inv h7
        unfold sendOwnExitCost; omega
      | some out =>
        dsimp only at h5
        split at h5
        · obtain ⟨⟨s, ib⟩, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
          have hc6 : c6 = 0 := (run_lift_inv h6).2
          obtain ⟨⟨l1, s1⟩, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
          have hc8 : c8 ≤ Kemit := (hemit l s).run_le h8
          obtain ⟨t1, c10, c11, h10, h11, rfl⟩ := Counted.run_bind_inv_explicit h9
          have hc10 : c10 = 1 := (run_storage_inv h10).2
          have hdec : owed { used with device := t1, link := l1 } < owed used :=
            hemitDec used own l c0 s l1 s1 c8 t1 h0 h8
          have hih := ih _ hdec { used with device := t1, link := l1 } t' c11 h11 rfl
          have hmul : (owed { used with device := t1, link := l1 } + 1) * sendOwnStepCost Kprep Kemit ≤
              owed used * sendOwnStepCost Kprep Kemit :=
            Nat.mul_le_mul_right _ hdec
          rw [Nat.add_mul, Nat.one_mul] at hmul
          unfold sendOwnStepCost sendOwnExitCost at *; omega
        · obtain ⟨l1, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
          have hc6 := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred.bounded
            fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
            l ms).run_le h6
          obtain ⟨_, hc7⟩ := run_pure_inv h7
          unfold sendOwnExitCost; omega

theorem router.Router.send_own.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (owed : interface.Used D → Nat)
    (self : router.Router Ports Routes Slots R) (port : Usize) {N Kprep Kemit : Nat}
    (howed : ∀ u : interface.Used D, owed u ≤ N)
    (hprep : ∀ l ms, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms) Kprep)
    (hemit : ∀ l ms s, Bounded (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
      fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      l ms s) Kemit)
    (hemitDec : ∀ ms (u : interface.Used D) own l c1 s l1 s1 c2 d1,
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        u.link ms).run = ok ((some own, l), c1) →
      (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
        fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        l ms s).run = ok ((l1, s1), c2) →
      owed { u with device := d1, link := l1 } < owed u) :
    Bounded (router.Router.send_own portRoom routeRoom slotRoom rule dev self port)
      (1 + table.Table.now_ms.cost + table.Table.port_mut.cost +
        N * sendOwnStepCost Kprep Kemit + sendOwnExitCost Kprep) := by
  unfold router.Router.send_own
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.now_ms.bounded portRoom routeRoom self.table) (fun ms _ _ => ?_) (by omega)
  refine Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self.table port) (fun ⟨o, back⟩ _ _ => ?_) (by omega)
  cases o with
  | none => dsimp only; exact Bounded.pure_le _ _
  | some used =>
    have hloop : Bounded (router.Router.send_own_loop dev back ms self.table.now used)
        (N * sendOwnStepCost Kprep Kemit + sendOwnExitCost Kprep) :=
      (router.Router.send_own_loop.work_le dev back owed ms self.table.now used
        (fun l => hprep l ms) (fun l s => hemit l ms s) (hemitDec ms)).mono (by
        have := Nat.mul_le_mul_right (sendOwnStepCost Kprep Kemit) (howed used)
        omega)
    exact Bounded.bind_sub hloop (fun _ _ _ => Bounded.pure_le _ _) (by omega)

end fictionet_router.Counted
