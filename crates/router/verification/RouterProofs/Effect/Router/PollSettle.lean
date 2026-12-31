import RouterProofs.Effect.Router.PollSettleBase
import RouterProofs.Effect.Table.Clock

/-! # Quiet-poll settling postconditions for `router::Router::poll`

Proves phase 3 (`send_from`, `send_waiting`, `send_own`, `serve`, `poll_loop2`)
and the top-level `quiet_poll_settled` theorem: a single quiet `router.Router.poll`
on `RouterAccept.recording driver` leaves every active port with `has_more = false`,
`ms < wake`, and its link settled at `ms = table.now_ms()`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section PollSettle

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
  (routeRoom : room.Room Routes RouterAccept.RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
  (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
  {LinkPre TimersSettled : Nat → Effect.Interface.PlacesLink → Prop}
  (hc : SettleContract portRoom routeRoom slotRoom rule driver portsIn LinkPre TimersSettled)

include hc

/-! ### Phase 2 (loop) and Phase 3: `poll_loop1`, `serve`, and `poll_loop2` -/

theorem poll_loop1_quiet (ports : Usize) (ms : Nat) :
    ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
      (portsIn self.table.ports).length = ports.val →
      (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
      (∀ j, j < ports.val → ActiveAt (portsIn self.table.ports) j (fun u => TimersSettled ms u.link)) →
      (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (fun u => u.has_more = false)) →
      Counted.OkThen (router.Router.poll_loop1 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after =>
          (∀ p, (RouterAccept.recordAt (portsIn after.table.ports) p).1.length ≤
            (RouterAccept.recordAt (portsIn self.table.ports) p).1.length) →
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = ports.val ∧
          (∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => TimersSettled ms u.link)) ∧
          (∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => u.has_more = false))) := by
  have hloop : ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
      Counted.OkThen (router.Router.poll_loop1 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after =>
          (∀ p, (RouterAccept.recordAt (portsIn self.table.ports) p).1.length ≤
            (RouterAccept.recordAt (portsIn after.table.ports) p).1.length) ∧
          ((portsIn self.table.ports).length = ports.val →
           (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
           (∀ j, j < ports.val → ActiveAt (portsIn self.table.ports) j (fun u => TimersSettled ms u.link)) →
           (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (fun u => u.has_more = false)) →
           (∀ p, (RouterAccept.recordAt (portsIn after.table.ports) p).1.length ≤
             (RouterAccept.recordAt (portsIn self.table.ports) p).1.length) →
           after.table.now = self.table.now ∧
           (portsIn after.table.ports).length = ports.val ∧
           (∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => TimersSettled ms u.link)) ∧
           (∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => u.has_more = false)))) := by
    apply router.Router.poll_loop1.fixpoint_induct
      (motive := fun f => ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
        Counted.OkThen (f self port)
          (fun after =>
            (∀ p, (RouterAccept.recordAt (portsIn self.table.ports) p).1.length ≤
              (RouterAccept.recordAt (portsIn after.table.ports) p).1.length) ∧
            ((portsIn self.table.ports).length = ports.val →
             (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
             (∀ j, j < ports.val → ActiveAt (portsIn self.table.ports) j (fun u => TimersSettled ms u.link)) →
             (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (fun u => u.has_more = false)) →
             (∀ p, (RouterAccept.recordAt (portsIn after.table.ports) p).1.length ≤
               (RouterAccept.recordAt (portsIn self.table.ports) p).1.length) →
             after.table.now = self.table.now ∧
             (portsIn after.table.ports).length = ports.val ∧
             (∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => TimersSettled ms u.link)) ∧
             (∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => u.has_more = false)))))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro rec ih self port
      rw [Counted.okThen_iff]
      intro after h
      dsimp only at h
      by_cases hlt : port < ports
      · rw [ite_eq_left hlt] at h
        obtain ⟨self1, hta, h1⟩ := Library.bind_ok_inv h
        obtain ⟨port1, hport1, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨z, hz, hp1v⟩ := Loop.loopIndex_next port ports hlt
        obtain rfl := Library.ok_inj (hport1.symm.trans hz)
        have htaMono := hc.came_mono_take_all self port self1 hta
        obtain ⟨hloopMono, hihRest⟩ := (Counted.okThen_iff _ _).mp (ih self1 port1) after h2
        refine ⟨fun p => Nat.le_trans (htaMono p) (hloopMono p),
          fun hplen hpos htimers hprev hquiet => ?_⟩
        have htaQuiet : (RouterAccept.recordAt (portsIn self1.table.ports) port.val).1.length ≤
            (RouterAccept.recordAt (portsIn self.table.ports) port.val).1.length := by
          have := hquiet port.val; have := hloopMono port.val; omega
        have hremQuiet : ∀ p, (RouterAccept.recordAt (portsIn after.table.ports) p).1.length ≤
            (RouterAccept.recordAt (portsIn self1.table.ports) p).1.length := by
          intro p; have := hquiet p; have := htaMono p; omega
        obtain ⟨hq1, hnow1, hlen1, htim1, hother1, hport1Nm⟩ :=
          take_all_quiet portRoom routeRoom slotRoom rule driver portsIn hc hta hpos htaQuiet
            (fun j hj => htimers j (hplen ▸ hj))
        have hplen1 : (portsIn self1.table.ports).length = ports.val := hlen1.trans hplen
        have hprev1 : ∀ j, j < port1.val → ActiveAt (portsIn self1.table.ports) j (fun u => u.has_more = false) := by
          intro j hj
          by_cases heq : j = port.val
          · exact heq ▸ hport1Nm
          · exact hother1 j heq (hprev j (by omega))
        obtain ⟨hnow2, hlen2, htim2, hnm2⟩ :=
          hihRest hplen1 (hq1.symm ▸ hpos) (fun j hj => htim1 j (hplen1.symm ▸ hj)) hprev1 hremQuiet
        exact ⟨hnow2.trans hnow1, hlen2, htim2, hnm2⟩
      · rw [ite_eq_right hlt] at h
        obtain rfl := Library.ok_inj h
        exact ⟨fun _ => Nat.le_refl _, fun hplen _ htimers hprev _ =>
          ⟨rfl, hplen, htimers, fun j hj => hprev j (by scalar_tac)⟩⟩
  intro self port hplen hpos htimers hprev
  rw [Counted.okThen_iff]
  intro after h hquiet
  exact ((Counted.okThen_iff _ _).mp (hloop self port) after h).2 hplen hpos htimers hprev hquiet

private theorem send_from_loop_settled («at» : Usize) (b allowFresh : Bool) (now : RouterAccept.Instant)
    (ms : U64) (port : Usize) (nextHop : fictionet_core.addresses.Address)
    (hms : ms.val < U64.max - 1) :
    ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize),
      ActiveAt (portsIn t.ports) port.val (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) →
      Counted.OkThen (router.Router.send_from_loop portRoom routeRoom slotRoom
          (RouterAccept.recording driver) t q «at» b allowFresh now ms port nextHop sent)
        (fun res =>
          res.2.1.now = t.now ∧
          (portsIn res.2.1.ports).length = (portsIn t.ports).length ∧
          (∀ j, j ≠ port.val → (portsIn res.2.1.ports)[j]? = (portsIn t.ports)[j]?) ∧
          ActiveAt (portsIn res.2.1.ports) port.val
            (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link)) := by
  apply router.Router.send_from_loop.fixpoint_induct
    (motive := fun f => ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize),
      ActiveAt (portsIn t.ports) port.val (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) →
      Counted.OkThen (f t q sent)
        (fun res =>
          res.2.1.now = t.now ∧
          (portsIn res.2.1.ports).length = (portsIn t.ports).length ∧
          (∀ j, j ≠ port.val → (portsIn res.2.1.ports)[j]? = (portsIn t.ports)[j]?) ∧
          ActiveAt (portsIn res.2.1.ports) port.val
            (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih t q sent hact
    rw [Counted.okThen_iff]
    intro res h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h3
      have hmn := hc.port_mut_none t port back hpm
      exact ⟨hmn.1, by rw [hmn.2.1], fun j _ => by rw [hmn.2.1],
        activeAt_of_port_mut_none_same portRoom routeRoom slotRoom rule driver portsIn hc hpm⟩
    | some used =>
      obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some t port used back hpm).1
      obtain ⟨hnm, hwake, hts⟩ := hact p0 used hp0 hu0
      obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨piece, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨l, hl, h8⟩ := Library.bind_ok_inv h7
      have hts1 := hc.link_advance used.link l ms hts hl
      obtain ⟨⟨s1, l1⟩, hhdr, h9⟩ := Library.bind_ok_inv h8
      have hts2 := hc.link_header l l1 ms.val _ s1 hts1 hhdr
      cases s1 with
      | Now _ =>
        obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
        obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨⟨o1, tback⟩, _, h13⟩ := Library.bind_ok_inv h12
        cases o1 with
        | none =>
          obtain ⟨i4, hi4, h14⟩ := Library.bind_ok_inv h13
          have hi4eq : i4 = core.num.U64.saturating_add ms 1#u64 := (Library.ok_inj hi4).symm
          obtain ⟨l2, hdef, h15⟩ := Library.bind_ok_inv h14
          obtain rfl := Library.ok_inj h15
          have hls := (hc.link_deferred l1 l2 ms hts2 hdef).1
          let used1 := { used with device := tback none, link := l2, wake := i4, is_blocked := true }
          have hms1 := (hc.port_mut_some t port used back hpm).2 used1
          exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
            activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
              (u' := used1) ⟨hnm, by dsimp only [used1]; rw [hi4eq]; exact u64_saturating_add_one_gt ms hms, hls⟩⟩
        | some out =>
          simp only [Std.uncurry_apply_pair] at h13
          split at h13
          · obtain ⟨⟨l2, _⟩, hwrap, h14⟩ := Library.bind_ok_inv h13
            have hts3 := hc.link_wrap l1 l2 ms _ out _ hts2 hwrap
            obtain ⟨⟨_, _⟩, _, h15⟩ := Library.bind_ok_inv h14
            obtain ⟨_, _, h16⟩ := Library.bind_ok_inv h15
            obtain ⟨⟨_, _⟩, _, h17⟩ := Library.bind_ok_inv h16
            obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17
            obtain ⟨t2, _, h19⟩ := Library.bind_ok_inv h18
            have hms1 := (hc.port_mut_some t port used back hpm).2 { used with device := t2, link := l2 }
            have hact1 := activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
              (P := fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link)
              (u' := { used with device := t2, link := l2 }) ⟨hnm, hwake, hts3⟩
            cases hpmore : piece.more with
            | true =>
              rw [hpmore] at h19
              simp only [↓reduceIte] at h19
              obtain ⟨sent1, _, h20⟩ := Library.bind_ok_inv h19
              obtain ⟨q1, _, h21⟩ := Library.bind_ok_inv h20
              obtain ⟨hnowIh, hlenIh, hotherIh, hactIh⟩ := (Counted.okThen_iff _ _).mp (ih _ q1 sent1 hact1) res h21
              exact ⟨hnowIh.trans hms1.1, hlenIh.trans hms1.2.1,
                fun j hne => (hotherIh j hne).trans (hms1.2.2.2 j hne), hactIh⟩
            | false =>
              rw [hpmore] at h19
              simp only [Bool.false_eq_true, ↓reduceIte] at h19
              obtain rfl := Library.ok_inj h19
              exact ⟨hms1.1, hms1.2.1, hms1.2.2.2, hact1⟩
          · obtain ⟨i5, hi5, h14⟩ := Library.bind_ok_inv h13
            have hi5eq : i5 = core.num.U64.saturating_add ms 1#u64 := (Library.ok_inj hi5).symm
            obtain ⟨l2, hdef, h15⟩ := Library.bind_ok_inv h14
            obtain rfl := Library.ok_inj h15
            have hls := (hc.link_deferred l1 l2 ms hts2 hdef).1
            let used1 := { used with device := tback (some out), link := l2, wake := i5, is_blocked := true }
            have hms1 := (hc.port_mut_some t port used back hpm).2 used1
            exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
              activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
                (u' := used1) ⟨hnm, by dsimp only [used1]; rw [hi5eq]; exact u64_saturating_add_one_gt ms hms, hls⟩⟩
      | Later =>
        have htail : ∀ (l2 : Effect.Interface.PlacesLink), TimersSettled ms.val l2 →
            (do
              let b1 ← fictionet_layer_link.Link.resolving
                fictionet_layer_link.memory.RouterLink.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn8ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                l2 nextHop
              if b1 then
                let q1 ← queue.Queue.is_asked slotRoom q «at»
                let t1 := back (some { used with link := l2 })
                ok (router.Sent.Waits, t1, q1)
              else
                let t1 := back (some { used with link := l2 })
                ok (router.Sent.Ended table.End.Full, t1, q)) = ok res →
            res.2.1.now = t.now ∧
            (portsIn res.2.1.ports).length = (portsIn t.ports).length ∧
            (∀ j, j ≠ port.val → (portsIn res.2.1.ports)[j]? = (portsIn t.ports)[j]?) ∧
            ActiveAt (portsIn res.2.1.ports) port.val
              (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) := fun l2 hts3 h10 => by
          obtain ⟨b1, _, h11⟩ := Library.bind_ok_inv h10
          have hms1 := (hc.port_mut_some t port used back hpm).2 { used with link := l2 }
          have hact1 := activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
            (P := fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link)
            (u' := { used with link := l2 }) ⟨hnm, hwake, hts3⟩
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h11
            obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
            obtain rfl := Library.ok_inj h12
            exact ⟨hms1.1, hms1.2.1, hms1.2.2.2, hact1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h11
            obtain rfl := Library.ok_inj h11
            exact ⟨hms1.1, hms1.2.1, hms1.2.2.2, hact1⟩
        cases b with
        | true =>
          simp only [↓reduceIte] at h9
          exact htail l1 hts2 h9
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          cases allowFresh with
          | true =>
            simp only [↓reduceIte] at h9
            obtain ⟨l2, hl2, h10⟩ := Library.bind_ok_inv h9
            exact htail l2 (hc.link_want l1 l2 ms _ hts2 hl2) h10
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9
            by_cases hsent0 : sent = 0#usize
            · simp only [ite_eq_left hsent0] at h9
              obtain ⟨b0, _, h10⟩ := Library.bind_ok_inv h9
              cases b0 with
              | true =>
                simp only [↓reduceIte] at h10
                obtain ⟨l2, hl2, h11⟩ := Library.bind_ok_inv h10
                exact htail l2 (hc.link_want l1 l2 ms _ hts2 hl2) h11
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h10
                obtain rfl := Library.ok_inj h10
                have hms1 := (hc.port_mut_some t port used back hpm).2 { used with link := l1 }
                exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
                  activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm ⟨hnm, hwake, hts2⟩⟩
            · simp only [ite_eq_right hsent0] at h9
              obtain ⟨l2, hl2, h10⟩ := Library.bind_ok_inv h9
              exact htail l2 (hc.link_want l1 l2 ms _ hts2 hl2) h10
      | Never _ =>
        cases b with
        | true =>
          simp only [↓reduceIte] at h9
          obtain rfl := Library.ok_inj h9
          have hms1 := (hc.port_mut_some t port used back hpm).2 { used with link := l1 }
          exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
            activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm ⟨hnm, hwake, hts2⟩⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          obtain ⟨i3, _, h10a⟩ := Library.bind_ok_inv h9
          obtain ⟨i4, _, h10b⟩ := Library.bind_ok_inv h10a
          obtain ⟨i5, _, h10c⟩ := Library.bind_ok_inv h10b
          by_cases hlt : ms < i5
          · rw [ite_eq_left hlt] at h10c
            obtain ⟨b1, _, h10⟩ := Library.bind_ok_inv h10c
            cases b1 with
            | true =>
              simp only [↓reduceIte] at h10
              obtain ⟨i6, hi6, h11⟩ := Library.bind_ok_inv h10
              have hi6eq : i6 = core.num.U64.saturating_add ms 1#u64 := (Library.ok_inj hi6).symm
              obtain rfl := Library.ok_inj h11
              have hms1 := (hc.port_mut_some t port used back hpm).2 { used with link := l1, wake := i6 }
              exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
                activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
                  ⟨hnm, by rw [hi6eq]; exact u64_saturating_add_one_gt ms hms, hts2⟩⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h10
              obtain rfl := Library.ok_inj h10
              have hms1 := (hc.port_mut_some t port used back hpm).2 { used with link := l1 }
              exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
                activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm ⟨hnm, hwake, hts2⟩⟩
          · rw [ite_eq_right hlt] at h10c
            obtain rfl := Library.ok_inj h10c
            have hms1 := (hc.port_mut_some t port used back hpm).2 { used with link := l1 }
            exact ⟨hms1.1, hms1.2.1, hms1.2.2.2,
              activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm ⟨hnm, hwake, hts2⟩⟩

private theorem send_waiting_for_loop_settled (port : Usize) (asked : Bool) (ms : U64) (hms : ms.val < U64.max - 1) :
    ∀ (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize),
      table.Table.now_ms portRoom routeRoom self.table = ok ms →
      ActiveAt (portsIn self.table.ports) port.val
        (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) →
      Counted.OkThen (router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) next self port asked steps)
        (fun res =>
          res.2.table.now = self.table.now ∧
          (portsIn res.2.table.ports).length = (portsIn self.table.ports).length ∧
          (∀ j (P : interface.Used (RouterAccept.Recorded D) → Prop), j ≠ port.val →
            (∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
              u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2) →
            ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn res.2.table.ports) j P) ∧
          ActiveAt (portsIn res.2.table.ports) port.val
            (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link)) := by
  apply router.Router.send_waiting_for_loop.fixpoint_induct
    (motive := fun f => ∀ (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize),
      table.Table.now_ms portRoom routeRoom self.table = ok ms →
      ActiveAt (portsIn self.table.ports) port.val
        (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) →
      Counted.OkThen (f next self steps)
        (fun res =>
          res.2.table.now = self.table.now ∧
          (portsIn res.2.table.ports).length = (portsIn self.table.ports).length ∧
          (∀ j (P : interface.Used (RouterAccept.Recorded D) → Prop), j ≠ port.val →
            (∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
              u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2) →
            ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn res.2.table.ports) j P) ∧
          ActiveAt (portsIn res.2.table.ports) port.val
            (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih next self steps hmsEq hact
    rw [Counted.okThen_iff]
    intro res h
    cases next with
    | none =>
      try dsimp only at h
      obtain rfl := Library.ok_inj h
      exact ⟨rfl, rfl, fun _ _ _ _ hj => hj, hact⟩
    | some place =>
      dsimp only at h
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h1
        obtain ⟨steps1, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨sl, _, h3⟩ := Library.bind_ok_inv h2
        by_cases hneq : (sl.held.is_asked != asked) = true
        · rw [ite_eq_left hneq] at h3
          obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3
          exact (Counted.okThen_iff _ _).mp (ih next1 self steps1 hmsEq hact) res h4
        · rw [ite_eq_right hneq] at h3
          obtain ⟨b, hb, h4⟩ := Library.bind_ok_inv h3
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h4
            obtain ⟨next1, _, h5⟩ := Library.bind_ok_inv h4
            exact (Counted.okThen_iff _ _).mp (ih next1 self steps1 hmsEq hact) res h5
          | true =>
            simp only [↓reduceIte] at h4
            obtain ⟨⟨s1, self1⟩, hsf, h5⟩ := Library.bind_ok_inv h4
            have hhopPort : ∃ addr, sl.held.hop = rules.Hop.Port port addr := by
              unfold router.leaves_by at hb
              cases hhp : sl.held.hop with
              | Host => rw [hhp] at hb; cases Library.ok_inj hb
              | Port by_ addr =>
                rw [hhp] at hb
                have hby : by_ = port := of_decide_eq_true (Library.ok_inj hb)
                exact ⟨addr, by rw [hby]⟩
            obtain ⟨addr, hhopEq⟩ := hhopPort
            unfold router.Router.send_from at hsf
            obtain ⟨ms0, hms0, hsf1⟩ := Library.bind_ok_inv hsf
            obtain rfl := hc.now_ms_det self.table ms ms0 hmsEq hms0
            rw [hhopEq] at hsf1
            obtain ⟨⟨s1', t', q'⟩, hsfLoop, hsf3⟩ := Library.bind_ok_inv hsf1
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hsf3)
            obtain ⟨hnow1, hlen1, hother1, hact1⟩ := (Counted.okThen_iff _ _).mp
              (send_from_loop_settled portRoom routeRoom slotRoom rule driver portsIn hc
                place.at sl.held.is_asked (!asked) self.table.now ms port addr hms self.table self.queue sl.held.sent hact)
              (s1', t', q') hsfLoop
            have hms1 : table.Table.now_ms portRoom routeRoom { self with table := t', queue := q' }.table = ok ms :=
              hc.now_ms_of_now_eq self.table t' ms hnow1.symm hmsEq
            have hPresP : ∀ u1 u2 : interface.Used (RouterAccept.Recorded D),
                u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link →
                (u1.has_more = false ∧ ms.val < u1.wake.val ∧ TimersSettled ms.val u1.link) →
                (u2.has_more = false ∧ ms.val < u2.wake.val ∧ TimersSettled ms.val u2.link) :=
              fun _ _ hm hw hl ⟨a, b, c⟩ => ⟨hm.trans a, hw ▸ b, hl ▸ c⟩
            cases s1' with
            | Ended «end» =>
              obtain ⟨⟨next1, self2⟩, hdf, h6⟩ := Library.bind_ok_inv h5
              obtain ⟨hnow2, hlen2, hdfAct⟩ := drop_for_preserves_state portRoom routeRoom slotRoom rule driver portsIn hc hPresP hdf
              have hms2 : table.Table.now_ms portRoom routeRoom self2.table = ok ms :=
                hc.now_ms_of_now_eq t' self2.table ms hnow2.symm hms1
              obtain ⟨hnowIh, hlenIh, hotherIh, hactIh⟩ :=
                (Counted.okThen_iff _ _).mp (ih next1 self2 steps1 hms2 (hdfAct port.val hact1)) res h6
              refine ⟨hnowIh.trans (hnow2.trans hnow1), hlenIh.trans (hlen2.trans hlen1), ?_, hactIh⟩
              intro j P hne hP hj
              obtain ⟨_, _, hdfP⟩ := drop_for_preserves_state portRoom routeRoom slotRoom rule driver portsIn hc hP hdf
              exact hotherIh j P hne hP (hdfP j (fun p u hp hu => hj p u (hother1 j hne ▸ hp) hu))
            | Waits | Ask =>
              obtain ⟨next1, _, h6⟩ := Library.bind_ok_inv h5
              obtain ⟨hnowIh, hlenIh, hotherIh, hactIh⟩ := (Counted.okThen_iff _ _).mp (ih next1 _ steps1 hms1 hact1) res h6
              exact ⟨hnowIh.trans hnow1, hlenIh.trans hlen1,
                fun j P hne hP hj => hotherIh j P hne hP (fun p u hp hu => hj p u (hother1 j hne ▸ hp) hu), hactIh⟩
            | Blocked =>
              obtain rfl := Library.ok_inj h5
              exact ⟨hnow1, hlen1,
                fun j P hne _ hj => fun p u hp hu => hj p u (hother1 j hne ▸ hp) hu, hact1⟩
      · rw [ite_eq_right hlt] at h1
        obtain rfl := Library.ok_inj h1
        exact ⟨rfl, rfl, fun _ _ _ _ hj => hj, hact⟩

private theorem send_own_loop_settled
    (portMutBack : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes)
    (ms : U64) (now : RouterAccept.Instant) :
    ∀ (used : interface.Used (RouterAccept.Recorded D)),
      used.has_more = false → ms.val < used.wake.val →
      TimersSettled ms.val used.link →
      Counted.OkThen (router.Router.send_own_loop (RouterAccept.recording driver) portMutBack ms now used)
        (fun t' => ∃ used', t' = portMutBack (some used') ∧ PortAfterQuietPoll ms.val used') := by
  apply router.Router.send_own_loop.fixpoint_induct
    (motive := fun f => ∀ (used : interface.Used (RouterAccept.Recorded D)),
      used.has_more = false → ms.val < used.wake.val →
      TimersSettled ms.val used.link →
      Counted.OkThen (f used)
        (fun t' => ∃ used', t' = portMutBack (some used') ∧ PortAfterQuietPoll ms.val used'))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih used hnm hwake hts
    rw [Counted.okThen_iff]
    intro t' h
    obtain ⟨⟨o, l⟩, hprep, h1⟩ := Library.bind_ok_inv h
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h1
      exact ⟨{ used with link := l }, rfl, ⟨hnm, hwake, hc.link_prepare_none used.link l ms hts hprep⟩⟩
    | some own =>
      have hl1 := hc.link_prepare_some used.link l ms own hts hprep
      obtain ⟨⟨o1, tback⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      cases o1 with
      | none =>
        obtain ⟨l1, hdef, h3⟩ := Library.bind_ok_inv h2
        obtain rfl := Library.ok_inj h3
        exact ⟨{ used with device := tback none, link := l1 }, rfl,
          ⟨hnm, hwake, (hc.link_deferred l l1 ms hl1 hdef).2⟩⟩
      | some out =>
        dsimp only at h2
        split at h2
        · obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨l1, _⟩, hemit, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨t1, _, h5⟩ := Library.bind_ok_inv h4
          have hl2 := hc.link_emit l l1 ms _ _ hl1 hemit
          exact (Counted.okThen_iff _ _).mp (ih { used with device := t1, link := l1 } hnm hwake hl2) t' h5
        · obtain ⟨l1, hdef, h3⟩ := Library.bind_ok_inv h2
          obtain rfl := Library.ok_inj h3
          exact ⟨{ used with device := tback (some out), link := l1 }, rfl,
            ⟨hnm, hwake, (hc.link_deferred l l1 ms hl1 hdef).2⟩⟩

private theorem serve_settled {self after : router.Router Ports Routes Slots R}
    {port : Usize} {ms : U64}
    (h : router.Router.serve portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port = ok after)
    (hmsEq : table.Table.now_ms portRoom routeRoom self.table = ok ms)
    (hportIn : ActiveAt (portsIn self.table.ports) port.val
      (fun u => u.has_more = false ∧ TimersSettled ms.val u.link)) :
    after.table.now = self.table.now ∧
    (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
    (∀ j (P : interface.Used (RouterAccept.Recorded D) → Prop), j ≠ port.val →
      (∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
        u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2) →
      ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn after.table.ports) j P) ∧
    ActiveAt (portsIn after.table.ports) port.val (PortAfterQuietPoll ms.val) := by
  have hmsLt := hc.now_ms_lt_max self.table ms hmsEq
  unfold router.Router.serve at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h1
    have hmn := hc.port_mut_none self.table port back hpm
    exact ⟨hmn.1, by rw [hmn.2.1],
      fun j P _ _ hj => activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hj,
      activeAt_of_port_mut_none_same portRoom routeRoom slotRoom rule driver portsIn hc hpm⟩
  | some used =>
    obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some self.table port used back hpm).1
    obtain ⟨hnm0, hts0⟩ := hportIn p0 used hp0 hu0
    obtain ⟨l, hunb, h2⟩ := Library.bind_ok_inv h1
    have hts1 := hc.link_unblocked used.link l ms.val hts0 hunb
    have hmsU := (hc.port_mut_some self.table port used back hpm).2 { used with link := l }
    obtain ⟨self1, hsw, h3⟩ := Library.bind_ok_inv h2
    unfold router.Router.send_waiting at hsw
    obtain ⟨⟨o2, back2⟩, hpm2, hsw2⟩ := Library.bind_ok_inv hsw
    obtain ⟨t2, ht2, hsw3⟩ := Library.bind_ok_inv hsw2
    have ht2Step : t2.now = self.table.now ∧ (portsIn t2.ports).length = (portsIn self.table.ports).length ∧
        (∀ j P, j ≠ port.val → ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn t2.ports) j P) ∧
        ActiveAt (portsIn t2.ports) port.val
          (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) := by
      cases o2 with
      | none =>
        obtain rfl := Library.ok_inj ht2
        have hmn2 := hc.port_mut_none _ port back2 hpm2
        exact ⟨hmn2.1.trans hmsU.1, (by rw [hmn2.2.1]; exact hmsU.2.1),
          fun j P hne hj => activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm2
            (activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hne hj),
          activeAt_of_port_mut_none_same portRoom routeRoom slotRoom rule driver portsIn hc hpm2⟩
      | some used2 =>
        obtain rfl := Library.ok_inj ht2
        obtain ⟨p2, hp2, hu2⟩ := (hc.port_mut_some _ port used2 back2 hpm2).1
        rw [hmsU.2.2.1] at hp2
        obtain rfl := Option.some.inj hp2
        dsimp only at hu2
        obtain rfl := Option.some.inj hu2
        let usedMax := { used with link := l, wake := core.num.U64.MAX, is_blocked := false }
        have hms2 := (hc.port_mut_some _ port _ back2 hpm2).2 usedMax
        exact ⟨hms2.1.trans hmsU.1, hms2.2.1.trans hmsU.2.1,
          fun j P hne hj => activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm2 hne
            (activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hne hj),
          activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm2
            (u' := usedMax) ⟨hnm0, u64_max_gt ms.val hmsLt, hts1⟩⟩
    have hmsEq2 : table.Table.now_ms portRoom routeRoom t2 = ok ms :=
      hc.now_ms_of_now_eq self.table t2 ms ht2Step.1.symm hmsEq
    obtain ⟨⟨bSw, selfMid⟩, hswf1, hsw4⟩ := Library.bind_ok_inv hsw3
    simp only [Std.uncurry_apply_pair] at hsw4
    unfold router.Router.send_waiting_for at hswf1
    obtain ⟨next0, _, hswl1⟩ := Library.bind_ok_inv hswf1
    obtain ⟨hnowSw1, hlenSw1, hotherSw1, hportSw1⟩ := (Counted.okThen_iff _ _).mp
      (send_waiting_for_loop_settled portRoom routeRoom slotRoom rule driver portsIn hc port true ms hmsLt
        next0 { self with table := t2 } 0#usize hmsEq2 ht2Step.2.2.2) (bSw, selfMid) hswl1
    have hswAll : self1.table.now = t2.now ∧ (portsIn self1.table.ports).length = (portsIn t2.ports).length ∧
        (∀ j (P : interface.Used (RouterAccept.Recorded D) → Prop), j ≠ port.val →
          (∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
            u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2) →
          ActiveAt (portsIn t2.ports) j P → ActiveAt (portsIn self1.table.ports) j P) ∧
        ActiveAt (portsIn self1.table.ports) port.val
          (fun u => u.has_more = false ∧ ms.val < u.wake.val ∧ TimersSettled ms.val u.link) := by
      cases bSw with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hsw4
        obtain rfl := Library.ok_inj hsw4
        exact ⟨hnowSw1, hlenSw1, hotherSw1, hportSw1⟩
      | true =>
        simp only [↓reduceIte] at hsw4
        obtain ⟨⟨bSw2, self2⟩, hswf2, hsw5⟩ := Library.bind_ok_inv hsw4
        simp only [Std.uncurry_apply_pair] at hsw5
        obtain rfl := Library.ok_inj hsw5
        unfold router.Router.send_waiting_for at hswf2
        obtain ⟨next1, _, hswl2⟩ := Library.bind_ok_inv hswf2
        have hmsMid : table.Table.now_ms portRoom routeRoom selfMid.table = ok ms :=
          hc.now_ms_of_now_eq t2 selfMid.table ms hnowSw1.symm hmsEq2
        obtain ⟨hnowSw2, hlenSw2, hotherSw2, hportSw2⟩ := (Counted.okThen_iff _ _).mp
          (send_waiting_for_loop_settled portRoom routeRoom slotRoom rule driver portsIn hc port false ms hmsLt
            next1 selfMid 0#usize hmsMid hportSw1) (bSw2, self2) hswl2
        exact ⟨hnowSw2.trans hnowSw1, hlenSw2.trans hlenSw1,
          fun j P hne hP hj => hotherSw2 j P hne hP (hotherSw1 j P hne hP hj), hportSw2⟩
    obtain ⟨hnowSw, hlenSw, hotherSw, hportSw⟩ := hswAll
    unfold router.Router.send_own at h3
    obtain ⟨ms3, hms3, h3a⟩ := Library.bind_ok_inv h3
    have hmsEqS1 : table.Table.now_ms portRoom routeRoom self1.table = ok ms :=
      hc.now_ms_of_now_eq t2 self1.table ms hnowSw.symm hmsEq2
    obtain rfl := hc.now_ms_det _ ms ms3 hmsEqS1 hms3
    obtain ⟨⟨o3, back3⟩, hpm3, h3b⟩ := Library.bind_ok_inv h3a
    cases o3 with
    | none =>
      obtain rfl := Library.ok_inj h3b
      have hmn3 := hc.port_mut_none self1.table port back3 hpm3
      exact ⟨hmn3.1.trans (hnowSw.trans ht2Step.1),
        (by rw [hmn3.2.1]; exact hlenSw.trans ht2Step.2.1),
        fun j P hne hP hj => activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm3
          (hotherSw j P hne hP (ht2Step.2.2.1 j P hne hj)),
        activeAt_of_port_mut_none_same portRoom routeRoom slotRoom rule driver portsIn hc hpm3⟩
    | some used3 =>
      obtain ⟨p3, hp3, hu3⟩ := (hc.port_mut_some self1.table port used3 back3 hpm3).1
      obtain ⟨hnm3, hwake3, hlink3⟩ := hportSw p3 used3 hp3 hu3
      obtain ⟨t3, hownLoop, h3c⟩ := Library.bind_ok_inv h3b
      obtain rfl := Library.ok_inj h3c
      obtain ⟨used4, rfl, hsettled4⟩ := (Counted.okThen_iff _ _).mp
        (send_own_loop_settled portRoom routeRoom slotRoom rule driver portsIn hc back3 ms self1.table.now
          used3 hnm3 hwake3 hlink3) t3 hownLoop
      have hms3' := (hc.port_mut_some self1.table port used3 back3 hpm3).2 used4
      exact ⟨hms3'.1.trans (hnowSw.trans ht2Step.1), hms3'.2.1.trans (hlenSw.trans ht2Step.2.1),
        fun j P hne hP hj => activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm3 hne
          (hotherSw j P hne hP (ht2Step.2.2.1 j P hne hj)),
        activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm3 hsettled4⟩

private theorem poll_loop2_settled (ports : Usize) (ms : U64) :
    ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
      table.Table.now_ms portRoom routeRoom self.table = ok ms →
      (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (PortAfterQuietPoll ms.val)) →
      (∀ j, port.val ≤ j → j < ports.val →
        ActiveAt (portsIn self.table.ports) j (fun u => u.has_more = false ∧ TimersSettled ms.val u.link)) →
      Counted.OkThen (router.Router.poll_loop2 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after =>
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
          ∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (PortAfterQuietPoll ms.val)) := by
  apply router.Router.poll_loop2.fixpoint_induct
    (motive := fun f => ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
      table.Table.now_ms portRoom routeRoom self.table = ok ms →
      (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (PortAfterQuietPoll ms.val)) →
      (∀ j, port.val ≤ j → j < ports.val →
        ActiveAt (portsIn self.table.ports) j (fun u => u.has_more = false ∧ TimersSettled ms.val u.link)) →
      Counted.OkThen (f self port)
        (fun after =>
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
          ∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (PortAfterQuietPoll ms.val)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self port hms hdone htodo
    rw [Counted.okThen_iff]
    intro after h
    dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨self1, hsv, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, hport1, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨z, hz, hp1v⟩ := Loop.loopIndex_next port ports hlt
      obtain rfl := Library.ok_inj (hport1.symm.trans hz)
      obtain ⟨hnow1, hlen1, hother1, hport1Set⟩ :=
        serve_settled portRoom routeRoom slotRoom rule driver portsIn hc hsv hms (htodo port.val (Nat.le_refl _) (by scalar_tac))
      have hms1 : table.Table.now_ms portRoom routeRoom self1.table = ok ms :=
        hc.now_ms_of_now_eq self.table self1.table ms hnow1.symm hms
      have hdone1 : ∀ j, j < port1.val → ActiveAt (portsIn self1.table.ports) j (PortAfterQuietPoll ms.val) := by
        intro j hj
        by_cases heq : j = port.val
        · exact heq ▸ hport1Set
        · exact hother1 j _ heq (fun _ _ hm hw hl ⟨a, b, c⟩ => ⟨hm.trans a, hw ▸ b, hl ▸ c⟩) (hdone j (by omega))
      have htodo1 : ∀ j, port1.val ≤ j → j < ports.val →
          ActiveAt (portsIn self1.table.ports) j (fun u => u.has_more = false ∧ TimersSettled ms.val u.link) := by
        intro j hge hltj
        exact hother1 j _ (by omega) (fun _ _ hm _ hl ⟨a, b⟩ => ⟨hm.trans a, hl ▸ b⟩) (htodo j (by omega) hltj)
      obtain ⟨hnow2, hlen2, hall2⟩ := (Counted.okThen_iff _ _).mp (ih self1 port1 hms1 hdone1 htodo1) after h2
      exact ⟨hnow2.trans hnow1, hlen2.trans hlen1, hall2⟩
    · rw [ite_eq_right hlt] at h
      obtain rfl := Library.ok_inj h
      exact ⟨rfl, rfl, fun j hj => hdone j (by scalar_tac)⟩

/-! ### Top-level quiet `poll` settling theorem -/

theorem quiet_poll_settled {self after : router.Router Ports Routes Slots R}
    {now : RouterAccept.Instant} {ms : U64}
    (h : router.Router.poll portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self now = ok after)
    (hpos : ∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val)
    (hpre : ∀ ms' : Nat, self.table.now.micros.val.toNat / 1000 ≤ ms' →
      ∀ j, j < (portsIn self.table.ports).length →
        ActiveAt (portsIn self.table.ports) j (fun u => LinkPre ms' u.link))
    (hquiet : ∀ p, (RouterAccept.recordAt (portsIn after.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn self.table.ports) p).1.length)
    (hmsAfter : table.Table.now_ms portRoom routeRoom after.table = ok ms) :
    now.micros.val.toNat / 1000 ≤ after.table.now.micros.val.toNat / 1000 ∧
    ∀ j, j < (portsIn after.table.ports).length →
      ActiveAt (portsIn after.table.ports) j (PortAfterQuietPoll ms.val) := by
  unfold router.Router.poll at h
  obtain ⟨s1, hfr, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨sp, hsp, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨s3, hl0, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨s4, hl1, h5⟩ := Library.bind_ok_inv h4
  have hplen2 : (portsIn s2.table.ports).length = (Slice.len sp).val := by
    have h1' := hc.all_eq s2.table.ports sp hsp
    have h2' : (Slice.len sp).val = sp.val.length := by simp [Slice.len]
    rw [h2', h1']
  have hmono0 : ∀ p, (RouterAccept.recordAt (portsIn self.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s3.table.ports) p).1.length := fun p =>
    Nat.le_trans (hc.came_mono_free_read _ s1 hfr p)
      (Nat.le_trans (hc.came_mono_advance s1 now s2 hadv p)
        (hc.came_mono_poll_loop0 (Slice.len sp) s2 0#usize s3 hl0 p))
  have hmono2 := hc.came_mono_poll_loop2 (Slice.len sp) s4 0#usize after h5
  have hquiet1 : ∀ p, (RouterAccept.recordAt (portsIn s4.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s3.table.ports) p).1.length := by
    intro p; have := hquiet p; have := hmono0 p; have := hmono2 p; omega
  obtain ⟨hfrNow, hfrLen, hfrPos, hfrLinks⟩ := hc.free_read_preserves_links _ s1 hfr
  obtain ⟨hadvNowGe, hadvOldLe, hadvLen, hadvPos, hadvLinks⟩ := hc.advance_preserves_links s1 now s2 hadv
  have hpos2 : ∀ n, queue.Queue.len slotRoom s2.queue = ok n → 1 ≤ n.val := hadvPos (hfrPos hpos)
  obtain ⟨ms2, hmsS2⟩ := hc.now_ms_ok s2.table
  have hms2Val : s2.table.now.micros.val.toNat / 1000 = ms2.val := by
    have h1' := hmsS2
    obtain ⟨ms2', hms2', hval2'⟩ := RouterProofs.Table.now_ms_spec portRoom routeRoom s2.table
    rw [hc.now_ms_det s2.table ms2 ms2' h1' hms2']; exact hval2'.symm
  have hpre2 : ∀ j, (0#usize : Usize).val ≤ j → j < (Slice.len sp).val →
      ActiveAt (portsIn s2.table.ports) j (fun u => LinkPre ms2.val u.link) := by
    intro j _ hj
    have hjSelf : j < (portsIn self.table.ports).length := by rw [← hfrLen, ← hadvLen, hplen2]; exact hj
    exact hadvLinks (LinkPre ms2.val) j (hfrLinks (LinkPre ms2.val) j
      (hpre ms2.val (by rw [hfrNow] at hadvOldLe; change self.table.now.micros.val.toNat / 1000 ≤ _ at hadvOldLe; omega) j hjSelf))
  obtain ⟨hnow3, hlen3, hpos3, htim3⟩ := (Counted.okThen_iff _ _).mp
    (poll_loop0_settled portRoom routeRoom slotRoom rule driver portsIn hc (Slice.len sp) ms2 s2 0#usize
      hmsS2 hpos2 (fun _ hj => absurd hj (by change ¬ _ < 0; omega)) hpre2) s3 hl0
  have hplen3 : (portsIn s3.table.ports).length = (Slice.len sp).val := hlen3.trans hplen2
  obtain ⟨hnow4, hlen4, htim4, hnm4⟩ := (Counted.okThen_iff _ _).mp
    (poll_loop1_quiet portRoom routeRoom slotRoom rule driver portsIn hc (Slice.len sp) ms2.val s3 0#usize
      hplen3 hpos3 htim3 (fun _ hj => absurd hj (by change ¬ _ < 0; omega))) s4 hl1 hquiet1
  have hmsS4 : table.Table.now_ms portRoom routeRoom s4.table = ok ms2 :=
    hc.now_ms_of_now_eq s2.table s4.table ms2 (hnow4.trans hnow3).symm hmsS2
  obtain ⟨hnow5, hlen5, hall5⟩ := (Counted.okThen_iff _ _).mp
    (poll_loop2_settled portRoom routeRoom slotRoom rule driver portsIn hc (Slice.len sp) ms2 s4 0#usize
      hmsS4 (fun _ hj => absurd hj (by change ¬ _ < 0; omega))
      (fun j _ hj => fun p u hp hu => ⟨hnm4 j hj p u hp hu, htim4 j hj p u hp hu⟩))
    after h5
  have hmsAfter2 : table.Table.now_ms portRoom routeRoom after.table = ok ms2 :=
    hc.now_ms_of_now_eq s4.table after.table ms2 hnow5.symm hmsS4
  obtain rfl := hc.now_ms_det after.table ms ms2 hmsAfter hmsAfter2
  refine ⟨by rw [hnow5, hnow4, hnow3]; exact hadvNowGe, fun j hj => hall5 j (hlen4 ▸ (hlen5 ▸ hj))⟩

end PollSettle

end RouterProofs.Effect.Router
