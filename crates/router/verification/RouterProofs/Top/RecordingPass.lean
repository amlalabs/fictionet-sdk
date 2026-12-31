import RouterProofs.Top.RecordingBase

/-! # Poll monotonicity helpers for forwarding, sending, dropping, and failure

Proves `PortsExtends` preservation for `free_read`, `drop_packet`, `drop_for`,
`drop_changed`, `advance`, `make_room`, `enter`, `may_go`, `send_from`,
`send_waiting`, `go`, `go_a_hop`, `leave`, `change`, `ask_received`,
`ask_routed`, `judge`, `report`, `send_made`, `pass_made`, `leave_and_tell`,
`pass`, and `fail`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Top.Recording

section PollMonotonicity

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
  (routeRoom : room.Room Routes RouterAccept.RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
  (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
  (hc : RecordingTableContract portRoom routeRoom portsIn)

theorem free_read_extends {self after : router.Router Ports Routes Slots R}
    (h : router.Router.free_read portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.free_read at h
  cases hrb : self.read_by_net with
  | none =>
    rw [hrb] at h
    obtain rfl := Library.ok_inj h
    exact PortsExtends.refl _
  | some _ =>
    rw [hrb] at h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h1
    exact PortsExtends.refl _

include hc

theorem drop_packet_extends {self after : router.Router Ports Routes Slots R}
    {place : queue.Place} {next : Option queue.Place}
    (h : router.Router.drop_packet portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self place =
      ok (next, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.drop_packet at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
  exact hc.one_goes self.table s.origin t ht

theorem drop_for_extends {self after : router.Router Ports Routes Slots R}
    {place : queue.Place} {«end» : table.End} {next : Option queue.Place}
    (h : router.Router.drop_for portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self place «end» =
      ok (next, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.drop_for at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  have h1e : PortsExtends (portsIn self.table.ports) (portsIn t.ports) := by
    cases hm : s.held.is_made with
    | true =>
      rw [hm] at ht
      simp only [↓reduceIte] at ht
      obtain rfl := Library.ok_inj ht
      exact PortsExtends.refl _
    | false =>
      rw [hm] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      exact hc.count self.table s.origin «end» t ht
  exact h1e.trans (drop_packet_extends portRoom routeRoom slotRoom rule driver portsIn hc h2)

private theorem drop_changed_loop_extends :
    ∀ next self steps,
      Counted.OkThen (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) next self steps)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.drop_changed_loop.fixpoint_induct
    (motive := fun f => ∀ next self steps,
      Counted.OkThen (f next self steps)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih next self steps
    rw [Counted.okThen_iff]
    intro after h
    cases next with
    | none =>
      try dsimp only at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _
    | some place =>
      dsimp only at h
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h1
        obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨⟨self1, next1⟩, hbr, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
        have he1 : PortsExtends (portsIn self.table.ports) (portsIn self1.table.ports) := by
          cases b with
          | true =>
            simp only [↓reduceIte] at hbr
            obtain ⟨_, _, hbr1⟩ := Library.bind_ok_inv hbr
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hbr1)
            exact PortsExtends.refl _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨⟨_, self2⟩, hdrop, hbr1⟩ := Library.bind_ok_inv hbr
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hbr1)
            exact drop_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hdrop
        exact he1.trans ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after h5)
      · rw [ite_eq_right hlt] at h1
        obtain rfl := Library.ok_inj h1
        exact PortsExtends.refl _

private theorem drop_changed_extends {self after : router.Router Ports Routes Slots R}
    (h : router.Router.drop_changed portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.drop_changed at h
  obtain ⟨next, _, h1⟩ := Library.bind_ok_inv h
  exact (Counted.okThen_iff _ _).mp
    (drop_changed_loop_extends portRoom routeRoom slotRoom rule driver portsIn hc next self 0#usize) after h1

theorem advance_extends {self after : router.Router Ports Routes Slots R}
    {now : RouterAccept.Instant}
    (h : router.Router.advance portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self now = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.advance at h
  obtain ⟨⟨b, t⟩, hadv, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  have he1 := hc.advance self.table now b t hadv
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain rfl := Library.ok_inj h1
    exact he1
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨t1, hexp, h2⟩ := Library.bind_ok_inv h1
    exact (he1.trans (hc.find_expiry t t1 hexp)).trans
      (drop_changed_extends portRoom routeRoom slotRoom rule driver portsIn hc h2)

private theorem make_room_loop_extends (t : table.Table Ports Routes) (q : queue.Queue Slots)
    (t1 : R) (b : Bool) (o : Option Usize) (busiest : rules.Origin) :
    ∀ next steps,
      Counted.OkThen (router.Router.make_room_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) next t q t1 b o busiest steps)
        (fun res => PortsExtends (portsIn t.ports) (portsIn res.2.1.ports)) := by
  apply router.Router.make_room_loop.fixpoint_induct
    (motive := fun f => ∀ next steps,
      Counted.OkThen (f next steps)
        (fun res => PortsExtends (portsIn t.ports) (portsIn res.2.1.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih next steps
    rw [Counted.okThen_iff]
    intro res h
    cases next with
    | none =>
      try dsimp only at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _
    | some place =>
      dsimp only at h
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h1
        obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h3
          obtain ⟨⟨_, self1⟩, hdrop, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
          obtain rfl := Library.ok_inj h5
          exact drop_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hdrop
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
          exact (Counted.okThen_iff _ _).mp (ih next1 steps1) res h5
      · rw [ite_eq_right hlt] at h1
        obtain rfl := Library.ok_inj h1
        exact PortsExtends.refl _

private theorem make_room_extends {self after : router.Router Ports Routes Slots R}
    {«from» : rules.Origin} {res : Option Usize}
    (h : router.Router.make_room portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self «from» =
      ok (res, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.make_room at h
  obtain ⟨⟨o, q⟩, _, h1⟩ := Library.bind_ok_inv h
  cases o with
  | some _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    exact PortsExtends.refl _
  | none =>
    obtain ⟨busiest, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨next, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨loopRes, hloop, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
    exact (Counted.okThen_iff _ _).mp
      (make_room_loop_extends portRoom routeRoom slotRoom rule driver portsIn hc
        self.table q self.rule self.is_lent self.read_by_net busiest next 0#usize) loopRes hloop

private theorem enter_extends {self after : router.Router Ports Routes Slots R}
    (h : router.Router.enter portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.enter at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, self1⟩, hmr, h2⟩ := Library.bind_ok_inv h1
  have he1 := make_room_extends portRoom routeRoom slotRoom rule driver portsIn hc hmr
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h2
    exact he1
  | some _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨t, hw, h4⟩ := Library.bind_ok_inv h3
    obtain rfl := Library.ok_inj h4
    exact he1.trans (hc.one_waits self1.table s.origin t hw)

theorem may_go_extends {self after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.may_go portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.may_go at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h1
    exact hc.port_mut_none self.table port back hpm
  | some used =>
    obtain rfl := Library.ok_inj h1
    exact hc.port_mut_some self.table port used back hpm _ (RecExtends.refl used.device)

private theorem send_from_loop_extends («at» : Usize) (b allowFresh : Bool) (now : RouterAccept.Instant)
    (ms : U64) (port : Usize) (nextHop : fictionet_core.addresses.Address) :
    ∀ t q sent,
      Counted.OkThen (router.Router.send_from_loop portRoom routeRoom slotRoom
          (RouterAccept.recording driver) t q «at» b allowFresh now ms port nextHop sent)
        (fun res => PortsExtends (portsIn t.ports) (portsIn res.2.1.ports)) := by
  apply router.Router.send_from_loop.fixpoint_induct
    (motive := fun f => ∀ t q sent,
      Counted.OkThen (f t q sent)
        (fun res => PortsExtends (portsIn t.ports) (portsIn res.2.1.ports)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih t q sent
    rw [Counted.okThen_iff]
    intro res h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h3
      exact hc.port_mut_none t port back hpm
    | some used =>
      obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨piece, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨⟨s1, _⟩, _, h9⟩ := Library.bind_ok_inv h8
      cases s1 with
      | Now _ =>
        obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
        obtain ⟨len, _, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨⟨o1, tback⟩, htr, h13⟩ := Library.bind_ok_inv h12
        have htrExt := recording_transmit_extends htr
        cases o1 with
        | none =>
          obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
          obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
          obtain rfl := Library.ok_inj h15
          exact hc.port_mut_some t port used back hpm _ (htrExt none)
        | some out =>
          simp only [Std.uncurry_apply_pair] at h13
          split at h13
          · obtain ⟨⟨l2, _⟩, _, h14⟩ := Library.bind_ok_inv h13
            obtain ⟨⟨_, _⟩, _, h15⟩ := Library.bind_ok_inv h14
            obtain ⟨_, _, h16⟩ := Library.bind_ok_inv h15
            obtain ⟨⟨_, _⟩, _, h17⟩ := Library.bind_ok_inv h16
            obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17
            obtain ⟨t2, hsend, h19⟩ := Library.bind_ok_inv h18
            have he1 := hc.port_mut_some t port used back hpm { used with device := t2, link := l2 }
              ((htrExt _).trans (recording_send_extends hsend))
            cases hpmore : piece.more with
            | true =>
              rw [hpmore] at h19
              simp only [↓reduceIte] at h19
              obtain ⟨sent1, _, h20⟩ := Library.bind_ok_inv h19
              obtain ⟨q1, _, h21⟩ := Library.bind_ok_inv h20
              exact he1.trans ((Counted.okThen_iff _ _).mp (ih _ q1 sent1) res h21)
            | false =>
              rw [hpmore] at h19
              simp only [Bool.false_eq_true, ↓reduceIte] at h19
              obtain rfl := Library.ok_inj h19
              exact he1
          · obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
            obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
            obtain rfl := Library.ok_inj h15
            exact hc.port_mut_some t port used back hpm _ (htrExt (some out))
      | Later =>
        have htail : ∀ l2,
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
            PortsExtends (portsIn t.ports) (portsIn res.2.1.ports) := fun l2 h10 => by
          obtain ⟨b1, _, h11⟩ := Library.bind_ok_inv h10
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h11
            obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
            obtain rfl := Library.ok_inj h12
            exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h11
            obtain rfl := Library.ok_inj h11
            exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)
        cases b with
        | true => simp only [↓reduceIte] at h9; exact htail _ h9
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          cases allowFresh with
          | true =>
            simp only [↓reduceIte] at h9
            obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; exact htail _ h10
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9
            by_cases hsent0 : sent = 0#usize
            · simp only [ite_eq_left hsent0] at h9
              obtain ⟨b0, _, h10⟩ := Library.bind_ok_inv h9
              cases b0 with
              | true =>
                simp only [↓reduceIte] at h10
                obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; exact htail _ h11
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h10
                obtain rfl := Library.ok_inj h10
                exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)
            · simp only [ite_eq_right hsent0] at h9
              obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; exact htail _ h10
      | Never _ =>
        cases b with
        | true =>
          simp only [↓reduceIte] at h9
          obtain rfl := Library.ok_inj h9
          exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          obtain ⟨_, _, h9a⟩ := Library.bind_ok_inv h9
          obtain ⟨_, _, h9b⟩ := Library.bind_ok_inv h9a
          obtain ⟨i5, _, h9c⟩ := Library.bind_ok_inv h9b
          by_cases hlt : ms < i5
          · rw [ite_eq_left hlt] at h9c
            obtain ⟨b1, _, h10⟩ := Library.bind_ok_inv h9c
            cases b1 with
            | true =>
              simp only [↓reduceIte] at h10
              obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
              obtain rfl := Library.ok_inj h11
              exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h10
              obtain rfl := Library.ok_inj h10
              exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)
          · rw [ite_eq_right hlt] at h9c
            obtain rfl := Library.ok_inj h9c
            exact hc.port_mut_some t port used back hpm _ (RecExtends.refl used.device)

private theorem send_from_extends {self after : router.Router Ports Routes Slots R}
    {«at» : Usize} {held : memory.Held} {allowFresh : Bool} {s : router.Sent}
    (h : router.Router.send_from portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self «at» held allowFresh =
      ok (s, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_from at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  cases hhop : held.hop with
  | Host =>
    rw [hhop] at h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    exact PortsExtends.refl _
  | Port port nh =>
    rw [hhop] at h1
    obtain ⟨loopRes, hloop, h3⟩ := Library.bind_ok_inv h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
    exact (Counted.okThen_iff _ _).mp
      (send_from_loop_extends portRoom routeRoom slotRoom driver portsIn hc «at» held.is_asked allowFresh
        self.table.now ms port nh self.table self.queue held.sent) loopRes hloop

private theorem send_waiting_for_loop_extends (port : Usize) (asked : Bool) :
    ∀ next self steps,
      Counted.OkThen (router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) next self port asked steps)
        (fun res => PortsExtends (portsIn self.table.ports) (portsIn res.2.table.ports)) := by
  apply router.Router.send_waiting_for_loop.fixpoint_induct
    (motive := fun f => ∀ next self steps,
      Counted.OkThen (f next self steps)
        (fun res => PortsExtends (portsIn self.table.ports) (portsIn res.2.table.ports)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih next self steps
    rw [Counted.okThen_iff]
    intro res h
    cases next with
    | none =>
      try dsimp only at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _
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
          exact (Counted.okThen_iff _ _).mp (ih next1 self steps1) res h4
        · rw [ite_eq_right hneq] at h3
          obtain ⟨b, _, h4⟩ := Library.bind_ok_inv h3
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h4
            obtain ⟨next1, _, h5⟩ := Library.bind_ok_inv h4
            exact (Counted.okThen_iff _ _).mp (ih next1 self steps1) res h5
          | true =>
            simp only [↓reduceIte] at h4
            obtain ⟨⟨s1, self1⟩, hsf, h5⟩ := Library.bind_ok_inv h4
            have he1 := send_from_extends portRoom routeRoom slotRoom rule driver portsIn hc hsf
            cases s1 with
            | Ended _ =>
              obtain ⟨⟨next1, self2⟩, hdf, h6⟩ := Library.bind_ok_inv h5
              exact (he1.trans (drop_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hdf)).trans
                ((Counted.okThen_iff _ _).mp (ih next1 self2 steps1) res h6)
            | Waits | Ask =>
              obtain ⟨next1, _, h6⟩ := Library.bind_ok_inv h5
              exact he1.trans ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) res h6)
            | Blocked =>
              obtain rfl := Library.ok_inj h5
              exact he1
      · rw [ite_eq_right hlt] at h1
        obtain rfl := Library.ok_inj h1
        exact PortsExtends.refl _

private theorem send_waiting_for_extends {self after : router.Router Ports Routes Slots R}
    {port : Usize} {asked b : Bool}
    (h : router.Router.send_waiting_for portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port asked =
      ok (b, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_waiting_for at h
  obtain ⟨next, _, h1⟩ := Library.bind_ok_inv h
  exact (Counted.okThen_iff _ _).mp
    (send_waiting_for_loop_extends portRoom routeRoom slotRoom rule driver portsIn hc port asked next self 0#usize)
    (b, after) h1

theorem send_waiting_extends {self after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.send_waiting portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_waiting at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  have he1 : PortsExtends (portsIn self.table.ports) (portsIn t.ports) := by
    cases o with
    | none =>
      obtain rfl := Library.ok_inj ht
      exact hc.port_mut_none self.table port back hpm
    | some used =>
      obtain rfl := Library.ok_inj ht
      exact hc.port_mut_some self.table port used back hpm _ (RecExtends.refl used.device)
  obtain ⟨⟨b, s1⟩, hswf1, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  have he2 := send_waiting_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hswf1
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h3
    obtain rfl := Library.ok_inj h3
    exact he1.trans he2
  | true =>
    simp only [↓reduceIte] at h3
    obtain ⟨⟨_, s2⟩, hswf2, h4⟩ := Library.bind_ok_inv h3
    simp only [Std.uncurry_apply_pair] at h4
    obtain rfl := Library.ok_inj h4
    exact (he1.trans he2).trans (send_waiting_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hswf2)

private theorem go_extends {self after : router.Router Ports Routes Slots R}
    {held : memory.Held} {at_once : Bool}
    (h : router.Router.go portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self held at_once =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.go at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases hhop : held.hop with
  | Host =>
    rw [hhop] at h1; dsimp only at h1
    have hr := enter_extends portRoom routeRoom slotRoom rule driver portsIn hc h1; exact hr
  | Port port _ =>
    rw [hhop] at h1; dsimp only at h1
    obtain ⟨t, _, h2⟩ := Library.bind_ok_inv h1
    cases t with
    | Now =>
      obtain ⟨⟨s1, self1⟩, hsf, h3⟩ := Library.bind_ok_inv h2
      have he1 := send_from_extends portRoom routeRoom slotRoom rule driver portsIn hc hsf
      cases s1 with
      | Ended «end» =>
        simp only [Std.uncurry_apply_pair] at h3
        cases hm : held.is_made with
        | true => rw [hm] at h3; simp only [↓reduceIte] at h3; obtain rfl := Library.ok_inj h3; exact he1
        | false =>
          rw [hm] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨s2, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨t1, hcnt, h5⟩ := Library.bind_ok_inv h4
          obtain rfl := Library.ok_inj h5
          exact he1.trans (hc.count self1.table s2.origin «end» t1 hcnt)
      | Waits =>
        simp only [Std.uncurry_apply_pair] at h3
        exact he1.trans (enter_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)
      | Ask =>
        simp only [Std.uncurry_apply_pair] at h3
        obtain ⟨⟨b, self2⟩, hswf, h4⟩ := Library.bind_ok_inv h3
        simp only [Std.uncurry_apply_pair] at h4
        have he2 := he1.trans (send_waiting_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hswf)
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h4
          exact he2.trans (enter_extends portRoom routeRoom slotRoom rule driver portsIn hc h4)
        | true =>
          simp only [↓reduceIte] at h4
          obtain ⟨⟨s2, self3⟩, hsf2, h5⟩ := Library.bind_ok_inv h4
          have he3 := he2.trans (send_from_extends portRoom routeRoom slotRoom rule driver portsIn hc hsf2)
          cases s2 with
          | Ended «end» =>
            simp only [Std.uncurry_apply_pair] at h5
            cases hm : held.is_made with
            | true => rw [hm] at h5; simp only [↓reduceIte] at h5; obtain rfl := Library.ok_inj h5; exact he3
            | false =>
              rw [hm] at h5; simp only [Bool.false_eq_true, ↓reduceIte] at h5
              obtain ⟨s3, _, h6⟩ := Library.bind_ok_inv h5
              obtain ⟨t1, hcnt, h7⟩ := Library.bind_ok_inv h6
              obtain rfl := Library.ok_inj h7
              exact he3.trans (hc.count self3.table s3.origin «end» t1 hcnt)
          | Waits | Ask | Blocked =>
            simp only [Std.uncurry_apply_pair] at h5
            exact he3.trans (enter_extends portRoom routeRoom slotRoom rule driver portsIn hc h5)
      | Blocked =>
        simp only [Std.uncurry_apply_pair] at h3
        exact he1.trans (enter_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)
    | AfterOthers =>
      obtain ⟨self1, hent, h3⟩ := Library.bind_ok_inv h2
      exact (enter_extends portRoom routeRoom slotRoom rule driver portsIn hc hent).trans
        (send_waiting_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)
    | Later =>
      obtain ⟨self1, hent, h3⟩ := Library.bind_ok_inv h2
      exact (enter_extends portRoom routeRoom slotRoom rule driver portsIn hc hent).trans
        (may_go_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)

omit hc in
private theorem go_a_hop_extends {self after : router.Router Ports Routes Slots R}
    {«from» : rules.Origin} {hop : rules.Hop}
    (h : router.Router.go_a_hop portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self «from» hop =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.go_a_hop at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨i1, _, h4⟩ := Library.bind_ok_inv h3
  split at h4
  · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    obtain rfl := Library.ok_inj h7
    exact PortsExtends.refl _
  · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
    obtain ⟨⟨_, _⟩, _, h10⟩ := Library.bind_ok_inv h9
    obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
    obtain rfl := Library.ok_inj h11
    exact PortsExtends.refl _

private theorem leave_extends {self after : router.Router Ports Routes Slots R}
    {«from» : rules.Origin} {held : memory.Held} {at_once : Bool}
    (h : router.Router.leave portRoom routeRoom slotRoom rule (RouterAccept.recording driver)
        self «from» held at_once = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.leave at h
  obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hs1, h2⟩ := Library.bind_ok_inv h1
  have he1 : PortsExtends (portsIn self.table.ports) (portsIn s1.table.ports) := by
    cases b with
    | true =>
      simp only [↓reduceIte] at hs1
      exact go_a_hop_extends portRoom routeRoom slotRoom rule driver portsIn hs1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain rfl := Library.ok_inj hs1
      exact PortsExtends.refl _
  exact he1.trans (go_extends portRoom routeRoom slotRoom rule driver portsIn hc h2)

omit hc in
private theorem change_extends {self after : router.Router Ports Routes Slots R}
    {flow : flows.Flow} {res : core.result.Result Unit rules.Refusal}
    (h : router.Router.change portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self flow =
      ok (res, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.change at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
  exact PortsExtends.refl _

omit hc in
private theorem ask_received_extends {self after : router.Router Ports Routes Slots R}
    {res : core.result.Result Unit rules.Refusal}
    (h : router.Router.ask_received portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self =
      ok (res, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.ask_received at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break _ =>
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
    exact PortsExtends.refl _
  | Continue _ =>
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
      exact PortsExtends.refl _
    | some _ =>
      dsimp only at h5
      have hr := change_extends portRoom routeRoom slotRoom rule driver portsIn h5; exact hr

omit hc in
private theorem ask_routed_extends {self after : router.Router Ports Routes Slots R}
    {hop hop1 : rules.Hop} {res : core.result.Result Unit rules.Refusal}
    (h : router.Router.ask_routed portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self hop =
      ok (res, after, hop1)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.ask_routed at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break _ =>
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    simp only [ok.injEq, Prod.mk.injEq] at h5; obtain ⟨_, rfl, _⟩ := h5
    exact PortsExtends.refl _
  | Continue _ =>
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none =>
      dsimp only at h5; simp only [ok.injEq, Prod.mk.injEq] at h5; obtain ⟨_, rfl, _⟩ := h5
      exact PortsExtends.refl _
    | some _ =>
      obtain ⟨⟨_, self1⟩, hch, h6⟩ := Library.bind_ok_inv h5
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h6; obtain ⟨_, rfl, _⟩ := h6
      have hr := change_extends portRoom routeRoom slotRoom rule driver portsIn hch; exact hr

omit hc in
private theorem judge_extends {self after : router.Router Ports Routes Slots R}
    {isMade : Bool} {f : table.Fate}
    (h : router.Router.judge portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self isMade =
      ok (f, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.judge at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨r, self1⟩, hrec, h2⟩ := Library.bind_ok_inv h1
  have he1 := ask_received_extends portRoom routeRoom slotRoom rule driver portsIn hrec
  cases r with
  | Err _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
    exact he1
  | Ok _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
      exact he1
    | some _ =>
      obtain ⟨r1, _, h6⟩ := Library.bind_ok_inv h5
      cases r1 with
      | Err _ =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
        exact he1
      | Ok _ =>
        obtain ⟨⟨r2, self2, _⟩, hrt, h7⟩ := Library.bind_ok_inv h6
        have he2 := he1.trans (ask_routed_extends portRoom routeRoom slotRoom rule driver portsIn hrt)
        cases r2 with
        | Err _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h8)
          exact he2
        | Ok _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o1, _, h10⟩ := Library.bind_ok_inv h9
          cases o1 with
          | none =>
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h10)
            exact he2
          | some _ =>
            obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h11)
            exact he2

private theorem report_extends {self after : router.Router Ports Routes Slots R}
    {«from» : rules.Origin} {rep : message.Report} {out out1 : Array U8 1280#usize}
    {o : Option Usize}
    (h : router.Router.report portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self «from» rep out =
      ok (o, after, out1)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.report at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  cases hsil : s.is_silent with
  | true =>
    rw [hsil] at h1
    simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨_, rfl, _⟩ := h1
    exact PortsExtends.refl _
  | false =>
    rw [hsil] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨o0, _, h3⟩ := Library.bind_ok_inv h2
    cases o0 with
    | none =>
      dsimp only at h3; simp only [ok.injEq, Prod.mk.injEq] at h3; obtain ⟨_, rfl, _⟩ := h3
      exact PortsExtends.refl _
    | some seen =>
      obtain ⟨⟨o2, t, out2⟩, hrep, h4⟩ := Library.bind_ok_inv h3
      simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h4; obtain ⟨_, rfl, _⟩ := h4
      exact hc.report self.table «from» seen rep MTU out o2 t out2 hrep

private theorem send_made_extends {self after : router.Router Ports Routes Slots R}
    {at_once : Bool}
    (h : router.Router.send_made portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self at_once =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_made at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1
  have he1 := judge_extends portRoom routeRoom slotRoom rule driver portsIn hj
  cases f with
  | Pass _ =>
    simp only [Std.uncurry_apply_pair] at h2
    exact he1.trans (go_extends portRoom routeRoom slotRoom rule driver portsIn hc h2)
  | Answer _ | Tell _ _ | Drop _ =>
    obtain rfl := Library.ok_inj h2
    exact he1

private theorem pass_made_extends {self after : router.Router Ports Routes Slots R}
    {«from» : rules.Origin} {octets : Slice U8} {at_once : Bool}
    (h : router.Router.pass_made portRoom routeRoom slotRoom rule (RouterAccept.recording driver)
        self «from» octets at_once = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.pass_made at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  dsimp only at h2
  have hr := send_made_extends portRoom routeRoom slotRoom rule driver portsIn hc h2; exact hr

private theorem leave_and_tell_extends {self after : router.Router Ports Routes Slots R}
    {«from» : rules.Origin} {held : memory.Held} {better : message.Neighbor} {at_once : Bool}
    (h : router.Router.leave_and_tell portRoom routeRoom slotRoom rule
        (RouterAccept.recording driver) self «from» held better at_once = ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.leave_and_tell at h
  obtain ⟨⟨told, s1, _⟩, hrep, h1⟩ := Library.bind_ok_inv h
  have he1 := report_extends portRoom routeRoom slotRoom rule driver portsIn hc hrep
  obtain ⟨s2, hlv, h2⟩ := Library.bind_ok_inv h1
  have he2 := he1.trans (leave_extends portRoom routeRoom slotRoom rule driver portsIn hc hlv)
  cases told with
  | none =>
    obtain rfl := Library.ok_inj h2
    exact he2
  | some _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    exact he2.trans (pass_made_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)

theorem pass_extends {self after : router.Router Ports Routes Slots R}
    {at_once : Bool}
    (h : router.Router.pass portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self at_once =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.pass at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨f, self1⟩, hj, h2⟩ := Library.bind_ok_inv h1
  have he1 := judge_extends portRoom routeRoom slotRoom rule driver portsIn hj
  cases f with
  | Pass _ =>
    obtain ⟨ob, _, h3⟩ := Library.bind_ok_inv h2
    cases ob with
    | none => dsimp only at h3; exact he1.trans (leave_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)
    | some _ => dsimp only at h3; exact he1.trans (leave_and_tell_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)
  | Answer _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    dsimp only at h6
    have hr := send_made_extends portRoom routeRoom slotRoom rule driver portsIn hc h6
    exact he1.trans hr
  | Tell «end» _ =>
    obtain ⟨t, hcnt, h3⟩ := Library.bind_ok_inv h2
    have he2 := he1.trans (hc.count self1.table s.origin «end» t hcnt)
    obtain ⟨⟨or, self2, _⟩, hrep, h4⟩ := Library.bind_ok_inv h3
    have he3 := he2.trans (report_extends portRoom routeRoom slotRoom rule driver portsIn hc hrep)
    cases or with
    | none =>
      obtain rfl := Library.ok_inj h4
      exact he3
    | some _ =>
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
      exact he3.trans (pass_made_extends portRoom routeRoom slotRoom rule driver portsIn hc h5)
  | Drop «end» =>
    obtain ⟨t, hcnt, h3⟩ := Library.bind_ok_inv h2
    obtain rfl := Library.ok_inj h3
    exact he1.trans (hc.count self1.table s.origin «end» t hcnt)

theorem fail_extends {self after : router.Router Ports Routes Slots R}
    {place : queue.Place} {wasAsked : Bool} {next : Option queue.Place}
    (h : router.Router.fail portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self place wasAsked =
      ok (next, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.fail at h
  obtain ⟨slot, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨t, _, told⟩, hrep, h4⟩ := Library.bind_ok_inv h3
  have he1 : PortsExtends (portsIn self.table.ports) (portsIn t.ports) := by
    cases o with
    | none =>
      dsimp only at hrep; simp only [ok.injEq, Prod.mk.injEq] at hrep; obtain ⟨rfl, _, _⟩ := hrep
      exact PortsExtends.refl _
    | some seen =>
      try dsimp only at hrep
      split at hrep
      · obtain ⟨⟨told1, t1, out1⟩, hr, hrep1⟩ := Library.bind_ok_inv hrep
        simp only [Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hrep1; obtain ⟨rfl, _, _⟩ := hrep1
        exact hc.report self.table slot.origin seen message.Report.NoAnswer MTU message.NOTHING told1 t1 out1 hr
      · simp only [ok.injEq, Prod.mk.injEq] at hrep; obtain ⟨rfl, _, _⟩ := hrep
        exact PortsExtends.refl _
  obtain ⟨⟨_, self1⟩, hdrop, h5⟩ := Library.bind_ok_inv h4
  have he2 := he1.trans (drop_for_extends portRoom routeRoom slotRoom rule driver portsIn hc hdrop)
  cases told with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
    exact he2
  | some _ =>
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨self2, hpm, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h7)
    exact he2.trans (pass_made_extends portRoom routeRoom slotRoom rule driver portsIn hc hpm)


end PollMonotonicity

end RouterProofs.Top.Recording
