import RouterProofs.Top.RecordingPass

/-! # Poll monotonicity for timer, receive, serve, and top-level poll loops

Proves `PortsExtends` across `end_waits`, `unanswered`, `run_timers`,
`receive_frame`, `take`, `take_all`, `send_own`, `serve`, and `poll`,
discharging `DoesSo.poll` via `counted_poll_passed`. -/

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

include hc

private theorem end_waits_loop_extends (port : Usize) (lost : fictionet_core.addresses.Address)
    (wasAsked : Bool) :
    ∀ next self steps,
      Counted.OkThen (router.Router.end_waits_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) next self port lost wasAsked steps)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.end_waits_loop.fixpoint_induct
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
        obtain ⟨sl, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨⟨self1, next1⟩, hbr, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
        have he1 : PortsExtends (portsIn self.table.ports) (portsIn self1.table.ports) := by
          cases hab : (sl.held.is_asked && b) with
          | false =>
            rw [hab] at hbr
            simp only [Bool.false_eq_true, ↓reduceIte] at hbr
            obtain ⟨_, _, hbr1⟩ := Library.bind_ok_inv hbr
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hbr1)
            exact PortsExtends.refl _
          | true =>
            rw [hab] at hbr
            simp only [↓reduceIte] at hbr
            obtain ⟨b1, _, hbr1⟩ := Library.bind_ok_inv hbr
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hbr1
              obtain ⟨⟨_, self2⟩, hfail, hbr2⟩ := Library.bind_ok_inv hbr1
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hbr2)
              exact fail_extends portRoom routeRoom slotRoom rule driver portsIn hc hfail
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hbr1
              obtain ⟨_, _, hbr2⟩ := Library.bind_ok_inv hbr1
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj hbr2)
              exact PortsExtends.refl _
        exact he1.trans ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after h5)
      · rw [ite_eq_right hlt] at h1
        obtain rfl := Library.ok_inj h1
        exact PortsExtends.refl _

private theorem end_waits_extends {self after : router.Router Ports Routes Slots R}
    {port : Usize} {lost : fictionet_core.addresses.Address}
    {reason : fictionet_interface_packets.UnreachableReason}
    (h : router.Router.end_waits portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port lost reason =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.end_waits at h
  obtain ⟨wa, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨next, _, h2⟩ := Library.bind_ok_inv h1
  exact (Counted.okThen_iff _ _).mp
    (end_waits_loop_extends portRoom routeRoom slotRoom rule driver portsIn hc port lost wa next self 0#usize)
    after h2

private theorem unanswered_extends {self after : router.Router Ports Routes Slots R}
    {port : Usize} {ms : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    (h : router.Router.unanswered portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port ms =
      ok (o, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.unanswered at h
  obtain ⟨⟨ou, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  cases ou with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    exact hc.port_mut_none self.table port back hpm
  | some used =>
    obtain ⟨⟨_, used1⟩, hu, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact hc.port_mut_some self.table port used back hpm used1 (hc.unanswered used ms _ used1 hu)

private theorem run_timers_loop_extends (ms : U64) (port : Usize) (known6 : Std.Array U128 8#usize) :
    ∀ self,
      Counted.OkThen (router.Router.run_timers_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) ms self port known6)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.run_timers_loop.fixpoint_induct
    (motive := fun f => ∀ self,
      Counted.OkThen (f self)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self
    rw [Counted.okThen_iff]
    intro after h
    obtain ⟨⟨o, self1⟩, hun, h1⟩ := Library.bind_ok_inv h
    have he1 := unanswered_extends portRoom routeRoom slotRoom rule driver portsIn hc hun
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h1
      exact he1
    | some _ =>
      obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h1
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨self2, hew, h2⟩ := Library.bind_ok_inv h1
        exact (he1.trans (end_waits_extends portRoom routeRoom slotRoom rule driver portsIn hc hew)).trans
          ((Counted.okThen_iff _ _).mp (ih self2) after h2)
      | true =>
        simp only [↓reduceIte] at h1
        obtain ⟨b1, _, h1⟩ := Library.bind_ok_inv h1
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h1
          exact he1.trans ((Counted.okThen_iff _ _).mp (ih self1) after h1)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨self2, hew, h2⟩ := Library.bind_ok_inv h1
          exact (he1.trans (end_waits_extends portRoom routeRoom slotRoom rule driver portsIn hc hew)).trans
            ((Counted.okThen_iff _ _).mp (ih self2) after h2)

private theorem run_timers_extends {self after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.run_timers portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.run_timers at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨t, known6⟩, ht, h3⟩ := Library.bind_ok_inv h2
  have he1 : PortsExtends (portsIn self.table.ports) (portsIn t.ports) := by
    cases o with
    | none =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
      exact hc.port_mut_none self.table port back hpm
    | some used =>
      try dsimp only at ht
      obtain ⟨⟨wk, blk⟩, _, ht⟩ := Library.bind_ok_inv ht
      have ht_eq : t = back (some { used with wake := wk, is_blocked := blk }) := by
        split at ht
        · obtain ⟨_, _, ht⟩ := Library.bind_ok_inv ht; exact (Prod.mk.inj (Library.ok_inj ht)).1.symm
        · exact (Prod.mk.inj (Library.ok_inj ht)).1.symm
      subst ht_eq
      exact hc.port_mut_some self.table port used back hpm _ (RecExtends.refl used.device)
  exact he1.trans ((Counted.okThen_iff _ _).mp
    (run_timers_loop_extends portRoom routeRoom slotRoom rule driver portsIn hc ms port known6
      { self with table := t }) after h3)

private theorem receive_frame_extends {self after : router.Router Ports Routes Slots R}
    {port : Usize} {came : router.Came}
    (h : router.Router.receive_frame portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok (came, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.receive_frame at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact hc.port_mut_none self.table port back hpm
  | some used =>
    obtain ⟨⟨o1, d1⟩, hrecv, h3⟩ := Library.bind_ok_inv h2
    have hd1 := recording_receive_extends hrecv
    cases o1 with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
      exact hc.port_mut_some self.table port used back hpm _ hd1
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨d2, hrel, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h8)
      exact hc.port_mut_some self.table port used back hpm _ (hd1.trans (recording_release_extends hrel))

private theorem take_extends {self after : router.Router Ports Routes Slots R}
    {port : Usize} {hm : Bool}
    (h : router.Router.take portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok (hm, after)) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.take at h
  obtain ⟨⟨c, self1⟩, hrf, h1⟩ := Library.bind_ok_inv h
  have he1 := receive_frame_extends portRoom routeRoom slotRoom rule driver portsIn hc hrf
  cases c with
  | NoFrame =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    exact he1
  | Nothing =>
    obtain ⟨self2, hmg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact he1.trans (may_go_extends portRoom routeRoom slotRoom rule driver portsIn hc hmg)
  | Malformed =>
    obtain ⟨t, hcnt, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact he1.trans (hc.count self1.table (rules.Origin.Port port) table.End.Malformed t hcnt)
  | Packet isForOne =>
    simp only [Std.uncurry_apply_pair] at h1
    cases isForOne with
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨self2, hp, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
      exact he1.trans (pass_extends portRoom routeRoom slotRoom rule driver portsIn hc hp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
      cases b with
      | true =>
        simp only [↓reduceIte] at h2
        obtain ⟨self2, hp, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
        exact he1.trans (pass_extends portRoom routeRoom slotRoom rule driver portsIn hc hp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨t, hcnt, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
        exact he1.trans (hc.count self1.table (rules.Origin.Port port) table.End.Unrouted t hcnt)

theorem take_all_loop_extends (port most : Usize) :
    ∀ self taken hm,
      Counted.OkThen (router.Router.take_all_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self port most taken hm)
        (fun res => PortsExtends (portsIn self.table.ports) (portsIn res.1.table.ports)) := by
  apply router.Router.take_all_loop.fixpoint_induct
    (motive := fun f => ∀ self taken hm,
      Counted.OkThen (f self taken hm)
        (fun res => PortsExtends (portsIn self.table.ports) (portsIn res.1.table.ports)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self taken hm
    rw [Counted.okThen_iff]
    intro res h
    dsimp only at h
    by_cases hlt : taken < most
    · rw [ite_eq_left hlt] at h
      cases hm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain rfl := Library.ok_inj h
        exact PortsExtends.refl _
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨hm1, self1⟩, ht, h1⟩ := Library.bind_ok_inv h
        obtain ⟨taken1, _, h2⟩ := Library.bind_ok_inv h1
        exact (take_extends portRoom routeRoom slotRoom rule driver portsIn hc ht).trans
          ((Counted.okThen_iff _ _).mp (ih self1 taken1 hm1) res h2)
    · rw [ite_eq_right hlt] at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _

theorem take_all_extends {self after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.take_all portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.take_all at h
  obtain ⟨most, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨self1, hm⟩, hloop, h2⟩ := Library.bind_ok_inv h1
  have he1 := (Counted.okThen_iff _ _).mp
    (take_all_loop_extends portRoom routeRoom slotRoom rule driver portsIn hc port most self 0#usize true)
    (self1, hm) hloop
  obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h3
    exact he1.trans (hc.port_mut_none self1.table port back hpm)
  | some used =>
    obtain rfl := Library.ok_inj h3
    exact he1.trans (hc.port_mut_some self1.table port used back hpm _ (RecExtends.refl used.device))

omit hc in
private theorem send_own_loop_extends
    (portMutBack : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes)
    (ms : U64) (now : RouterAccept.Instant)
    (ps0 : List (interface.Port (RouterAccept.Recorded D))) :
    ∀ used,
      (∀ u', RecExtends used.device u'.device →
        PortsExtends ps0 (portsIn (portMutBack (some u')).ports)) →
      Counted.OkThen (router.Router.send_own_loop (RouterAccept.recording driver) portMutBack ms now used)
        (fun t' => PortsExtends ps0 (portsIn t'.ports)) := by
  apply router.Router.send_own_loop.fixpoint_induct
    (motive := fun f => ∀ used,
      (∀ u', RecExtends used.device u'.device →
        PortsExtends ps0 (portsIn (portMutBack (some u')).ports)) →
      Counted.OkThen (f used) (fun t' => PortsExtends ps0 (portsIn t'.ports)))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih used hback
    rw [Counted.okThen_iff]
    intro t' h
    obtain ⟨⟨o, _⟩, _, h1⟩ := Library.bind_ok_inv h
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h1
      exact hback _ (RecExtends.refl used.device)
    | some own =>
      obtain ⟨⟨o1, tback⟩, htr, h2⟩ := Library.bind_ok_inv h1
      have htrExt := recording_transmit_extends htr
      cases o1 with
      | none =>
        obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
        obtain rfl := Library.ok_inj h3
        exact hback _ (htrExt none)
      | some out =>
        simp only [Std.uncurry_apply_pair] at h2
        split at h2
        · obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨t1, hsend, h5⟩ := Library.bind_ok_inv h4
          have he := (htrExt _).trans (recording_send_extends hsend)
          exact (Counted.okThen_iff _ _).mp
            (ih _ (fun u' hu' => hback u' (he.trans hu'))) t' h5
        · obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
          obtain rfl := Library.ok_inj h3
          exact hback _ (htrExt (some out))

private theorem send_own_extends {self after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.send_own portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_own at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h2
    exact hc.port_mut_none self.table port back hpm
  | some used =>
    obtain ⟨t', hloop, h3⟩ := Library.bind_ok_inv h2
    obtain rfl := Library.ok_inj h3
    exact (Counted.okThen_iff _ _).mp
      (send_own_loop_extends driver portsIn back ms self.table.now (portsIn self.table.ports) used
        (hc.port_mut_some self.table port used back hpm)) t' hloop

private theorem serve_extends {self after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.serve portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.serve at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h1
    exact hc.port_mut_none self.table port back hpm
  | some used =>
    obtain ⟨l, _, h2⟩ := Library.bind_ok_inv h1
    have he1 := hc.port_mut_some self.table port used back hpm { used with link := l }
      (RecExtends.refl used.device)
    obtain ⟨self1, hsw, h3⟩ := Library.bind_ok_inv h2
    exact (he1.trans (send_waiting_extends portRoom routeRoom slotRoom rule driver portsIn hc hsw)).trans
      (send_own_extends portRoom routeRoom slotRoom rule driver portsIn hc h3)

private theorem poll_loop0_extends (ports : Usize) :
    ∀ self port,
      Counted.OkThen (router.Router.poll_loop0 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.poll_loop0.fixpoint_induct
    (motive := fun f => ∀ self port,
      Counted.OkThen (f self port)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self port
    rw [Counted.okThen_iff]
    intro after h
    dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨self1, hrt, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, _, h2⟩ := Library.bind_ok_inv h1
      exact (run_timers_extends portRoom routeRoom slotRoom rule driver portsIn hc hrt).trans
        ((Counted.okThen_iff _ _).mp (ih self1 port1) after h2)
    · rw [ite_eq_right hlt] at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _

theorem poll_loop1_extends (ports : Usize) :
    ∀ self port,
      Counted.OkThen (router.Router.poll_loop1 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.poll_loop1.fixpoint_induct
    (motive := fun f => ∀ self port,
      Counted.OkThen (f self port)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self port
    rw [Counted.okThen_iff]
    intro after h
    dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨self1, hta, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, _, h2⟩ := Library.bind_ok_inv h1
      exact (take_all_extends portRoom routeRoom slotRoom rule driver portsIn hc hta).trans
        ((Counted.okThen_iff _ _).mp (ih self1 port1) after h2)
    · rw [ite_eq_right hlt] at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _

theorem poll_loop2_extends (ports : Usize) :
    ∀ self port,
      Counted.OkThen (router.Router.poll_loop2 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.poll_loop2.fixpoint_induct
    (motive := fun f => ∀ self port,
      Counted.OkThen (f self port)
        (fun after => PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self port
    rw [Counted.okThen_iff]
    intro after h
    dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨self1, hsv, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, _, h2⟩ := Library.bind_ok_inv h1
      exact (serve_extends portRoom routeRoom slotRoom rule driver portsIn hc hsv).trans
        ((Counted.okThen_iff _ _).mp (ih self1 port1) after h2)
    · rw [ite_eq_right hlt] at h
      obtain rfl := Library.ok_inj h
      exact PortsExtends.refl _

theorem poll_extends {self after : router.Router Ports Routes Slots R}
    {now : RouterAccept.Instant}
    (h : router.Router.poll portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self now =
      ok after) :
    PortsExtends (portsIn self.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.poll at h
  obtain ⟨s1, hfr, h1⟩ := Library.bind_ok_inv h
  have he1 := free_read_extends portRoom routeRoom slotRoom rule driver portsIn hfr
  obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  have he2 := he1.trans (advance_extends portRoom routeRoom slotRoom rule driver portsIn hc hadv)
  obtain ⟨sp, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨s3, hl0, h4⟩ := Library.bind_ok_inv h3
  have he3 := he2.trans ((Counted.okThen_iff _ _).mp
    (poll_loop0_extends portRoom routeRoom slotRoom rule driver portsIn hc (Slice.len sp) s2 0#usize) s3 hl0)
  obtain ⟨s4, hl1, h5⟩ := Library.bind_ok_inv h4
  have he4 := he3.trans ((Counted.okThen_iff _ _).mp
    (poll_loop1_extends portRoom routeRoom slotRoom rule driver portsIn hc (Slice.len sp) s3 0#usize) s4 hl1)
  exact he4.trans ((Counted.okThen_iff _ _).mp
    (poll_loop2_extends portRoom routeRoom slotRoom rule driver portsIn hc (Slice.len sp) s4 0#usize) after h5)

/-- Any successful `Counted.router.Router.poll` run satisfies `DoesSo.poll`'s `passed` condition. -/
theorem counted_poll_passed {self after : router.Router Ports Routes Slots R}
    {now : RouterAccept.Instant} {steps : Nat}
    (h : (Counted.router.Router.poll portRoom routeRoom slotRoom rule
      (RouterAccept.recording driver) self now).run = ok (after, steps)) :
    ∃ came went : Nat → List RouterAccept.Octets,
      ∀ p, RouterAccept.recordAt (portsIn after.table.ports) p =
        ((RouterAccept.recordAt (portsIn self.table.ports) p).1 ++ came p,
         (RouterAccept.recordAt (portsIn self.table.ports) p).2 ++ went p) :=
  exists_passed_of_portsExtends
    (poll_extends portRoom routeRoom slotRoom rule driver portsIn hc
      ((Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule
        (RouterAccept.recording driver) self now after).mpr ⟨steps, h⟩))

end PollMonotonicity

end RouterProofs.Top.Recording
