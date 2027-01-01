import RouterProofs.Top.RecordingBase
import RouterProofs.Effect.Memory.Slot

/-! # Device independence (`RouterAccept.Alone`) for non-poll public calls

Proves `RouterAccept.Alone` for all 12 non-poll public calls on `Counted.*`
(`poll_at`, `counts`, `device_mut`, `addresses`, `release`, `set_rule`,
`set_ip_addrs`, `set_routes`, `set_port`, `receive`, `transmit`, `send`),
plus `transmit_some_len`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Top.Recording

section Alone

unseal Counted.C
attribute [local implicit_reducible] Counted.C

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R)

private theorem drop_for_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (place : queue.Place) («end» : table.End) :
    Counted.router.Router.drop_for portRoom routeRoom slotRoom rule d1 self place «end» =
    Counted.router.Router.drop_for portRoom routeRoom slotRoom rule d2 self place «end» := by
  unfold Counted.router.Router.drop_for Counted.router.Router.drop_packet; rfl

private theorem free_read_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) :
    Counted.router.Router.free_read portRoom routeRoom slotRoom rule d1 self =
    Counted.router.Router.free_read portRoom routeRoom slotRoom rule d2 self := by
  unfold Counted.router.Router.free_read; rfl

private theorem first_for_host_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) :
    Counted.host.Router.first_for_host portRoom routeRoom slotRoom rule d1 self =
    Counted.host.Router.first_for_host portRoom routeRoom slotRoom rule d2 self := by
  unfold Counted.host.Router.first_for_host; rfl

private theorem judge_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (isMade : Bool) :
    Counted.router.Router.judge portRoom routeRoom slotRoom rule d1 self isMade =
    Counted.router.Router.judge portRoom routeRoom slotRoom rule d2 self isMade := by
  unfold Counted.router.Router.judge Counted.router.Router.ask_received
    Counted.router.Router.ask_routed Counted.router.Router.change
  rfl

private theorem better_hop_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hop : rules.Hop) :
    Counted.router.Router.better_hop portRoom routeRoom slotRoom rule d1 self «from» hop =
    Counted.router.Router.better_hop portRoom routeRoom slotRoom rule d2 self «from» hop := by
  unfold Counted.router.Router.better_hop; rfl

private theorem report_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin)
    (rep : message.Report) (out : Array U8 1280#usize) :
    Counted.router.Router.report portRoom routeRoom slotRoom rule d1 self «from» rep out =
    Counted.router.Router.report portRoom routeRoom slotRoom rule d2 self «from» rep out := by
  unfold Counted.router.Router.report; rfl

private theorem go_a_hop_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hop : rules.Hop) :
    Counted.router.Router.go_a_hop portRoom routeRoom slotRoom rule d1 self «from» hop =
    Counted.router.Router.go_a_hop portRoom routeRoom slotRoom rule d2 self «from» hop := by
  unfold Counted.router.Router.go_a_hop; rfl

private theorem turn_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) (at_once : Bool) :
    Counted.router.Router.turn portRoom routeRoom slotRoom rule d1 self port at_once =
    Counted.router.Router.turn portRoom routeRoom slotRoom rule d2 self port at_once := by
  unfold Counted.router.Router.turn; rfl

private theorem may_go_dev_eq (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) :
    Counted.router.Router.may_go portRoom routeRoom slotRoom rule d1 self port =
    Counted.router.Router.may_go portRoom routeRoom slotRoom rule d2 self port := by
  unfold Counted.router.Router.may_go; rfl

private theorem turn_false_is_later (d : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    {t : router.Turn} {c : Nat}
    (h : (Counted.router.Router.turn portRoom routeRoom slotRoom rule d self port false).run = ok (t, c)) :
    t = router.Turn.Later := by
  unfold Counted.router.Router.turn at h
  obtain ⟨_, _, _, _, h1, _⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨o, _, _, _, h2, _⟩ := Counted.run_bind_inv_explicit h1
  cases o with
  | none => exact (Counted.run_pure_value_ok h2).1
  | some used =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
    exact (Counted.run_pure_value_ok h2).1

private theorem empty_loop_dev_run (d1 d2 : fictionet_stack.device.Device D) (port : Usize) :
    ∀ next self steps,
      Counted.OkThen (Counted.router.Router.empty_loop portRoom routeRoom slotRoom rule d1 next self port steps).run
        (fun p => (Counted.router.Router.empty_loop portRoom routeRoom slotRoom rule d2 next self port steps).run = ok p) := by
  apply Counted.router.Router.empty_loop.fixpoint_induct
    (motive := fun f => ∀ next self steps,
      Counted.OkThen (f next self steps).run
        (fun p => (Counted.router.Router.empty_loop portRoom routeRoom slotRoom rule d2 next self port steps).run = ok p))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_run_func_admissible
  · intro rec ih next self steps
    rw [Counted.okThen_iff]
    intro ⟨r, c⟩ hp
    rw [Counted.router.Router.empty_loop.eq_def]
    cases next with
    | none => try dsimp only at hp ⊢; exact hp
    | some place =>
      dsimp only at hp ⊢
      obtain ⟨u, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hp
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
      refine run_bind_of h0 (run_bind_of h2 ?_)
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3 ⊢
        obtain ⟨sl, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
        obtain ⟨b, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
        obtain ⟨⟨self1, next1⟩, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
        try dsimp only at h9
        obtain ⟨steps1, c10, c11, h10, h11, rfl⟩ := Counted.run_bind_inv_explicit h9
        refine run_bind_of h4 (run_bind_of h6 (run_bind_of (a := (self1, next1)) ?_ ?_))
        · cases b with
          | true =>
            simp only [↓reduceIte] at h8 ⊢
            obtain ⟨⟨next2, self2⟩, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h8
            rw [drop_for_dev_eq portRoom routeRoom slotRoom rule d1 d2] at ha
            exact run_bind_of ha hb
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h8 ⊢
            obtain ⟨b1, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h8
            refine run_bind_of ha ?_
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hb ⊢
              obtain ⟨⟨next2, self2⟩, cc, cd, hc, hd, rfl⟩ := Counted.run_bind_inv_explicit hb
              rw [drop_for_dev_eq portRoom routeRoom slotRoom rule d1 d2] at hc
              exact run_bind_of hc hd
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
              exact hb
        · try dsimp only
          exact run_bind_of h10 ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) (r, c11) h11)
      · rw [ite_eq_right hlt] at h3 ⊢; exact h3

private theorem drop_changed_loop_dev_run (d1 d2 : fictionet_stack.device.Device D) :
    ∀ next self steps,
      Counted.OkThen (Counted.router.Router.drop_changed_loop portRoom routeRoom slotRoom rule d1 next self steps).run
        (fun p => (Counted.router.Router.drop_changed_loop portRoom routeRoom slotRoom rule d2 next self steps).run = ok p) := by
  apply Counted.router.Router.drop_changed_loop.fixpoint_induct
    (motive := fun f => ∀ next self steps,
      Counted.OkThen (f next self steps).run
        (fun p => (Counted.router.Router.drop_changed_loop portRoom routeRoom slotRoom rule d2 next self steps).run = ok p))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_run_func_admissible
  · intro rec ih next self steps
    rw [Counted.okThen_iff]
    intro ⟨r, c⟩ hp
    rw [Counted.router.Router.drop_changed_loop.eq_def]
    cases next with
    | none => try dsimp only at hp ⊢; exact hp
    | some place =>
      dsimp only at hp ⊢
      obtain ⟨u, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hp
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
      refine run_bind_of h0 (run_bind_of h2 ?_)
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3 ⊢
        obtain ⟨sl, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
        obtain ⟨b, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
        obtain ⟨⟨self1, next1⟩, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
        try dsimp only at h9
        obtain ⟨steps1, c10, c11, h10, h11, rfl⟩ := Counted.run_bind_inv_explicit h9
        refine run_bind_of h4 (run_bind_of h6 (run_bind_of (a := (self1, next1)) ?_ ?_))
        · cases b with
          | true =>
            simp only [↓reduceIte] at h8 ⊢; exact h8
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h8 ⊢
            obtain ⟨⟨next2, self2⟩, ca, cb, ha, hb, rfl⟩ := Counted.run_bind_inv_explicit h8
            rw [drop_for_dev_eq portRoom routeRoom slotRoom rule d1 d2] at ha
            exact run_bind_of ha hb
        · try dsimp only
          exact run_bind_of h10 ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) (r, c11) h11)
      · rw [ite_eq_right hlt] at h3 ⊢; exact h3

private theorem make_room_loop_dev_run (d1 d2 : fictionet_stack.device.Device D)
    (t : table.Table Ports Routes) (q : queue.Queue Slots) (t1 : R) (b : Bool)
    (o : Option Usize) (busiest : rules.Origin) :
    ∀ next steps,
      Counted.OkThen (Counted.router.Router.make_room_loop portRoom routeRoom slotRoom rule d1
          next t q t1 b o busiest steps).run
        (fun p => (Counted.router.Router.make_room_loop portRoom routeRoom slotRoom rule d2
          next t q t1 b o busiest steps).run = ok p) := by
  apply Counted.router.Router.make_room_loop.fixpoint_induct
    (motive := fun f => ∀ next steps,
      Counted.OkThen (f next steps).run
        (fun p => (Counted.router.Router.make_room_loop portRoom routeRoom slotRoom rule d2
          next t q t1 b o busiest steps).run = ok p))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_run_func_admissible
  · intro rec ih next steps
    rw [Counted.okThen_iff]
    intro ⟨r, c⟩ hp
    rw [Counted.router.Router.make_room_loop.eq_def]
    cases next with
    | none => try dsimp only at hp ⊢; exact hp
    | some place =>
      dsimp only at hp ⊢
      obtain ⟨u, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hp
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
      refine run_bind_of h0 (run_bind_of h2 ?_)
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3 ⊢
        obtain ⟨s, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
        obtain ⟨b1, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
        refine run_bind_of h4 (run_bind_of h6 ?_)
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h7 ⊢
          obtain ⟨⟨_, self1⟩, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
          rw [drop_for_dev_eq portRoom routeRoom slotRoom rule d1 d2] at h8
          exact run_bind_of h8 h9
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢
          obtain ⟨next1, c8, c9, h8, h9, rfl⟩ := Counted.run_bind_inv_explicit h7
          obtain ⟨steps1, c10, c11, h10, h11, rfl⟩ := Counted.run_bind_inv_explicit h9
          exact run_bind_of h8 (run_bind_of h10 ((Counted.okThen_iff _ _).mp (ih next1 steps1) (r, c11) h11))
      · rw [ite_eq_right hlt] at h3 ⊢; exact h3

private theorem empty_devSame (self : router.Router Ports Routes Slots R) (port : Usize) :
    DevSame (fun d => Counted.router.Router.empty portRoom routeRoom slotRoom rule d self port) := by
  unfold Counted.router.Router.empty
  exact DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun next =>
      fun d1 d2 r c h => (Counted.okThen_iff _ _).mp
        (empty_loop_dev_run portRoom routeRoom slotRoom rule d1 d2 port next self 0#usize) (r, c) h

private theorem drop_changed_devSame (self : router.Router Ports Routes Slots R) :
    DevSame (fun d => Counted.router.Router.drop_changed portRoom routeRoom slotRoom rule d self) := by
  unfold Counted.router.Router.drop_changed
  exact DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun next =>
      fun d1 d2 r c h => (Counted.okThen_iff _ _).mp
        (drop_changed_loop_dev_run portRoom routeRoom slotRoom rule d1 d2 next self 0#usize) (r, c) h

private theorem advance_devSame (self : router.Router Ports Routes Slots R)
    (now : fictionet_stack.time.Instant) :
    DevSame (fun d => Counted.router.Router.advance portRoom routeRoom slotRoom rule d self now) := by
  unfold Counted.router.Router.advance
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun ⟨b, t⟩ => ?_
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact DevSame.const _
  | true =>
    simp only [↓reduceIte]
    exact DevSame.bind (DevSame.const _) fun t1 =>
      drop_changed_devSame portRoom routeRoom slotRoom rule { self with table := t1 }

private theorem make_room_devSame (self : router.Router Ports Routes Slots R) («from» : rules.Origin) :
    DevSame (fun d => Counted.router.Router.make_room portRoom routeRoom slotRoom rule d self «from») := by
  unfold Counted.router.Router.make_room
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun ⟨o, q⟩ => ?_
  cases o with
  | some _ => exact DevSame.const _
  | none =>
    refine DevSame.bind (DevSame.const _) fun busiest =>
      DevSame.bind (DevSame.const _) fun next =>
        DevSame.bind (fun d1 d2 r c h => (Counted.okThen_iff _ _).mp
          (make_room_loop_dev_run portRoom routeRoom slotRoom rule d1 d2
            self.table q self.rule self.is_lent self.read_by_net busiest next 0#usize) (r, c) h)
          fun _ => DevSame.const _

private theorem enter_devSame (self : router.Router Ports Routes Slots R) :
    DevSame (fun d => Counted.router.Router.enter portRoom routeRoom slotRoom rule d self) := by
  unfold Counted.router.Router.enter
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun s =>
      DevSame.bind (make_room_devSame portRoom routeRoom slotRoom rule self s.origin) fun ⟨o, _⟩ => ?_
  cases o with
  | none => exact DevSame.const _
  | some _ => exact DevSame.const _

private theorem go_false_devSame (self : router.Router Ports Routes Slots R) (held : memory.Held) :
    DevSame (fun d => Counted.router.Router.go portRoom routeRoom slotRoom rule d self held false) := by
  unfold Counted.router.Router.go
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun ⟨s, back⟩ => ?_
  cases held.hop with
  | Host =>
    exact enter_devSame portRoom routeRoom slotRoom rule { self with queue := back { s with held } }
  | Port port _ =>
    intro d1 d2 r c h
    obtain ⟨t, c1, c2, h1, h2, rfl⟩ := Counted.run_bind_inv_explicit h
    have ht := turn_false_is_later portRoom routeRoom slotRoom rule d1
      { self with queue := back { s with held } } port h1
    subst ht
    rw [turn_dev_eq portRoom routeRoom slotRoom rule d1 d2] at h1
    refine run_bind_of h1 ?_
    obtain ⟨self1, c3, c4, h3, h4, rfl⟩ := Counted.run_bind_inv_explicit h2
    have h3' := enter_devSame portRoom routeRoom slotRoom rule
      { self with queue := back { s with held } } d1 d2 self1 c3 h3
    rw [may_go_dev_eq portRoom routeRoom slotRoom rule d1 d2] at h4
    exact run_bind_of h3' h4

private theorem leave_false_devSame (self : router.Router Ports Routes Slots R)
    («from» : rules.Origin) (held : memory.Held) :
    DevSame (fun d => Counted.router.Router.leave portRoom routeRoom slotRoom rule d self «from» held false) := by
  unfold Counted.router.Router.leave
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun _ =>
      DevSame.bind (DevSame.ite (fun _ => DevSame.of_eq fun d1 d2 =>
        go_a_hop_dev_eq portRoom routeRoom slotRoom rule d1 d2 self «from» held.hop)
        (fun _ => DevSame.const _)) fun s1 =>
        go_false_devSame portRoom routeRoom slotRoom rule s1 held

private theorem send_made_false_devSame (self : router.Router Ports Routes Slots R) :
    DevSame (fun d => Counted.router.Router.send_made portRoom routeRoom slotRoom rule d self false) := by
  unfold Counted.router.Router.send_made
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun ⟨s, back⟩ =>
      DevSame.bind (DevSame.of_eq fun d1 d2 =>
        judge_dev_eq portRoom routeRoom slotRoom rule d1 d2 { self with queue := back { s with time := self.table.now } } true)
        fun ⟨f, s1⟩ => ?_
  cases f with
  | Pass held =>
    exact go_false_devSame portRoom routeRoom slotRoom rule s1 held
  | Answer _ | Tell _ _ | Drop _ => exact DevSame.const _

private theorem pass_made_false_devSame (self : router.Router Ports Routes Slots R)
    («from» : rules.Origin) (octets : Slice U8) :
    DevSame (fun d => Counted.router.Router.pass_made portRoom routeRoom slotRoom rule d self «from» octets false) := by
  unfold Counted.router.Router.pass_made
  exact DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun ⟨slot, back⟩ =>
      DevSame.bind (DevSame.const _) fun slot1 =>
        send_made_false_devSame portRoom routeRoom slotRoom rule
          { self with queue := back { slot1 with origin := «from» } }

private theorem leave_and_tell_false_devSame (self : router.Router Ports Routes Slots R)
    («from» : rules.Origin) (held : memory.Held) (better : message.Neighbor) :
    DevSame (fun d => Counted.router.Router.leave_and_tell portRoom routeRoom slotRoom rule d
      self «from» held better false) := by
  unfold Counted.router.Router.leave_and_tell
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.of_eq fun d1 d2 =>
      report_dev_eq portRoom routeRoom slotRoom rule d1 d2 self «from» (message.Report.Redirect better) message.NOTHING)
      fun ⟨told, s1, _⟩ =>
      DevSame.bind (leave_false_devSame portRoom routeRoom slotRoom rule s1 «from» held) fun s2 => ?_
  cases told with
  | none => exact DevSame.const _
  | some _ =>
    exact DevSame.bind (DevSame.const _) fun s =>
      pass_made_false_devSame portRoom routeRoom slotRoom rule s2 «from» s

private theorem pass_false_devSame (self : router.Router Ports Routes Slots R) :
    DevSame (fun d => Counted.router.Router.pass portRoom routeRoom slotRoom rule d self false) := by
  unfold Counted.router.Router.pass
  refine DevSame.bind (DevSame.const _) fun _ =>
    DevSame.bind (DevSame.const _) fun s =>
      DevSame.bind (DevSame.of_eq fun d1 d2 =>
        judge_dev_eq portRoom routeRoom slotRoom rule d1 d2 self false) fun ⟨f, self1⟩ => ?_
  cases f with
  | Pass held =>
    refine DevSame.bind (DevSame.of_eq fun d1 d2 =>
      better_hop_dev_eq portRoom routeRoom slotRoom rule d1 d2 self1 s.origin held.hop) fun o => ?_
    cases o with
    | none => exact leave_false_devSame portRoom routeRoom slotRoom rule self1 s.origin held
    | some better => exact leave_and_tell_false_devSame portRoom routeRoom slotRoom rule self1 s.origin held better
  | Answer _ =>
    exact DevSame.bind (DevSame.const _) fun id =>
      DevSame.bind (DevSame.const _) fun ⟨s1, back1⟩ =>
        DevSame.bind (DevSame.const _) fun ⟨s2, back2⟩ =>
          DevSame.bind (DevSame.const _) fun s3 =>
            send_made_false_devSame portRoom routeRoom slotRoom rule
              { self1 with table := { self1.table with identification := id }, queue := back1 (back2 s3) }
  | Tell «end» rep =>
    refine DevSame.bind (DevSame.const _) fun t =>
      DevSame.bind (DevSame.of_eq fun d1 d2 =>
        report_dev_eq portRoom routeRoom slotRoom rule d1 d2 { self1 with table := t } s.origin rep message.NOTHING)
        fun ⟨o, self2, _⟩ => ?_
    cases o with
    | none => exact DevSame.const _
    | some _ =>
      exact DevSame.bind (DevSame.const _) fun s1 =>
        pass_made_false_devSame portRoom routeRoom slotRoom rule self2 s.origin s1
  | Drop _ => exact DevSame.const _

theorem set_ip_addrs_alone
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    (port : Usize) (addrs : Slice RouterAccept.IpCidr)
    {res : RouterAccept.Answer Unit} {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule d0 self port addrs).run =
      ok ((res, after), steps)) :
    RouterAccept.Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · self port addrs)
      (res, after) steps := by
  have hs : DevSame (fun d => Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule d self port addrs) := by
    unfold Counted.router.Router.set_ip_addrs
    refine DevSame.bind (DevSame.const _) fun _ =>
      DevSame.bind (DevSame.const _) fun _ =>
        DevSame.bind (DevSame.const _) fun ⟨o, back⟩ => ?_
    cases o with
    | none => exact DevSame.const _
    | some _ =>
      refine DevSame.bind (DevSame.const _) fun ⟨b, used1⟩ => ?_
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact DevSame.const _
      | true =>
        simp only [↓reduceIte]
        exact DevSame.bind (drop_changed_devSame portRoom routeRoom slotRoom rule
          { self with table := back (some used1) }) fun _ => DevSame.const _
  exact hs.alone d0 h

theorem set_routes_alone
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R) (routes : Routes)
    {res : RouterAccept.Answer Unit} {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule d0 self routes).run =
      ok ((res, after), steps)) :
    RouterAccept.Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · self routes)
      (res, after) steps := by
  have hs : DevSame (fun d => Counted.router.Router.set_routes portRoom routeRoom slotRoom rule d self routes) := by
    unfold Counted.router.Router.set_routes
    refine DevSame.bind (DevSame.const _) fun _ =>
      DevSame.bind (DevSame.const _) fun _ =>
        DevSame.bind (DevSame.const _) fun _ =>
          DevSame.bind (DevSame.const _) fun _ =>
            DevSame.bind (DevSame.const _) fun cf => ?_
    cases cf with
    | Break _ => exact DevSame.const _
    | Continue _ =>
      exact DevSame.bind (DevSame.const _) fun t =>
        DevSame.bind (DevSame.const _) fun t1 =>
          DevSame.bind (drop_changed_devSame portRoom routeRoom slotRoom rule { self with table := t1 })
            fun _ => DevSame.const _
  exact hs.alone d0 h

theorem set_port_alone
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    (port : Usize) (new : interface.Port (RouterAccept.Recorded D))
    {res : RouterAccept.Answer Unit} {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.set_port portRoom routeRoom slotRoom rule d0 self port new).run =
      ok ((res, after), steps)) :
    RouterAccept.Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · self port new)
      (res, after) steps := by
  have hs : DevSame (fun d => Counted.router.Router.set_port portRoom routeRoom slotRoom rule d self port new) := by
    unfold Counted.router.Router.set_port
    refine DevSame.bind (DevSame.const _) fun _ =>
      DevSame.bind (DevSame.const _) fun s =>
        DevSame.ite (fun _ => DevSame.const _) fun _ =>
          DevSame.bind (DevSame.const _) fun b => ?_
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact DevSame.const _
    | true =>
      simp only [↓reduceIte]
      exact DevSame.bind (empty_devSame portRoom routeRoom slotRoom rule self port) fun self1 =>
        DevSame.bind (DevSame.const _) fun ⟨_, back⟩ =>
          DevSame.bind (DevSame.const _) fun _ =>
            DevSame.bind (DevSame.const _) fun s3 =>
              DevSame.bind (drop_changed_devSame portRoom routeRoom slotRoom rule
                { self1 with table := { self1.table with ports := back s3 } })
                fun _ => DevSame.const _
  exact hs.alone d0 h

theorem receive_alone
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R) (now : RouterAccept.Instant)
    {pkt : Option (Slice U8)} {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule d0 self now).run = ok ((pkt, after), steps)) :
    RouterAccept.Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule · self now) (pkt, after) steps := by
  have hs : DevSame (fun d => Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule d self now) := by
    unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
    exact DevSame.bind (DevSame.const _) fun _ =>
      DevSame.bind (DevSame.of_eq fun d1 d2 =>
        free_read_dev_eq portRoom routeRoom slotRoom rule d1 d2
          { self with table := { self.table with has_net := true } }) fun s1 =>
        DevSame.bind (advance_devSame portRoom routeRoom slotRoom rule s1 now) fun s2 =>
          DevSame.bind (DevSame.of_eq fun d1 d2 =>
            first_for_host_dev_eq portRoom routeRoom slotRoom rule d1 d2 s2) fun _ =>
            DevSame.const _
  exact hs.alone d0 h

theorem transmit_alone
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    (now : RouterAccept.Instant) (len : Usize)
    {lent : Option (Slice U8)}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule d0 self now len).run = ok ((lent, back), steps)) :
    RouterAccept.Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule · self now len) (lent, back) steps := by
  have hs : DevSame (fun d => Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule d self now len) := by
    unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
    exact DevSame.bind (DevSame.const _) fun _ =>
      DevSame.bind (advance_devSame portRoom routeRoom slotRoom rule self now) fun _ =>
        DevSame.const _
  exact hs.alone d0 h

/-- Whenever `Counted.Router.transmit` lends a slice, its length equals the requested `len`. -/
theorem transmit_some_len
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (self : router.Router Ports Routes Slots R) (now : RouterAccept.Instant) (len : Usize)
    {lent : Slice U8} {back : Option (Slice U8) → router.Router Ports Routes Slots R} {steps : Nat}
    (h : (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule d0 self now len).run = ok ((some lent, back), steps)) :
    lent.len = len := by
  have hraw := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
    portRoom routeRoom slotRoom rule d0 self now len (some lent, back)).mpr ⟨steps, h⟩
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit at hraw
  obtain ⟨s1, _, h1⟩ := Library.bind_ok_inv hraw
  obtain ⟨bf, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨hr, _, h3⟩ := Library.bind_ok_inv h2
  split at h3
  · rename_i hcond
    have hle : len.val ≤ MTU.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      scalar_tac
    obtain ⟨⟨slot, _⟩, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨slot1, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨s, rback⟩, hroom, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨s', rback', hroom', hslen, _⟩ := RouterProofs.Effect.Memory.slot_room_ok slot1 len hle
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (hroom.symm.trans hroom'))
    have hpair := Prod.mk.inj (Library.ok_inj h6)
    have hsome : some s = some lent := hpair.1
    obtain rfl := Option.some.inj hsome
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val] using hslen
  · have hpair := Prod.mk.inj (Library.ok_inj h3)
    cases hpair.1

theorem send_alone
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule d0 self).run = ok (after, steps)) :
    RouterAccept.Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule · self) after steps := by
  have hs : DevSame (fun d => Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule d self) := by
    unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
    refine DevSame.bind (DevSame.const _) fun _ => ?_
    cases self.is_lent with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact DevSame.const _
    | true =>
      simp only [↓reduceIte]
      refine DevSame.bind (DevSame.const _) fun ⟨slot, back⟩ =>
        DevSame.bind (DevSame.const _) fun _ =>
          DevSame.bind (DevSame.const _) fun o => ?_
      cases o with
      | none => exact DevSame.const _
      | some _ =>
        exact DevSame.bind (DevSame.const _) fun ⟨s2, rback⟩ =>
          pass_false_devSame portRoom routeRoom slotRoom rule
            { self with queue := back (rback s2), is_lent := false }
  exact hs.alone d0 h

end Alone

end RouterProofs.Top.Recording
