import RouterProofs.Top.BridgePollInvTimers
import RouterProofs.Effect.Router.PollSettle
import RouterProofs.Top.RecordingPass
import RouterProofs.Top.Settles

/-! # Quiet-poll settling bridge (`QuietPollSettled`) for `PollReachInv`

Discharges all router, table, queue-length, link-frame, and recording
monotonicity fields of `Effect.Router.SettleContract` from `Keeps` and
`RecordingTableContract`, and lifts `PlacesSettleLinkContract` into
`Top.QuietPollSettled` over `PollReachInv`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

section PollSettleBridge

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

private theorem came_len_le_of_portsExtends {ps1 ps2 : List (Port (Recorded D))}
    (h : Recording.PortsExtends ps1 ps2) (p : Nat) :
    (recordAt ps1 p).1.length ≤ (recordAt ps2 p).1.length := by
  obtain ⟨came, went, hpass⟩ := Recording.exists_passed_of_portsExtends h
  have hp := congrArg Prod.fst (hpass p)
  rw [hp, List.length_append]
  exact Nat.le_add_right _ _

private theorem poll_loop0_extends_rec (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (ports : Usize) :
    ∀ (s : router.Router Ports Routes Slots R) (port : Usize),
      OkThen (router.Router.poll_loop0 portRoom routeRoom slotRoom rule (recording driver) s ports port)
        (fun after => Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports)) := by
  have hewLoop : ∀ port lost wa, ∀ next self steps,
      OkThen (router.Router.end_waits_loop portRoom routeRoom slotRoom rule (recording driver)
          next self port lost wa steps)
        (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
    intro port lost wa
    apply router.Router.end_waits_loop.fixpoint_induct
      (motive := fun f => ∀ next self steps,
        OkThen (f next self steps)
          (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
    · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply okThen_func_admissible
    · intro _ ih next self steps
      rw [okThen_iff]; intro after h
      cases next with
      | none => dsimp only at h; obtain rfl := Library.ok_inj h; exact Recording.PortsExtends.refl _
      | some place =>
        dsimp only at h
        obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1
          obtain ⟨sl, _, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨self1, next1⟩, hbr, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
          have he1 : Recording.PortsExtends (portsIn self.table.ports) (portsIn self1.table.ports) := by
            cases hab : (sl.held.is_asked && b) with
            | false =>
              rw [hab] at hbr
              simp only [Bool.false_eq_true, ↓reduceIte] at hbr
              obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hbr
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj b1); exact Recording.PortsExtends.refl _
            | true =>
              rw [hab] at hbr
              simp only [↓reduceIte] at hbr
              obtain ⟨b1, _, br1⟩ := Library.bind_ok_inv hbr
              cases b1 with
              | true =>
                simp only [↓reduceIte] at br1
                obtain ⟨⟨_, s2⟩, hf, br2⟩ := Library.bind_ok_inv br1
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj br2)
                exact Recording.fail_extends portRoom routeRoom slotRoom rule driver portsIn hrec hf
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at br1
                obtain ⟨_, _, br2⟩ := Library.bind_ok_inv br1
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj br2); exact Recording.PortsExtends.refl _
          exact he1.trans ((okThen_iff _ _).mp (ih next1 self1 steps1) after h5)
        · rw [ite_eq_right hlt] at h1; obtain rfl := Library.ok_inj h1; exact Recording.PortsExtends.refl _
  have hrtLoop : ∀ ms port known6, ∀ self,
      OkThen (router.Router.run_timers_loop portRoom routeRoom slotRoom rule (recording driver) ms self port known6)
        (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
    intro ms port known6
    apply router.Router.run_timers_loop.fixpoint_induct
      (motive := fun f => ∀ self,
        OkThen (f self) (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
    · repeat' (apply Lean.Order.admissible_pi; intro); apply okThen_func_admissible
    · intro _ ih self
      rw [okThen_iff]; intro after h
      obtain ⟨⟨o, s1⟩, hun, h1⟩ := Library.bind_ok_inv h
      have he1 : Recording.PortsExtends (portsIn self.table.ports) (portsIn s1.table.ports) := by
        unfold router.Router.unanswered at hun
        obtain ⟨⟨ou, back⟩, hpm, u1⟩ := Library.bind_ok_inv hun
        cases ou with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj u1); exact hrec.port_mut_none self.table port back hpm
        | some used =>
          obtain ⟨⟨_, used1⟩, hu, u2⟩ := Library.bind_ok_inv u1
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj u2)
          exact hrec.port_mut_some self.table port used back hpm used1 (hrec.unanswered used ms _ used1 hu)
      cases o with
      | none => obtain rfl := Library.ok_inj h1; exact he1
      | some p =>
        obtain ⟨lost, silent⟩ := p
        obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h1
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
          unfold router.Router.end_waits at hew
          obtain ⟨wa, _, e1⟩ := Library.bind_ok_inv hew
          obtain ⟨fst, _, e2⟩ := Library.bind_ok_inv e1
          exact (he1.trans ((okThen_iff _ _).mp (hewLoop port lost wa fst s1 0#usize) s2 e2)).trans
            ((okThen_iff _ _).mp (ih s2) after h2)
        | true =>
          simp only [↓reduceIte] at h1
          obtain ⟨b1, _, h1⟩ := Library.bind_ok_inv h1
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h1
            exact he1.trans ((okThen_iff _ _).mp (ih s1) after h1)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
            unfold router.Router.end_waits at hew
            obtain ⟨wa, _, e1⟩ := Library.bind_ok_inv hew
            obtain ⟨fst, _, e2⟩ := Library.bind_ok_inv e1
            exact (he1.trans ((okThen_iff _ _).mp (hewLoop port lost wa fst s1 0#usize) s2 e2)).trans
              ((okThen_iff _ _).mp (ih s2) after h2)
  apply router.Router.poll_loop0.fixpoint_induct
    (motive := fun f => ∀ s port,
      OkThen (f s port) (fun after => Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro _ ih s port
    rw [okThen_iff]; intro after h; dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨s1, hrt, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, _, h2⟩ := Library.bind_ok_inv h1
      have he1 : Recording.PortsExtends (portsIn s.table.ports) (portsIn s1.table.ports) := by
        unfold router.Router.run_timers at hrt
        obtain ⟨ms, _, r1⟩ := Library.bind_ok_inv hrt
        obtain ⟨⟨o, back⟩, hpm, r2⟩ := Library.bind_ok_inv r1
        obtain ⟨⟨t, known6⟩, ht, r3⟩ := Library.bind_ok_inv r2
        have het : Recording.PortsExtends (portsIn s.table.ports) (portsIn t.ports) := by
          cases o with
          | none =>
            obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
            exact hrec.port_mut_none s.table port back hpm
          | some used =>
            dsimp only at ht
            obtain ⟨⟨wk, blk⟩, _, ht⟩ := Library.bind_ok_inv ht
            split at ht
            · obtain ⟨_, _, ht⟩ := Library.bind_ok_inv ht
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
              exact hrec.port_mut_some s.table port used back hpm _ (Recording.RecExtends.refl used.device)
            · obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
              exact hrec.port_mut_some s.table port used back hpm _ (Recording.RecExtends.refl used.device)
        exact het.trans ((okThen_iff _ _).mp (hrtLoop ms port known6 { s with table := t }) s1 r3)
      exact he1.trans ((okThen_iff _ _).mp (ih s1 port1) after h2)
    · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h; exact Recording.PortsExtends.refl _

private theorem take_all_loop_extends_rec (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (port most : Usize) :
    ∀ (s : router.Router Ports Routes Slots R) (taken : Usize) (hm : Bool),
      OkThen (router.Router.take_all_loop portRoom routeRoom slotRoom rule (recording driver) s port most taken hm)
        (fun res => Recording.PortsExtends (portsIn s.table.ports) (portsIn res.1.table.ports)) := by
  have htake : ∀ (s s' : router.Router Ports Routes Slots R) hm1,
      router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port = ok (hm1, s') →
      Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports) := by
    intro s s' hm1 ht
    unfold router.Router.take at ht
    obtain ⟨⟨c, s1⟩, hrf, h1⟩ := Library.bind_ok_inv ht
    simp only [Std.uncurry_apply_pair] at h1
    have he1 : Recording.PortsExtends (portsIn s.table.ports) (portsIn s1.table.ports) := by
      unfold router.Router.receive_frame at hrf
      obtain ⟨_, _, r1⟩ := Library.bind_ok_inv hrf
      obtain ⟨⟨o, back⟩, hpm, r2⟩ := Library.bind_ok_inv r1
      cases o with
      | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r2); exact hrec.port_mut_none s.table port back hpm
      | some used =>
        obtain ⟨⟨o1, d1⟩, hrecv, r3⟩ := Library.bind_ok_inv r2
        have hd1 := Recording.recording_receive_extends hrecv
        cases o1 with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r3); exact hrec.port_mut_some s.table port used back hpm _ hd1
        | some _ =>
          obtain ⟨⟨_, _⟩, _, r4⟩ := Library.bind_ok_inv r3; obtain ⟨⟨_, _⟩, _, r5⟩ := Library.bind_ok_inv r4
          obtain ⟨⟨_, _⟩, _, r6⟩ := Library.bind_ok_inv r5; obtain ⟨d2, hrel, r7⟩ := Library.bind_ok_inv r6
          obtain ⟨_, _, r8⟩ := Library.bind_ok_inv r7; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r8)
          exact hrec.port_mut_some s.table port used back hpm _ (hd1.trans (Recording.recording_release_extends hrel))
    cases c with
    | NoFrame => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1); exact he1
    | Nothing =>
      obtain ⟨s2, hmg, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
      exact he1.trans (Recording.may_go_extends portRoom routeRoom slotRoom rule driver portsIn hrec hmg)
    | Malformed =>
      obtain ⟨t, hc, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
      exact he1.trans (hrec.count s1.table (.Port port) .Malformed t hc)
    | Packet isForOne =>
      cases isForOne with
      | true =>
        simp only [↓reduceIte] at h1
        obtain ⟨s2, hp, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
        exact he1.trans (Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hrec hp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
        cases b with
        | true =>
          simp only [↓reduceIte] at h2
          obtain ⟨s2, hp, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
          exact he1.trans (Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hrec hp)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨t, hc, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
          exact he1.trans (hrec.count s1.table (.Port port) .Unrouted t hc)
  apply router.Router.take_all_loop.fixpoint_induct
    (motive := fun f => ∀ s taken hm,
      OkThen (f s taken hm) (fun res => Recording.PortsExtends (portsIn s.table.ports) (portsIn res.1.table.ports)))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro _ ih s taken hm
    rw [okThen_iff]; intro res h; dsimp only at h
    by_cases hlt : taken < most
    · rw [ite_eq_left hlt] at h
      cases hm with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain rfl := Library.ok_inj h; exact Recording.PortsExtends.refl _
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨hm1, s1⟩, ht, h1⟩ := Library.bind_ok_inv h
        obtain ⟨t1, _, h2⟩ := Library.bind_ok_inv h1
        exact (htake s s1 hm1 ht).trans ((okThen_iff _ _).mp (ih s1 t1 hm1) res h2)
    · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h; exact Recording.PortsExtends.refl _

private theorem take_all_extends_rec (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {s after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.take_all portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.take_all at h
  obtain ⟨most, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨s1, hm⟩, hloop, h2⟩ := Library.bind_ok_inv h1
  have he1 := (okThen_iff _ _).mp
    (take_all_loop_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec port most s 0#usize true)
    (s1, hm) hloop
  obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
  cases o with
  | none => obtain rfl := Library.ok_inj h3; exact he1.trans (hrec.port_mut_none s1.table port back hpm)
  | some used => obtain rfl := Library.ok_inj h3; exact he1.trans (hrec.port_mut_some s1.table port used back hpm _ (Recording.RecExtends.refl used.device))

private theorem poll_loop1_extends_rec (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (ports : Usize) :
    ∀ (s : router.Router Ports Routes Slots R) (port : Usize),
      OkThen (router.Router.poll_loop1 portRoom routeRoom slotRoom rule (recording driver) s ports port)
        (fun after => Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports)) := by
  apply router.Router.poll_loop1.fixpoint_induct
    (motive := fun f => ∀ s port,
      OkThen (f s port) (fun after => Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro _ ih s port
    rw [okThen_iff]; intro after h; dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨s1, hta, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, _, h2⟩ := Library.bind_ok_inv h1
      exact (take_all_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec hta).trans
        ((okThen_iff _ _).mp (ih s1 port1) after h2)
    · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h; exact Recording.PortsExtends.refl _

private theorem poll_loop2_extends_rec (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (ports : Usize) :
    ∀ (s : router.Router Ports Routes Slots R) (port : Usize),
      OkThen (router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver) s ports port)
        (fun after => Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports)) := by
  have hownLoop : ∀ (back : Option (Used (Recorded D)) → table.Table Ports Routes) (ms : U64) (now : Instant)
      (ps0 : List (Port (Recorded D))) (used : Used (Recorded D)),
      OkThen (router.Router.send_own_loop (recording driver) back ms now used)
        (fun t' =>
          (∀ u', Recording.RecExtends used.device u'.device →
            Recording.PortsExtends ps0 (portsIn (back (some u')).ports)) →
          Recording.PortsExtends ps0 (portsIn t'.ports)) := by
    intro back ms now ps0
    apply router.Router.send_own_loop.fixpoint_induct
      (motive := fun f => ∀ used,
        OkThen (f used) (fun t' =>
          (∀ u', Recording.RecExtends used.device u'.device →
            Recording.PortsExtends ps0 (portsIn (back (some u')).ports)) →
          Recording.PortsExtends ps0 (portsIn t'.ports)))
    · repeat' (apply Lean.Order.admissible_pi; intro); apply okThen_func_admissible
    · intro _ ih used
      rw [okThen_iff]; intro t' h hback
      obtain ⟨⟨o, _⟩, _, h1⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h1
      cases o with
      | none => obtain rfl := Library.ok_inj h1; exact hback _ (Recording.RecExtends.refl used.device)
      | some _ =>
        obtain ⟨⟨o1, _⟩, htr, h2⟩ := Library.bind_ok_inv h1
        simp only [Std.uncurry_apply_pair] at h2
        have htrExt := Recording.recording_transmit_extends htr
        cases o1 with
        | none => obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3; exact hback _ (htrExt none)
        | some out =>
          dsimp only at h2
          split at h2
          · obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
            simp only [Std.uncurry_apply_pair] at h3
            obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
            simp only [Std.uncurry_apply_pair] at h4
            obtain ⟨_, hsend, h5⟩ := Library.bind_ok_inv h4
            have he := (htrExt _).trans (Recording.recording_send_extends hsend)
            exact (okThen_iff _ _).mp (ih _) t' h5 (fun u' hu' => hback u' (he.trans hu'))
          · obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3; exact hback _ (htrExt (some out))
  apply router.Router.poll_loop2.fixpoint_induct
    (motive := fun f => ∀ s port,
      OkThen (f s port) (fun after => Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply okThen_func_admissible
  · intro _ ih s port
    rw [okThen_iff]; intro after h; dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨s1, hsv, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, _, h2⟩ := Library.bind_ok_inv h1
      have he1 : Recording.PortsExtends (portsIn s.table.ports) (portsIn s1.table.ports) := by
        unfold router.Router.serve at hsv
        obtain ⟨⟨o, back⟩, hpm, v1⟩ := Library.bind_ok_inv hsv
        cases o with
        | none => obtain rfl := Library.ok_inj v1; exact hrec.port_mut_none s.table port back hpm
        | some used =>
          obtain ⟨l, _, v2⟩ := Library.bind_ok_inv v1
          have heA := hrec.port_mut_some s.table port used back hpm { used with link := l }
            (Recording.RecExtends.refl used.device)
          obtain ⟨s2, hsw, v3⟩ := Library.bind_ok_inv v2
          have heB := Recording.send_waiting_extends portRoom routeRoom slotRoom rule driver portsIn hrec hsw
          unfold router.Router.send_own at v3
          obtain ⟨ms, _, w1⟩ := Library.bind_ok_inv v3
          obtain ⟨⟨o2, back2⟩, hpm2, w2⟩ := Library.bind_ok_inv w1
          cases o2 with
          | none => obtain rfl := Library.ok_inj w2; exact (heA.trans heB).trans (hrec.port_mut_none s2.table port back2 hpm2)
          | some used2 =>
            obtain ⟨t', hloop, w3⟩ := Library.bind_ok_inv w2
            obtain rfl := Library.ok_inj w3
            exact (heA.trans heB).trans ((okThen_iff _ _).mp
              (hownLoop back2 ms s2.table.now (portsIn s2.table.ports) used2) t' hloop
              (hrec.port_mut_some s2.table port used2 back2 hpm2))
      exact he1.trans ((okThen_iff _ _).mp (ih s1 port1) after h2)
    · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h; exact Recording.PortsExtends.refl _

private theorem port_mut_preserves_fields (hPorts : Keeps portRoom portsIn)
    {t : table.Table Ports Routes} {port : Usize}
    {o : Option (Used (Recorded D))} {back : Option (Used (Recorded D)) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (o, back))
    (next : Option (Used (Recorded D)))
    (hf : match o, next with
      | none, none => True
      | some u1, some u2 => u2.has_more = u1.has_more ∧ u2.wake = u1.wake ∧ u2.link = u1.link
      | _, _ => False) :
    (back next).now = t.now ∧ (portsIn (back next).ports).length = (portsIn t.ports).length ∧
    ∀ (j : Nat) (p1 p2 : Port (Recorded D)),
      (portsIn t.ports)[j]? = some p1 → (portsIn (back next).ports)[j]? = some p2 →
      match p1.used, p2.used with
      | none, none => True
      | some u1, some u2 => u2.has_more = u1.has_more ∧ u2.wake = u1.wake ∧ u2.link = u1.link
      | _, _ => False := by
  obtain ⟨sl, _, cur, at_back, _, hslVal, hat_ok, hpm2, hpm_back⟩ :=
    Table.port_mut_spec hPorts routeRoom t port (fun sl' => by
      obtain ⟨c, b, hok, hfr⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hfr.1⟩)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
  obtain ⟨_, _, hok1, hc1, hrest1⟩ := Effect.Interface.at_mut_ok sl port
  obtain ⟨hcEq, hbEq⟩ := Library.ok_pair_inj (hat_ok.symm.trans hok1)
  have hcurEq : o = ((portsIn t.ports)[port.val]?).bind (·.used) := by rw [hcEq, hc1, hslVal]
  refine ⟨rfl, (hpm_back next).2, fun j p1 p2 hp1 hp2 => ?_⟩
  rw [(hpm_back next).1, hbEq] at hp2
  by_cases hne : j = port.val
  · subst hne
    have h1 := (hrest1 next).2.1
    rw [hp2, hslVal, hp1] at h1
    dsimp only [Option.map] at h1
    cases hu1 : p1.used with
    | none =>
      rw [hu1] at h1; obtain rfl := Option.some.inj h1.symm; trivial
    | some u1 =>
      rw [hp1, Option.bind_some, hu1] at hcurEq
      cases o with
      | none => cases hcurEq
      | some u1' =>
        have : u1 = u1' := Option.some.inj hcurEq.symm
        subst this
        cases next with
        | none => exact hf.elim
        | some u2 =>
          dsimp only at hf
          simp only [hu1, Option.getD] at h1
          obtain rfl := Option.some.inj h1.symm
          exact hf
  · rw [(hrest1 next).2.2 j hne, hslVal, hp1] at hp2
    obtain rfl := Option.some.inj hp2
    cases p1.used with | none => trivial | some _ => exact ⟨rfl, rfl, rfl⟩

/-- Construct `Effect.Router.SettleContract` from `Keeps`, `RecordingTableContract`,
and `PlacesSettleLinkContract`. -/
theorem settleContract_of_places
    {TimersSettled : Nat → Effect.Interface.PlacesLink → Prop}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hSettle : PlacesSettleLinkContract TimersSettled) :
    Effect.Router.SettleContract portRoom routeRoom slotRoom rule driver portsIn
      (fun ms l => PlacesLinkInv l ∧ ExtraSettleInv l ∧ l.now.val ≤ ms) TimersSettled where
  all_eq p s hs := by
    obtain ⟨s', hs', hs'val⟩ := hPorts.all p
    obtain rfl := Library.ok_inj (hs.symm.trans hs'); exact hs'val
  port_mut_none t port back hpm := by
    obtain ⟨sl, _, cur, at_back, _, hslVal, hat_ok, hpm2, hpm_back⟩ :=
      Table.port_mut_spec hPorts routeRoom t port (fun sl' => by
        obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hf.1⟩)
    obtain ⟨hcur, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
    obtain ⟨_, _, hok1, hc1, hrest1⟩ := Effect.Interface.at_mut_ok sl port
    obtain ⟨hcEq, hbEq⟩ := Library.ok_pair_inj (hat_ok.symm.trans hok1)
    have hcurEq : none = ((portsIn t.ports)[port.val]?).bind (·.used) := by rw [hcur, hcEq, hc1, hslVal]
    refine ⟨rfl, ?_, fun p u hp hu => by rw [hp, Option.bind_some, hu] at hcurEq; cases hcurEq⟩
    apply List.ext_getElem?
    intro j
    rw [(hpm_back none).1, hbEq]
    by_cases hne : j = port.val
    · subst hne
      rw [(hrest1 none).2.1, hslVal]
      cases hg : (portsIn t.ports)[port.val]? with
      | none => rfl
      | some prt =>
        cases prt with
        | mk pu =>
          cases pu with
          | none => rfl
          | some u => rw [hg, Option.bind_some] at hcurEq; cases hcurEq
    · rw [(hrest1 none).2.2 j hne, hslVal]
  port_mut_some t port u back hpm := by
    obtain ⟨sl, _, cur, at_back, _, hslVal, hat_ok, hpm2, hpm_back⟩ :=
      Table.port_mut_spec hPorts routeRoom t port (fun sl' => by
        obtain ⟨c, b, hok, hf⟩ := poll_at_mut_frame_ok sl' port; exact ⟨c, b, hok, hf.1⟩)
    obtain ⟨hcur, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm2)
    obtain ⟨_, _, hok1, hc1, hrest1⟩ := Effect.Interface.at_mut_ok sl port
    obtain ⟨hcEq, hbEq⟩ := Library.ok_pair_inj (hat_ok.symm.trans hok1)
    have hcurEq : some u = ((portsIn t.ports)[port.val]?).bind (·.used) := by rw [hcur, hcEq, hc1, hslVal]
    have hex : ∃ p : Port (Recorded D), (portsIn t.ports)[port.val]? = some p ∧ p.used = some u := by
      cases hg : (portsIn t.ports)[port.val]? with
      | none => rw [hg] at hcurEq; cases hcurEq
      | some prt => rw [hg, Option.bind_some] at hcurEq; exact ⟨prt, rfl, hcurEq.symm⟩
    refine ⟨hex, fun u' => ⟨rfl, (hpm_back (some u')).2, ?_, fun j hne => ?_⟩⟩
    · obtain ⟨p0, hp0, hu0⟩ := hex
      rw [(hpm_back (some u')).1, hbEq, (hrest1 (some u')).2.1, hslVal, hp0]
      simp [hu0]
    · rw [(hpm_back (some u')).1, hbEq, (hrest1 (some u')).2.2 j hne, hslVal]
  now_ms_ok t := by obtain ⟨ms, hms, _⟩ := Table.now_ms_spec portRoom routeRoom t; exact ⟨ms, hms⟩
  now_ms_det t ms1 ms2 h1 h2 := Library.ok_inj (h1.symm.trans h2)
  now_ms_of_now_eq t1 t2 ms hnow h1 := by
    obtain ⟨m1, hm1, hm1v⟩ := Table.now_ms_spec portRoom routeRoom t1
    obtain ⟨m2, hm2, hm2v⟩ := Table.now_ms_spec portRoom routeRoom t2
    obtain rfl := Library.ok_inj (h1.symm.trans hm1)
    have heq : ms = m2 := UScalar.eq_of_val_eq (by rw [hm1v, hm2v, hnow])
    rwa [heq]
  now_ms_lt_max t ms h1 := by
    obtain ⟨m, hm, hmv⟩ := Table.now_ms_spec portRoom routeRoom t
    obtain rfl := Library.ok_inj (h1.symm.trans hm)
    have hmax := t.now.micros.hBounds.2
    have hbits : (IScalarTy.I64.numBits : Nat) = 64 := by decide
    rw [hbits] at hmax
    have hU64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
    omega
  unanswered_none u u' ms hpre hlt hu := hSettle.unanswered_none u u' ms hpre.1 hpre.2.1 hpre.2.2 hlt hu
  unanswered_some u u' ms hop hpre hlt hu := hSettle.unanswered_some u u' ms hop hpre.1 hpre.2.1 hpre.2.2 hlt hu
  free_read_preserves_links s s' h := by
    obtain ⟨hnow, hsl, hqlen⟩ := free_read_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hSlots h
    refine ⟨hnow, hsl.1, fun hpos n hn => ?_, hsl.2⟩
    obtain ⟨m1, hm1, hm1v⟩ := Queue.len_spec hSlots s.queue
    obtain ⟨m2, hm2, hm2v⟩ := Queue.len_spec hSlots s'.queue
    obtain rfl := Library.ok_inj (hn.symm.trans hm2)
    have := hpos m1 hm1; omega
  advance_preserves_links s now s' h := by
    obtain ⟨h1, h2, hsl, hqlen⟩ := advance_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots h
    refine ⟨h1, h2, hsl.1, fun hpos n hn => ?_, hsl.2⟩
    obtain ⟨m1, hm1, hm1v⟩ := Queue.len_spec hSlots s.queue
    obtain ⟨m2, hm2, hm2v⟩ := Queue.len_spec hSlots s'.queue
    obtain rfl := Library.ok_inj (hn.symm.trans hm2)
    have := hpos m1 hm1; omega
  end_waits_preserves_links s s' port lost _ h := by
    obtain ⟨hnow, hsl, hqlen⟩ := end_waits_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots h
    refine ⟨hnow, hsl.1, fun hpos n hn => ?_, hsl.2⟩
    obtain ⟨m1, hm1, hm1v⟩ := Queue.len_spec hSlots s.queue
    obtain ⟨m2, hm2, hm2v⟩ := Queue.len_spec hSlots s'.queue
    obtain rfl := Library.ok_inj (hn.symm.trans hm2)
    have := hpos m1 hm1; omega
  count_preserves t t' orig e hc := by
    have hext := came_len_le_of_portsExtends (hrec.count t orig e t' hc)
    unfold table.Table.count at hc
    cases orig with
    | Host =>
      obtain rfl := Library.ok_inj hc
      exact ⟨rfl, rfl, hext, fun j p1 p2 h1 h2 => by
        rw [h1] at h2; obtain rfl := Option.some.inj h2; cases p1.used with | none => trivial | some _ => exact ⟨rfl, rfl, rfl⟩⟩
    | Port port =>
      obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv hc
      simp only [Std.uncurry_apply_pair] at h1
      cases o with
      | none =>
        obtain rfl := Library.ok_inj h1
        have hpf := port_mut_preserves_fields portRoom routeRoom portsIn hPorts hpm none trivial
        exact ⟨hpf.1, hpf.2.1, hext, hpf.2.2⟩
      | some u =>
        obtain ⟨⟨_, cback⟩, _, h2⟩ := Library.bind_ok_inv h1
        simp only [Std.uncurry_apply_pair] at h2
        obtain ⟨i1, _, h3⟩ := Library.bind_ok_inv h2
        rcases hcb : cback i1 with ⟨i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩
        rw [hcb] at h3
        obtain rfl := Library.ok_inj h3
        have hpf := port_mut_preserves_fields portRoom routeRoom portsIn hPorts hpm
          (some { u with counts := ⟨i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ }) ⟨rfl, rfl, rfl⟩
        exact ⟨hpf.1, hpf.2.1, hext, hpf.2.2⟩
  one_goes_preserves t t' orig hg := by
    unfold table.Table.one_goes at hg
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hg
    obtain ⟨i1, _, h2⟩ := Library.bind_ok_inv h1
    unfold table.Table.set_waiting at h2
    cases orig with
    | Host =>
      obtain rfl := Library.ok_inj h2
      exact ⟨rfl, rfl, fun j p1 p2 h1 h2 => by
        rw [h1] at h2; obtain rfl := Option.some.inj h2; cases p1.used with | none => trivial | some _ => exact ⟨rfl, rfl, rfl⟩⟩
    | Port _ =>
      obtain ⟨⟨o, _⟩, hpm, h3⟩ := Library.bind_ok_inv h2
      simp only [Std.uncurry_apply_pair] at h3
      cases o with
      | none => obtain rfl := Library.ok_inj h3; exact port_mut_preserves_fields portRoom routeRoom portsIn hPorts hpm none trivial
      | some u =>
        obtain rfl := Library.ok_inj h3
        exact port_mut_preserves_fields portRoom routeRoom portsIn hPorts hpm (some { u with waiting := i1 }) ⟨rfl, rfl, rfl⟩
  came_mono_free_read _ _ h p := came_len_le_of_portsExtends
    (Recording.free_read_extends portRoom routeRoom slotRoom rule driver portsIn h) p
  came_mono_advance _ _ _ h p := came_len_le_of_portsExtends
    (Recording.advance_extends portRoom routeRoom slotRoom rule driver portsIn hrec h) p
  came_mono_poll_loop0 ports s port s' h p := came_len_le_of_portsExtends
    ((okThen_iff _ _).mp (poll_loop0_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec ports s port) s' h) p
  came_mono_take_all_loop port most s taken hm s' hm' h p := came_len_le_of_portsExtends
    ((okThen_iff _ _).mp (take_all_loop_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec port most s taken hm) (s', hm') h) p
  came_mono_take_all _ _ _ h p := came_len_le_of_portsExtends
    (take_all_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec h) p
  came_mono_pass _ _ _ h p := came_len_le_of_portsExtends
    (Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hrec h) p
  came_mono_poll_loop1 ports s port s' h p := came_len_le_of_portsExtends
    ((okThen_iff _ _).mp (poll_loop1_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec ports s port) s' h) p
  came_mono_poll_loop2 ports s port s' h p := came_len_le_of_portsExtends
    ((okThen_iff _ _).mp (poll_loop2_extends_rec driver portRoom routeRoom slotRoom portsIn rule hrec ports s port) s' h) p
  link_unblocked := hSettle.link_unblocked
  link_advance := hSettle.link_advance
  link_header := hSettle.link_header
  link_wrap := hSettle.link_wrap
  link_want := hSettle.link_want
  link_deferred := hSettle.link_deferred
  link_prepare_none := hSettle.link_prepare_none
  link_prepare_some := hSettle.link_prepare_some
  link_emit := hSettle.link_emit

/-- Full `Top.QuietPollSettled` over `PollReachInv`. -/
theorem quietPollSettled_pollReachInv
    {TimersSettled : Nat → Effect.Interface.PlacesLink → Prop}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hrec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hSettle : PlacesSettleLinkContract TimersSettled) :
    QuietPollSettled driver portRoom routeRoom slotRoom portsIn rule
      (PollReachInv portsIn slotsIn slots) where
  poll_settled := by
    intro prev last now hprev hpoll hquiet
    obtain ⟨ms, hms, hmsv⟩ := Table.now_ms_spec portRoom routeRoom last.table
    have hpos : ∀ n, queue.Queue.len slotRoom prev.queue = ok n → 1 ≤ n.val := by
      intro n hn
      obtain ⟨_, _, hv, _⟩ := hprev.base.queue_valid
      obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots prev.queue
      obtain rfl := Library.ok_inj (hn.symm.trans hm)
      have := hv.len_ge_two; omega
    have hpre : ∀ ms' : Nat, prev.table.now.micros.val.toNat / 1000 ≤ ms' →
        ∀ j, j < (portsIn prev.table.ports).length →
          Effect.Router.ActiveAt (portsIn prev.table.ports) j
            (fun u => PlacesLinkInv u.link ∧ ExtraSettleInv u.link ∧ u.link.now.val ≤ ms') := by
      intro ms' hle j _ p u hp hu
      have hmem := List.mem_of_getElem? hp
      exact ⟨(hprev.base.ports_inv p hmem u hu).2, hprev.extra_link p hmem u hu,
        Nat.le_trans (hprev.link_now_le p hmem u hu) hle⟩
    obtain ⟨hnowGe, hall⟩ := Effect.Router.quiet_poll_settled portRoom routeRoom slotRoom rule driver portsIn
      (settleContract_of_places driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hrec hSettle)
      hpoll hpos hpre (fun p => by rw [hquiet p]) hms
    refine ⟨hnowGe, fun p hp used hused => ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
    have hjlt : j < (portsIn last.table.ports).length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hj; cases hj
    have hpa := hall j hjlt p used hj hused
    exact ⟨hpa.no_more, hmsv ▸ hpa.wake_gt,
      ⟨hmsv ▸ hpa.link.now_eq, hmsv ▸ hpa.link.now_lt_max, hpa.link.owed_up_zero,
        hmsv ▸ hpa.link.ready_or_deferred⟩⟩

end PollSettleBridge

end RouterProofs.Top
