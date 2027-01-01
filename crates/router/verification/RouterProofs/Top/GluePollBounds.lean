import RouterProofs.Top.GluePollSend
import RouterProofs.Top.GluePollTake
import RouterProofs.Top.GluePollFail
import RouterProofs.Top.BridgePollBounds
import RouterProofs.Top.RecordingPass

/-! # Full `PollSendStateContract` and `RemainingStepBounds` over `PollReachInv`

Discharges:
- `pollSendStateContract_pollReachInv` (all 19 fields of `Top.PollSendStateContract`
  for `Inv := PollReachInv portsIn slotsIn slots`)
- `remainingStepBounds_pollReachInv` (all 12 arms of `Top.RemainingStepBounds`
  at the default `RouterAccept.stepsOf` budget `(4096, 128, 131072)`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

section GluePollBounds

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

/-! ## 1. Recording monotonicity and `SameLinks` helpers -/

private theorem glue_end_waits_extends (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {s s' : router.Router Ports Routes Slots R} {port : Usize} {lost : fictionet_core.addresses.Address}
    {reason : fictionet_interface_packets.UnreachableReason}
    (h : router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s port lost reason = ok s') :
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports) := by
  have hloop : ∀ wa next self steps,
      Counted.OkThen (router.Router.end_waits_loop portRoom routeRoom slotRoom rule
          (recording driver) next self port lost wa steps)
        (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
    intro wa
    apply router.Router.end_waits_loop.fixpoint_induct
      (motive := fun f => ∀ next self steps,
        Counted.OkThen (f next self steps)
          (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
    · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih next self steps
      rw [Counted.okThen_iff]; intro after h1
      cases next with
      | none => dsimp only at h1; obtain rfl := Library.ok_inj h1; exact Recording.PortsExtends.refl _
      | some place =>
        dsimp only at h1
        obtain ⟨i, _, h2⟩ := Library.bind_ok_inv h1
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h2
          obtain ⟨sl, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨b, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨⟨self1, next1⟩, hbr, h5⟩ := Library.bind_ok_inv h4
          simp only [Std.uncurry_apply_pair] at h5
          obtain ⟨steps1, _, h6⟩ := Library.bind_ok_inv h5
          have he1 : Recording.PortsExtends (portsIn self.table.ports) (portsIn self1.table.ports) := by
            cases hab : (sl.held.is_asked && b) with
            | false =>
              simp only [hab, Bool.false_eq_true, ↓reduceIte] at hbr
              obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hbr
              obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj b1); exact Recording.PortsExtends.refl _
            | true =>
              simp only [hab, ↓reduceIte] at hbr
              obtain ⟨b1, _, br1⟩ := Library.bind_ok_inv hbr
              cases b1 with
              | true =>
                simp only [↓reduceIte] at br1
                obtain ⟨⟨_, s2⟩, hf, br2⟩ := Library.bind_ok_inv br1
                simp only [Std.uncurry_apply_pair] at br2
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj br2)
                exact Recording.fail_extends portRoom routeRoom slotRoom rule driver portsIn hRec hf
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at br1
                obtain ⟨_, _, br2⟩ := Library.bind_ok_inv br1
                obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj br2); exact Recording.PortsExtends.refl _
          exact he1.trans ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after h6)
        · rw [ite_eq_right hlt] at h2; obtain rfl := Library.ok_inj h2; exact Recording.PortsExtends.refl _
  unfold router.Router.end_waits at h
  obtain ⟨wa, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨next, _, h2⟩ := Library.bind_ok_inv h1
  exact (Counted.okThen_iff _ _).mp (hloop wa next s 0#usize) s' h2

private theorem glue_sameLinks_extends_link_eq {ps1 ps2 : List (Port (Recorded D))}
    (hsl : SameLinks ps1 ps2) (hext : Recording.PortsExtends ps1 ps2) (p : Nat) :
    ((ps2[p]?).bind (·.used)).map (·.link) = ((ps1[p]?).bind (·.used)).map (·.link) := by
  cases h1 : ps1[p]? with
  | none =>
    have hnone : Effect.Router.ActiveAt ps2 p (fun _ => False) :=
      hsl.2 (fun _ => False) p (fun _ _ hp _ => by rw [h1] at hp; cases hp)
    cases h2 : ps2[p]? with
    | none => rfl
    | some pt2 => cases hu2 : pt2.used with
      | none => simp [hu2]
      | some u2 => exact (hnone pt2 u2 h2 hu2).elim
  | some pt1 =>
    cases hu1 : pt1.used with
    | none =>
      have hnone : Effect.Router.ActiveAt ps2 p (fun _ => False) :=
        hsl.2 (fun _ => False) p (fun pt _ hp hu => by
          rw [h1] at hp; obtain rfl := Option.some.inj hp; rw [hu1] at hu; cases hu)
      cases h2 : ps2[p]? with
      | none => simp [hu1]
      | some pt2 => cases hu2 : pt2.used with
        | none => simp [hu1, hu2]
        | some u2 => exact (hnone pt2 u2 h2 hu2).elim
    | some u1 =>
      have hlt1 : p < ps1.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
      have hlt2 : p < ps2.length := by rw [hsl.1]; exact hlt1
      have hpe := hext.2 p hlt1
      have hget1 : ps1[p]'hlt1 = pt1 := Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans h1)
      have hget2 := List.getElem?_eq_getElem hlt2
      rw [hget2, Option.bind_some, Option.bind_some, hu1]
      cases hu2 : (ps2[p]'hlt2).used with
      | none =>
        unfold Recording.PortExtends at hpe
        rw [hget1, hu1, hu2] at hpe; exact hpe.elim
      | some u2 =>
        have heq : Effect.Router.ActiveAt ps2 p (fun u => u.link = u1.link) :=
          hsl.2 (fun l => l = u1.link) p (fun pt u hp hu => by
            rw [h1] at hp; obtain rfl := Option.some.inj hp
            rw [hu1] at hu; obtain rfl := Option.some.inj hu; rfl)
        simp [heq (ps2[p]'hlt2) u2 hget2 hu2]

private theorem glue_run_timers_extends (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {s s' : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.run_timers portRoom routeRoom slotRoom rule (recording driver) s port = ok s') :
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports) := by
  have hloop : ∀ ms known6, ∀ self,
      Counted.OkThen (router.Router.run_timers_loop portRoom routeRoom slotRoom rule
          (recording driver) ms self port known6)
        (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)) := by
    intro ms known6
    apply router.Router.run_timers_loop.fixpoint_induct
      (motive := fun f => ∀ self,
        Counted.OkThen (f self)
          (fun after => Recording.PortsExtends (portsIn self.table.ports) (portsIn after.table.ports)))
    · repeat' (apply Lean.Order.admissible_pi; intro); apply Counted.okThen_func_admissible
    · intro _ ih self
      rw [Counted.okThen_iff]; intro after h1
      obtain ⟨⟨o, s1⟩, hun, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      have he1 : Recording.PortsExtends (portsIn self.table.ports) (portsIn s1.table.ports) := by
        unfold router.Router.unanswered at hun
        obtain ⟨⟨ou, bk⟩, hpm, u1⟩ := Library.bind_ok_inv hun
        simp only [Std.uncurry_apply_pair] at u1
        cases ou with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj u1); exact hRec.port_mut_none self.table port bk hpm
        | some used =>
          obtain ⟨⟨_, u'⟩, hu, u2⟩ := Library.bind_ok_inv u1
          simp only [Std.uncurry_apply_pair] at u2
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj u2)
          exact hRec.port_mut_some self.table port used bk hpm u' (hRec.unanswered used ms _ u' hu)
      cases o with
      | none => obtain rfl := Library.ok_inj h2; exact he1
      | some lost =>
        obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h2
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          obtain ⟨s2, hew, h3⟩ := Library.bind_ok_inv h2
          exact (he1.trans (glue_end_waits_extends driver portRoom routeRoom slotRoom portsIn rule hRec hew)).trans
            ((Counted.okThen_iff _ _).mp (ih s2) after h3)
        | true =>
          simp only [↓reduceIte] at h2
          obtain ⟨b1, _, h2⟩ := Library.bind_ok_inv h2
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h2
            exact he1.trans ((Counted.okThen_iff _ _).mp (ih s1) after h2)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            obtain ⟨s2, hew, h3⟩ := Library.bind_ok_inv h2
            exact (he1.trans (glue_end_waits_extends driver portRoom routeRoom slotRoom portsIn rule hRec hew)).trans
              ((Counted.okThen_iff _ _).mp (ih s2) after h3)
  unfold router.Router.run_timers at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, bk⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨⟨t, known6⟩, ht, h3⟩ := Library.bind_ok_inv h2
  have het : Recording.PortsExtends (portsIn s.table.ports) (portsIn t.ports) := by
    cases o with
    | none =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
      exact hRec.port_mut_none s.table port bk hpm
    | some used =>
      dsimp only at ht
      obtain ⟨⟨wk, blk⟩, _, ht⟩ := Library.bind_ok_inv ht
      split at ht
      · obtain ⟨_, _, ht⟩ := Library.bind_ok_inv ht
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
        exact hRec.port_mut_some s.table port used bk hpm _ (Recording.RecExtends.refl used.device)
      · obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht)
        exact hRec.port_mut_some s.table port used bk hpm _ (Recording.RecExtends.refl used.device)
  exact het.trans ((Counted.okThen_iff _ _).mp (hloop ms known6 { s with table := t }) s' h3)

private theorem glue_take_extends (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {s s' : router.Router Ports Routes Slots R} {port : Usize} {hm : Bool}
    (h : router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port = ok (hm, s')) :
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports) := by
  unfold router.Router.take at h
  obtain ⟨⟨c, s1⟩, hrf, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  have he1 : Recording.PortsExtends (portsIn s.table.ports) (portsIn s1.table.ports) := by
    unfold router.Router.receive_frame at hrf
    obtain ⟨_, _, r1⟩ := Library.bind_ok_inv hrf
    obtain ⟨⟨o, bk⟩, hpm, r2⟩ := Library.bind_ok_inv r1
    simp only [Std.uncurry_apply_pair] at r2
    cases o with
    | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r2); exact hRec.port_mut_none s.table port bk hpm
    | some used =>
      obtain ⟨⟨o1, d1⟩, hrc, r3⟩ := Library.bind_ok_inv r2
      simp only [Std.uncurry_apply_pair] at r3
      have hd1 := Recording.recording_receive_extends hrc
      cases o1 with
      | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r3); exact hRec.port_mut_some s.table port used bk hpm _ hd1
      | some _ =>
        obtain ⟨⟨_, _⟩, _, r4⟩ := Library.bind_ok_inv r3; simp only [Std.uncurry_apply_pair] at r4
        obtain ⟨⟨_, _⟩, _, r5⟩ := Library.bind_ok_inv r4; simp only [Std.uncurry_apply_pair] at r5
        obtain ⟨⟨_, _⟩, _, r6⟩ := Library.bind_ok_inv r5; simp only [Std.uncurry_apply_pair] at r6
        obtain ⟨d2, hrl, r7⟩ := Library.bind_ok_inv r6
        obtain ⟨_, _, r8⟩ := Library.bind_ok_inv r7; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj r8)
        exact hRec.port_mut_some s.table port used bk hpm _ (hd1.trans (Recording.recording_release_extends hrl))
  cases c with
  | NoFrame => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1); exact he1
  | Nothing =>
    obtain ⟨s2, hmg, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact he1.trans (Recording.may_go_extends portRoom routeRoom slotRoom rule driver portsIn hRec hmg)
  | Malformed =>
    obtain ⟨t, hcnt, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    exact he1.trans (hRec.count s1.table (.Port port) .Malformed t hcnt)
  | Packet isForOne =>
    cases isForOne with
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨s2, hp, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
      exact he1.trans (Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hRec hp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
      cases b with
      | true =>
        simp only [↓reduceIte] at h2
        obtain ⟨s2, hp, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
        exact he1.trans (Recording.pass_extends portRoom routeRoom slotRoom rule driver portsIn hRec hp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨t, hcnt, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
        exact he1.trans (hRec.count s1.table (.Port port) .Unrouted t hcnt)

private theorem glue_serve_extends (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {s s' : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s port = ok s') :
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports) := by
  have hownLoop : ∀ (bk : Option (interface.Used (Recorded D)) → table.Table Ports Routes)
      (ms : U64) (now : Instant) (ps0 : List (Port (Recorded D))),
      ∀ used,
        Counted.OkThen (router.Router.send_own_loop (recording driver) bk ms now used)
          (fun t' => (∀ u', Recording.RecExtends used.device u'.device →
            Recording.PortsExtends ps0 (portsIn (bk (some u')).ports)) →
            Recording.PortsExtends ps0 (portsIn t'.ports)) := by
    intro bk ms now ps0
    apply router.Router.send_own_loop.fixpoint_induct
      (motive := fun f => ∀ used,
        Counted.OkThen (f used)
          (fun t' => (∀ u', Recording.RecExtends used.device u'.device →
            Recording.PortsExtends ps0 (portsIn (bk (some u')).ports)) →
            Recording.PortsExtends ps0 (portsIn t'.ports)))
    · apply Lean.Order.admissible_pi; intro; apply Counted.okThen_func_admissible
    · intro _ ih used
      rw [Counted.okThen_iff]; intro t' h1 hbk
      obtain ⟨⟨o, _⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      cases o with
      | none => obtain rfl := Library.ok_inj h2; exact hbk _ (Recording.RecExtends.refl used.device)
      | some _ =>
        obtain ⟨⟨o1, tbk⟩, htr, h3⟩ := Library.bind_ok_inv h2
        simp only [Std.uncurry_apply_pair] at h3
        have htrE := Recording.recording_transmit_extends htr
        cases o1 with
        | none => obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain rfl := Library.ok_inj h4; exact hbk _ (htrE none)
        | some out =>
          dsimp only at h3
          split at h3
          · obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
            simp only [Std.uncurry_apply_pair] at h4
            obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
            simp only [Std.uncurry_apply_pair] at h5
            obtain ⟨t1, hsd, h6⟩ := Library.bind_ok_inv h5
            have he := (htrE _).trans (Recording.recording_send_extends hsd)
            exact (Counted.okThen_iff _ _).mp (ih _) t' h6 (fun u' hu' => hbk u' (he.trans hu'))
          · obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain rfl := Library.ok_inj h4; exact hbk _ (htrE (some out))
  unfold router.Router.serve at h
  obtain ⟨⟨o, bk⟩, hpm, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases o with
  | none => obtain rfl := Library.ok_inj h1; exact hRec.port_mut_none s.table port bk hpm
  | some used =>
    obtain ⟨l, _, h2⟩ := Library.bind_ok_inv h1
    have he1 := hRec.port_mut_some s.table port used bk hpm { used with link := l } (Recording.RecExtends.refl used.device)
    obtain ⟨s1, hsw, h3⟩ := Library.bind_ok_inv h2
    have he2 := Recording.send_waiting_extends portRoom routeRoom slotRoom rule driver portsIn hRec hsw
    unfold router.Router.send_own at h3
    obtain ⟨ms, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨⟨o2, bk2⟩, hpm2, h5⟩ := Library.bind_ok_inv h4
    simp only [Std.uncurry_apply_pair] at h5
    have he3 : Recording.PortsExtends (portsIn s1.table.ports) (portsIn s'.table.ports) := by
      cases o2 with
      | none => obtain rfl := Library.ok_inj h5; exact hRec.port_mut_none s1.table port bk2 hpm2
      | some u2 =>
        obtain ⟨t', hl, h6⟩ := Library.bind_ok_inv h5; obtain rfl := Library.ok_inj h6
        exact (Counted.okThen_iff _ _).mp
          (hownLoop bk2 ms s1.table.now (portsIn s1.table.ports) u2) t' hl
          (hRec.port_mut_some s1.table port u2 bk2 hpm2)
    exact (he1.trans he2).trans he3

/-! ## 4. Full `PollSendStateContract` and `RemainingStepBounds` over `PollReachInv` -/

noncomputable def pollSendStateContract_pollReachInv
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hUnansLe : ∀ l, PlacesLinkInv l → hPlaces.unansweredMeasure l ≤ 56)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    (hK4 : K_arrive_up + 2 * K_want4 ≤ 1380)
    (hK6 : K_arrive_up + 2 * K_wrap6 + 2 * max K_want4 K_want6 ≤ 48000)
    (hKdone : K_arrive_done ≤ 77000)
    (hKb : K_arrive_b ≤ 128)
    (n : Sizes) :
    PollSendStateContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      (PollReachInv portsIn slotsIn slots) (800 + K_wrap6 + max K_want4 K_want6) n where
  free_read_advance_inv := fun s now s1 s2 c1 c2 hs hsz hFr hAdv => by
    have hs0 : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes
        { s with is_lent := false } := by
      obtain ⟨w, f, hv, hfit⟩ := hs.base.queue_valid
      exact ⟨⟨⟨hs.base.slots_len, hs.base.ports_inv,
        ⟨w, f, hv, ⟨hfit.waiting_fit, hfit.read_fit, (fun hc => by cases hc)⟩⟩⟩,
        hs.waiting_valid, hs.link_now_le, hs.host_limit_le, hs.port_limit_le, hs.extra_link⟩, rfl, rfl⟩
    have hFrNat := (Counted.router.Router.free_read.erase portRoom routeRoom slotRoom rule (recording driver)
      { s with is_lent := false } s1).mpr ⟨c1, hFr⟩
    obtain ⟨s1', hFr', hinv1⟩ := free_read_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hSlots hs0
    obtain rfl := Library.ok_inj (hFrNat.symm.trans hFr')
    have hl1 : s1.is_lent = false := by
      unfold router.Router.free_read at hFr'
      dsimp only at hFr'
      cases hrb : s.read_by_net with
      | none => rw [hrb] at hFr'; dsimp only at hFr'; exact congrArg router.Router.is_lent (Library.ok_inj hFr').symm
      | some _ =>
        rw [hrb] at hFr'; dsimp only at hFr'
        obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hFr'
        exact congrArg router.Router.is_lent (Library.ok_inj h1).symm
    have hAdvNat := (Counted.router.Router.advance.erase portRoom routeRoom slotRoom rule (recording driver)
      s1 now s2).mpr ⟨c2, hAdv⟩
    obtain ⟨s2', hAdv', hinv2⟩ :=
      advance_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots now hinv1
    obtain rfl := Library.ok_inj (hAdvNat.symm.trans hAdv')
    have hl2 : s2.is_lent = s1.is_lent := by
      have hdcLoop : ∀ next self steps,
          Counted.OkThen (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver) next self steps)
            (fun after => after.is_lent = self.is_lent) := by
        apply router.Router.drop_changed_loop.fixpoint_induct
          (motive := fun f => ∀ next self steps, Counted.OkThen (f next self steps) (fun after => after.is_lent = self.is_lent))
        · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
          apply Counted.okThen_func_admissible
        · intro _ ih next self steps
          rw [Counted.okThen_iff]; intro after hd
          cases next with
          | none => dsimp only at hd; obtain rfl := Library.ok_inj hd; rfl
          | some place =>
            dsimp only at hd
            obtain ⟨i, _, d1⟩ := Library.bind_ok_inv hd
            by_cases hlt : steps < i
            · rw [ite_eq_left hlt] at d1
              obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
              obtain ⟨b, _, d3⟩ := Library.bind_ok_inv d2
              obtain ⟨⟨self1, next1⟩, hbr, d4⟩ := Library.bind_ok_inv d3
              simp only [Std.uncurry_apply_pair] at d4
              obtain ⟨steps1, _, d5⟩ := Library.bind_ok_inv d4
              have hstep : self1.is_lent = self.is_lent := by
                cases b with
                | true =>
                  simp only [↓reduceIte] at hbr
                  obtain ⟨_, _, b1⟩ := Library.bind_ok_inv hbr
                  obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj b1); rfl
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                  obtain ⟨⟨_, s2'⟩, hdf, b1⟩ := Library.bind_ok_inv hbr
                  simp only [Std.uncurry_apply_pair] at b1
                  obtain ⟨hEqS, _⟩ := Prod.mk.inj (Library.ok_inj b1)
                  rw [← hEqS]
                  unfold router.Router.drop_for router.Router.drop_packet at hdf
                  obtain ⟨_, _, f1⟩ := Library.bind_ok_inv hdf; obtain ⟨_, _, f2⟩ := Library.bind_ok_inv f1
                  obtain ⟨_, _, f3⟩ := Library.bind_ok_inv f2; obtain ⟨_, _, f4⟩ := Library.bind_ok_inv f3
                  obtain ⟨⟨_, _⟩, _, f5⟩ := Library.bind_ok_inv f4; obtain ⟨_, _, f6⟩ := Library.bind_ok_inv f5
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj f6); rfl
              exact ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) after d5).trans hstep
            · rw [ite_eq_right hlt] at d1; obtain rfl := Library.ok_inj d1; rfl
      unfold router.Router.advance at hAdv'
      obtain ⟨⟨b, _⟩, _, a1⟩ := Library.bind_ok_inv hAdv'
      simp only [Std.uncurry_apply_pair] at a1
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at a1; rw [← Library.ok_inj a1]
      | true =>
        simp only [↓reduceIte] at a1
        obtain ⟨t1, _, a2⟩ := Library.bind_ok_inv a1
        unfold router.Router.drop_changed at a2
        obtain ⟨fst, _, a3⟩ := Library.bind_ok_inv a2
        exact (Counted.okThen_iff _ _).mp (hdcLoop fst { s1 with table := t1 } 0#usize) s2 a3
    exact ⟨hinv2.reach, hl2.trans hl1,
      ⟨by rw [hinv2.ports_len]; exact hsz.1,
       by rw [hinv2.routes_eq]; exact hsz.2.1,
       by rw [hinv2.routes_eq, Effect.Router.advance_index hAdvNat, Effect.Router.free_read_index hFrNat]; exact hsz.2.2⟩⟩
  send_prep_inv := fun s slot back oct seen pr c1 c2 c3 c4 hs hlent _ h1 h2 h3 h4 => by
    obtain ⟨w0, f0, hv0, hfit0⟩ := hs.base.queue_valid
    have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (slot, back)).mpr ⟨c1, h1⟩
    obtain ⟨qback, hqmut, hback2⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv0
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hqmut)
    have hlen_sl : ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).len.val ≤ MTU.val :=
      hfit0.lent_fit hlent hv0.at_hand_lt
    have hoctNat := (Counted.memory.Slot.impl.octets.erase _ oct).mpr ⟨c2, h2⟩
    obtain ⟨oct', hoct', _, hoctsLen⟩ := Effect.Memory.slot_octets_ok _ hlen_sl
    obtain rfl := Library.ok_inj (hoctNat.symm.trans hoct')
    have hreadNat := (Counted.header.read.erase oct (some seen)).mpr ⟨c3, h3⟩
    obtain ⟨o, hread, hreadSpec⟩ := header_read_total oct
    obtain ⟨hval, hle, _, _, _, _⟩ := hreadSpec seen (Library.ok_inj (hread.symm.trans hreadNat))
    have hseenMtu : (Slice.len seen.octets).val ≤ MTU.val := by rw [Slice.len_val]; omega
    have hseenMax : (Slice.len seen.octets).val ≤ 65575 := by
      rw [Slice.len_val]; exact Effect.Header.validSeen_len_le hval
    have hroomNat := (Counted.memory.Slot.room.erase _ (Slice.len seen.octets) pr).mpr ⟨c4, h4⟩
    obtain ⟨s2, rback, hroom, hs2Len, hrback⟩ := Effect.Memory.slot_room_ok _ (Slice.len seen.octets) hseenMtu
    obtain rfl : pr = (s2, rback) := Library.ok_inj (hroomNat.symm.trans hroom)
    obtain ⟨_, hrlen, _, _, _, _, _⟩ := hrback s2 hs2Len
    obtain ⟨hslots2, hv2⟩ := hback2 (rback s2)
    obtain ⟨back3, hmut3, hback3⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    have hbkEq : back = back3 := (Library.ok_pair_inj (hqmut.symm.trans hmut3)).2
    have hah2 : (back (rback s2)).at_hand = s.queue.at_hand := by rw [hbkEq]; exact (hback3 _).2.2.2.2
    have hlen2 : (slotsIn (back (rback s2)).slots).length = (slotsIn s.queue.slots).length := by
      rw [hslots2, List.length_set]
    have hne_wait : ∀ i ∈ w0, s.queue.at_hand.val ≠ i := fun i hi eq => hv0.at_hand_not_wait (by rw [eq]; exact hi)
    have hne_read : ∀ r, s.read_by_net = some r → s.queue.at_hand.val ≠ r.val := fun r hr eq =>
      hv0.read_ne_at_hand r hr eq.symm
    have hget_ne : ∀ (j : Nat) (hj : j < (slotsIn (back (rback s2)).slots).length),
        s.queue.at_hand.val ≠ j →
        (slotsIn (back (rback s2)).slots)[j]'hj = (slotsIn s.queue.slots)[j]'(by omega) := fun j hj hne => by
      simp only [hslots2]; exact List.getElem_set_ne hne (by simpa only [hslots2] using hj)
    have hfit2 : LiveSlotsFit slotsIn (back (rback s2)) false s.read_by_net w0 :=
      ⟨fun i hi hj => by rw [hget_ne i hj (hne_wait i hi)]; exact hfit0.waiting_fit i hi (by omega),
       fun r hr hj => by rw [hget_ne r.val hj (hne_read r hr)]; exact hfit0.read_fit r hr (by omega),
       (fun hc => by cases hc)⟩
    have hwv2 : ∀ i ∈ w0, ∀ (h : i < (slotsIn (back (rback s2)).slots).length),
        WaitingSlotValid ((slotsIn (back (rback s2)).slots)[i]'h) := fun i hi hj => by
      rw [hget_ne i hj (hne_wait i hi)]; exact hs.waiting_valid w0 f0 hv0 i hi (by omega)
    refine ⟨⟨⟨hlen2.trans hs.base.slots_len, hs.base.ports_inv, ⟨w0, f0, hv2, hfit2⟩⟩,
      fun w' f' hv' => by rw [poll_chain_det hv'.wait_chain hv2.wait_chain]; exact hwv2,
      hs.link_now_le, hs.host_limit_le, hs.port_limit_le, hs.extra_link⟩, fun sl' hsl' => ?_⟩
    have hathand1 : queue.Queue.impl.at_hand slotRoom (back (rback s2)) = ok (rback s2) := by
      rw [Queue.at_hand_spec hSlots (back (rback s2)) hv2.at_hand_lt]
      congr 1; simp only [hslots2, hah2]
      exact List.getElem_set_self (by rw [List.length_set]; exact hv0.at_hand_lt)
    obtain rfl := Library.ok_inj (hathand1.symm.trans hsl')
    rw [hrlen]; exact ⟨hseenMtu, hseenMax⟩
  pass_false_bound := fun s hs hlent hfit hsz =>
    glue_pass_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hs hlent hfit hsz
  notices := fun port s =>
    match ((portsIn s.table.ports)[port.val]?).bind (·.used) with
    | some used => hPlaces.unansweredMeasure used.link
    | none => 0
  asked := glueAsked slotsIn
  notices_le := fun s port hs => by
    cases hg : (portsIn s.table.ports)[port.val]? with
    | none => exact Nat.zero_le _
    | some prt =>
      cases hu : prt.used with
      | none => simp [hu]
      | some used =>
        simp only [Option.bind_some, hu]
        exact hUnansLe used.link (hs.base.ports_inv prt (List.mem_of_getElem? hg) used hu).2
  asked_le := fun s hs => glueAsked_le hs.base
  unanswered_step := fun port ms s o s1 c hs hlent hsz hms hrun => by
    unfold Counted.router.Router.unanswered at hrun
    obtain ⟨_, _, _, _, h1, _⟩ := _root_.Counted.run_bind_inv_explicit hrun
    obtain ⟨⟨ou, bk⟩, c2, _, h2, h3, _⟩ := _root_.Counted.run_bind_inv_explicit h1
    have hpmNat := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (ou, bk)).mpr ⟨c2, h2⟩
    obtain ⟨ou0, bk0, hpm0, hnone0, hsome0⟩ :=
      pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port (PollInv.mk hs rfl rfl)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpmNat.symm.trans hpm0)
    have hnowBk : ∀ next, (bk next).now = s.table.now := fun next => by
      obtain ⟨_, _, _, _, _, _, _, hpm', _⟩ := Table.port_mut_spec hPorts routeRoom s.table port
        (fun sl' => at_mut_len_ok sl' port)
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hpmNat.symm.trans hpm'); rfl
    have hidxBk := Effect.Router.table_port_mut_index hpmNat
    obtain ⟨hcurAt, hupdAt⟩ := port_mut_at_port portRoom routeRoom portsIn hPorts s.table port hpmNat
    cases ou with
    | none =>
      obtain ⟨heq, _⟩ := pollRunPureInv h3; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hinv1 := hnone0 rfl
      refine ⟨hinv1.reach, hlent, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk none]; exact hsz.2.2⟩,
        hnowBk none, Nat.le_refl _, fun h => by cases h⟩
    | some used =>
      obtain ⟨⟨o1, used1⟩, c4, _, h4, h5, _⟩ := _root_.Counted.run_bind_inv_explicit h3
      obtain ⟨heq, _⟩ := pollRunPureInv h5; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have huNat := (Counted.interface.Used.unanswered.erase used ms (o, used1)).mpr ⟨c4, h4⟩
      obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
      obtain ⟨o1', u1', hu', huEq, hlinv1, hextra1, hnow1, hdec⟩ :=
        hPlaces.unanswered_ok used ms hlink hextra
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (huNat.symm.trans hu')
      have hinv1 := hupd used1 (by rw [huEq]; exact hmtu) hlinv1 hextra1 (by omega) (by rw [huEq]; exact hlim)
      refine ⟨hinv1.reach, hlent, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk (some used1)]; exact hsz.2.2⟩,
        hnowBk (some used1), Nat.le_refl _, fun hsome1 => ?_⟩
      dsimp only
      have hnew := hupdAt (some used1); dsimp only [Option.getD] at hnew
      rw [← hcurAt, hnew]
      exact hdec hsome1
  run_timers_port_mut_step := fun s port t hs _ hsz h => by
    obtain ⟨o, bk, hpm, hor⟩ := h
    obtain ⟨o0, bk0, hpm0, hnone0, hsome0⟩ :=
      pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port (PollInv.mk hs rfl rfl)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
    have hnowBk : ∀ next, (bk next).now = s.table.now := fun next => by
      obtain ⟨_, _, _, _, _, _, _, hpm', _⟩ := Table.port_mut_spec hPorts routeRoom s.table port
        (fun sl' => at_mut_len_ok sl' port)
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm'); rfl
    have hidxBk := Effect.Router.table_port_mut_index hpm
    obtain ⟨hcurAt, hupdAt⟩ := port_mut_at_port portRoom routeRoom portsIn hPorts s.table port hpm
    rcases hor with ⟨rfl, rfl⟩ | ⟨used, rfl, rfl | rfl⟩
    · have hinv1 := hnone0 rfl
      refine ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk none]; exact hsz.2.2⟩,
        hnowBk none, ?_, Nat.le_refl _⟩
      dsimp only; rw [← hcurAt, hupdAt none]
    · obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
      have hinv1 := hupd { used with wake := 0#u64, is_blocked := false } hmtu hlink hextra hnowL hlim
      refine ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk _]; exact hsz.2.2⟩,
        hnowBk (some { used with wake := 0#u64, is_blocked := false }), ?_, Nat.le_refl _⟩
      dsimp only; rw [← hcurAt, hupdAt (some { used with wake := 0#u64, is_blocked := false })]; exact Nat.le_refl _
    · obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
      have hinv1 := hupd _ hmtu hlink hextra hnowL hlim
      refine ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk _]; exact hsz.2.2⟩,
        hnowBk _, ?_, Nat.le_refl _⟩
      dsimp only; rw [← hcurAt, hupdAt _]; exact Nat.le_refl _
  fail_step := fun s place wa sl next1 s' c hs hlent hsz hvp hget hasked hrun =>
    glue_fail_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hs hlent hsz hvp hget hasked hrun
  end_waits_notices_le := fun port s lost reason s' c hs _ _ hrun => by
    have hewNat := (Counted.router.Router.end_waits.erase portRoom routeRoom slotRoom rule (recording driver)
      s port lost reason s').mpr ⟨c, hrun⟩
    obtain ⟨_, hsl, _⟩ := end_waits_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hewNat
    have hext := glue_end_waits_extends driver portRoom routeRoom slotRoom portsIn rule hRec hewNat
    have hleq := glue_sameLinks_extends_link_eq hsl hext port.val
    cases h1 : ((portsIn s.table.ports)[port.val]?).bind (·.used) with
    | none =>
      cases h2 : ((portsIn s'.table.ports)[port.val]?).bind (·.used) with
      | none => exact Nat.le_refl _
      | some u2 => rw [h1, h2] at hleq; cases hleq
    | some u1 =>
      cases h2 : ((portsIn s'.table.ports)[port.val]?).bind (·.used) with
      | none => rw [h1, h2] at hleq; cases hleq
      | some u2 =>
        rw [h1, h2] at hleq
        simp only [Option.map_some, Option.some.injEq] at hleq
        dsimp only; rw [hleq]
  end_waits_port_link_eq := fun port s lost reason s' c _ _ _ hrun => by
    have hewNat := (Counted.router.Router.end_waits.erase portRoom routeRoom slotRoom rule (recording driver)
      s port lost reason s').mpr ⟨c, hrun⟩
    obtain ⟨hnow, hsl, _⟩ := end_waits_sameLinks driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hewNat
    exact ⟨hnow, glue_sameLinks_extends_link_eq hsl
      (glue_end_waits_extends driver portRoom routeRoom slotRoom portsIn rule hRec hewNat) port.val⟩
  pot := gluePot K_wrap6 K_want4 K_want6 slotsIn
  pot_le := fun s hs => gluePot_le K_wrap6 K_want4 K_want6 hs.base
  send_waiting_port_mut_step := fun s port t hs _ hsz h => by
    obtain ⟨o, bk, hpm, hor⟩ := h
    obtain ⟨o0, bk0, hpm0, hnone0, hsome0⟩ :=
      pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port (PollInv.mk hs rfl rfl)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
    have hidxBk := Effect.Router.table_port_mut_index hpm
    rcases hor with ⟨rfl, rfl⟩ | ⟨used, rfl, rfl⟩
    · have hinv1 := hnone0 rfl
      exact ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk none]; exact hsz.2.2⟩,
        Nat.le_refl _⟩
    · obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
      have hinv1 := hupd { used with wake := core.num.U64.MAX, is_blocked := false } hmtu hlink hextra hnowL hlim
      exact ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk _]; exact hsz.2.2⟩,
        Nat.le_refl _⟩
  send_from_waits_blocked_step := fun s place sl allowFresh res s1 c hs hlent hsz hvp hget hcond hres hrun =>
    glue_send_from_waits_blocked driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hSlots hWork hPlaces hFrame hs hlent hsz hvp hget hcond hres hrun
  send_from_ended_step := fun s place sl allowFresh e s1 next1 s2 c1 c2 hs hlent hsz hvp hget hcond h1 h2 =>
    glue_send_from_ended driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hSlots hWork hPlaces hFrame hs hlent hsz hvp hget hcond h1 h2
  serve_unblocked_step := fun s port t hs _ hsz h => by
    obtain ⟨used, bk, l, hpm, hunb, rfl⟩ := h
    obtain ⟨o0, bk0, hpm0, _, hsome0⟩ :=
      pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port (PollInv.mk hs rfl rfl)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
    obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
    have hlinv1 := Effect.Interface.places_unblocked_inv hlink hunb
    have hextra1 := places_unblocked_extra_inv hextra hunb
    have hnow1 : l.now.val ≤ s.table.now.micros.val.toNat / 1000 := by
      have heq := Library.ok_inj (hunb.symm.trans (LinkEffect.unblocked_eq placesMem used.link))
      rw [heq]; exact hnowL
    have hidxBk := Effect.Router.table_port_mut_index hpm
    have hinv1 := hupd { used with link := l } hmtu hlinv1 hextra1 hnow1 hlim
    exact ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
      by rw [hinv1.routes_eq, hidxBk _]; exact hsz.2.2⟩,
      Nat.le_refl _⟩
  send_own_step := fun s port s' c hs hlent hsz hrun => by
    have hnat := (Counted.router.Router.send_own.erase portRoom routeRoom slotRoom rule (recording driver)
      s port s').mpr ⟨c, hrun⟩
    obtain ⟨s0, hso, hinv1, hl1⟩ := send_own_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hWork hPlaces port (PollInv.mk hs rfl rfl) hlent
    obtain rfl := Library.ok_inj (hnat.symm.trans hso)
    have hqEq : s'.queue = s.queue := by
      unfold router.Router.send_own at hnat
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hnat
      obtain ⟨⟨o, _⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      cases o with
      | none => obtain rfl := Library.ok_inj h2; rfl
      | some _ => obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3; rfl
    refine ⟨hinv1.reach, hl1, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
      by rw [hinv1.routes_eq, Effect.Router.send_own_index hnat]; exact hsz.2.2⟩, ?_⟩
    unfold gluePot waitingSum; rw [hqEq]
  take_all_port_mut_step := fun s port t hs _ hsz h => by
    obtain ⟨o, bk, hpm, hor⟩ := h
    obtain ⟨o0, bk0, hpm0, hnone0, hsome0⟩ :=
      pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port (PollInv.mk hs rfl rfl)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
    have hidxBk := Effect.Router.table_port_mut_index hpm
    rcases hor with ⟨rfl, rfl⟩ | ⟨used, hm, rfl, rfl⟩
    · have hinv1 := hnone0 rfl
      exact ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk none]; exact hsz.2.2⟩,
        Nat.le_refl _⟩
    · obtain ⟨hmtu, hlink, hextra, hnowL, hlim, hupd⟩ := hsome0 used rfl
      have hinv1 := hupd { used with has_more := hm } hmtu hlink hextra hnowL hlim
      exact ⟨hinv1.reach, ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
        by rw [hinv1.routes_eq, hidxBk _]; exact hsz.2.2⟩,
        Nat.le_refl _⟩
  take_step := fun s port hm s' c hs hlent hsz hframes hrun =>
    glue_take_amortized driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hRec hFrame hK4 hK6 hKdone hKb hs hlent hsz hframes hrun
  run_timers_extends := fun s port s' c hrun =>
    glue_run_timers_extends driver portRoom routeRoom slotRoom portsIn rule hRec
      ((Counted.router.Router.run_timers.erase portRoom routeRoom slotRoom rule (recording driver) s port s').mpr ⟨c, hrun⟩)
  take_extends := fun s port hm s' c hrun =>
    glue_take_extends driver portRoom routeRoom slotRoom portsIn rule hRec
      ((Counted.router.Router.take.erase portRoom routeRoom slotRoom rule (recording driver) s port (hm, s')).mpr ⟨c, hrun⟩)
  take_all_port_mut_extends := fun s port t h => by
    obtain ⟨o, bk, hpm, hor⟩ := h
    rcases hor with ⟨rfl, rfl⟩ | ⟨used, hm, rfl, rfl⟩
    · exact hRec.port_mut_none s.table port bk hpm
    · exact hRec.port_mut_some s.table port used bk hpm _ (Recording.RecExtends.refl used.device)
  serve_extends := fun s port s' c hrun =>
    glue_serve_extends driver portRoom routeRoom slotRoom portsIn rule hRec
      ((Counted.router.Router.serve.erase portRoom routeRoom slotRoom rule (recording driver) s port s').mpr ⟨c, hrun⟩)

/-- Full twelve-arm `RemainingStepBounds` over `PollReachInv` at the default
`RouterAccept.stepsOf` budget (`4096 * n.ports + 128 * (n.routes + mtu + n.length) + 131072`). -/
theorem remainingStepBounds_pollReachInv
    {KportNew Kset K_pull_total K_pull_exit K_own
      K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hKp : KportNew + 128 ≤ 131072) (hKs : Kset + 128 ≤ 131072)
    (hPotC : 800 + K_wrap6 + max K_want4 K_want6 ≤ 55000)
    (hK : K_pull_total + K_pull_exit + K_own ≤ 232000)
    (hK4 : K_arrive_up + 2 * K_want4 ≤ 1380)
    (hK6 : K_arrive_up + 2 * K_wrap6 + 2 * max K_want4 K_want6 ≤ 48000)
    (hKdone : K_arrive_done ≤ 77000)
    (hKb : K_arrive_b ≤ 128)
    (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule)
    (hWork : Working driver)
    (hSimplePlaces : SimplePlacesContract driver KportNew Kset)
    (hPollPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    (hPlaces : PollPlacesContract)
    (hUnansLe : ∀ l, PlacesLinkInv l → hPlaces.unansweredMeasure l ≤ 56)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b) :
    RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      4096 128 131072 (PollReachInv portsIn slotsIn slots) (RouterSizedInv portsIn routesIn) :=
  remainingStepBounds_default driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (fun _ hs => hs.base) (fun _ hs => hs.extra_link) hKp hKs hPotC hK hPorts hRoutes hSlots hSimplePlaces hPollPlaces hRec
    (pollSendStateContract_pollReachInv driver portRoom routeRoom slotRoom portsIn routesIn
      slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hUnansLe hRec hFrame
      hK4 hK6 hKdone hKb)

end GluePollBounds

end RouterProofs.Top
