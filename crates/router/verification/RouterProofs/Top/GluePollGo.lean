import RouterProofs.Top.GluePollJudge
import RouterProofs.Effect.Router.IndexFrame

/-! # Amortized `send_from`, `send_waiting`, `enter`, and `go`

Discharges:
- `glue_send_from_waits_blocked` and `glue_send_from_ended` (used directly by
  `PollSendStateContract` and by `glue_send_waiting_amortized`),
- `glue_send_waiting_amortized`,
- `glue_enter_work`, `glue_enter_amortized`, `glue_go_false_work`, and
  `glue_go_true_amortized`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

section GluePass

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

private theorem glue_slotPot_next_eq (K_wrap6 K_want4 K_want6 : Nat) (sl : memory.Slot MTU) (nxt : Usize) :
    slotPot K_wrap6 K_want4 K_want6 { sl with next := nxt } = slotPot K_wrap6 K_want4 K_want6 sl := rfl

private theorem glue_make_room_loop_work
    (next : Option queue.Place) (t : table.Table Ports Routes) (q : queue.Queue Slots)
    (t1 : R) (b : Bool) (o : Option Usize) (busiest : rules.Origin) (steps : Usize) {S : Nat}
    (hlen : ∀ i c, (Counted.queue.Queue.len slotRoom q).run = ok (i, c) → i.val ≤ S) :
    Bounded (Counted.router.Router.make_room_loop portRoom routeRoom slotRoom rule (recording driver)
        next t q t1 b o busiest steps)
      ((S - steps.val) * 40 + (1 + Counted.queue.Queue.len.cost)) := by
  have hhit : 1 + Counted.queue.Queue.len.cost + Counted.queue.Queue.slot.cost +
      Counted.router.is_same.cost + Counted.router.Router.drop_for.cost +
      Counted.queue.Queue.take_free.cost ≤ 40 := by cost_norm; omega
  have hmiss : 1 + Counted.queue.Queue.len.cost + Counted.queue.Queue.slot.cost +
      Counted.router.is_same.cost + Counted.queue.Queue.after.cost ≤ 40 := by cost_norm; omega
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next steps with
  | _ k ih =>
    subst hk
    rw [Counted.router.Router.make_room_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.mono (Bounded.bind_tick (Bounded.bind_dep
        (Counted.queue.Queue.len.bounded slotRoom q)
        (K₂ := (S - steps.val) * 40)
        fun i ci hrun => ?_)) (by omega)
      have hi : i.val ≤ S := hlen i ci hrun
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt]
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        have IH : ∀ n1, Bounded (Counted.router.Router.make_room_loop portRoom routeRoom slotRoom rule
            (recording driver) n1 t q t1 b o busiest nxt)
            ((S - nxt.val) * 40 + (1 + Counted.queue.Queue.len.cost)) :=
          fun n1 => ih _ (by omega) n1 nxt rfl
        refine Bounded.mono (Bounded.bind_dep (Counted.queue.Queue.slot.bounded slotRoom q place.at)
          (K₂ := Counted.router.is_same.cost +
            max (Counted.router.Router.drop_for.cost + (Counted.queue.Queue.take_free.cost + 0))
                (Counted.queue.Queue.after.cost + ((S - nxt.val) * 40 + (1 + Counted.queue.Queue.len.cost))))
          fun sl _ _ =>
            Bounded.bind_dep (Counted.router.is_same.bounded sl.origin busiest)
              (K₂ := max (Counted.router.Router.drop_for.cost + (Counted.queue.Queue.take_free.cost + 0))
                         (Counted.queue.Queue.after.cost + ((S - nxt.val) * 40 + (1 + Counted.queue.Queue.len.cost))))
              fun b1 _ _ => ?_) (by rw [hstep, Nat.add_mul, Nat.one_mul]; omega)
        cases b1 with
        | true =>
          simp only [↓reduceIte]
          refine Bounded.mono (Bounded.bind_dep (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom
            rule (recording driver) { table := t, queue := q, rule := t1, is_lent := b, read_by_net := o }
            place table.End.Full)
            (K₂ := Counted.queue.Queue.take_free.cost + 0)
            fun pair _ _ => by
              obtain ⟨_, self'⟩ := pair
              exact Bounded.bind_dep (Counted.queue.Queue.take_free.bounded slotRoom self'.queue)
                (K₂ := 0) fun _ _ _ => Bounded.pure_le _ _) (Nat.le_max_left _ _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Bounded.mono (Bounded.bind_dep (Counted.queue.Queue.after.bounded slotRoom q place)
            (K₂ := (S - nxt.val) * 40 + (1 + Counted.queue.Queue.len.cost))
            fun next1 _ _ => Bounded.lift_known hnxt (IH next1)) (Nat.le_max_right _ _)
      · rw [ite_eq_right hlt]; exact Bounded.pure_le _ _

theorem glue_busiestRoundCost_le : Work.busiestRoundCost ≤ 4 := by
  unfold Work.busiestRoundCost; cost_norm; omega

theorem glue_sendWaitingAmortizedStepCost_le : Counted.sendWaitingAmortizedStepCost 186 ≤ 200 := by
  unfold Counted.sendWaitingAmortizedStepCost; cost_norm; omega

/-- Discharges `PollSendStateContract.send_from_waits_blocked_step`. -/
theorem glue_send_from_waits_blocked
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s1 : router.Router Ports Routes Slots R} {place : queue.Place}
    {sl : memory.Slot MTU} {allowFresh : Bool} {res : router.Sent} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hvp : ValidPlace slotsIn s place) (hsl : (slotsIn s.queue.slots)[place.at.val]? = some sl)
    (hcond : sl.held.is_asked = true ∨ allowFresh = true)
    (hwb : res = .Waits ∨ res = .Ask ∨ res = .Blocked)
    (hrun : (Counted.router.Router.send_from portRoom routeRoom slotRoom rule (recording driver)
      s place.at sl.held allowFresh).run = ok ((res, s1), c)) :
    PollReachInv portsIn slotsIn slots s1 ∧ s1.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s1 ∧ ValidPlace slotsIn s1 place ∧
    gluePot K_wrap6 K_want4 K_want6 slotsIn s1 ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s1 ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s + 186 := by
  obtain ⟨w, fr, w', hv, hpin⟩ := hvp
  obtain ⟨w1, f1, hv1, hfit1⟩ := hs.base.queue_valid
  have hwEq : w = w1 := poll_chain_det hv.wait_chain hv1.wait_chain
  have hfrEq : fr = f1 := poll_chain_det hv.free_chain hv1.free_chain
  subst w1; subst f1
  have hmem : place.at.val ∈ w := poll_placeIn_at_mem hpin
  have hat_lt : place.at.val < (slotsIn s.queue.slots).length := Queue.chain_lt hv.wait_chain _ hmem
  have hslEq : (slotsIn s.queue.slots)[place.at.val]'hat_lt = sl :=
    Option.some.inj ((List.getElem?_eq_getElem hat_lt).symm.trans hsl)
  have hslLen : sl.len.val ≤ MTU.val := hslEq ▸ hfit1.waiting_fit place.at.val hmem hat_lt
  have hvalid : WaitingSlotValid sl := hslEq ▸ hs.waiting_valid w fr hv place.at.val hmem hat_lt
  have hnat := (Counted.router.Router.send_from.erase portRoom routeRoom slotRoom rule (recording driver)
    s place.at sl.held allowFresh (res, s1)).mpr ⟨c, hrun⟩
  obtain ⟨res', s1', hok', hinv', hlent', hvp', _, _⟩ :=
    send_from_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces place.at sl.held allowFresh (PollInv.mk hs rfl rfl) hat_lt
      (by rw [hslEq]; exact hslLen) (by rw [hslEq]; exact hvalid)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hnat.symm.trans hok'))
  obtain ⟨sl1, hget1, hfe, _, hfre, _, hlene, hnexte, hothere, hcost⟩ :=
    send_from_slotPot_amortized hPorts hSlots hFrame hPlaces hs hat_lt hsl rfl hslLen hvalid hrun
  obtain ⟨w2, fr2, hv2, _⟩ := hinv'.reach.base.queue_valid
  have hchainSame : w2 = w ∧ fr2 = fr := by
    have hnextAll : ∀ i, i < (slotsIn s.queue.slots).length →
        ((slotsIn s1.queue.slots)[i]?.map (·.next)) = ((slotsIn s.queue.slots)[i]?.map (·.next)) := by
      intro i hi
      by_cases hia : i = place.at.val
      · subst hia; rw [hget1, hsl]; simp [hnexte]
      · rw [hothere i hia]
    have hwaitSame : ∀ (head : Usize) (xs : List Nat),
        Queue.Chain (slotsIn s.queue.slots) head xs → Queue.Chain (slotsIn s1.queue.slots) head xs := by
      intro head xs hc
      induction hc with
      | nil hge => exact Queue.Chain.nil (by omega)
      | @cons hd _ hlt _ ih =>
        have hlt1 : hd.val < (slotsIn s1.queue.slots).length := by omega
        have hn := hnextAll hd.val hlt
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt1] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        exact Queue.Chain.cons hlt1 (by rw [hn]; exact ih)
    exact ⟨poll_chain_det hv2.wait_chain (by rw [hfe]; exact hwaitSame s.queue.first w hv.wait_chain),
      poll_chain_det hv2.free_chain (by rw [hfre]; exact hwaitSame s.queue.free fr hv.free_chain)⟩
  obtain ⟨hw2, hfr2⟩ := hchainSame
  subst w2; subst fr2
  have hsum := waitingSum_set_waiting_slot (slotPot K_wrap6 K_want4 K_want6) hv hv2 hmem hsl hget1
    (fun j _ hne => hothere j hne)
  have hsz1 : RouterSizedInv portsIn routesIn n s1 :=
    ⟨by rw [hinv'.ports_len]; exact hsz.1, by rw [hinv'.routes_eq]; exact hsz.2.1,
     by rw [hinv'.routes_eq, Effect.Router.send_from_index hnat]; exact hsz.2.2⟩
  have hnotBoth : ¬ (sl.held.is_asked = false ∧ allowFresh = false) := by
    rcases hcond with h1 | h2 <;> intro ⟨a, b⟩ <;> simp_all
  have hpot : slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl ∧
      c + slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 sl + 186 := by
    rcases hwb with rfl | rfl | rfl
    · simp only [hnotBoth, ↓reduceIte] at hcost; exact hcost
    · exact hcost.2
    · simp only [hnotBoth, ↓reduceIte] at hcost; exact hcost
  refine ⟨hinv'.reach, hlent'.trans hlent, hsz1, hvp' place ⟨w, fr, w', hv, hpin⟩, ?_, ?_⟩
  · unfold gluePot; omega
  · unfold gluePot; omega

/-- Discharges `PollSendStateContract.send_from_ended_step`. -/
theorem glue_send_from_ended
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s1 s2 : router.Router Ports Routes Slots R} {place : queue.Place}
    {sl : memory.Slot MTU} {allowFresh : Bool} {e : table.End} {next1 : Option queue.Place} {c1 c2 : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hvp : ValidPlace slotsIn s place) (hsl : (slotsIn s.queue.slots)[place.at.val]? = some sl)
    (hcond : sl.held.is_asked = true ∨ allowFresh = true)
    (hrun1 : (Counted.router.Router.send_from portRoom routeRoom slotRoom rule (recording driver)
      s place.at sl.held allowFresh).run = ok ((.Ended e, s1), c1))
    (hrun2 : (Counted.router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
      s1 place e).run = ok ((next1, s2), c2)) :
    PollReachInv portsIn slotsIn slots s2 ∧ s2.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s2 ∧ (∀ p, next1 = some p → ValidPlace slotsIn s2 p) ∧
    gluePot K_wrap6 K_want4 K_want6 slotsIn s2 ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s ∧
    c1 + c2 + gluePot K_wrap6 K_want4 K_want6 slotsIn s2 ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s + 186 := by
  obtain ⟨w, fr, w', hv, hpin⟩ := hvp
  obtain ⟨w1, f1, hv1, hfit1⟩ := hs.base.queue_valid
  have hwEq : w = w1 := poll_chain_det hv.wait_chain hv1.wait_chain
  have hfrEq : fr = f1 := poll_chain_det hv.free_chain hv1.free_chain
  subst w1; subst f1
  have hmem : place.at.val ∈ w := poll_placeIn_at_mem hpin
  have hat_lt : place.at.val < (slotsIn s.queue.slots).length := Queue.chain_lt hv.wait_chain _ hmem
  have hslEq : (slotsIn s.queue.slots)[place.at.val]'hat_lt = sl :=
    Option.some.inj ((List.getElem?_eq_getElem hat_lt).symm.trans hsl)
  have hslLen : sl.len.val ≤ MTU.val := hslEq ▸ hfit1.waiting_fit place.at.val hmem hat_lt
  have hvalid : WaitingSlotValid sl := hslEq ▸ hs.waiting_valid w fr hv place.at.val hmem hat_lt
  have hnat1 := (Counted.router.Router.send_from.erase portRoom routeRoom slotRoom rule (recording driver)
    s place.at sl.held allowFresh (.Ended e, s1)).mpr ⟨c1, hrun1⟩
  obtain ⟨res', s1', hok1', hinv1', hlent1', hvp1', _, _⟩ :=
    send_from_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces place.at sl.held allowFresh (PollInv.mk hs rfl rfl) hat_lt
      (by rw [hslEq]; exact hslLen) (by rw [hslEq]; exact hvalid)
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hnat1.symm.trans hok1'))
  obtain ⟨sl1, hget1, hfe, _, hfre, _, hlene, hnexte, hothere, hcost1⟩ :=
    send_from_slotPot_amortized hPorts hSlots hFrame hPlaces hs hat_lt hsl rfl hslLen hvalid hrun1
  have hnotBoth : ¬ (sl.held.is_asked = false ∧ allowFresh = false) := by
    rcases hcond with h1 | h2 <;> intro ⟨a, b⟩ <;> simp_all
  simp only [hnotBoth, ↓reduceIte] at hcost1
  have hvp1 := hvp1' place ⟨w, fr, w', hv, hpin⟩
  have hc2 : c2 ≤ Counted.sendWaitingDropCost :=
    (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom rule (recording driver)
      s1 place e).run_le hrun2
  have hnat2 := (Counted.router.Router.drop_for.erase portRoom routeRoom slotRoom rule (recording driver)
    s1 place e (next1, s2)).mpr ⟨c2, hrun2⟩
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    (numPorts := (portsIn s.table.ports).length) (routes := s.table.routes) hPorts hSlots hlen0
  obtain ⟨next1', s2', hdf', hinv2', hvp2'⟩ := hqc.drop_for s1 place e hinv1' hvp1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hnat2.symm.trans hdf'))
  have hlent2 : s2.is_lent = false := by
    unfold router.Router.drop_for router.Router.drop_packet at hnat2
    obtain ⟨_, _, d1⟩ := Library.bind_ok_inv hnat2; obtain ⟨_, _, d2⟩ := Library.bind_ok_inv d1
    obtain ⟨_, _, d3⟩ := Library.bind_ok_inv d2; obtain ⟨_, _, d4⟩ := Library.bind_ok_inv d3
    obtain ⟨⟨_, _⟩, _, d5⟩ := Library.bind_ok_inv d4; obtain ⟨_, _, d6⟩ := Library.bind_ok_inv d5
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj d6); exact hlent1'.trans hlent
  obtain ⟨w2, fr2, hv2, _⟩ := hinv1'.reach.base.queue_valid
  have hchainSame : w2 = w ∧ fr2 = fr := by
    have hnextAll : ∀ i, i < (slotsIn s.queue.slots).length →
        ((slotsIn s1.queue.slots)[i]?.map (·.next)) = ((slotsIn s.queue.slots)[i]?.map (·.next)) := by
      intro i hi
      by_cases hia : i = place.at.val
      · subst hia; rw [hget1, hsl]; simp [hnexte]
      · rw [hothere i hia]
    have hwaitSame : ∀ (head : Usize) (xs : List Nat),
        Queue.Chain (slotsIn s.queue.slots) head xs → Queue.Chain (slotsIn s1.queue.slots) head xs := by
      intro head xs hc
      induction hc with
      | nil hge => exact Queue.Chain.nil (by omega)
      | @cons hd _ hlt _ ih =>
        have hlt1 : hd.val < (slotsIn s1.queue.slots).length := by omega
        have hn := hnextAll hd.val hlt
        rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt1] at hn
        simp only [Option.map_some, Option.some.injEq] at hn
        exact Queue.Chain.cons hlt1 (by rw [hn]; exact ih)
    exact ⟨poll_chain_det hv2.wait_chain (by rw [hfe]; exact hwaitSame s.queue.first w hv.wait_chain),
      poll_chain_det hv2.free_chain (by rw [hfre]; exact hwaitSame s.queue.free fr hv.free_chain)⟩
  obtain ⟨rfl, rfl⟩ := hchainSame
  have hsum1 := waitingSum_set_waiting_slot (slotPot K_wrap6 K_want4 K_want6) hv hv2 hmem hsl hget1
    (fun j _ hne => hothere j hne)
  have hsum2 := waitingSum_drop_for hSlots (slotPot K_wrap6 K_want4 K_want6)
    (glue_slotPot_next_eq K_wrap6 K_want4 K_want6) hvp1 hget1 hnat2
  have hsz2 : RouterSizedInv portsIn routesIn n s2 :=
    ⟨by rw [hinv2'.ports_len]; exact hsz.1, by rw [hinv2'.routes_eq]; exact hsz.2.1,
     by rw [hinv2'.routes_eq, (Effect.Router.drop_for_index hnat2).trans (Effect.Router.send_from_index hnat1)]; exact hsz.2.2⟩
  have hpotEq : gluePot K_wrap6 K_want4 K_want6 slotsIn s2 + slotPot K_wrap6 K_want4 K_want6 sl =
      gluePot K_wrap6 K_want4 K_want6 slotsIn s := by
    unfold gluePot; omega
  exact ⟨hinv2'.reach, hlent2, hsz2, hvp2', by omega, by omega⟩

theorem glue_send_waiting_for_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {port : Usize} {asked bOut : Bool} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver)
      s port asked).run = ok ((bOut, s'), c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s + 200 * (slotsIn slots).length + 12 := by
  have hloop : ∀ (next : Option queue.Place) (s0 s1 : router.Router Ports Routes Slots R) (bO : Bool)
      (steps : Usize) (cL : Nat),
      PollReachInv portsIn slotsIn slots s0 → s0.is_lent = false →
      RouterSizedInv portsIn routesIn n s0 →
      (∀ p, next = some p → ValidPlace slotsIn s0 p) →
      (Counted.router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule (recording driver)
        next s0 port asked steps).run = ok ((bO, s1), cL) →
      PollReachInv portsIn slotsIn slots s1 ∧ s1.is_lent = false ∧
      RouterSizedInv portsIn routesIn n s1 ∧
      gluePot K_wrap6 K_want4 K_want6 slotsIn s1 ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s0 ∧
      cL + gluePot K_wrap6 K_want4 K_want6 slotsIn s1 ≤
        gluePot K_wrap6 K_want4 K_want6 slotsIn s0 +
        ((slotsIn slots).length - steps.val) * Counted.sendWaitingAmortizedStepCost 186 +
        (1 + Counted.queue.Queue.len.cost) := by
    intro next s0 s1 bO steps cL
    generalize hk : (slotsIn slots).length - steps.val = k
    induction k using Nat.strong_induction_on generalizing next s0 s1 bO steps cL with
    | _ k ih =>
      subst hk
      intro hs0 hl0 hsz0 hvp0 hrunL
      rw [Counted.router.Router.send_waiting_for_loop.eq_def] at hrunL
      cases next with
      | none =>
        dsimp only at hrunL; obtain ⟨heq, hcL⟩ := pollRunPureInv hrunL
        obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact ⟨hs0, hl0, hsz0, Nat.le_refl _, by omega⟩
      | some place =>
        dsimp only at hrunL
        obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrunL
        have hc0 := pollRunTickInv h0
        obtain ⟨i, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
        have hc2 := (Counted.queue.Queue.len.bounded slotRoom s0.queue).run_le h2
        have hi := queue_len_val_of_inv slotRoom portsIn slotsIn slots hSlots hs0.base h2
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h3
          obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
          have hltS : steps.val < (slotsIn slots).length := by scalar_tac
          have hstep : (slotsIn slots).length - steps.val = ((slotsIn slots).length - nxt.val) + 1 := by omega
          obtain ⟨st1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
          obtain ⟨hst1, hc4⟩ := pollRunLiftInv h4
          obtain rfl := Library.ok_inj (hnxt.symm.trans hst1)
          obtain ⟨sl, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
          have hc6 := (Counted.queue.Queue.slot.bounded slotRoom s0.queue place.at).run_le h6
          have hsl := validPlace_slot_of_run slotRoom slotsIn hSlots (hvp0 place rfl) h6
          by_cases hneq : (sl.held.is_asked != asked) = true
          · rw [ite_eq_left hneq] at h7
            obtain ⟨next1, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
            have hc10 := (Counted.queue.Queue.after.bounded slotRoom s0.queue place).run_le h10
            have hvp1 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
              slotsIn slots rule hPorts hSlots hs0.base (hvp0 place rfl) h10
            obtain ⟨hs1, hl1, hsz1, hp1, hc11⟩ :=
              ih ((slotsIn slots).length - nxt.val) (by omega) next1 s0 s1 bO nxt c11 rfl hs0 hl0 hsz0 hvp1 h11
            refine ⟨hs1, hl1, hsz1, hp1, ?_⟩
            rw [hstep, Nat.add_mul, Nat.one_mul]
            unfold Counted.sendWaitingAmortizedStepCost at hc11 ⊢; omega
          · rw [ite_eq_right hneq] at h7
            have hcond : sl.held.is_asked = true ∨ (!asked) = true := by
              cases ha : sl.held.is_asked <;> cases hb : asked <;> simp [ha, hb] at hneq ⊢
            obtain ⟨b, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
            have hc8 := (Counted.router.leaves_by.bounded sl.held.hop port).run_le h8
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h9
              obtain ⟨next1, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
              have hc10 := (Counted.queue.Queue.after.bounded slotRoom s0.queue place).run_le h10
              have hvp1 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
                slotsIn slots rule hPorts hSlots hs0.base (hvp0 place rfl) h10
              obtain ⟨hs1, hl1, hsz1, hp1, hc11⟩ :=
                ih ((slotsIn slots).length - nxt.val) (by omega) next1 s0 s1 bO nxt c11 rfl hs0 hl0 hsz0 hvp1 h11
              refine ⟨hs1, hl1, hsz1, hp1, ?_⟩
              rw [hstep, Nat.add_mul, Nat.one_mul]
              unfold Counted.sendWaitingAmortizedStepCost at hc11 ⊢; omega
            | true =>
              simp only [↓reduceIte] at h9
              obtain ⟨⟨sent, sA⟩, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
              cases sent with
              | Ended e =>
                obtain ⟨⟨next1, sB⟩, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
                obtain ⟨hsB, hlB, hszB, hvpB, hpB, hcB⟩ :=
                  glue_send_from_ended driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
                    hPorts hSlots hWork hPlaces hFrame hs0 hl0 hsz0 (hvp0 place rfl) hsl hcond h10 h12
                obtain ⟨hs1, hl1, hsz1, hp1, hc13⟩ :=
                  ih ((slotsIn slots).length - nxt.val) (by omega) next1 sB s1 bO nxt c13 rfl hsB hlB hszB hvpB h13
                refine ⟨hs1, hl1, hsz1, Nat.le_trans hp1 hpB, ?_⟩
                rw [hstep, Nat.add_mul, Nat.one_mul]
                unfold Counted.sendWaitingAmortizedStepCost at hc13 ⊢; omega
              | Waits =>
                obtain ⟨hsA, hlA, hszA, hvpA, hpA, hcA⟩ :=
                  glue_send_from_waits_blocked driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
                    hPorts hSlots hWork hPlaces hFrame hs0 hl0 hsz0 (hvp0 place rfl) hsl hcond (Or.inl rfl) h10
                obtain ⟨next1, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
                have hc12 := (Counted.queue.Queue.after.bounded slotRoom sA.queue place).run_le h12
                have hvp1 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
                  slotsIn slots rule hPorts hSlots hsA.base hvpA h12
                obtain ⟨hs1, hl1, hsz1, hp1, hc13⟩ :=
                  ih ((slotsIn slots).length - nxt.val) (by omega) next1 sA s1 bO nxt c13 rfl hsA hlA hszA hvp1 h13
                refine ⟨hs1, hl1, hsz1, Nat.le_trans hp1 hpA, ?_⟩
                rw [hstep, Nat.add_mul, Nat.one_mul]
                unfold Counted.sendWaitingAmortizedStepCost at hc13 ⊢; omega
              | Ask =>
                obtain ⟨hsA, hlA, hszA, hvpA, hpA, hcA⟩ :=
                  glue_send_from_waits_blocked driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
                    hPorts hSlots hWork hPlaces hFrame hs0 hl0 hsz0 (hvp0 place rfl) hsl hcond (Or.inr (Or.inl rfl)) h10
                obtain ⟨next1, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
                have hc12 := (Counted.queue.Queue.after.bounded slotRoom sA.queue place).run_le h12
                have hvp1 := validPlace_after_of_run driver portRoom routeRoom slotRoom portsIn routesIn
                  slotsIn slots rule hPorts hSlots hsA.base hvpA h12
                obtain ⟨hs1, hl1, hsz1, hp1, hc13⟩ :=
                  ih ((slotsIn slots).length - nxt.val) (by omega) next1 sA s1 bO nxt c13 rfl hsA hlA hszA hvp1 h13
                refine ⟨hs1, hl1, hsz1, Nat.le_trans hp1 hpA, ?_⟩
                rw [hstep, Nat.add_mul, Nat.one_mul]
                unfold Counted.sendWaitingAmortizedStepCost at hc13 ⊢; omega
              | Blocked =>
                obtain ⟨hsA, hlA, hszA, _, hpA, hcA⟩ :=
                  glue_send_from_waits_blocked driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
                    hPorts hSlots hWork hPlaces hFrame hs0 hl0 hsz0 (hvp0 place rfl) hsl hcond (Or.inr (Or.inr rfl)) h10
                obtain ⟨heq, hc11⟩ := pollRunPureInv h11
                obtain ⟨_, rfl⟩ := Prod.mk.inj heq
                refine ⟨hsA, hlA, hszA, hpA, ?_⟩
                rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.sendWaitingAmortizedStepCost; omega
        · rw [ite_eq_right hlt] at h3
          obtain ⟨heq, hc3⟩ := pollRunPureInv h3
          obtain ⟨_, rfl⟩ := Prod.mk.inj heq
          exact ⟨hs0, hl0, hsz0, Nat.le_refl _, by omega⟩
  have hfix : 1 + Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost) ≤ 12 := by
    cost_norm; omega
  unfold Counted.router.Router.send_waiting_for at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨next, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc6 := (Counted.queue.Queue.impl.first.bounded slotRoom s.queue).run_le h6
  have hfst := validPlace_first_of_run driver portRoom routeRoom slotRoom portsIn routesIn
    slotsIn slots rule hPorts hSlots hs.base h6
  obtain ⟨hs', hl', hsz', hp', hc7⟩ := hloop next s s' bOut 0#usize c7 hs hlent hsz hfst h7
  have h0v : (0#usize : Usize).val = 0 := rfl; rw [h0v, Nat.sub_zero] at hc7
  have hmul : (slotsIn slots).length * Counted.sendWaitingAmortizedStepCost 186 ≤
      200 * (slotsIn slots).length := by
    rw [Nat.mul_comm 200]; exact Nat.mul_le_mul_left _ glue_sendWaitingAmortizedStepCost_le
  have hc7' : c7 + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s + 200 * (slotsIn slots).length +
      (1 + Counted.queue.Queue.len.cost) :=
    Nat.le_trans hc7 (Nat.add_le_add_right (Nat.add_le_add_left hmul _) _)
  clear hc7 hmul
  exact ⟨hs', hl', hsz', hp', by omega⟩

theorem glue_send_waiting_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {port : Usize} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver)
      s port).run = ok (s', c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤ gluePot K_wrap6 K_want4 K_want6 slotsIn s ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s + 400 * (slotsIn slots).length + 30 := by
  have hfix : 1 + Counted.table.Table.port_mut.cost ≤ 6 := by cost_norm; omega
  unfold Counted.router.Router.send_waiting at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨o, back⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.table.Table.port_mut.bounded portRoom routeRoom s.table port).run_le h2
  have hpm := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (o, back)).mpr ⟨c2, h2⟩
  obtain ⟨o0, b0, hpm0, hnone0, hsome0⟩ :=
    pollInv_port_mut_update portRoom routeRoom portsIn slotsIn slots hPorts port (PollInv.mk hs rfl rfl)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
  obtain ⟨t1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have ht1 : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes { s with table := t1 } ∧
      t1.index = s.table.index ∧ c4 = 0 := by
    cases o with
    | none => obtain ⟨rfl, hc4⟩ := pollRunPureInv h4; exact ⟨hnone0 rfl, Effect.Router.table_port_mut_index hpm none, hc4⟩
    | some u =>
      obtain ⟨rfl, hc4⟩ := pollRunPureInv h4
      obtain ⟨hm, hl, hex, hn, hli, hupd⟩ := hsome0 u rfl
      exact ⟨hupd { u with wake := core.num.U64.MAX, is_blocked := false } hm hl hex hn hli,
        Effect.Router.table_port_mut_index hpm _, hc4⟩
  have hsz1 : RouterSizedInv portsIn routesIn n { s with table := t1 } :=
    ⟨by rw [ht1.1.ports_len]; exact hsz.1, by rw [ht1.1.routes_eq]; exact hsz.2.1,
     by dsimp only; rw [ht1.1.routes_eq, ht1.2.1]; exact hsz.2.2⟩
  have hpotT1 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s with table := t1 } =
      gluePot K_wrap6 K_want4 K_want6 slotsIn s := rfl
  obtain ⟨⟨b1, s1⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  obtain ⟨hs1, hl1, hsz1', hp1, hc6⟩ :=
    glue_send_waiting_for_amortized driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hSlots hWork hPlaces hFrame ht1.1.reach hlent hsz1 h6
  have hc4 := ht1.2.2
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h7
    obtain ⟨rfl, hc7⟩ := pollRunPureInv h7
    rw [hpotT1] at hp1 hc6
    exact ⟨hs1, hl1, hsz1', hp1, by omega⟩
  | true =>
    simp only [↓reduceIte] at h7
    obtain ⟨⟨_, s2⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
    obtain ⟨rfl, hc9⟩ := pollRunPureInv h9
    obtain ⟨hs2, hl2, hsz2, hp2, hc8⟩ :=
      glue_send_waiting_for_amortized driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hSlots hWork hPlaces hFrame hs1 hl1 hsz1' h8
    rw [hpotT1] at hp1 hc6
    exact ⟨hs2, hl2, hsz2, Nat.le_trans hp2 hp1, by omega⟩

theorem glue_enter_work
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R}
    (hslen : (slotsIn s.queue.slots).length = (slotsIn slots).length) :
    Bounded (Counted.router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s)
      (40 * (slotsIn slots).length + 4 * (portsIn s.table.ports).length + 40) := by
  have hbr := glue_busiestRoundCost_le
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost +
      (1 + Counted.queue.Queue.take_free.cost + (2 + Counted.table.Table.impl.waiting.cost) +
        Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost)) +
      Counted.queue.Queue.append.cost + Counted.table.Table.one_waits.cost ≤ 40 := by
    cost_norm; omega
  have hmulP := Nat.mul_le_mul_left (portsIn s.table.ports).length hbr
  have hmrB : ∀ from_, Bounded (Counted.router.Router.make_room portRoom routeRoom slotRoom rule (recording driver) s from_)
      (1 + Counted.queue.Queue.take_free.cost +
        (2 + Counted.table.Table.impl.waiting.cost + (portsIn s.table.ports).length * Work.busiestRoundCost) +
        Counted.queue.Queue.impl.first.cost + (slotsIn slots).length * 40 +
        (1 + Counted.queue.Queue.len.cost)) := by
    intro from_
    unfold Counted.router.Router.make_room
    refine Bounded.mono (Bounded.bind_tick (Bounded.bind_dep (Counted.queue.Queue.take_free.bounded slotRoom s.queue)
      (K₂ := (2 + Counted.table.Table.impl.waiting.cost + (portsIn s.table.ports).length * Work.busiestRoundCost) +
        (Counted.queue.Queue.impl.first.cost + ((slotsIn slots).length * 40 +
          (1 + Counted.queue.Queue.len.cost) + 0)))
      fun pr ctf htf => ?_)) (by omega)
    obtain ⟨o, q0⟩ := pr
    cases o with
    | some _ => exact Bounded.pure_le _ _
    | none =>
      have htfNat := (Counted.queue.Queue.take_free.erase slotRoom s.queue (none, q0)).mpr ⟨ctf, htf⟩
      have hq0len : (slotsIn q0.slots).length = (slotsIn slots).length := by
        obtain ⟨_, _, htfS, hnoneS, hsomeS⟩ := Queue.take_free_spec hSlots s.queue
        by_cases hf : s.queue.free.val < (slotsIn s.queue.slots).length
        · have h1 := (hsomeS hf).1
          have h2 := (Prod.mk.inj (Library.ok_inj (htfNat.symm.trans htfS))).1
          rw [h1] at h2; cases h2
        · have hq := (hnoneS (by omega)).2
          have h2 := (Prod.mk.inj (Library.ok_inj (htfNat.symm.trans htfS))).2
          rw [h2, hq]; exact hslen
      refine Bounded.bind_dep (Work.table_busiest_bounded hPorts routeRoom s.table from_) fun bus _ _ => ?_
      refine Bounded.bind_dep (Counted.queue.Queue.impl.first.bounded slotRoom q0) fun fst _ _ => ?_
      have hlp := (glue_make_room_loop_work driver portRoom routeRoom slotRoom rule
        fst s.table q0 s.rule s.is_lent s.read_by_net bus 0#usize
        (S := (slotsIn slots).length) (fun i ci hqi => by
          have hnat := (Counted.queue.Queue.len.erase slotRoom q0 i).mpr ⟨ci, hqi⟩
          obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots q0
          obtain rfl := Library.ok_inj (hnat.symm.trans hm); omega)).mono (by
        have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero])
      exact Bounded.bind_dep hlp (K₂ := 0) fun _ _ _ => Bounded.pure_le _ _
  exact (Counted.router.Router.enter.work_le portRoom routeRoom slotRoom rule (recording driver) s hmrB).mono (by omega)

theorem glue_enter_amortized
    {K_wrap6 K_want4 K_want6 : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {slAh : memory.Slot MTU} {c : Nat}
    (hs : RouterBaseInv portsIn slotsIn slots s)
    (hslAh : (slotsIn s.queue.slots)[s.queue.at_hand.val]? = some slAh)
    (hrun : (Counted.router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s).run =
      ok (s', c)) :
    gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s + slotPot K_wrap6 K_want4 K_want6 slAh ∧
    c ≤ 40 * (slotsIn slots).length + 4 * (portsIn s.table.ports).length + 40 := by
  have hc := (glue_enter_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    hPorts hSlots hs.slots_len).run_le hrun
  obtain ⟨w, fr, hv, _⟩ := hs.queue_valid
  have hnat := (Counted.router.Router.enter.erase portRoom routeRoom slotRoom rule (recording driver) s s').mpr ⟨c, hrun⟩
  have hpot := waitingSum_enter_le hSlots (slotPot K_wrap6 K_want4 K_want6)
    (glue_slotPot_next_eq K_wrap6 K_want4 K_want6) hv hslAh hnat
  exact ⟨hpot, hc⟩

theorem glue_go_false_work
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (held : memory.Held)
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hslen : (slotsIn s.queue.slots).length = (slotsIn slots).length) :
    Bounded (Counted.router.Router.go portRoom routeRoom slotRoom rule (recording driver) s held false)
      (40 * (slotsIn slots).length + 4 * (portsIn s.table.ports).length + 80) := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost + Counted.router.Router.turn.cost +
      Counted.router.Router.may_go.cost ≤ 40 := by cost_norm; omega
  unfold Counted.router.Router.go
  refine Bounded.mono (Bounded.bind_tick (Bounded.bind_dep (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue)
    (K₂ := Counted.router.Router.turn.cost +
      ((40 * (slotsIn slots).length + 4 * (portsIn s.table.ports).length + 40) +
        Counted.router.Router.may_go.cost))
    fun pr cm hm => ?_)) (by omega)
  obtain ⟨sl, back⟩ := pr
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨cm, hm⟩
  obtain ⟨b0, hb0, hback0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hb0)
  obtain ⟨hset, _⟩ := hback0 { sl with held }
  have hent1 := glue_enter_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    hPorts hSlots (s := { s with queue := back { sl with held } }) (by rw [hset, List.length_set]; exact hslen)
  dsimp only at hent1
  cases held.hop with
  | Host => exact hent1.mono (by omega)
  | Port port _ =>
    refine Bounded.bind_dep (Counted.router.Router.turn.bounded portRoom routeRoom slotRoom rule (recording driver)
      { s with queue := back { sl with held } } port false) fun t ct ht => ?_
    have hturn : t = router.Turn.Later := by
      have hnat := (Counted.router.Router.turn.erase portRoom routeRoom slotRoom rule (recording driver)
        { s with queue := back { sl with held } } port false t).mpr ⟨ct, ht⟩
      unfold router.Router.turn at hnat
      obtain ⟨o, _, hnat⟩ := Library.bind_ok_inv hnat
      cases o with
      | none => exact (Library.ok_inj hnat).symm
      | some _ => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnat; exact (Library.ok_inj hnat).symm
    rw [hturn]; dsimp only
    exact Bounded.bind_dep hent1 fun s1 _ _ =>
      Counted.router.Router.may_go.bounded portRoom routeRoom slotRoom rule (recording driver) s1 port

theorem glue_go_true_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {held : memory.Held}
    {slAh : memory.Slot MTU} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hslAh : queue.Queue.impl.at_hand slotRoom s.queue = ok slAh)
    (hlen : slAh.len.val ≤ MTU.val) (hvalid : WaitingSlotValid { slAh with held })
    (hrun : (Counted.router.Router.go portRoom routeRoom slotRoom rule (recording driver)
      s held true).run = ok (s', c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      slotPot K_wrap6 K_want4 K_want6 { slAh with held } +
      440 * (slotsIn slots).length + 4 * (portsIn s.table.ports).length + 460 := by
  have hfix_pre : 1 + Counted.queue.Queue.at_hand_mut.cost + Counted.router.Router.turn.cost ≤ 12 := by
    cost_norm; omega
  have hfix_post : Counted.queue.Queue.impl.at_hand.cost + Counted.table.Table.count.cost +
      Counted.router.Router.may_go.cost ≤ 15 := by cost_norm; omega
  have hnatAll := (Counted.router.Router.go.erase portRoom routeRoom slotRoom rule (recording driver)
    s held true s').mpr ⟨c, hrun⟩
  obtain ⟨s'0, hgo0, hinv0, hlent0⟩ :=
    go_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hWork hPlaces held true (PollInv.mk hs rfl rfl) hlent
      (fun sl' hsl' => by obtain rfl := Library.ok_inj (hslAh.symm.trans hsl'); exact ⟨hlen, hvalid⟩)
  obtain rfl := Library.ok_inj (hnatAll.symm.trans hgo0)
  have hsz' : RouterSizedInv portsIn routesIn n s' :=
    ⟨by rw [hinv0.ports_len]; exact hsz.1, by rw [hinv0.routes_eq]; exact hsz.2.1,
     by rw [hinv0.routes_eq, Effect.Router.go_index hnatAll]; exact hsz.2.2⟩
  refine ⟨hinv0.reach, hlent0, hsz', ?_⟩
  unfold Counted.router.Router.go at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨sl, back⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le h2
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨c2, h2⟩
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  have hslEq : sl = slAh := by
    have h1' := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
    obtain ⟨_, h2', _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
    exact ((Library.ok_pair_inj (hmutNat.symm.trans h2')).1).trans (Library.ok_inj (h1'.symm.trans hslAh))
  subst hslEq
  obtain ⟨_, qbackP, hmutP, _, hqspecP⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots (PollInv.mk hs rfl rfl)
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hmutP)
  obtain ⟨_, _, hathand0, hinvQ0⟩ := hqspecP { sl with held } (fun hc => by rw [hlent] at hc; cases hc)
  have hpotQ0 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s with queue := back { sl with held } } =
      gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
    waitingSum_at_hand_mut hSlots (slotPot K_wrap6 K_want4 K_want6) hv0 hmutNat { sl with held }
  obtain ⟨w1, fr1, hv1, _⟩ := hinvQ0.reach.base.queue_valid
  have hgetAh0 : (slotsIn (back { sl with held }).slots)[(back { sl with held }).at_hand.val]? = some { sl with held } := by
    rw [List.getElem?_eq_getElem hv1.at_hand_lt]
    exact congrArg some (Library.ok_inj ((Queue.at_hand_spec hSlots (back { sl with held }) hv1.at_hand_lt).symm.trans hathand0))
  cases hhop : held.hop with
  | Host =>
    rw [hhop] at h3
    obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
      hPorts hSlots hinvQ0.reach.base hgetAh0 h3
    dsimp only at hcE; rw [hpotQ0] at hpE; omega
  | Port port _ =>
    rw [hhop] at h3
    obtain ⟨t, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
    have hc4 := (Counted.router.Router.turn.bounded portRoom routeRoom slotRoom rule (recording driver)
      { s with queue := back { sl with held } } port true).run_le h4
    cases t with
    | Now =>
      obtain ⟨⟨res1, s1⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
      obtain ⟨sl1, hget1, hfe, _, hfre, hahe, hlene, hnexte, hothere, hcostSF⟩ :=
        send_from_slotPot_amortized hPorts hSlots hFrame hPlaces hinvQ0.reach hv1.at_hand_lt
          hgetAh0 rfl hlen hvalid h6
      dsimp only at hfe hfre hahe hlene hothere
      have hsfNat := (Counted.router.Router.send_from.erase portRoom routeRoom slotRoom rule (recording driver)
        { s with queue := back { sl with held } } (back { sl with held }).at_hand held false (res1, s1)).mpr ⟨c6, h6⟩
      obtain ⟨res1', s1', hsf0, hinv1, hl1, _, _, _⟩ :=
        send_from_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots hWork hPlaces (back { sl with held }).at_hand held false hinvQ0 hv1.at_hand_lt
          (by
            have hge := Option.some.inj ((List.getElem?_eq_getElem hv1.at_hand_lt).symm.trans hgetAh0)
            rw [hge]; exact hlen)
          (by
            have hge := Option.some.inj ((List.getElem?_eq_getElem hv1.at_hand_lt).symm.trans hgetAh0)
            rw [hge]; exact hvalid)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hsfNat.symm.trans hsf0))
      obtain ⟨w2, fr2, hv2, _⟩ := hinv1.reach.base.queue_valid
      have hchainSame : w2 = w1 ∧ fr2 = fr1 := by
        have hnextAll : ∀ i, i < (slotsIn (back { sl with held }).slots).length →
            ((slotsIn s1.queue.slots)[i]?.map (·.next)) = ((slotsIn (back { sl with held }).slots)[i]?.map (·.next)) := by
          intro i hi
          by_cases hia : i = (back { sl with held }).at_hand.val
          · subst hia; rw [hget1, hgetAh0]; simp [hnexte]
          · rw [hothere i hia]
        have hwaitSame : ∀ (head : Usize) (xs : List Nat),
            Queue.Chain (slotsIn (back { sl with held }).slots) head xs → Queue.Chain (slotsIn s1.queue.slots) head xs := by
          intro head xs hc
          induction hc with
          | nil hge => exact Queue.Chain.nil (by omega)
          | @cons hd _ hlt _ ih =>
            have hlt1 : hd.val < (slotsIn s1.queue.slots).length := by omega
            have hn := hnextAll hd.val hlt
            rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt1] at hn
            simp only [Option.map_some, Option.some.injEq] at hn
            exact Queue.Chain.cons hlt1 (by rw [hn]; exact ih)
        exact ⟨poll_chain_det hv2.wait_chain (by rw [hfe]; exact hwaitSame _ w1 hv1.wait_chain),
          poll_chain_det hv2.free_chain (by rw [hfre]; exact hwaitSame _ fr1 hv1.free_chain)⟩
      obtain ⟨rfl, rfl⟩ := hchainSame
      have hpotS1 : gluePot K_wrap6 K_want4 K_want6 slotsIn s1 = gluePot K_wrap6 K_want4 K_want6 slotsIn s := by
        rw [← hpotQ0]
        exact waitingSum_set_nonwaiting_slot (slotPot K_wrap6 K_want4 K_want6) hv1 hv2
          hv1.at_hand_not_wait (fun j _ hne => hothere j hne)
      cases res1 with
      | Ended e =>
        dsimp only at hcostSF
        have hcostSF' : c6 + Counted.sendWaitingDropCost ≤ slotPot K_wrap6 K_want4 K_want6 { sl with held } + 240 := by
          split at hcostSF <;> omega
        cases hmade : held.is_made with
        | true =>
          rw [hmade] at h7; simp only [↓reduceIte] at h7; obtain ⟨rfl, hc7⟩ := pollRunPureInv h7; omega
        | false =>
          rw [hmade] at h7; simp only [Bool.false_eq_true, ↓reduceIte] at h7
          obtain ⟨sl2, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
          have hc8 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s1.queue).run_le h8
          obtain ⟨t2, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
          have hc10 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl2.origin e).run_le h10
          obtain ⟨rfl, hc11⟩ := pollRunPureInv h11
          have hpotS' : gluePot K_wrap6 K_want4 K_want6 slotsIn { s1 with table := t2 } =
              gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
            (waitingSum_table_eq slotsIn (slotPot K_wrap6 K_want4 K_want6) s1 t2).trans hpotS1
          rw [hpotS']; omega
      | Waits | Blocked =>
        dsimp only at hcostSF
        have hcostSF' : c6 + slotPot K_wrap6 K_want4 K_want6 sl1 ≤ slotPot K_wrap6 K_want4 K_want6 { sl with held } + 240 := by
          have := hcostSF.2; split at this <;> omega
        obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
          hPorts hSlots hinv1.reach.base (hahe ▸ hget1) h7
        rw [hinv1.ports_len] at hcE
        omega
      | Ask =>
        dsimp only at hcostSF
        have hsl1_eq : sl1 = { sl with held } := hcostSF.1
        have hc6 : c6 ≤ 186 := by have := hcostSF.2.2; rw [hsl1_eq] at this; omega
        have hsz1 : RouterSizedInv portsIn routesIn n s1 :=
          ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
           by rw [hinv1.routes_eq, Effect.Router.send_from_index hsfNat]; exact hsz.2.2⟩
        obtain ⟨⟨bSw, s2⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
        obtain ⟨hs2, hl2, hsz2, hp2, hc8⟩ :=
          glue_send_waiting_for_amortized driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
            hPorts hSlots hWork hPlaces hFrame hinv1.reach (hl1.trans hlent) hsz1 h8
        have hswfNat := (Counted.router.Router.send_waiting_for.erase portRoom routeRoom slotRoom rule (recording driver)
          s1 port true (bSw, s2)).mpr ⟨c8, h8⟩
        obtain ⟨bSw', s2', hswf0, hinv2, hl2', hah2, hget2⟩ :=
          send_waiting_for_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            hPorts hSlots hWork hPlaces port true hinv1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hswfNat.symm.trans hswf0))
        have hgetAh2 : (slotsIn s2.queue.slots)[s2.queue.at_hand.val]? = some sl1 := by
          rw [hah2, hget2, hahe, hget1]
        cases bSw with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
            (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
            hPorts hSlots hs2.base hgetAh2 h9
          rw [hinv2.ports_len] at hcE
          rw [hsl1_eq] at hpE
          omega
        | true =>
          simp only [↓reduceIte] at h9
          obtain ⟨⟨res2, s3⟩, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
          obtain ⟨w3, fr3, hv3, _⟩ := hs2.base.queue_valid
          subst hsl1_eq
          obtain ⟨sl3, hget3, hfe3, _, hfre3, hahe3, hlene3, hnexte3, hothere3, hcostSF2⟩ :=
            send_from_slotPot_amortized hPorts hSlots hFrame hPlaces hs2 hv3.at_hand_lt
              hgetAh2 rfl hlen hvalid h10
          have hsf2Nat := (Counted.router.Router.send_from.erase portRoom routeRoom slotRoom rule (recording driver)
            s2 s2.queue.at_hand held true (res2, s3)).mpr ⟨c10, h10⟩
          obtain ⟨res2', s3', hsf20, hinv3, _, _, _, _⟩ :=
            send_from_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
              hPorts hSlots hWork hPlaces s2.queue.at_hand held true hinv2 hv3.at_hand_lt
              (by
                have hge := Option.some.inj ((List.getElem?_eq_getElem hv3.at_hand_lt).symm.trans hgetAh2)
                rw [hge]; exact hlen)
              (by
                have hge := Option.some.inj ((List.getElem?_eq_getElem hv3.at_hand_lt).symm.trans hgetAh2)
                rw [hge]; exact hvalid)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hsf2Nat.symm.trans hsf20))
          obtain ⟨w4, fr4, hv4, _⟩ := hinv3.reach.base.queue_valid
          have hchainSame3 : w4 = w3 ∧ fr4 = fr3 := by
            have hnextAll : ∀ i, i < (slotsIn s2.queue.slots).length →
                ((slotsIn s3.queue.slots)[i]?.map (·.next)) = ((slotsIn s2.queue.slots)[i]?.map (·.next)) := by
              intro i hi
              by_cases hia : i = s2.queue.at_hand.val
              · subst hia; rw [hget3, hgetAh2]; simp [hnexte3]
              · rw [hothere3 i hia]
            have hwaitSame : ∀ (head : Usize) (xs : List Nat),
                Queue.Chain (slotsIn s2.queue.slots) head xs → Queue.Chain (slotsIn s3.queue.slots) head xs := by
              intro head xs hc
              induction hc with
              | nil hge => exact Queue.Chain.nil (by omega)
              | @cons hd _ hlt _ ih =>
                have hlt1 : hd.val < (slotsIn s3.queue.slots).length := by omega
                have hn := hnextAll hd.val hlt
                rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt1] at hn
                simp only [Option.map_some, Option.some.injEq] at hn
                exact Queue.Chain.cons hlt1 (by rw [hn]; exact ih)
            exact ⟨poll_chain_det hv4.wait_chain (by rw [hfe3]; exact hwaitSame _ w3 hv3.wait_chain),
              poll_chain_det hv4.free_chain (by rw [hfre3]; exact hwaitSame _ fr3 hv3.free_chain)⟩
          obtain ⟨rfl, rfl⟩ := hchainSame3
          have hpotS3 : gluePot K_wrap6 K_want4 K_want6 slotsIn s3 = gluePot K_wrap6 K_want4 K_want6 slotsIn s2 :=
            waitingSum_set_nonwaiting_slot (slotPot K_wrap6 K_want4 K_want6) hv3 hv4
              hv3.at_hand_not_wait (fun j _ hne => hothere3 j hne)
          cases res2 with
          | Ended e =>
            dsimp only at hcostSF2
            simp only [Bool.true_eq_false, and_false, ↓reduceIte] at hcostSF2
            cases hmade : held.is_made with
            | true =>
              rw [hmade] at h11; simp only [↓reduceIte] at h11; obtain ⟨rfl, hc11⟩ := pollRunPureInv h11; omega
            | false =>
              rw [hmade] at h11; simp only [Bool.false_eq_true, ↓reduceIte] at h11
              obtain ⟨sl4, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
              have hc12 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s3.queue).run_le h12
              obtain ⟨t2, c14, c15, h14, h15, rfl⟩ := _root_.Counted.run_bind_inv_explicit h13
              have hc14 := (Counted.table.Table.count.bounded portRoom routeRoom s3.table sl4.origin e).run_le h14
              obtain ⟨rfl, hc15⟩ := pollRunPureInv h15
              have hpotS' : gluePot K_wrap6 K_want4 K_want6 slotsIn { s3 with table := t2 } =
                  gluePot K_wrap6 K_want4 K_want6 slotsIn s2 :=
                (waitingSum_table_eq slotsIn (slotPot K_wrap6 K_want4 K_want6) s3 t2).trans hpotS3
              rw [hpotS']; omega
          | Waits | Blocked =>
            dsimp only at hcostSF2
            simp only [Bool.true_eq_false, and_false, ↓reduceIte] at hcostSF2
            obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
              (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
              hPorts hSlots hinv3.reach.base (hahe3 ▸ hget3) h11
            rw [hinv3.ports_len] at hcE
            omega
          | Ask =>
            dsimp only at hcostSF2
            obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
              (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
              hPorts hSlots hinv3.reach.base (hahe3 ▸ hget3) h11
            rw [hinv3.ports_len] at hcE
            have := hcostSF2.2.2; omega
    | AfterOthers =>
      obtain ⟨s1, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
      obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
        hPorts hSlots hinvQ0.reach.base hgetAh0 h6
      have hentNat := (Counted.router.Router.enter.erase portRoom routeRoom slotRoom rule (recording driver)
        { s with queue := back { sl with held } } s1).mpr ⟨c6, h6⟩
      obtain ⟨s1', hent', hinv1, hlent1⟩ :=
        enter_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule hPorts hSlots
          hinvQ0 hlent (fun sl' hsl' => by obtain rfl := Library.ok_inj (hathand0.symm.trans hsl'); exact ⟨hlen, hvalid⟩)
      obtain rfl := Library.ok_inj (hentNat.symm.trans hent')
      have hsz1 : RouterSizedInv portsIn routesIn n s1 :=
        ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
         by rw [hinv1.routes_eq, Effect.Router.enter_index hentNat]; exact hsz.2.2⟩
      obtain ⟨_, _, _, _, hcSW⟩ :=
        glue_send_waiting_amortized driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hSlots hWork hPlaces hFrame hinv1.reach hlent1 hsz1 h7
      dsimp only at hcE; rw [hpotQ0] at hpE; omega
    | Later =>
      obtain ⟨s1, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
      obtain ⟨hpE, hcE⟩ := glue_enter_amortized driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        (K_wrap6 := K_wrap6) (K_want4 := K_want4) (K_want6 := K_want6)
        hPorts hSlots hinvQ0.reach.base hgetAh0 h6
      have hc7 := (Counted.router.Router.may_go.bounded portRoom routeRoom slotRoom rule (recording driver) s1 port).run_le h7
      have hmgNat := (Counted.router.Router.may_go.erase portRoom routeRoom slotRoom rule (recording driver)
        s1 port s').mpr ⟨c7, h7⟩
      have hpotMg : gluePot K_wrap6 K_want4 K_want6 slotsIn s' = gluePot K_wrap6 K_want4 K_want6 slotsIn s1 := by
        unfold router.Router.may_go at hmgNat
        obtain ⟨⟨o, _⟩, _, m1⟩ := Library.bind_ok_inv hmgNat
        simp only [Std.uncurry_apply_pair] at m1
        cases o <;> (obtain rfl := Library.ok_inj m1; rfl)
      dsimp only at hcE; rw [hpotMg]; rw [hpotQ0] at hpE; omega

end GluePass

end RouterProofs.Top
