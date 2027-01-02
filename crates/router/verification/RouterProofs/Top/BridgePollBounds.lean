import RouterProofs.Top.BridgePollLoops

/-! # Top-level step-bound bridge for `Device::send` and `Router::poll`

Discharges `Device::send` and `Router::poll` against `stepsOfWith pCoeff oCoeff cConst`
(defaulting to `RouterAccept.stepsOf` at
`4096 * n.ports + 128 * (n.routes + mtu + n.length) + 131072`) for any reachable
invariant `Inv` implying `RouterBaseInv`, using `2 ≤ slots` from `Queue.Valid`
to share per-port constant headroom between `take_all`, `run_timers`, and `serve`,
and assembles the full twelve-arm `RemainingStepBounds`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Places (placesMem)

set_option autoImplicit false

namespace RouterProofs.Top

section PollSendBridge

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

/-! ## 1. Discharging `Device::send` against `stepsOfWith` -/

theorem send_work_le_stepsOfWith
    {Inv : router.Router Ports Routes Slots R → Prop}
    {pCoeff oCoeff cConst K_pot_c : Nat}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    {n : Sizes} (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    {s after : router.Router Ports Routes Slots R} {steps : Nat}
    (hs : Inv s) (hsz : RouterSizedInv portsIn routesIn n s)
    (halone : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule · s) after steps) :
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n := by
  have hsend : Bounded (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule (recording driver) s)
      (1 + Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.impl.octets.cost + 8192 +
        Counted.memory.Slot.room.cost +
        (128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000)) := by
    unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
    refine Bounded.bind_tick_sub ?_ (by omega)
    cases hl : s.is_lent with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      refine Bounded.bind_sub (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue)
        (fun pair c1 h1 => ?_) (by omega)
      obtain ⟨slot, back⟩ := pair
      refine Bounded.bind_sub (Counted.memory.Slot.impl.octets.bounded slot)
        (fun oct c2 h2 => ?_) (by omega)
      refine Bounded.bind_sub (header_read_work_le oct) (fun o c3 h3 => ?_) (by omega)
      cases o with
      | none => exact Bounded.pure_le _ _
      | some seen =>
        refine Bounded.bind_sub (Counted.memory.Slot.room.bounded slot (Slice.len seen.octets))
          (fun pr c4 h4 => ?_) (by omega)
        obtain ⟨hs', hfit'⟩ :=
          hState.send_prep_inv s slot back oct seen pr c1 c2 c3 c4 hs hl hsz h1 h2 h3 h4
        exact (hState.pass_false_bound { s with queue := back (pr.2 pr.1), is_lent := false }
          hs' rfl hfit' hsz).mono (by omega)
  have hstep : steps ≤ 8256 +
      (128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000) :=
    Nat.le_trans (hsend.run_le (halone (recording driver)))
      (Nat.add_le_add_right (by cost_norm; omega) _)
  clear hsend
  have hleB : 8256 +
      (128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000) ≤
      innerBudgetOf pCoeff oCoeff cConst (slotsIn slots).length MTU.val n := by
    unfold innerBudgetOf; rw [← Nat.add_assoc 8256]
    have hmP := Nat.mul_le_mul_right n.ports hp
    have hmO := Nat.mul_le_mul_right (MTU.val + n.length) ho
    have hdist : 128 * (MTU.val + n.length) = 128 * MTU.val + 128 * n.length := Nat.mul_add _ _ _
    omega
  exact Nat.le_trans hstep (Nat.le_trans hleB (by
    unfold stepsOfWith; simpa [Nat.one_mul] using Nat.mul_le_mul_right
      (innerBudgetOf pCoeff oCoeff cConst (slotsIn slots).length MTU.val n)
      (Nat.mul_pos (Nat.succ_pos n.ports) (Nat.succ_pos (slotsIn slots).length))))

/-! ## 2. Amortized `serve`, `take_all`, and `poll` loop bounds -/

private theorem sendWaitingAmortizedStepCost_le : Counted.sendWaitingAmortizedStepCost 186 ≤ 200 := by
  unfold Counted.sendWaitingAmortizedStepCost; cost_norm; omega

private theorem send_own_work_inv (hPorts : Keeps portRoom portsIn)
    {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    {s : router.Router Ports Routes Slots R} (hs : RouterBaseInv portsIn slotsIn slots s)
    (hex : ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link) (port : Usize) :
    Bounded (Counted.router.Router.send_own portRoom routeRoom slotRoom rule (recording driver) s port)
      (1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost + K_own) := by
  unfold Counted.router.Router.send_own
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.table.Table.now_ms.bounded portRoom routeRoom s.table)
    (fun ms _ _ => ?_) (by omega)
  refine Bounded.bind_sub (Counted.table.Table.port_mut.bounded portRoom routeRoom s.table port)
    (fun pair c hr => ?_) (by omega)
  obtain ⟨o, back⟩ := pair
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used =>
    have hpm := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (some used, back)).mpr ⟨c, hr⟩
    have hlink := port_mut_some_link_inv portRoom routeRoom portsIn slotsIn slots hPorts hs hpm
    have hexu := port_mut_some_extra_inv portRoom routeRoom portsIn hPorts hex hpm
    exact Bounded.bind_sub (hPlaces.send_own_loop_work back ms s.table.now used hlink hexu)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem serve_amortized_inv
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    {s s' : router.Router Ports Routes Slots R} {port : Usize} {c : Nat}
    (hs : Inv s) (hlent : s.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.serve portRoom routeRoom slotRoom rule (recording driver)
      s port).run = ok (s', c)) :
    Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
    hState.pot s' ≤ hState.pot s ∧
    c + hState.pot s' ≤ hState.pot s + (400 * (slotsIn slots).length + K_own + 60) := by
  unfold Counted.router.Router.serve at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨o, back⟩, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 : c2 ≤ 8 := Nat.le_trans
    ((Counted.table.Table.port_mut.bounded portRoom routeRoom s.table port).run_le h2) (by cost_norm; omega)
  have hpmRaw := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table port (o, back)).mpr ⟨c2, h2⟩
  cases o with
  | none =>
    obtain ⟨rfl, hc3⟩ := pollRunPureInv h3
    have hst := hState.send_waiting_port_mut_step s port (back none) hs hlent hsz
      ⟨none, back, hpmRaw, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨hst.1, hlent, hst.2.1, hst.2.2, by omega⟩
  | some used =>
    obtain ⟨l, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
    have hc4 : c4 ≤ 4 := Nat.le_trans
      ((fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked.bounded
        placesMem used.link).run_le h4) (by cost_norm; omega)
    have hunb := (fictionet_layer_link.Counted.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked.erase
      placesMem used.link l).mpr ⟨c4, h4⟩
    have hst0 := hState.serve_unblocked_step s port (back (some { used with link := l })) hs hlent hsz
      ⟨used, back, l, hpmRaw, hunb, rfl⟩
    obtain ⟨s1, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hsw : Inv s1 ∧ s1.is_lent = false ∧ RouterSizedInv portsIn routesIn n s1 ∧
        hState.pot s1 ≤ hState.pot { s with table := back (some { used with link := l }) } ∧
        c6 + hState.pot s1 ≤ hState.pot { s with table := back (some { used with link := l }) } +
          (400 * (slotsIn slots).length + 30) := by
      unfold Counted.router.Router.send_waiting at h6
      obtain ⟨_, w0, w1, hw0, hw1, rfl⟩ := _root_.Counted.run_bind_inv_explicit h6
      have htw0 := pollRunTickInv hw0
      obtain ⟨⟨o1, b1⟩, w2, w3, hw2, hw3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hw1
      have htw2 : w2 ≤ 4 := Nat.le_trans
        ((Counted.table.Table.port_mut.bounded portRoom routeRoom _ port).run_le hw2) (by cost_norm; omega)
      have hpm1 := (Counted.table.Table.port_mut.erase portRoom routeRoom _ port (o1, b1)).mpr ⟨w2, hw2⟩
      obtain ⟨t1, w4, w5, hw4, hw5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hw3
      have ht1 : Inv { s with table := t1 } ∧
          RouterSizedInv portsIn routesIn n { s with table := t1 } ∧
          hState.pot { s with table := t1 } ≤ hState.pot { s with table := back (some { used with link := l }) } ∧
          w4 = 0 := by
        cases o1 with
        | none =>
          obtain ⟨rfl, hw4'⟩ := pollRunPureInv hw4
          have h := hState.send_waiting_port_mut_step { s with table := back (some { used with link := l }) }
            port (b1 none) hst0.1 hlent hst0.2.1 ⟨none, b1, hpm1, Or.inl ⟨rfl, rfl⟩⟩
          exact ⟨h.1, h.2.1, h.2.2, hw4'⟩
        | some u1 =>
          obtain ⟨rfl, hw4'⟩ := pollRunPureInv hw4
          have h := hState.send_waiting_port_mut_step { s with table := back (some { used with link := l }) }
            port _ hst0.1 hlent hst0.2.1 ⟨some u1, b1, hpm1, Or.inr ⟨u1, rfl, rfl⟩⟩
          exact ⟨h.1, h.2.1, h.2.2, hw4'⟩
      have hfor : ∀ s0 asked bOut sOut cf,
          Inv s0 → s0.is_lent = false → RouterSizedInv portsIn routesIn n s0 →
          (Counted.router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver)
            s0 port asked).run = ok ((bOut, sOut), cf) →
          Inv sOut ∧ sOut.is_lent = false ∧ RouterSizedInv portsIn routesIn n sOut ∧
          hState.pot sOut ≤ hState.pot s0 ∧
          cf + hState.pot sOut ≤ hState.pot s0 + (200 * (slotsIn slots).length + 12) := by
        intro s0 asked bOut sOut cf hs0 hl0 hsz0 hforRun
        unfold Counted.router.Router.send_waiting_for at hforRun
        obtain ⟨_, fa, fb, hfa, hfb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hforRun
        have hfa1 := pollRunTickInv hfa
        obtain ⟨next, fc, fd, hfc, hfd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hfb
        have hfc1 : fc ≤ 4 := Nat.le_trans
          ((Counted.queue.Queue.impl.first.bounded slotRoom s0.queue).run_le hfc) (by cost_norm; omega)
        have hfirst := validPlace_first_of_run driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hSlots (hInvBase _ hs0) hfc
        obtain ⟨hsO, hlO, hszO, hpO, hcL⟩ := send_waiting_for_loop_amortized_inv driver portRoom routeRoom slotRoom
          portsIn routesIn slotsIn slots rule hInvBase hPorts hSlots hState port asked next
          s0 sOut bOut 0#usize fd hs0 hl0 hsz0 hfirst hfd
        have h0v : (0#usize : Usize).val = 0 := rfl; rw [h0v, Nat.sub_zero] at hcL
        have hcL' : fd + hState.pot sOut ≤ hState.pot s0 + (slotsIn slots).length * 200 + 5 :=
          Nat.le_trans hcL (Nat.add_le_add (Nat.add_le_add_left
            (Nat.mul_le_mul_left _ sendWaitingAmortizedStepCost_le) _) (by cost_norm; omega))
        have hcm : (slotsIn slots).length * 200 = 200 * (slotsIn slots).length := Nat.mul_comm _ _
        clear hcL; exact ⟨hsO, hlO, hszO, hpO, by omega⟩
      obtain ⟨⟨bSw, sMid⟩, w6, w7, hw6, hw7, rfl⟩ := _root_.Counted.run_bind_inv_explicit hw5
      obtain ⟨hsM, hlM, hszM, hpM, hcw6⟩ := hfor { s with table := t1 } true bSw sMid w6 ht1.1 hlent ht1.2.1 hw6
      cases bSw with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hw7
        obtain ⟨rfl, hw7'⟩ := pollRunPureInv hw7
        exact ⟨hsM, hlM, hszM, Nat.le_trans hpM ht1.2.2.1, by omega⟩
      | true =>
        simp only [↓reduceIte] at hw7
        obtain ⟨⟨bSw2, s2⟩, w8, w9, hw8, hw9, rfl⟩ := _root_.Counted.run_bind_inv_explicit hw7
        obtain ⟨hs2, hl2, hsz2, hp2, hcw8⟩ := hfor sMid false bSw2 s2 w8 hsM hlM hszM hw8
        obtain ⟨rfl, hw9'⟩ := pollRunPureInv hw9
        exact ⟨hs2, hl2, hsz2, Nat.le_trans hp2 (Nat.le_trans hpM ht1.2.2.1), by omega⟩
    have hc7 : c7 ≤ 17 + K_own := Nat.le_trans
      ((send_own_work_inv driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hPlaces (hInvBase s1 hsw.1) (hInvExtra s1 hsw.1) port).run_le h7)
      (Nat.add_le_add_right (by cost_norm; omega) K_own)
    obtain ⟨hs', hl', hsz', hp'⟩ := hState.send_own_step s1 port s' c7 hsw.1 hsw.2.1 hsw.2.2.1 h7
    exact ⟨hs', hl', hsz', Nat.le_trans hp' (Nat.le_trans hsw.2.2.2.1 hst0.2.2), by omega⟩

private theorem take_all_amortized_inv
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hSlots : Keeps slotRoom slotsIn)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    {s s' : router.Router Ports Routes Slots R} {port : Usize} {c : Nat}
    (hs : Inv s) (hlent : s.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n s)
    (hframes : ∀ f ∈ (recordAt (portsIn s'.table.ports) port.val).1.drop
      (recordAt (portsIn s.table.ports) port.val).1.length, f.length ≤ n.length)
    (hrun : (Counted.router.Router.take_all portRoom routeRoom slotRoom rule (recording driver)
      s port).run = ok (s', c)) :
    Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
    Recording.PortsExtends (portsIn s.table.ports) (portsIn s'.table.ports) ∧
    c + hState.pot s' ≤ hState.pot s +
      (32 + (slotsIn slots).length * (1 + takeAmortizedCap n.ports n.routes (slotsIn slots).length MTU.val n.length)) := by
  have hloop : ∀ most taken hm (s0 s1 : router.Router Ports Routes Slots R) hm1 c0,
      Inv s0 → s0.is_lent = false → RouterSizedInv portsIn routesIn n s0 →
      (∀ f ∈ (recordAt (portsIn s1.table.ports) port.val).1.drop
        (recordAt (portsIn s0.table.ports) port.val).1.length, f.length ≤ n.length) →
      (Counted.router.Router.take_all_loop portRoom routeRoom slotRoom rule (recording driver)
        s0 port most taken hm).run = ok ((s1, hm1), c0) →
      Inv s1 ∧ s1.is_lent = false ∧ RouterSizedInv portsIn routesIn n s1 ∧
      c0 + hState.pot s1 ≤ hState.pot s0 +
        (most.val - taken.val) * (1 + takeAmortizedCap n.ports n.routes (slotsIn slots).length MTU.val n.length) := by
    intro most taken hm s0 s1 hm1 c0 hs0 hl0 hsz0 hfr hl
    generalize hk : most.val - taken.val = k
    induction k using Nat.strong_induction_on generalizing taken hm s0 s1 hm1 c0 with
    | _ k ih =>
      subst hk
      rw [Counted.router.Router.take_all_loop.eq_def] at hl
      by_cases hlt : taken < most
      · rw [ite_eq_left hlt] at hl
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next taken most (by scalar_tac)
        have hstep : most.val - taken.val = (most.val - nxt.val) + 1 := by scalar_tac
        obtain ⟨_, c0', c1', h0', h1', rfl⟩ := _root_.Counted.run_bind_inv_explicit hl
        have hc0' := pollRunTickInv h0'
        cases hm with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1'
          obtain ⟨heq, hc1'⟩ := pollRunPureInv h1'; obtain ⟨rfl, _⟩ := Prod.mk.inj heq
          rw [hstep, Nat.add_mul, Nat.one_mul]; exact ⟨hs0, hl0, hsz0, by omega⟩
        | true =>
          simp only [↓reduceIte] at h1'
          obtain ⟨⟨hmA, sA⟩, cA, c2', hA, h2', rfl⟩ := _root_.Counted.run_bind_inv_explicit h1'
          obtain ⟨tk1, c3', c4', h3', h4', rfl⟩ := _root_.Counted.run_bind_inv_explicit h2'
          obtain ⟨htk1eq, hc3'⟩ := pollRunLiftInv h3'
          obtain rfl := Library.ok_inj (hnxt.symm.trans htk1eq)
          have heA := hState.take_extends s0 port hmA sA cA hA
          have heRem := (_root_.Counted.okThen_iff _ _).mp
            (Recording.take_all_loop_extends portRoom routeRoom slotRoom rule driver portsIn hRec port most sA nxt hmA)
            (s1, hm1) ((Counted.router.Router.take_all_loop.erase portRoom routeRoom slotRoom rule
              (recording driver) sA port most nxt hmA (s1, hm1)).mpr ⟨c4', h4'⟩)
          have hfrA := came_drop_of_extends (Recording.PortsExtends.refl _) heA heRem hfr
          have hfrRem := came_drop_of_extends heA heRem (Recording.PortsExtends.refl _) hfr
          obtain ⟨hsA, hlA, hszA, hcA⟩ := hState.take_step s0 port hmA sA cA hs0 hl0 hsz0 hfrA hA
          obtain ⟨hs1, hl1, hsz1, hc4'⟩ :=
            ih (most.val - nxt.val) (by omega) nxt hmA sA s1 hm1 c4' hsA hlA hszA hfrRem h4' rfl
          rw [hstep, Nat.add_mul, Nat.one_mul]; exact ⟨hs1, hl1, hsz1, by omega⟩
      · rw [ite_eq_right hlt] at hl
        obtain ⟨heq, hc0⟩ := pollRunPureInv hl; obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        exact ⟨hs0, hl0, hsz0, by omega⟩
  have heAll := Recording.take_all_extends portRoom routeRoom slotRoom rule driver portsIn hRec
    ((Counted.router.Router.take_all.erase portRoom routeRoom slotRoom rule (recording driver) s port s').mpr ⟨c, hrun⟩)
  unfold Counted.router.Router.take_all at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨most, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.len.bounded slotRoom s.queue).run_le h2
  have hmost := queue_len_val_of_inv slotRoom portsIn slotsIn slots hSlots (hInvBase s hs) h2
  obtain ⟨⟨s1, hm⟩, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  obtain ⟨⟨o, back⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hc6 := (Counted.table.Table.port_mut.bounded portRoom routeRoom s1.table port).run_le h6
  have hpmRaw := (Counted.table.Table.port_mut.erase portRoom routeRoom s1.table port (o, back)).mpr ⟨c6, h6⟩
  have heLoop := (_root_.Counted.okThen_iff _ _).mp
    (Recording.take_all_loop_extends portRoom routeRoom slotRoom rule driver portsIn hRec port most s 0#usize true)
    (s1, hm) ((Counted.router.Router.take_all_loop.erase portRoom routeRoom slotRoom rule
      (recording driver) s port most 0#usize true (s1, hm)).mpr ⟨c4, h4⟩)
  have hTail : Inv s' ∧ s'.is_lent = false ∧ RouterSizedInv portsIn routesIn n s' ∧
      Recording.PortsExtends (portsIn s1.table.ports) (portsIn s'.table.ports) ∧
      (∀ (hs1 : Inv s1) (hl1 : s1.is_lent = false) (hsz1 : RouterSizedInv portsIn routesIn n s1),
        hState.pot s' ≤ hState.pot s1) ∧ c7 = 0 := by
    have hfrL : ∀ f ∈ (recordAt (portsIn s1.table.ports) port.val).1.drop
        (recordAt (portsIn s.table.ports) port.val).1.length, f.length ≤ n.length := by
      cases o with
      | none =>
        obtain ⟨rfl, _⟩ := pollRunPureInv h7
        exact came_drop_of_extends (Recording.PortsExtends.refl _) heLoop
          (hState.take_all_port_mut_extends s1 port (back none) ⟨none, back, hpmRaw, Or.inl ⟨rfl, rfl⟩⟩) hframes
      | some used =>
        obtain ⟨rfl, _⟩ := pollRunPureInv h7
        exact came_drop_of_extends (Recording.PortsExtends.refl _) heLoop
          (hState.take_all_port_mut_extends s1 port _ ⟨some used, back, hpmRaw, Or.inr ⟨used, hm, rfl, rfl⟩⟩) hframes
    obtain ⟨hs1, hl1, hsz1, _⟩ := hloop most 0#usize true s s1 hm c4 hs hlent hsz hfrL h4
    cases o with
    | none =>
      obtain ⟨rfl, hc7⟩ := pollRunPureInv h7
      have hst := hState.take_all_port_mut_step s1 port (back none) hs1 hl1 hsz1 ⟨none, back, hpmRaw, Or.inl ⟨rfl, rfl⟩⟩
      exact ⟨hst.1, hl1, hst.2.1,
        hState.take_all_port_mut_extends s1 port (back none) ⟨none, back, hpmRaw, Or.inl ⟨rfl, rfl⟩⟩,
        fun _ _ _ => hst.2.2, hc7⟩
    | some used =>
      obtain ⟨rfl, hc7⟩ := pollRunPureInv h7
      have hst := hState.take_all_port_mut_step s1 port _ hs1 hl1 hsz1 ⟨some used, back, hpmRaw, Or.inr ⟨used, hm, rfl, rfl⟩⟩
      exact ⟨hst.1, hl1, hst.2.1,
        hState.take_all_port_mut_extends s1 port _ ⟨some used, back, hpmRaw, Or.inr ⟨used, hm, rfl, rfl⟩⟩,
        fun _ _ _ => hst.2.2, hc7⟩
  have hfrLoop := came_drop_of_extends (Recording.PortsExtends.refl _) heLoop hTail.2.2.2.1 hframes
  obtain ⟨hs1, hl1, hsz1, hc4⟩ := hloop most 0#usize true s s1 hm c4 hs hlent hsz hfrLoop h4
  have h0v : (0#usize : Usize).val = 0 := rfl
  rw [h0v, Nat.sub_zero, hmost] at hc4
  have hfix : 1 + Counted.queue.Queue.len.cost + Counted.table.Table.port_mut.cost ≤ 32 := by cost_norm; omega
  have hpotTail := hTail.2.2.2.2.1 hs1 hl1 hsz1
  exact ⟨hTail.1, hTail.2.1, hTail.2.2.1, heAll, by omega⟩

private theorem poll_loop0_amortized
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    (ports port : Usize) (s after : router.Router Ports Routes Slots R) (c : Nat)
    (hs : Inv s) (hlent : s.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.poll_loop0 portRoom routeRoom slotRoom rule (recording driver)
      s ports port).run = ok (after, c)) :
    Inv after ∧ after.is_lent = false ∧ RouterSizedInv portsIn routesIn n after ∧
    Recording.PortsExtends (portsIn s.table.ports) (portsIn after.table.ports) ∧
    c + hState.asked after * failCap n.ports n.routes (slotsIn slots).length MTU.val ≤
      hState.asked s * failCap n.ports n.routes (slotsIn slots).length MTU.val +
        (ports.val - port.val) * (1 + (896 * (slotsIn slots).length + K_pull_total + K_pull_exit + 5550)) := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing port s after c with
  | _ k ih =>
    subst hk
    rw [Counted.router.Router.poll_loop0.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port ports (by scalar_tac)
      have hstep : ports.val - port.val = (ports.val - nxt.val) + 1 := by scalar_tac
      obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc0 := pollRunTickInv h0
      obtain ⟨s1, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
      obtain ⟨p1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
      obtain ⟨hp1eq, hc4⟩ := pollRunLiftInv h4
      obtain rfl := Library.ok_inj (hnxt.symm.trans hp1eq)
      obtain ⟨hs1, hl1, hsz1, _, hc2⟩ := run_timers_amortized_inv driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hInvBase hInvExtra hPorts hSlots hPlaces hState hs hlent hsz h2
      have he1 := hState.run_timers_extends s port s1 c2 h2
      obtain ⟨ha, hla, hsza, he2, hc5⟩ :=
        ih (ports.val - nxt.val) (by omega) nxt s1 after c5 hs1 hl1 hsz1 h5 rfl
      refine ⟨ha, hla, hsza, he1.trans he2, ?_⟩
      rw [hstep, Nat.add_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hlt] at hrun
      obtain ⟨rfl, rfl⟩ := pollRunPureInv hrun
      exact ⟨hs, hlent, hsz, Recording.PortsExtends.refl _, by omega⟩

private theorem poll_loop1_amortized
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hSlots : Keeps slotRoom slotsIn)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    (psStart psEnd : List (Port (Recorded D)))
    (ports port : Usize) (s after : router.Router Ports Routes Slots R) (c : Nat)
    (hs : Inv s) (hlent : s.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n s)
    (hExtL : Recording.PortsExtends psStart (portsIn s.table.ports))
    (hExtR : Recording.PortsExtends (portsIn after.table.ports) psEnd)
    (hall : ∀ p, ∀ f ∈ (recordAt psEnd p).1.drop (recordAt psStart p).1.length, f.length ≤ n.length)
    (hrun : (Counted.router.Router.poll_loop1 portRoom routeRoom slotRoom rule (recording driver)
      s ports port).run = ok (after, c)) :
    Inv after ∧ after.is_lent = false ∧ RouterSizedInv portsIn routesIn n after ∧
    c + hState.pot after ≤ hState.pot s +
      (ports.val - port.val) * (1 + (32 + (slotsIn slots).length *
        (1 + takeAmortizedCap n.ports n.routes (slotsIn slots).length MTU.val n.length))) := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing port s after c with
  | _ k ih =>
    subst hk
    rw [Counted.router.Router.poll_loop1.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port ports (by scalar_tac)
      have hstep : ports.val - port.val = (ports.val - nxt.val) + 1 := by scalar_tac
      obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc0 := pollRunTickInv h0
      obtain ⟨s1, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
      obtain ⟨p1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
      obtain ⟨hp1eq, hc4⟩ := pollRunLiftInv h4
      obtain rfl := Library.ok_inj (hnxt.symm.trans hp1eq)
      have he1 := Recording.take_all_extends portRoom routeRoom slotRoom rule driver portsIn hRec
        ((Counted.router.Router.take_all.erase portRoom routeRoom slotRoom rule (recording driver) s port s1).mpr ⟨c2, h2⟩)
      have heRem := (_root_.Counted.okThen_iff _ _).mp
        (Recording.poll_loop1_extends portRoom routeRoom slotRoom rule driver portsIn hRec ports s1 nxt)
        after ((Counted.router.Router.poll_loop1.erase portRoom routeRoom slotRoom rule
          (recording driver) s1 ports nxt after).mpr ⟨c5, h5⟩)
      have hfr1 := came_drop_of_extends hExtL he1 (heRem.trans hExtR) (hall port.val)
      obtain ⟨hs1, hl1, hsz1, _, hc2⟩ := take_all_amortized_inv driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hInvBase hSlots hRec hState hs hlent hsz hfr1 h2
      obtain ⟨ha, hla, hsza, hc5⟩ := ih (ports.val - nxt.val) (by omega) nxt s1 after c5
        hs1 hl1 hsz1 (hExtL.trans he1) hExtR h5 rfl
      refine ⟨ha, hla, hsza, ?_⟩
      rw [hstep, Nat.add_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hlt] at hrun
      obtain ⟨rfl, rfl⟩ := pollRunPureInv hrun
      exact ⟨hs, hlent, hsz, by omega⟩

private theorem poll_loop2_amortized
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {K_pull_total K_pull_exit K_own : Nat}
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    {K_pot_c : Nat} {n : Sizes}
    (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    (ports port : Usize) (s after : router.Router Ports Routes Slots R) (c : Nat)
    (hs : Inv s) (hlent : s.is_lent = false) (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver)
      s ports port).run = ok (after, c)) :
    c + hState.pot after ≤ hState.pot s +
      (ports.val - port.val) * (1 + (400 * (slotsIn slots).length + K_own + 60)) := by
  generalize hk : ports.val - port.val = k
  induction k using Nat.strong_induction_on generalizing port s after c with
  | _ k ih =>
    subst hk
    rw [Counted.router.Router.poll_loop2.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port ports (by scalar_tac)
      have hstep : ports.val - port.val = (ports.val - nxt.val) + 1 := by scalar_tac
      obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
      have hc0 := pollRunTickInv h0
      obtain ⟨s1, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
      obtain ⟨p1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
      obtain ⟨hp1eq, hc4⟩ := pollRunLiftInv h4
      obtain rfl := Library.ok_inj (hnxt.symm.trans hp1eq)
      obtain ⟨hs1, hl1, hsz1, _, hc2⟩ := serve_amortized_inv driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hInvBase hInvExtra hPorts hSlots hPlaces hState hs hlent hsz h2
      have hc5 := ih (ports.val - nxt.val) (by omega) nxt s1 after c5 hs1 hl1 hsz1 h5 rfl
      rw [hstep, Nat.add_mul, Nat.one_mul]; omega
    · rw [ite_eq_right hlt] at hrun
      obtain ⟨rfl, rfl⟩ := pollRunPureInv hrun
      omega

/-! ## 3. Discharging `Router::poll` and assembling `RemainingStepBounds` -/

/-- What a poll spends on one port stays below the port's share of the budget, but for a constant that the rows of
eleven ports pay. -/
private theorem portShare_le {pCoeff oCoeff cConst K_pull_total K_pull_exit K_own S mtu : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hK : K_pull_total + K_pull_exit + K_own + 161147 ≤ 3 * cConst + 41000) (hS : 2 ≤ S) :
    (1 + (896 * S + K_pull_total + K_pull_exit + 5550)) +
      (1 + (32 + S * (1 + takeAmortizedCap n.ports n.routes S mtu n.length))) +
      (1 + (400 * S + K_own + 60)) + 4096 * n.ports ≤
        (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n + 41000 := by
  have hmP : 4096 * n.ports ≤ pCoeff * n.ports := Nat.mul_le_mul_right n.ports hp
  have hmO : 128 * (mtu + n.length) ≤ oCoeff * (mtu + n.length) := Nat.mul_le_mul_right (mtu + n.length) ho
  have hdistO : 128 * (mtu + n.length) = 128 * mtu + 128 * n.length := Nat.mul_add _ _ _
  set B0 := 1024 * S + pCoeff * n.ports + 128 * n.routes + oCoeff * (mtu + n.length)
  set B := innerBudgetOf pCoeff oCoeff cConst S mtu n
  have hBeq : B = B0 + cConst := rfl
  have hSquad : 880 * S + 1296 ≤ 1024 * S + 1024 := by omega
  have hSlin : S * (880 * S) + 1296 * S ≤ (S + 1) * (1024 * S) := by
    have h1 : S * (880 * S) + 1296 * S = S * (880 * S + 1296) := by rw [Nat.mul_add, Nat.mul_comm 1296 S]
    have h2 : (S + 1) * (1024 * S) = S * (1024 * S + 1024) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm 1024 S]
    rw [h1, h2]; exact Nat.mul_le_mul_left S hSquad
  have hRestB0 : S * (4096 * n.ports + 126 * n.routes + 124 * mtu + 128 * n.length) + 4096 * n.ports ≤
      (S + 1) * (pCoeff * n.ports + 128 * n.routes + oCoeff * (mtu + n.length)) := by
    rw [Nat.add_mul S 1, Nat.one_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left S ?_) ?_ <;> omega
  have hSB0 : S * (880 * S + 4096 * n.ports + 126 * n.routes + 124 * mtu + 128 * n.length) +
      1296 * S + 4096 * n.ports ≤ (S + 1) * B0 := by
    have hB0d : (S + 1) * B0 =
        (S + 1) * (1024 * S) + (S + 1) * (pCoeff * n.ports + 128 * n.routes + oCoeff * (mtu + n.length)) := by
      dsimp only [B0]; rw [← Nat.mul_add]; congr 1; omega
    rw [hB0d, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have hre : S * (4096 * n.ports) + S * (126 * n.routes) + S * (124 * mtu) + S * (128 * n.length) =
        S * (4096 * n.ports + 126 * n.routes + 124 * mtu + 128 * n.length) := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  have hSC : S * 77751 + (K_pull_total + K_pull_exit + K_own + 5645) ≤ (S + 1) * cConst + 41000 := by
    have hTail : (S - 2) * 77751 ≤ (S - 2) * cConst := Nat.mul_le_mul_left (S - 2) (by omega)
    have hMul1 : S * 77751 = (S - 2) * 77751 + 2 * 77751 := by rw [← Nat.add_mul]; congr 1; omega
    have hMul2 : (S + 1) * cConst = (S - 2) * cConst + 3 * cConst := by rw [← Nat.add_mul]; congr 1; omega
    have hconst : 2 * 77751 + (K_pull_total + K_pull_exit + K_own + 5645) ≤ 3 * cConst + 41000 := by
      rw [Nat.add_comm (2 * 77751), Nat.add_assoc (K_pull_total + K_pull_exit + K_own),
        show 5645 + 2 * 77751 = 161147 from rfl]; exact hK
    rw [hMul1, hMul2, Nat.add_assoc, Nat.add_assoc _ (3 * cConst)]; exact Nat.add_le_add hTail hconst
  have hSsplit : 896 * S + S * (1 + takeAmortizedCap n.ports n.routes S mtu n.length) + 400 * S =
      S * (880 * S + 4096 * n.ports + 126 * n.routes + 124 * mtu + 128 * n.length) +
      1296 * S + S * 77751 := by
    have hcomm1 : 896 * S + 400 * S = 1296 * S := by omega
    have hdist : S * (1 + takeAmortizedCap n.ports n.routes S mtu n.length) =
        S * (880 * S + 4096 * n.ports + 126 * n.routes + 124 * mtu + 128 * n.length) + S * 77751 := by
      rw [← Nat.mul_add]; apply congrArg (S * ·); unfold takeAmortizedCap
      rw [Nat.add_comm 1, Nat.add_assoc (880 * S + 4096 * n.ports + 126 * n.routes + 124 * mtu + 128 * n.length)]
    omega
  have hBsplit : (S + 1) * B = (S + 1) * B0 + (S + 1) * cConst := by rw [hBeq, Nat.mul_add]
  rw [← Nat.add_assoc 1 (896 * S + K_pull_total + K_pull_exit)]; omega

/-- What is over the budget of each port is a constant, and the rows of eleven ports pay it. -/
private theorem shares_le {ports count share budget : Nat} (few : ports ≤ count) (each : share + 4096 * count ≤ budget + 41000) :
    ports * share ≤ count * budget + 103000 := by
  have shares := Nat.mul_le_mul_left count each
  rw [Nat.mul_add, Nat.mul_add] at shares
  have constant : count * 41000 ≤ count * (4096 * count) + 103000 := by
    by_cases many : 11 ≤ count
    · exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right _ _)
    · interval_cases count <;> decide
  have := Nat.mul_le_mul_right share few
  omega

/-- What a poll spends on its ports stays below their share of the budget, but for a constant. -/
private theorem portShares_le {pCoeff oCoeff cConst K_pull_total K_pull_exit K_own S mtu ports : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hK : K_pull_total + K_pull_exit + K_own + 161147 ≤ 3 * cConst + 41000) (hS : 2 ≤ S) (few : ports ≤ n.ports) :
    ports * (1 + (896 * S + K_pull_total + K_pull_exit + 5550)) +
      ports * (1 + (32 + S * (1 + takeAmortizedCap n.ports n.routes S mtu n.length))) +
      ports * (1 + (400 * S + K_own + 60)) ≤
        n.ports * ((S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) + 103000 := by
  rw [← Nat.mul_add, ← Nat.mul_add]
  exact shares_le few (portShare_le hp ho hc hK hS)

/-- What a poll spends before it looks at its ports: on a frame read before, and on the frames whose time is over. -/
private theorem opening_work_le (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn) {n : Sizes} {s s1 s2 : router.Router Ports Routes Slots R} {now : Instant} {cFr cAdv : Nat}
    (hBase : RouterBaseInv portsIn slotsIn slots s) (hsz : RouterSizedInv portsIn routesIn n s)
    (hFr : (Counted.router.Router.free_read portRoom routeRoom slotRoom rule (recording driver)
      { s with is_lent := false }).run = ok (s1, cFr))
    (hAdv : (Counted.router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s1 now).run = ok (s2, cAdv)) :
    s1.table = s.table ∧ cFr ≤ 30 ∧
      cAdv ≤ 128 + 16 * n.routes + (slotsIn slots).length * (4224 + 32 * n.routes + 512 * n.ports) := by
  have hcFr : cFr ≤ 30 :=
    Nat.le_trans ((Counted.router.Router.free_read.bounded portRoom routeRoom slotRoom rule
      (recording driver) { s with is_lent := false }).run_le hFr) (by cost_norm; omega)
  have hFrNat := (Counted.router.Router.free_read.erase portRoom routeRoom slotRoom rule
    (recording driver) { s with is_lent := false } s1).mpr ⟨cFr, hFr⟩
  have table : s1.table = s.table := by
    unfold router.Router.free_read at hFrNat
    dsimp only at hFrNat
    cases hr : s.read_by_net with
    | none => rw [hr] at hFrNat; obtain rfl := Library.ok_inj hFrNat; rfl
    | some _ =>
      rw [hr] at hFrNat
      obtain ⟨_, _, hgb⟩ := Library.bind_ok_inv hFrNat
      obtain rfl := Library.ok_inj hgb; rfl
  have hq0 : QStateInv portsIn routesIn slotsIn (portsIn s.table.ports).length
      (routesIn s.table.routes).length (slotsIn slots).length { s with is_lent := false } :=
    ⟨rfl, rfl, hBase.slots_len, by
      obtain ⟨w, f, hv, hfit⟩ := hBase.queue_valid
      exact ⟨w, f, hv, ⟨hfit.waiting_fit, hfit.read_fit, fun h => by cases h⟩⟩⟩
  obtain ⟨s1', hFr', hq1⟩ := free_read_qinv driver portRoom routeRoom slotRoom portsIn routesIn
    slotsIn slots rule hSlots hq0
  obtain rfl := Library.ok_inj (hFrNat.symm.trans hFr')
  refine ⟨table, hcFr, ?_⟩
  have hcAdv0 := (advance_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hRoutes hSlots (fun t o m a h1 h2 => h1 ▸ h2 ▸ table_way_work hPorts hRoutes t o m a)
    s1 now hq1).run_le hAdv
  have hba := advanceBound_le (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length
  have hSadv := Nat.mul_le_mul_left (slotsIn slots).length
    (show 4224 + 32 * (routesIn s.table.routes).length + 512 * (portsIn s.table.ports).length ≤
      4224 + 32 * n.routes + 512 * n.ports by have := hsz.1; have := hsz.2.1; omega)
  have := hsz.2.1; omega

/-- The parts of a poll's work stay within the budget: what it spends first, and in its three walks over the ports, where the
slots asked for and the room left carry work from one walk to the next. -/
private theorem pollParts_le {pCoeff oCoeff cConst K_pull_total K_pull_exit K_own K_pot_c S mtu ports : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst) (hPotC : 75000 + K_pot_c ≤ cConst)
    (hK : K_pull_total + K_pull_exit + K_own + 161147 ≤ 3 * cConst + 41000) (hS2 : 2 ≤ S) (hportsLe : ports ≤ n.ports)
    {cTick cFr cAdv cSp cL0 cL1 cL2 asked pot pot' : Nat} (askedLe : asked ≤ S) (potLe : pot ≤ S * (96 * mtu + K_pot_c))
    (hcTick : cTick = 1) (hcFr : cFr ≤ 30)
    (hcAdv : cAdv ≤ 128 + 16 * n.routes + S * (4224 + 32 * n.routes + 512 * n.ports)) (hcSp : cSp = 1)
    (hcL0 : cL0 ≤ asked * failCap n.ports n.routes S mtu + ports * (1 + (896 * S + K_pull_total + K_pull_exit + 5550)))
    (hcL1 : cL1 + pot' ≤ pot + ports * (1 + (32 + S * (1 + takeAmortizedCap n.ports n.routes S mtu n.length))))
    (hcL2 : cL2 ≤ pot' + ports * (1 + (400 * S + K_own + 60))) :
    cTick + (cFr + (cAdv + (cSp + (cL0 + (cL1 + cL2))))) ≤ stepsOfWith pCoeff oCoeff cConst S mtu n := by
  have hHalf2 := portShares_le (K_pull_total := K_pull_total) (K_pull_exit := K_pull_exit) (K_own := K_own) (mtu := mtu)
    hp ho hc hK hS2 hportsLe
  have hTotal : (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n +
      n.ports * ((S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) = stepsOfWith pCoeff oCoeff cConst S mtu n := by
    unfold stepsOfWith
    rw [Nat.mul_assoc (n.ports + 1), Nat.add_mul n.ports 1, Nat.one_mul, Nat.add_comm]
  set B := innerBudgetOf pCoeff oCoeff cConst S mtu n
  have hmP : 4096 * n.ports ≤ pCoeff * n.ports := Nat.mul_le_mul_right n.ports hp
  have hmO : 128 * (mtu + n.length) ≤ oCoeff * (mtu + n.length) :=
    Nat.mul_le_mul_right (mtu + n.length) ho
  have hdistO : 128 * (mtu + n.length) = 128 * mtu + 128 * n.length := Nat.mul_add _ _ _
  have hB1 : 160 + 16 * n.routes + 103000 ≤ B := by dsimp only [B, innerBudgetOf]; omega
  have hSB2 : S * (4224 + 32 * n.routes + 512 * n.ports) +
      S * failCap n.ports n.routes S mtu + S * (96 * mtu + K_pot_c) ≤ S * B := by
    rw [← Nat.mul_add, ← Nat.mul_add]; refine Nat.mul_le_mul_left S ?_
    unfold failCap; dsimp only [B, innerBudgetOf]; rw [← Nat.add_assoc (4224 + 32 * n.routes + 512 * n.ports)]; omega
  have hHalf1 : cTick + cFr + cAdv + cSp +
      asked * failCap n.ports n.routes S mtu + pot + 103000 ≤ (S + 1) * B := by
    have hAskS : asked * failCap n.ports n.routes S mtu ≤ S * failCap n.ports n.routes S mtu :=
      Nat.mul_le_mul_right _ askedLe
    have hPotS : pot ≤ S * (96 * mtu + K_pot_c) := potLe
    have hSB : (S + 1) * B = S * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- Full `Router::poll` step bound against `stepsOfWith pCoeff oCoeff cConst`
at `(4096, 128, 131072)` or higher, using `2 ≤ slots` from `Queue.Valid`. -/
theorem poll_work_le_stepsOfWith
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    {pCoeff oCoeff cConst K_pull_total K_pull_exit K_own K_pot_c : Nat}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hPotC : 75000 + K_pot_c ≤ cConst)
    (hK : K_pull_total + K_pull_exit + K_own + 161147 ≤ 3 * cConst + 41000)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    {n : Sizes} (hState : PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n)
    {s after : router.Router Ports Routes Slots R} {now : Instant} {steps : Nat}
    (hs : Inv s) (hsz : RouterSizedInv portsIn routesIn n s)
    (hrun : (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
      ok (after, steps))
    (hpassed : ∃ came went : Nat → List Octets,
      (∀ p, recordAt (portsIn after.table.ports) p =
        ((recordAt (portsIn s.table.ports) p).1 ++ came p,
         (recordAt (portsIn s.table.ports) p).2 ++ went p)) ∧
      (∀ p frame, frame ∈ came p → frame.length ≤ n.length)) :
    steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n := by
  obtain ⟨came, _, hpassEq, hframeLe⟩ := hpassed
  have hallFrames : ∀ p, ∀ f ∈ (recordAt (portsIn after.table.ports) p).1.drop
      (recordAt (portsIn s.table.ports) p).1.length, f.length ≤ n.length := by
    intro p f hf
    have hp1 : (recordAt (portsIn after.table.ports) p).1 = (recordAt (portsIn s.table.ports) p).1 ++ came p :=
      congrArg Prod.fst (hpassEq p)
    rw [hp1, List.drop_left] at hf
    exact hframeLe p f hf
  have hBase := hInvBase s hs
  have hS2 : 2 ≤ (slotsIn slots).length := by
    obtain ⟨_, _, hv, _⟩ := hBase.queue_valid
    rw [← hBase.slots_len]; exact hv.len_ge_two
  unfold Counted.router.Router.poll at hrun
  obtain ⟨_, cTick, c1, hTick, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hcTick := pollRunTickInv hTick
  obtain ⟨s1, cFr, c2, hFr, h2, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  obtain ⟨s2, cAdv, c3, hAdv, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h2
  obtain ⟨hs1Tab, hcFr, hcAdv⟩ := opening_work_le driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hRoutes hSlots hBase hsz hFr hAdv
  have hAdvNat := (Counted.router.Router.advance.erase portRoom routeRoom slotRoom rule
    (recording driver) s1 now s2).mpr ⟨cAdv, hAdv⟩
  have hExtAdv := Recording.advance_extends portRoom routeRoom slotRoom rule driver portsIn hRec hAdvNat
  obtain ⟨hs2, hl2, hsz2⟩ := hState.free_read_advance_inv s now s1 s2 cFr cAdv hs hsz hFr hAdv
  obtain ⟨sp, cSp, c4, hSp, h4, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  obtain ⟨hSpOk, hcSp⟩ := pollRunStorageInv hSp
  obtain ⟨sp0, hsp0, _, hsp0Len, _⟩ := Room.all_spec hPorts s2.table.ports
  obtain rfl := Library.ok_inj (hSpOk.symm.trans hsp0)
  have hportsLe : (Slice.len sp).val ≤ n.ports := by rw [Slice.len_val, hsp0Len]; exact hsz2.1
  obtain ⟨s3, cL0, c5, hL0, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h4
  obtain ⟨s4, cL1, cL2, hL1, hL2, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hExtL2 := (_root_.Counted.okThen_iff _ _).mp
    (Recording.poll_loop2_extends portRoom routeRoom slotRoom rule driver portsIn hRec (Slice.len sp) s4 0#usize)
    after ((Counted.router.Router.poll_loop2.erase portRoom routeRoom slotRoom rule
      (recording driver) s4 (Slice.len sp) 0#usize after).mpr ⟨cL2, hL2⟩)
  obtain ⟨hs3, hl3, hsz3, hExtL0, hcL0⟩ := poll_loop0_amortized driver portRoom routeRoom slotRoom
    portsIn routesIn slotsIn slots rule hInvBase hInvExtra hPorts hSlots hPlaces hState (Slice.len sp) 0#usize
    s2 s3 cL0 hs2 hl2 hsz2 hL0
  have hExtLeft : Recording.PortsExtends (portsIn s.table.ports) (portsIn s3.table.ports) := by
    rw [← hs1Tab]; exact hExtAdv.trans hExtL0
  obtain ⟨hs4, hl4, hsz4, hcL1⟩ := poll_loop1_amortized driver portRoom routeRoom slotRoom
    portsIn routesIn slotsIn slots rule hInvBase hSlots hRec hState
    (portsIn s.table.ports) (portsIn after.table.ports)
    (Slice.len sp) 0#usize s3 s4 cL1 hs3 hl3 hsz3 hExtLeft hExtL2 hallFrames hL1
  have hcL2 := poll_loop2_amortized driver portRoom routeRoom slotRoom
    portsIn routesIn slotsIn slots rule hInvBase hInvExtra hPorts hSlots hPlaces hState
    (Slice.len sp) 0#usize s4 after cL2 hs4 hl4 hsz4 hL2
  have h0v : (0#usize : Usize).val = 0 := rfl
  rw [h0v, Nat.sub_zero] at hcL0 hcL1 hcL2
  exact pollParts_le hp ho hc hPotC hK hS2 hportsLe (hState.asked_le s2 hs2) (hState.pot_le s3 hs3) hcTick hcFr hcAdv hcSp
    ((Nat.le_add_right _ _).trans hcL0) hcL1 ((Nat.le_add_right _ _).trans hcL2)

/-- Assembles all twelve arms of `RemainingStepBounds` at `stepsOfWith pCoeff oCoeff cConst`
over any reachable invariant `Inv` implying `RouterBaseInv`. -/
theorem remainingStepBounds_of_contracts
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    {pCoeff oCoeff cConst KportNew Kset K_pull_total K_pull_exit K_own K_pot_c : Nat}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hKp : KportNew + 128 ≤ cConst) (hKs : Kset + 128 ≤ cConst)
    (hPotC : 75000 + K_pot_c ≤ cConst)
    (hK : K_pull_total + K_pull_exit + K_own + 161147 ≤ 3 * cConst + 41000)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hSimplePlaces : SimplePlacesContract driver KportNew Kset)
    (hPollPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hState : ∀ n, PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n) :
    RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      pCoeff oCoeff cConst Inv (RouterSizedInv portsIn routesIn) :=
  remainingStepBounds_of_poll_send driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hp ho hc hKp hKs hPorts hRoutes hSlots hSimplePlaces
    (table_way_work hPorts hRoutes)
    hInvBase
    (fun {_ _ _ _ n} hs hsz hrun hpassed =>
      poll_work_le_stepsOfWith driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hInvBase hInvExtra hp ho hc hPotC hK hPorts hRoutes hSlots hPollPlaces hRec (hState n) hs hsz hrun hpassed)
    (fun {_ _ _ n} hs hsz halone =>
      send_work_le_stepsOfWith driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hp ho hc (hState n) hs hsz halone)

/-- Assembles all twelve arms of `RemainingStepBounds` at the default `RouterAccept.stepsOf`
budget (`4096 * n.ports + 128 * (n.routes + mtu + n.length) + 131072`), giving
`run_timers` + `send_own_loop` up to `273,000` ticks per port and per-slot
potential overhead up to `55,000` ticks. -/
theorem remainingStepBounds_default
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hInvExtra : ∀ s, Inv s → ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    {KportNew Kset K_pull_total K_pull_exit K_own K_pot_c : Nat}
    (hKp : KportNew + 128 ≤ 131072) (hKs : Kset + 128 ≤ 131072)
    (hPotC : K_pot_c ≤ 55000)
    (hK : K_pull_total + K_pull_exit + K_own ≤ 273000)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hSimplePlaces : SimplePlacesContract driver KportNew Kset)
    (hPollPlaces : PlacesPollWorkContract (Ports := Ports) (Routes := Routes) driver
      K_pull_total K_pull_exit K_own)
    (hRec : Recording.RecordingTableContract portRoom routeRoom portsIn)
    (hState : ∀ n, PollSendStateContract driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule Inv K_pot_c n) :
    RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      4096 128 131072 Inv (RouterSizedInv portsIn routesIn) :=
  remainingStepBounds_of_contracts driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hInvBase hInvExtra (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hKp hKs (by omega) (by omega)
    hPorts hRoutes hSlots hSimplePlaces hPollPlaces hRec hState

end PollSendBridge

end RouterProofs.Top
