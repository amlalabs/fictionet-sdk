import RouterProofs.Top.GluePollPass
import RouterProofs.Top.BridgePollInv

/-! # Amortized `leave(..., true)` and `pass(..., true)` step bounds

Provides:
- `glue_pass_true_amortized`: family- and outcome-aware amortized bound for
  `Router::pass(..., true)` under `gluePot`, using `answer_echo_len_b0` and
  plain-IPv4/non-IPv4 `pass_made` / `send_made`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section GluePassTrue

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

private def leaveNeedsHop : rules.Origin → rules.Hop → Bool
  | .Port _, .Port _ _ => true
  | _, _ => false

private theorem leaveNeedsHop_host (o : rules.Origin) : leaveNeedsHop o .Host = false := by
  cases o <;> rfl

private theorem glue_go_a_hop_waitingSum (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {from_ : rules.Origin} {hop : rules.Hop}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hgh : router.Router.go_a_hop portRoom routeRoom slotRoom rule (recording driver) s from_ hop = ok s')
    (g : memory.Slot MTU → Nat) :
    waitingSum slotsIn g s' = waitingSum slotsIn g s := by
  unfold router.Router.go_a_hop at hgh
  obtain ⟨⟨sl, bk⟩, hmut, h1⟩ := Library.bind_ok_inv hgh
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨⟨_, obk⟩, _, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  split at h4
  · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨oct1, _, h7⟩ := Library.bind_ok_inv h6
    obtain rfl := Library.ok_inj h7
    exact waitingSum_at_hand_mut hSlots g hv hmut (obk oct1)
  · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
    obtain ⟨⟨_, ibk⟩, _, h10⟩ := Library.bind_ok_inv h9
    simp only [Std.uncurry_apply_pair] at h10
    obtain ⟨s2, _, h11⟩ := Library.bind_ok_inv h10
    obtain rfl := Library.ok_inj h11
    exact waitingSum_at_hand_mut hSlots g hv hmut (obk (ibk s2))

private theorem glue_leave_true_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R}
    {from_ : rules.Origin} {held : memory.Held} {len c : Nat} {b0 : U8}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hmeta : AtHandMeta slotRoom s len b0) (h20 : 20 ≤ len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hv4o : AtHandV4Opts slotRoom s)
    (hwv : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → WaitingSlotValid { sl with held })
    (hhop4 : b0.val / 16 = 4 → held.hop = .Host ∨ ∃ p a4, held.hop = .Port p (.V4 a4))
    (hrun : (Counted.router.Router.leave portRoom routeRoom slotRoom rule (recording driver)
      s from_ held true).run = ok (s', c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      440 * (slotsIn slots).length + 4 * (portsIn s.table.ports).length +
      (if b0.val / 16 = 4
       then (if leaveNeedsHop from_ held.hop = true then 3085 + 1496 * (portsIn s.table.ports).length else 0) +
            1270 + K_want4 + 96 * len
       else 1300 + K_wrap6 + max K_want4 K_want6 + len) := by
  unfold Counted.router.Router.leave at hrun
  obtain ⟨_, l0, l1, hl0, hl1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hcl0 := pollRunTickInv hl0
  obtain ⟨bHop, l2, l3, hl2, hl3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl1
  have hbHop : bHop = leaveNeedsHop from_ held.hop ∧ l2 = 0 := by
    cases from_ with
    | Host => exact pollRunPureInv hl2
    | Port _ =>
      cases hhp : held.hop with
      | Host => rw [hhp] at hl2; exact pollRunPureInv hl2
      | Port _ _ => rw [hhp] at hl2; exact pollRunPureInv hl2
  obtain ⟨rfl, rfl⟩ := hbHop
  obtain ⟨sz, l4, l5, hl4, hl5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl3
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  have hah0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  cases hbr : leaveNeedsHop from_ held.hop with
  | false =>
    rw [hbr] at hl4; simp only [Bool.false_eq_true, ↓reduceIte] at hl4
    obtain ⟨hszEq, rfl⟩ := pollRunPureInv hl4
    subst sz
    obtain ⟨hslL, hslB0⟩ := hmeta _ hah0
    obtain ⟨hs', hl', hsz', hcg⟩ := glue_go_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hSlots hWork hPlaces hFrame hs hlent hsz
      hah0 (by rw [hslL]; exact hmtu) (hwv _ hah0) hl5
    refine ⟨hs', hl', hsz', ?_⟩
    by_cases hv4 : b0.val / 16 = 4
    · simp only [hv4, Bool.false_eq_true, ↓reduceIte]
      have hsp := slotPot_v4_le K_wrap6 K_want4 K_want6 { (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt with held }
        (by unfold isV4Slot; dsimp only; rw [hslB0]; simp [hv4])
      dsimp only at hsp; omega
    · simp only [hv4, ↓reduceIte]
      have hsp := slotPot_non4_le K_wrap6 K_want4 K_want6 { (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt with held }
        (by unfold isV4Slot; dsimp only; rw [hslB0]; simp [hv4])
      dsimp only at hsp; omega
  | true =>
    rw [hbr] at hl4; simp only [↓reduceIte] at hl4
    have hcl4 := (glue_go_a_hop_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots hs.base hmeta h20 hmtu hv4o hhop4).run_le hl4
    have hghNat := (Counted.router.Router.go_a_hop.erase portRoom routeRoom slotRoom rule (recording driver)
      s from_ held.hop sz).mpr ⟨l4, hl4⟩
    obtain ⟨sz', hgh', hinvZ, hlZ, hmetaZ⟩ :=
      go_a_hop_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots from_ held.hop (PollInv.mk hs rfl rfl) hlent
        ⟨hlent, fun slX hslX => by obtain ⟨hL', _⟩ := hmeta slX hslX; exact ⟨by omega, by omega⟩⟩ hv4o
        (fun slX hslX => by obtain ⟨hL', _⟩ := hmeta slX hslX; omega)
    obtain rfl := Library.ok_inj (hghNat.symm.trans hgh')
    have hpotZ : gluePot K_wrap6 K_want4 K_want6 slotsIn sz = gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
      glue_go_a_hop_waitingSum driver portRoom routeRoom slotRoom slotsIn rule hSlots hv0 hghNat _
    obtain ⟨_, _, hvZ, _⟩ := hinvZ.reach.base.queue_valid
    have hahZ := Queue.at_hand_spec hSlots sz.queue hvZ.at_hand_lt
    obtain ⟨hslZ_L, hslZ_B0, _⟩ := hmetaZ _ _ hah0 hahZ
    obtain ⟨hsl0L, hsl0B0⟩ := hmeta _ hah0
    have hwv0 := hwv _ hah0
    have hwvZ : WaitingSlotValid { (slotsIn sz.queue.slots)[sz.queue.at_hand.val]'hvZ.at_hand_lt with held } :=
      ⟨by dsimp only; rw [hslZ_L]; exact hwv0.len_pos,
       by dsimp only; rw [hslZ_L]; exact hwv0.len_le_max,
       fun h => by dsimp only at h ⊢; rw [hslZ_B0, hslZ_L]; exact hwv0.v4_valid (hslZ_B0 ▸ h),
       fun h => by dsimp only at h ⊢; exact hwv0.v4_hop_v4 (hslZ_B0 ▸ h),
       fun h => by dsimp only at h ⊢; exact hwv0.non4_sent (hslZ_B0 ▸ h)⟩
    have hszZ : RouterSizedInv portsIn routesIn n sz :=
      ⟨by rw [hinvZ.ports_len]; exact hsz.1, by rw [hinvZ.routes_eq]; exact hsz.2.1,
       by rw [hinvZ.routes_eq, Effect.Router.go_a_hop_index hghNat]; exact hsz.2.2⟩
    obtain ⟨hs', hl', hsz', hcg⟩ := glue_go_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hSlots hWork hPlaces hFrame
      hinvZ.reach hlZ hszZ hahZ (by rw [hslZ_L, hsl0L]; exact hmtu) hwvZ hl5
    rw [hpotZ, hinvZ.ports_len] at hcg
    refine ⟨hs', hl', hsz', ?_⟩
    by_cases hv4 : b0.val / 16 = 4
    · simp only [hv4, ne_eq, not_true_eq_false, ↓reduceIte] at hcl4
      simp only [hv4, ↓reduceIte]
      have hsp := slotPot_v4_le K_wrap6 K_want4 K_want6 { (slotsIn sz.queue.slots)[sz.queue.at_hand.val]'hvZ.at_hand_lt with held }
        (by unfold isV4Slot; dsimp only; rw [hslZ_B0, hsl0B0]; simp [hv4])
      dsimp only at hsp
      have hlenZ : ((slotsIn sz.queue.slots)[sz.queue.at_hand.val]'hvZ.at_hand_lt).len.val = len := by
        rw [hslZ_L]; exact hsl0L
      omega
    · rw [ite_eq_left hv4] at hcl4
      simp only [hv4, ↓reduceIte]
      have hsp := slotPot_non4_le K_wrap6 K_want4 K_want6 { (slotsIn sz.queue.slots)[sz.queue.at_hand.val]'hvZ.at_hand_lt with held }
        (by unfold isV4Slot; dsimp only; rw [hslZ_B0, hsl0B0]; simp [hv4])
      dsimp only at hsp
      have hlenZ : ((slotsIn sz.queue.slots)[sz.queue.at_hand.val]'hvZ.at_hand_lt).len.val = len := by
        rw [hslZ_L]; exact hsl0L
      omega

private theorem glue_pass_true_v4_pass
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s1 s' : router.Router Ports Routes Slots R}
    {from_ : rules.Origin} {held : memory.Held} {len cJ cRem : Nat} {b0 : U8}
    {w1 fr1 : List Nat}
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575) (hv4 : b0.val / 16 = 4)
    (hinv1 : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes s1)
    (hfit1 : AtHandFit slotRoom s1)
    (hpass1 : AtHandV4Opts slotRoom s1 ∧
      ∀ slX, queue.Queue.impl.at_hand slotRoom s1.queue = ok slX →
        9 ≤ slX.len.val ∧ WaitingSlotValid { slX with held })
    (hv1 : Queue.Valid slotsIn s1.queue s1.read_by_net w1 fr1)
    (ht1 : s1.table = s.table)
    (hpot1 : gluePot K_wrap6 K_want4 K_want6 slotsIn s1 = gluePot K_wrap6 K_want4 K_want6 slotsIn s)
    (hmeta1 : AtHandMeta slotRoom s1 len b0) (hp20 : 20 ≤ len)
    (hcJ : cJ ≤ match held.hop with
      | .Port _ _ => 34840 + 2 * len + 1463 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
      | .Host => 35210 + 3 * len + 1677 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length)
    (hsz1 : RouterSizedInv portsIn routesIn n s1)
    (hRem : ((Counted.router.Router.better_hop portRoom routeRoom slotRoom rule (recording driver)
        s1 from_ held.hop).bind fun o =>
      match o with
      | none => Counted.router.Router.leave portRoom routeRoom slotRoom rule (recording driver)
          s1 from_ held true
      | some better => Counted.router.Router.leave_and_tell portRoom routeRoom slotRoom rule (recording driver)
          s1 from_ held better true).run = ok (s', cRem)) :
    cJ + cRem + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      880 * (slotsIn slots).length + 3975 * (portsIn s.table.ports).length +
      126 * (routesIn s.table.routes).length + 115 * MTU.val + (62350 + 2 * K_want4) := by
  obtain ⟨obet, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
  obtain ⟨_, hc4⟩ := glue_better_hop_step driver portRoom routeRoom slotRoom portsIn rule
    hPorts hmeta1 hpos hmtu h4
  simp only [hv4, ↓reduceIte, ht1] at hc4
  have hhop4 : b0.val / 16 = 4 → held.hop = .Host ∨ ∃ p a4, held.hop = .Port p (.V4 a4) := by
    intro _
    cases hh : held.hop with
    | Host => exact Or.inl rfl
    | Port p addr =>
      obtain ⟨_, hwv1⟩ := hpass1.2 _ (Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt)
      obtain ⟨_, hb1⟩ := hmeta1 _ (Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt)
      cases addr with
      | V4 a4 => exact Or.inr ⟨p, a4, rfl⟩
      | V6 a6 =>
        obtain ⟨a, ha⟩ := hwv1.v4_hop_v4 (by dsimp only; rw [hb1]; exact hv4) p (.V6 a6) hh
        cases ha
  cases obet with
  | none =>
    obtain ⟨_, _, _, hcL⟩ := glue_leave_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hSlots hWork hPlaces hFrame
      hinv1.reach hfit1.1 hsz1 hmeta1 hp20 hmtu hmax hpass1.1
      (fun slX hslX => (hpass1.2 slX hslX).2) hhop4 h5
    rw [ite_eq_left hv4, ht1, hpot1] at hcL
    cases hhp : held.hop with
    | Host =>
      rw [hhp] at hcJ; dsimp only at hcJ
      rw [hhp, leaveNeedsHop_host, ite_eq_right Bool.false_ne_true] at hcL
      omega
    | Port _ _ =>
      rw [hhp] at hcJ; dsimp only at hcJ
      have hnhLe : (if leaveNeedsHop from_ held.hop = true then 3085 + 1496 * (portsIn s.table.ports).length else 0) ≤
          3085 + 1496 * (portsIn s.table.ports).length := by split <;> omega
      omega
  | some better =>
    unfold Counted.router.Router.leave_and_tell at h5
    obtain ⟨_, t0, t1, ht0, ht1', rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hct0 := pollRunTickInv ht0
    obtain ⟨⟨told, s2, out⟩, t2, t3, ht2, ht3, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht1'
    obtain ⟨hq2, hl2, _, hidx2, hinv2, hfb2, hct2⟩ :=
      glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hinv1.reach hsz1.2.2 hmeta1 hpos hmtu ht2
    simp only [hv4, ↓reduceIte, ht1] at hct2
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn s2 = gluePot K_wrap6 K_want4 K_want6 slotsIn s := by
      unfold gluePot waitingSum; rw [hq2]; exact hpot1
    have hsz2 : RouterSizedInv portsIn routesIn n s2 :=
      ⟨by rw [hinv2.ports_len, hinv1.ports_len]; exact hsz.1,
       by rw [hinv2.routes_eq, hinv1.routes_eq]; exact hsz.2.1,
       by rw [hinv2.routes_eq, hidx2]; exact hsz1.2.2⟩
    obtain ⟨s3, t4, t5, ht4, ht5, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht3
    obtain ⟨hs3, hl3, hsz3, hcL⟩ := glue_leave_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hSlots hWork hPlaces hFrame
      hinv2.reach (hl2.trans hfit1.1) hsz2 (fun slX hslX => hmeta1 slX (hq2 ▸ hslX))
      hp20 hmtu hmax (fun slX hslX => hpass1.1 slX (hq2 ▸ hslX))
      (fun slX hslX => (hpass1.2 slX (hq2 ▸ hslX)).2) hhop4 ht4
    rw [ite_eq_left hv4, hinv2.ports_len, hinv1.ports_len, hpot2] at hcL
    have hlt4 := (Counted.router.Router.leave.erase portRoom routeRoom slotRoom rule (recording driver)
      s2 from_ held true s3).mpr ⟨t4, ht4⟩
    obtain ⟨s3', hlv', hinv3, _⟩ :=
      leave_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hWork hPlaces from_ held true hinv2
        ⟨hl2.trans hfit1.1, fun slX hslX => by obtain ⟨hL', _⟩ := hmeta1 slX (hq2 ▸ hslX); exact ⟨by omega, by omega⟩⟩
        (fun slX hslX => hpass1.1 slX (hq2 ▸ hslX))
        (fun slX hslX => (hpass1.2 slX (hq2 ▸ hslX)).1)
        (fun slX hslX => (hpass1.2 slX (hq2 ▸ hslX)).2)
    obtain rfl := Library.ok_inj (hlt4.symm.trans hlv')
    cases told with
    | none =>
      obtain ⟨rfl, ht5c⟩ := pollRunPureInv ht5
      cases hhp : held.hop with
      | Host =>
        rw [hhp] at hcJ; dsimp only at hcJ
        rw [hhp, leaveNeedsHop_host, ite_eq_right Bool.false_ne_true] at hcL
        omega
      | Port _ _ =>
        rw [hhp] at hcJ; dsimp only at hcJ
        have hnhLe : (if leaveNeedsHop from_ held.hop = true then 3085 + 1496 * (portsIn s.table.ports).length else 0) ≤
            3085 + 1496 * (portsIn s.table.ports).length := by split <;> omega
        omega
    | some rlen =>
      obtain ⟨oct1, t6, t7, ht6, ht7, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht5
      obtain ⟨hidx, hct6⟩ := pollRunLiftInv ht6
      obtain ⟨hrMtu, hr4, _⟩ := hfb2 rlen rfl
      obtain ⟨h28, h576, hb69⟩ := hr4 hv4
      obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
      obtain ⟨_, _, _, hct7⟩ := glue_pass_made_true_amortized driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
        hs3 hl3 hsz3 (by omega) (by omega) (by omega) (Or.inl (ho1b0.trans hb69)) ht7
      simp only [ho1b0.trans hb69, ↓reduceIte, hinv3.ports_len, hinv3.routes_eq,
        hinv1.ports_len, hinv1.routes_eq] at hct7
      cases hhp : held.hop with
      | Host =>
        rw [hhp] at hcJ; dsimp only at hcJ
        rw [hhp, leaveNeedsHop_host, ite_eq_right Bool.false_ne_true] at hcL
        omega
      | Port _ _ =>
        rw [hhp] at hcJ; dsimp only at hcJ
        have hnhLe : (if leaveNeedsHop from_ held.hop = true then 3085 + 1496 * (portsIn s.table.ports).length else 0) ≤
            3085 + 1496 * (portsIn s.table.ports).length := by split <;> omega
        omega

private theorem glue_pass_true_v4
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {len c : Nat} {b0 : U8}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hlen65535 : len ≤ 65535) (hv4 : b0.val / 16 = 4)
    (hrun : (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok (s', c)) :
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      880 * (slotsIn slots).length + 3975 * (portsIn s.table.ports).length +
      126 * (routesIn s.table.routes).length + 115 * MTU.val + (62460 + 2 * K_want4) := by
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.table.Table.count.cost +
      Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.octets_mut.cost +
      Counted.options.quad.cost + Counted.message.outgoing.cost + 350 ≤ 460 := by
    cost_norm; omega
  have hfit0 : AtHandFit slotRoom s := ⟨hlent, fun slX hslX => by obtain ⟨hL, _⟩ := hmeta slX hslX; exact ⟨by omega, by omega⟩⟩
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  unfold Counted.router.Router.pass at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨⟨f, s1⟩, cJ, cRem, hJ, hRem, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hJnat := (Counted.router.Router.judge.erase portRoom routeRoom slotRoom rule (recording driver)
    s false (f, s1)).mpr ⟨cJ, hJ⟩
  obtain ⟨f', s1', hJ0, hinv1, hfit1, hpass1, hans1⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep false (PollInv.mk hs rfl rfl) hfit0
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hJnat.symm.trans hJ0)
  obtain ⟨ht1, _, _, _, hv1, hws1, hmeta1, hp20, hansFam1, hcJ⟩ :=
    glue_judge_v4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts hRoutes hSlots hv0 hsz.2.2 hmeta hv4 hpos hmtu hmax hJ
  have hpot1 : gluePot K_wrap6 K_want4 K_want6 slotsIn s1 = gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
    hws1 _
  have hsz1 : RouterSizedInv portsIn routesIn n s1 :=
    ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
     by rw [ht1]; exact hsz.2.2⟩
  cases f with
  | Drop e =>
    obtain ⟨t1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin e).run_le h4
    obtain ⟨rfl, hc5⟩ := pollRunPureInv h5
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s1 with table := t1 } =
        gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
      (waitingSum_table_eq slotsIn (slotPot K_wrap6 K_want4 K_want6) s1 t1).trans hpot1
    rw [hpot2]; dsimp only at hcJ; omega
  | Tell e rep =>
    obtain ⟨t1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin e).run_le h4
    have ht1Nat := (Counted.table.Table.count.erase portRoom routeRoom s1.table sl.origin e t1).mpr ⟨c4, h4⟩
    obtain ⟨t1', hcnt', hinvT1⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts sl.origin e hinv1
    obtain rfl := Library.ok_inj (ht1Nat.symm.trans hcnt')
    have ht1P : (portsIn t1.ports).length = (portsIn s.table.ports).length := hinvT1.ports_len
    have ht1R : t1.routes = s.table.routes := hinvT1.routes_eq
    have ht1Idx : Work.IndexBitsLe (routesIn t1.routes).length t1.index := by
      rw [ht1R, Effect.Router.table_count_index ht1Nat, ht1]; exact hsz.2.2
    obtain ⟨⟨told, s2, out⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    obtain ⟨hq2, hl2, _, hidx2, hinv2, hfb2, hc6⟩ :=
      glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hinvT1.reach ht1Idx hmeta1 hpos hmtu h6
    dsimp only at hc6; rw [ite_eq_left hv4, ht1P, ht1R] at hc6
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn s2 = gluePot K_wrap6 K_want4 K_want6 slotsIn s := by
      unfold gluePot waitingSum; rw [hq2]; exact hpot1
    cases told with
    | none =>
      obtain ⟨rfl, hc7⟩ := pollRunPureInv h7
      rw [hpot2]; dsimp only at hcJ; omega
    | some rlen =>
      obtain ⟨oct1, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
      obtain ⟨hidx, hc8⟩ := pollRunLiftInv h8
      obtain ⟨hrMtu, hr4, _⟩ := hfb2 rlen rfl
      obtain ⟨h28, h576, hb69⟩ := hr4 hv4
      obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
      have hsz2 : RouterSizedInv portsIn routesIn n s2 :=
        ⟨by rw [hinv2.ports_len, hinvT1.ports_len]; exact hsz.1,
         by rw [hinv2.routes_eq, hinvT1.routes_eq]; exact hsz.2.1,
         by rw [hinv2.routes_eq, hidx2]; exact ht1Idx⟩
      obtain ⟨_, _, _, hc9⟩ := glue_pass_made_true_amortized driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
        hinv2.reach (hl2.trans hfit1.1) hsz2 (by omega) (by omega) (by omega)
        (Or.inl (ho1b0.trans hb69)) h9
      have hs2P : (portsIn s2.table.ports).length = (portsIn s.table.ports).length := hinv2.ports_len.trans ht1P
      have hs2R : s2.table.routes = s.table.routes := hinv2.routes_eq.trans ht1R
      rw [ite_eq_left (ho1b0.trans hb69), hs2P, hs2R, hpot2] at hc9
      dsimp only at hcJ; omega
  | Answer me =>
    obtain ⟨a4, rfl⟩ := hansFam1 me rfl
    obtain ⟨id, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (pollRunLiftInv h4).2
    obtain ⟨⟨sl1, back1⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hc6 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s1.queue).run_le h6
    have hmut1 := (Counted.queue.Queue.at_hand_mut.erase slotRoom s1.queue (sl1, back1)).mpr ⟨c6, h6⟩
    obtain ⟨⟨oct1, obk1⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
    have hc8 := (Counted.memory.Slot.octets_mut.bounded sl1).run_le h8
    have homut1 := (Counted.memory.Slot.octets_mut.erase sl1 (oct1, obk1)).mpr ⟨c8, h8⟩
    have hsl1Ah : queue.Queue.impl.at_hand slotRoom s1.queue = ok sl1 := by
      obtain ⟨_, hm2, _⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
      rw [(Library.ok_pair_inj (hmut1.symm.trans hm2)).1]
      exact Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt
    obtain ⟨hsl1L, hsl1B0⟩ := hmeta1 sl1 hsl1Ah
    obtain ⟨ho1l, ho1b0, hobk1⟩ := slot_octets_mut_meta hsl1L hsl1B0 hpos hmtu homut1
    obtain ⟨oct2, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (Work.Message.answer_echo_work oct1 (.V4 a4) id).run_le h10
    have haeNat := (Counted.message.answer_echo.erase oct1 (.V4 a4) id oct2).mpr ⟨c10, h10⟩
    obtain ⟨ha4, _⟩ := hans1 (.V4 a4) rfl sl1 hsl1Ah
    obtain ⟨ho2l, ho2b69, _⟩ := answer_echo_len_b0 oct1 oct2 (.V4 a4) id
      (fun _ => by have := ha4 ⟨a4, rfl⟩; omega) (fun ⟨_, hc⟩ _ => by cases hc) haeNat
    have hb69_2 : oct2.val[0]! = 69#u8 := ho2b69 a4 rfl
    obtain ⟨hobl, hobb0, _, _, _⟩ := hobk1 oct2 (ho2l.trans ho1l)
    obtain ⟨slP, qbkP, hmutP, _, hqspecP⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hinv1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hmut1.symm.trans hmutP)
    obtain ⟨_, _, hathand2, hinv2⟩ := hqspecP (obk1 oct2) (fun hc => by rw [hfit1.1] at hc; cases hc)
    have hinv2' : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) } :=
      pollInv_with_ports_only_meta portsIn slotsIn slots hinv2 (Table.portsOnlyMeta_refl _) rfl rfl
        hinv2.reach.host_limit_le hinv2.reach.port_limit_le
    have hmeta2 : AtHandMeta slotRoom
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) } len 69#u8 := by
      intro slX hslX; obtain rfl := Library.ok_inj (hathand2.symm.trans hslX)
      exact ⟨by rw [hobl]; exact hsl1L, hobb0.trans hb69_2⟩
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) } =
        gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
      (waitingSum_at_hand_mut hSlots (slotPot K_wrap6 K_want4 K_want6) hv1 hmut1 (obk1 oct2)).trans hpot1
    obtain ⟨_, _, _, hc11⟩ := glue_send_made_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
      hinv2'.reach hfit1.1 hsz1 hmeta2 hpos hmtu hmax (Or.inl rfl) h11
    rw [hpot2] at hc11; dsimp only at hc11
    simp only [↓reduceIte, ht1] at hc11
    dsimp only at hcJ; omega
  | Pass held =>
    dsimp only at hcJ
    have hpass := glue_pass_true_v4_pass driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hFrame hsz hpos hmtu hmax hv4
      hinv1 hfit1 (hpass1 held rfl) hv1 ht1 hpot1 hmeta1 (hp20 held rfl) hcJ hsz1 hRem
    omega

private theorem glue_pass_true_non4_pass
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s1 s' : router.Router Ports Routes Slots R}
    {from_ : rules.Origin} {held : memory.Held} {len cJ cRem : Nat} {b0 : U8}
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575) (hv4 : b0.val / 16 ≠ 4)
    (hinv1 : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes s1)
    (hfit1 : AtHandFit slotRoom s1)
    (hpass1 : AtHandV4Opts slotRoom s1 ∧
      ∀ slX, queue.Queue.impl.at_hand slotRoom s1.queue = ok slX →
        9 ≤ slX.len.val ∧ WaitingSlotValid { slX with held })
    (ht1 : s1.table = s.table)
    (hpot1 : gluePot K_wrap6 K_want4 K_want6 slotsIn s1 = gluePot K_wrap6 K_want4 K_want6 slotsIn s)
    (hmeta1 : AtHandMeta slotRoom s1 len b0) (hp20 : 20 ≤ len)
    (hcJ : cJ ≤ match held.hop with
      | .Port _ _ => 7928 + 28 * len + 573 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length
      | .Host => 10448 + 29 * len + 2901 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length)
    (hsz1 : RouterSizedInv portsIn routesIn n s1)
    (hRem : ((Counted.router.Router.better_hop portRoom routeRoom slotRoom rule (recording driver)
        s1 from_ held.hop).bind fun o =>
      match o with
      | none => Counted.router.Router.leave portRoom routeRoom slotRoom rule (recording driver)
          s1 from_ held true
      | some better => Counted.router.Router.leave_and_tell portRoom routeRoom slotRoom rule (recording driver)
          s1 from_ held better true).run = ok (s', cRem)) :
    cJ + cRem + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      880 * (slotsIn slots).length + 3828 * (portsIn s.table.ports).length +
      126 * (routesIn s.table.routes).length + 92 * MTU.val +
      (27374 + 2 * K_wrap6 + 2 * max K_want4 K_want6) := by
  obtain ⟨obet, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
  obtain ⟨hbet6, hc4⟩ := glue_better_hop_step driver portRoom routeRoom slotRoom portsIn rule
    hPorts hmeta1 hpos hmtu h4
  simp only [hv4, ↓reduceIte, ht1] at hc4
  cases obet with
  | none =>
    obtain ⟨_, _, _, hcL⟩ := glue_leave_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hSlots hWork hPlaces hFrame
      hinv1.reach hfit1.1 hsz1 hmeta1 hp20 hmtu hmax hpass1.1
      (fun slX hslX => (hpass1.2 slX hslX).2) (fun h => absurd h hv4) h5
    simp only [hv4, ↓reduceIte, ht1, hpot1] at hcL
    cases hhp : held.hop <;> (rw [hhp] at hcJ; dsimp only at hcJ; omega)
  | some better =>
    obtain ⟨b6, hb6eq⟩ := hbet6 better rfl hv4
    unfold Counted.router.Router.leave_and_tell at h5
    obtain ⟨_, t0, t1, ht0, ht1', rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hct0 := pollRunTickInv ht0
    obtain ⟨⟨told, s2, out⟩, t2, t3, ht2, ht3, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht1'
    obtain ⟨hq2, hl2, _, hidx2, hinv2, hfb2, hct2⟩ :=
      glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hinv1.reach hsz1.2.2 hmeta1 hpos hmtu ht2
    simp only [hv4, ↓reduceIte, show ∃ b6, better.address = .V6 b6 from ⟨b6, hb6eq⟩, ht1] at hct2
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn s2 = gluePot K_wrap6 K_want4 K_want6 slotsIn s := by
      unfold gluePot waitingSum; rw [hq2]; exact hpot1
    have hsz2 : RouterSizedInv portsIn routesIn n s2 :=
      ⟨by rw [hinv2.ports_len, hinv1.ports_len]; exact hsz.1,
       by rw [hinv2.routes_eq, hinv1.routes_eq]; exact hsz.2.1,
       by rw [hinv2.routes_eq, hidx2]; exact hsz1.2.2⟩
    obtain ⟨s3, t4, t5, ht4, ht5, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht3
    obtain ⟨hs3, hl3, hsz3, hcL⟩ := glue_leave_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hSlots hWork hPlaces hFrame
      hinv2.reach (hl2.trans hfit1.1) hsz2 (fun slX hslX => hmeta1 slX (hq2 ▸ hslX))
      hp20 hmtu hmax (fun slX hslX => hpass1.1 slX (hq2 ▸ hslX))
      (fun slX hslX => (hpass1.2 slX (hq2 ▸ hslX)).2) (fun h => absurd h hv4) ht4
    simp only [hv4, ↓reduceIte, hinv2.ports_len, hinv1.ports_len, hpot2] at hcL
    have hlt4 := (Counted.router.Router.leave.erase portRoom routeRoom slotRoom rule (recording driver)
      s2 from_ held true s3).mpr ⟨t4, ht4⟩
    obtain ⟨s3', hlv', hinv3, _⟩ :=
      leave_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hWork hPlaces from_ held true hinv2
        ⟨hl2.trans hfit1.1, fun slX hslX => by obtain ⟨hL', _⟩ := hmeta1 slX (hq2 ▸ hslX); exact ⟨by omega, by omega⟩⟩
        (fun slX hslX => hpass1.1 slX (hq2 ▸ hslX))
        (fun slX hslX => (hpass1.2 slX (hq2 ▸ hslX)).1)
        (fun slX hslX => (hpass1.2 slX (hq2 ▸ hslX)).2)
    obtain rfl := Library.ok_inj (hlt4.symm.trans hlv')
    cases told with
    | none =>
      obtain ⟨rfl, ht5c⟩ := pollRunPureInv ht5
      cases hhp : held.hop <;> (rw [hhp] at hcJ; dsimp only at hcJ; omega)
    | some rlen =>
      obtain ⟨oct1, t6, t7, ht6, ht7, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht5
      obtain ⟨hidx, hct6⟩ := pollRunLiftInv ht6
      obtain ⟨hrMtu, _, hr6⟩ := hfb2 rlen rfl
      obtain ⟨h48, h1280, hb6⟩ := hr6 hv4
      obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
      have hne4' : oct1.val[0]!.val / 16 ≠ 4 := by rw [ho1b0]; omega
      have hne69' : oct1.val[0]! ≠ 69#u8 := fun h => hne4' (by rw [h]; decide)
      obtain ⟨_, _, _, hct7⟩ := glue_pass_made_true_amortized driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
        hs3 hl3 hsz3 (by omega) (by omega) (by omega) (Or.inr hne4') ht7
      simp only [hne69', ↓reduceIte, hinv3.ports_len, hinv3.routes_eq,
        hinv1.ports_len, hinv1.routes_eq] at hct7
      cases hhp : held.hop <;> (rw [hhp] at hcJ; dsimp only at hcJ; omega)

private theorem glue_pass_true_non4
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {len c : Nat} {b0 : U8}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575) (hv4 : b0.val / 16 ≠ 4)
    (hrun : (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok (s', c)) :
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      880 * (slotsIn slots).length + 3828 * (portsIn s.table.ports).length +
      126 * (routesIn s.table.routes).length + 92 * MTU.val +
      (27484 + 2 * K_wrap6 + 2 * max K_want4 K_want6) := by
  have hfix : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.table.Table.count.cost +
      Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.octets_mut.cost +
      Counted.options.quad.cost + Counted.message.outgoing.cost + 350 ≤ 460 := by
    cost_norm; omega
  have hfit0 : AtHandFit slotRoom s := ⟨hlent, fun slX hslX => by obtain ⟨hL, _⟩ := hmeta slX hslX; exact ⟨by omega, by omega⟩⟩
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  unfold Counted.router.Router.pass at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨⟨f, s1⟩, cJ, cRem, hJ, hRem, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hJnat := (Counted.router.Router.judge.erase portRoom routeRoom slotRoom rule (recording driver)
    s false (f, s1)).mpr ⟨cJ, hJ⟩
  obtain ⟨f', s1', hJ0, hinv1, hfit1, hpass1, hans1⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep false (PollInv.mk hs rfl rfl) hfit0
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hJnat.symm.trans hJ0)
  obtain ⟨ht1, _, _, _, hv1, hws1, hmeta1, hp20, hansFam1, hcJ⟩ :=
    glue_judge_non4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts hRoutes hSlots hv0 hsz.2.2 hmeta hv4 hpos hmtu hmax hJ
  have hpot1 : gluePot K_wrap6 K_want4 K_want6 slotsIn s1 = gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
    hws1 _
  have hsz1 : RouterSizedInv portsIn routesIn n s1 :=
    ⟨by rw [hinv1.ports_len]; exact hsz.1, by rw [hinv1.routes_eq]; exact hsz.2.1,
     by rw [ht1]; exact hsz.2.2⟩
  cases f with
  | Drop e =>
    obtain ⟨t1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin e).run_le h4
    obtain ⟨rfl, hc5⟩ := pollRunPureInv h5
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn { s1 with table := t1 } =
        gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
      (waitingSum_table_eq slotsIn (slotPot K_wrap6 K_want4 K_want6) s1 t1).trans hpot1
    rw [hpot2]; dsimp only at hcJ; omega
  | Tell e rep =>
    obtain ⟨t1, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin e).run_le h4
    have ht1Nat := (Counted.table.Table.count.erase portRoom routeRoom s1.table sl.origin e t1).mpr ⟨c4, h4⟩
    obtain ⟨t1', hcnt', hinvT1⟩ := table_count_poll_ok portRoom routeRoom portsIn slotsIn slots hPorts sl.origin e hinv1
    obtain rfl := Library.ok_inj (ht1Nat.symm.trans hcnt')
    have ht1P : (portsIn t1.ports).length = (portsIn s.table.ports).length := hinvT1.ports_len
    have ht1R : t1.routes = s.table.routes := hinvT1.routes_eq
    have ht1Idx : Work.IndexBitsLe (routesIn t1.routes).length t1.index := by
      rw [ht1R, Effect.Router.table_count_index ht1Nat, ht1]; exact hsz.2.2
    obtain ⟨⟨told, s2, out⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    obtain ⟨hq2, hl2, _, hidx2, hinv2, hfb2, hc6⟩ :=
      glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hinvT1.reach ht1Idx hmeta1 hpos hmtu h6
    dsimp only at hc6; rw [ite_eq_right hv4, ht1P, ht1R] at hc6
    have hc6' : c6 ≤ 8058 + 32 * len + 2549 * (portsIn s.table.ports).length +
        42 * (routesIn s.table.routes).length := by
      cases rep with
      | Redirect better =>
        by_cases hb6 : ∃ b6, better.address = fictionet_core.addresses.Address.V6 b6 <;>
          simp only [hb6, ↓reduceIte] at hc6 <;> omega
      | NoRoute | OutOfHops | NoAnswer | StaysOnLink | TooBig _ | RouteFailed | Wrong _ | OffRoute | Refused =>
        dsimp only at hc6; omega
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn s2 = gluePot K_wrap6 K_want4 K_want6 slotsIn s := by
      unfold gluePot waitingSum; rw [hq2]; exact hpot1
    cases told with
    | none =>
      obtain ⟨rfl, hc7⟩ := pollRunPureInv h7
      rw [hpot2]; dsimp only at hcJ; omega
    | some rlen =>
      obtain ⟨oct1, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
      obtain ⟨hidx, hc8⟩ := pollRunLiftInv h8
      obtain ⟨hrMtu, _, hr6⟩ := hfb2 rlen rfl
      obtain ⟨h48, h1280, hb6⟩ := hr6 hv4
      obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
      have hne4' : oct1.val[0]!.val / 16 ≠ 4 := by rw [ho1b0]; omega
      have hne69' : oct1.val[0]! ≠ 69#u8 := fun h => hne4' (by rw [h]; decide)
      have hsz2 : RouterSizedInv portsIn routesIn n s2 :=
        ⟨by rw [hinv2.ports_len, hinvT1.ports_len]; exact hsz.1,
         by rw [hinv2.routes_eq, hinvT1.routes_eq]; exact hsz.2.1,
         by rw [hinv2.routes_eq, hidx2]; exact ht1Idx⟩
      obtain ⟨_, _, _, hc9⟩ := glue_pass_made_true_amortized driver portRoom routeRoom slotRoom
        portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
        hinv2.reach (hl2.trans hfit1.1) hsz2 (by omega) (by omega) (by omega) (Or.inr hne4') h9
      have hs2P : (portsIn s2.table.ports).length = (portsIn s.table.ports).length := hinv2.ports_len.trans ht1P
      have hs2R : s2.table.routes = s.table.routes := hinv2.routes_eq.trans ht1R
      rw [ite_eq_right hne69', hs2P, hs2R, hpot2] at hc9
      dsimp only at hcJ; omega
  | Answer me =>
    obtain ⟨a6, rfl⟩ := hansFam1 me rfl
    obtain ⟨id, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (pollRunLiftInv h4).2
    obtain ⟨⟨sl1, back1⟩, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
    have hc6 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s1.queue).run_le h6
    have hmut1 := (Counted.queue.Queue.at_hand_mut.erase slotRoom s1.queue (sl1, back1)).mpr ⟨c6, h6⟩
    obtain ⟨⟨oct1, obk1⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
    have hc8 := (Counted.memory.Slot.octets_mut.bounded sl1).run_le h8
    have homut1 := (Counted.memory.Slot.octets_mut.erase sl1 (oct1, obk1)).mpr ⟨c8, h8⟩
    have hsl1Ah : queue.Queue.impl.at_hand slotRoom s1.queue = ok sl1 := by
      obtain ⟨_, hm2, _⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
      rw [(Library.ok_pair_inj (hmut1.symm.trans hm2)).1]
      exact Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt
    obtain ⟨hsl1L, hsl1B0⟩ := hmeta1 sl1 hsl1Ah
    obtain ⟨ho1l, ho1b0, hobk1⟩ := slot_octets_mut_meta hsl1L hsl1B0 hpos hmtu homut1
    obtain ⟨oct2, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (Work.Message.answer_echo_work oct1 (.V6 a6) id).run_le h10
    have haeNat := (Counted.message.answer_echo.erase oct1 (.V6 a6) id oct2).mpr ⟨c10, h10⟩
    obtain ⟨_, ha6⟩ := hans1 (.V6 a6) rfl sl1 hsl1Ah
    obtain ⟨ho2l, _, ho2ne4⟩ := answer_echo_len_b0 oct1 oct2 (.V6 a6) id
      (fun ⟨_, hc⟩ => by cases hc) (fun _ _ => by have := ha6 ⟨a6, rfl⟩; omega) haeNat
    have hne4_2 : oct2.val[0]!.val / 16 ≠ 4 := ho2ne4 a6 rfl (ho1b0 ▸ hv4)
    have hne69_2 : oct2.val[0]! ≠ 69#u8 := fun h => hne4_2 (by rw [h]; decide)
    obtain ⟨hobl, hobb0, _, _, _⟩ := hobk1 oct2 (ho2l.trans ho1l)
    obtain ⟨slP, qbkP, hmutP, _, hqspecP⟩ := pollInv_at_hand_mut slotRoom portsIn slotsIn slots hSlots hinv1
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hmut1.symm.trans hmutP)
    obtain ⟨_, _, hathand2, hinv2⟩ := hqspecP (obk1 oct2) (fun hc => by rw [hfit1.1] at hc; cases hc)
    have hinv2' : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) } :=
      pollInv_with_ports_only_meta portsIn slotsIn slots hinv2 (Table.portsOnlyMeta_refl _) rfl rfl
        hinv2.reach.host_limit_le hinv2.reach.port_limit_le
    have hmeta2 : AtHandMeta slotRoom
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) } len oct2.val[0]! := by
      intro slX hslX; obtain rfl := Library.ok_inj (hathand2.symm.trans hslX)
      exact ⟨by rw [hobl]; exact hsl1L, hobb0⟩
    have hpot2 : gluePot K_wrap6 K_want4 K_want6 slotsIn
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) } =
        gluePot K_wrap6 K_want4 K_want6 slotsIn s :=
      (waitingSum_at_hand_mut hSlots (slotPot K_wrap6 K_want4 K_want6) hv1 hmut1 (obk1 oct2)).trans hpot1
    obtain ⟨_, _, _, hc11⟩ := glue_send_made_true_amortized driver portRoom routeRoom slotRoom
      portsIn routesIn slotsIn slots rule hPorts hRoutes hSlots hRep hWork hPlaces hFrame
      hinv2'.reach hfit1.1 hsz1 hmeta2 hpos hmtu hmax (Or.inr hne4_2) h11
    rw [hpot2] at hc11; dsimp only at hc11
    simp only [hne69_2, ↓reduceIte, ht1] at hc11
    dsimp only at hcJ; omega
  | Pass held =>
    dsimp only at hcJ
    have hpass := glue_pass_true_non4_pass driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hFrame hsz hpos hmtu hmax hv4
      hinv1 hfit1 (hpass1 held rfl) ht1 hpot1 hmeta1 (hp20 held rfl) hcJ hsz1 hRem
    omega

theorem glue_pass_true_amortized
    {K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b : Nat}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    (hFrame : PlacesFrameWorkContract K_wrap6 K_want4 K_want6 K_arrive_up K_arrive_done K_arrive_b)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R} {len c : Nat} {b0 : U8}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hmeta : AtHandMeta slotRoom s len b0)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hv4len : b0.val / 16 = 4 → len ≤ 65535)
    (hrun : (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s true).run =
      ok (s', c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    c + gluePot K_wrap6 K_want4 K_want6 slotsIn s' ≤
      gluePot K_wrap6 K_want4 K_want6 slotsIn s +
      880 * (slotsIn slots).length +
      (if b0.val / 16 = 4 then 3975 else 3828) * (portsIn s.table.ports).length +
      126 * (routesIn s.table.routes).length +
      (if b0.val / 16 = 4 then 115 else 92) * MTU.val +
      (if b0.val / 16 = 4 then 62460 + 2 * K_want4
       else 27484 + 2 * K_wrap6 + 2 * max K_want4 K_want6) := by
  have hfit0 : AtHandFit slotRoom s := ⟨hlent, fun slX hslX => by obtain ⟨hL, _⟩ := hmeta slX hslX; exact ⟨by omega, by omega⟩⟩
  have hpassNat := (Counted.router.Router.pass.erase portRoom routeRoom slotRoom rule (recording driver)
    s true s').mpr ⟨c, hrun⟩
  obtain ⟨sEnd, hpass0, hinvEnd, hlEnd⟩ :=
    pass_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces true (PollInv.mk hs rfl rfl) hfit0
  obtain rfl := Library.ok_inj (hpassNat.symm.trans hpass0)
  have hszEnd : RouterSizedInv portsIn routesIn n s' :=
    ⟨by rw [hinvEnd.ports_len]; exact hsz.1, by rw [hinvEnd.routes_eq]; exact hsz.2.1,
     by rw [hinvEnd.routes_eq, Effect.Router.pass_index hpassNat]; exact hsz.2.2⟩
  refine ⟨hinvEnd.reach, hlEnd, hszEnd, ?_⟩
  by_cases hv4 : b0.val / 16 = 4
  · simp only [hv4, ↓reduceIte]
    exact glue_pass_true_v4 driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hFrame hs hlent hsz hmeta hpos hmtu hmax (hv4len hv4) hv4 hrun
  · simp only [hv4, ↓reduceIte]
    exact glue_pass_true_non4 driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces hFrame hs hlent hsz hmeta hpos hmtu hmax hv4 hrun

end GluePassTrue

end RouterProofs.Top
