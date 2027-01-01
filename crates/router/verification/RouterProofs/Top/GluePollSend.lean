import RouterProofs.Top.GluePollPass

/-! # `pass(..., false)` work bound for `Device::send`

Provides `glue_pass_false_work`, discharging `PollSendStateContract.pass_false_bound`
(`≤ 128 * S + 4096 * P + 96 * R + 60 * MTU + 115000`) for `Device::send`,
including the `sl0.len = 0` edge case. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

section GlueSend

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

private theorem better_hop_host_none
    {s : router.Router Ports Routes Slots R} {from_ : rules.Origin} {o : Option message.Neighbor} {c : Nat}
    (hrun : (Counted.router.Router.better_hop portRoom routeRoom slotRoom rule (recording driver)
      s from_ .Host).run = ok (o, c)) : o = none := by
  have hnat := (Counted.router.Router.better_hop.erase portRoom routeRoom slotRoom rule (recording driver)
    s from_ .Host o).mpr ⟨c, hrun⟩
  unfold router.Router.better_hop at hnat
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hnat
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨oH, _, h3⟩ := Library.bind_ok_inv h2
  cases oH with
  | none => exact (Library.ok_inj h3).symm
  | some _ =>
    unfold table.Table.better_hop at h3
    cases from_ <;> exact (Library.ok_inj h3).symm

private theorem glue_send_made_false_anyV4
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} {len : Nat} {b0 : U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hidx : Work.IndexBitsLe (routesIn s.table.routes).length s.table.index)
    (hslen : (slotsIn s.queue.slots).length = (slotsIn slots).length)
    (hmeta : AtHandMeta slotRoom s len b0) (hv4 : b0.val / 16 = 4)
    (hpos : 0 < len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575) :
    Bounded (Counted.router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s false)
      (32670 + 2 * len + 40 * (slotsIn slots).length +
        488 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length) := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost ≤ 20 := by cost_norm; omega
  unfold Bounded
  intro res ctot htot
  unfold Counted.router.Router.send_made at htot
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit htot
  have hc0 := pollRunTickInv h0
  obtain ⟨⟨sl, back⟩, cm, c2, hm, h2, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hcm := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le hm
  have hmutNat := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (sl, back)).mpr ⟨cm, hm⟩
  obtain ⟨b0m, hb0m, hback0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutNat.symm.trans hb0m)
  obtain ⟨hset1, hv1⟩ := hback0 { sl with time := s.table.now }
  have hslMeta : sl.len.val = len ∧ sl.octets.val[0]! = b0 := by
    obtain ⟨_, hbM, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    exact hmeta sl (by rw [(Library.ok_pair_inj (hmutNat.symm.trans hbM)).1]; exact Queue.at_hand_spec hSlots s.queue hv.at_hand_lt)
  have hmeta1 : AtHandMeta slotRoom { s with queue := back { sl with time := s.table.now } } len b0 := by
    intro slX hslX
    obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s.queue hv.at_hand_lt
    obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmutNat.symm.trans hbM)
    obtain rfl := Library.ok_inj (hslX.symm.trans (Queue.at_hand_spec hSlots _ hv1.at_hand_lt))
    have hget : (slotsIn (back { sl with time := s.table.now }).slots)[(back { sl with time := s.table.now }).at_hand.val]'hv1.at_hand_lt =
        { sl with time := s.table.now } := by
      simp only [hbEq, (hspM { sl with time := s.table.now }).2.2.2.2, (hspM { sl with time := s.table.now }).1]
      exact List.getElem_set_self (by rw [List.length_set]; exact hv.at_hand_lt)
    rw [hget]; exact hslMeta
  have hlen1 : (slotsIn (back { sl with time := s.table.now }).slots).length = (slotsIn slots).length := by
    rw [hset1, List.length_set]; exact hslen
  obtain ⟨⟨f, sJ⟩, cJ, cG, hJ, hG, rfl⟩ := _root_.Counted.run_bind_inv_explicit h2
  obtain ⟨htJ, _, _, hslenJ, hvJ, _, _, hcJ⟩ :=
    glue_judge_made_anyV4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts hRoutes hSlots (s := { s with queue := back { sl with time := s.table.now } })
      hv1 hidx hmeta1 hv4 hpos hmtu hmax hJ
  dsimp only at htJ hcJ
  cases f with
  | Answer _ | Tell _ _ | Drop _ => have hcG := (pollRunPureInv hG).2; omega
  | Pass held =>
    have hcG := (glue_go_false_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots held hvJ (hslenJ.trans hlen1)).run_le hG
    rw [htJ] at hcG; omega

private theorem glue_pass_false_leave_v4 (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {P : Nat} {routes : Routes} {sx syEnd : router.Router Ports Routes Slots R}
    {orig : rules.Origin} {held : memory.Held} {len cL : Nat} {b0 : U8}
    (hinvX : PollInv portsIn slotsIn slots P routes sx) (hlentX : sx.is_lent = false)
    (hmetaX : AtHandMeta slotRoom sx len b0) (hv4oX : AtHandV4Opts slotRoom sx)
    (hv4 : b0.val / 16 = 4) (h20 : 20 ≤ len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hhop4 : b0.val / 16 = 4 → held.hop = .Host ∨ ∃ p a4, held.hop = .Port p (.V4 a4))
    (hL : (Counted.router.Router.leave portRoom routeRoom slotRoom rule (recording driver) sx orig held false).run =
      ok (syEnd, cL)) :
    cL ≤ (match held.hop with | .Host => 0 | .Port _ _ => 3085 + 1496 * P) +
      40 * (slotsIn slots).length + 4 * P + 100 := by
  unfold Counted.router.Router.leave at hL
  obtain ⟨_, l0, l1, hl0, hl1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hL
  have hcl0 := pollRunTickInv hl0
  obtain ⟨bHop, l2, l3, hl2, hl3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl1
  obtain ⟨sy, l4, l5, hl4, hl5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl3
  have hgo0 : bHop = false → l2 = 0 →
      l0 + (l2 + (l4 + l5)) ≤ 40 * (slotsIn slots).length + 4 * P + 100 := by
    rintro rfl rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl4
    obtain ⟨rfl, rfl⟩ := pollRunPureInv hl4
    obtain ⟨_, _, hvX, _⟩ := hinvX.reach.base.queue_valid
    have hc5 := (glue_go_false_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots held hvX hinvX.reach.base.slots_len).run_le hl5
    rw [hinvX.ports_len] at hc5; omega
  cases hhp : held.hop with
  | Host =>
    have hbF : bHop = false ∧ l2 = 0 := by
      cases orig with | Host => exact pollRunPureInv hl2 | Port _ => rw [hhp] at hl2; exact pollRunPureInv hl2
    have := hgo0 hbF.1 hbF.2; omega
  | Port p a =>
    cases orig with
    | Host => obtain ⟨hb0, hl20⟩ := pollRunPureInv hl2; have := hgo0 hb0 hl20; omega
    | Port pIn =>
      rw [hhp] at hl2 hl4; obtain ⟨rfl, rfl⟩ := pollRunPureInv hl2
      simp only [↓reduceIte] at hl4
      have hcl4 := (glue_go_a_hop_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hinvX.reach.base hmetaX h20 hmtu hv4oX (fun h => hhp ▸ hhop4 h)).run_le hl4
      simp only [hv4, ne_eq, not_true_eq_false, ↓reduceIte, hinvX.ports_len] at hcl4
      have hghNat := (Counted.router.Router.go_a_hop.erase portRoom routeRoom slotRoom rule (recording driver)
        sx (.Port pIn) (.Port p a) sy).mpr ⟨l4, hl4⟩
      obtain ⟨sy', hgh', hinvY, _, _⟩ :=
        go_a_hop_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots (.Port pIn) (.Port p a) hinvX hlentX
          ⟨hlentX, fun slX hslX => by obtain ⟨hL', _⟩ := hmetaX slX hslX; exact ⟨by omega, by omega⟩⟩ hv4oX
          (fun slX hslX => by obtain ⟨hL', _⟩ := hmetaX slX hslX; omega)
      obtain rfl := Library.ok_inj (hghNat.symm.trans hgh')
      obtain ⟨_, _, hvY, _⟩ := hinvY.reach.base.queue_valid
      have hc5 := (glue_go_false_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots held hvY hinvY.reach.base.slots_len).run_le hl5
      rw [hinvY.ports_len] at hc5; dsimp only; omega

private theorem glue_pass_false_leave_non4 (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {P : Nat} {routes : Routes} {sx syEnd : router.Router Ports Routes Slots R}
    {orig : rules.Origin} {held : memory.Held} {len cL : Nat} {b0 : U8}
    (hinvX : PollInv portsIn slotsIn slots P routes sx) (hlentX : sx.is_lent = false)
    (hmetaX : AtHandMeta slotRoom sx len b0) (hv4oX : AtHandV4Opts slotRoom sx)
    (hv4 : b0.val / 16 ≠ 4) (h20 : 20 ≤ len) (hmtu : len ≤ MTU.val) (hmax : len ≤ 65575)
    (hL : (Counted.router.Router.leave portRoom routeRoom slotRoom rule (recording driver) sx orig held false).run =
      ok (syEnd, cL)) :
    cL ≤ 40 * (slotsIn slots).length + 4 * P + 130 := by
  unfold Counted.router.Router.leave at hL
  obtain ⟨_, l0, l1, hl0, hl1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hL
  have hcl0 := pollRunTickInv hl0
  obtain ⟨bHop, l2, l3, hl2, hl3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl1
  obtain ⟨sz, l4, l5, hl4, hl5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hl3
  have hfalse : bHop = false → l2 = 0 →
      l0 + (l2 + (l4 + l5)) ≤ 40 * (slotsIn slots).length + 4 * P + 130 := by
    rintro rfl rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hl4
    obtain ⟨rfl, rfl⟩ := pollRunPureInv hl4
    obtain ⟨_, _, hvX, _⟩ := hinvX.reach.base.queue_valid
    have hc5 := (glue_go_false_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
      hPorts hSlots held hvX hinvX.reach.base.slots_len).run_le hl5
    rw [hinvX.ports_len] at hc5; omega
  cases orig with
  | Host => obtain ⟨hb0, hl20⟩ := pollRunPureInv hl2; exact hfalse hb0 hl20
  | Port pIn =>
    cases hhp : held.hop with
    | Host => rw [hhp] at hl2; obtain ⟨hb0, hl20⟩ := pollRunPureInv hl2; exact hfalse hb0 hl20
    | Port p a =>
      rw [hhp] at hl2 hl4; obtain ⟨rfl, rfl⟩ := pollRunPureInv hl2
      simp only [↓reduceIte] at hl4
      have hcl4 := (glue_go_a_hop_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hinvX.reach.base hmetaX h20 hmtu hv4oX (fun h4 => absurd h4 hv4)).run_le hl4
      rw [ite_eq_left hv4] at hcl4
      have hghNat := (Counted.router.Router.go_a_hop.erase portRoom routeRoom slotRoom rule (recording driver)
        sx (.Port pIn) (.Port p a) sz).mpr ⟨l4, hl4⟩
      obtain ⟨sz', hgh', hinvZ, _, _⟩ :=
        go_a_hop_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots (.Port pIn) (.Port p a) hinvX hlentX
          ⟨hlentX, fun slX hslX => by obtain ⟨hL', _⟩ := hmetaX slX hslX; exact ⟨by omega, by omega⟩⟩ hv4oX
          (fun slX hslX => by obtain ⟨hL', _⟩ := hmetaX slX hslX; omega)
      obtain rfl := Library.ok_inj (hghNat.symm.trans hgh')
      obtain ⟨_, _, hvZ, _⟩ := hinvZ.reach.base.queue_valid
      have hc5 := (glue_go_false_work driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots held hvZ hinvZ.reach.base.slots_len).run_le hl5
      rw [hinvZ.ports_len] at hc5; omega

private theorem glue_pass_false_v4 (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn) (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {n : Sizes} {s sEnd : router.Router Ports Routes Slots R} {w0 fr0 : List Nat} {sl0 : memory.Slot MTU} {ctot : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hfit : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → sl.len.val ≤ MTU.val ∧ sl.len.val ≤ 65575)
    (hsz : RouterSizedInv portsIn routesIn n s) (hv0 : Queue.Valid slotsIn s.queue s.read_by_net w0 fr0)
    (hmeta0 : AtHandMeta slotRoom s sl0.len.val sl0.octets.val[0]!)
    (hpos : 0 < sl0.len.val) (hlen0 : sl0.len.val ≤ MTU.val) (hmax0 : sl0.len.val ≤ 65575)
    (hv4 : sl0.octets.val[0]!.val / 16 = 4)
    (htot : (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s false).run = ok (sEnd, ctot)) :
    ctot ≤ 128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000 := by
  have hfixP : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.queue.Queue.at_hand_mut.cost +
      Counted.memory.Slot.octets_mut.cost + Counted.table.Table.count.cost + 1 + 1 ≤ 60 := by
    cost_norm; omega
  have haeFix : Counted.options.quad.cost + Counted.message.outgoing.cost + 350 ≤ 380 := by
    cost_norm; omega
  have hP : (portsIn s.table.ports).length ≤ n.ports := hsz.1
  have hR : (routesIn s.table.routes).length ≤ n.routes := hsz.2.1
  unfold Counted.router.Router.pass at htot
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit htot
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨⟨f, s1⟩, cJ, cRem, hJ, hRem, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hJnat := (Counted.router.Router.judge.erase portRoom routeRoom slotRoom rule (recording driver)
    s false (f, s1)).mpr ⟨cJ, hJ⟩
  obtain ⟨f0, s10, hJ0, hinv1, hfit1, hpass1, hans1⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep false (PollInv.mk hs rfl rfl) ⟨hlent, hfit⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hJnat.symm.trans hJ0))
  obtain ⟨ht1, _, _, hslen1, hv1, _, hmeta1, hp20, _, hcJ⟩ :=
    glue_judge_v4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts hRoutes hSlots hv0 hsz.2.2 hmeta0 hv4 hpos hlen0 hmax0 hJ
  cases f with
  | Drop e =>
    obtain ⟨_, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin e).run_le h4
    have hc5 := (pollRunPureInv h5).2
    dsimp only at hcJ; omega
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
    obtain ⟨_, _, _, hidx2, hinv2, hfb2, hc6⟩ :=
      glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hinvT1.reach ht1Idx hmeta1 hpos hlen0 h6
    simp only [hv4, ↓reduceIte, ht1P, ht1R] at hc6
    cases told with
    | none => have hc7 := (pollRunPureInv h7).2; dsimp only at hcJ; omega
    | some rlen =>
      obtain ⟨oct1, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
      obtain ⟨hidx, hc8⟩ := pollRunLiftInv h8
      obtain ⟨hrMtu, hr4, _⟩ := hfb2 rlen rfl
      obtain ⟨h28, h576, hb69⟩ := hr4 hv4
      obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
      have hs2Idx : Work.IndexBitsLe (routesIn s2.table.routes).length s2.table.index := by
        rw [hinv2.routes_eq, hidx2]; exact ht1Idx
      have hc9 := (glue_pass_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hinv2.reach.base hs2Idx (by omega) (by omega) (by omega)
        (Or.inl (ho1b0.trans hb69))).run_le h9
      simp only [ho1b0.trans hb69, ↓reduceIte, hinv2.ports_len, hinv2.routes_eq, ht1P, ht1R] at hc9
      dsimp only at hcJ; omega
  | Answer me =>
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
    obtain ⟨ho1l, ho1b0, hobk1⟩ := slot_octets_mut_meta hsl1L hsl1B0 hpos hlen0 homut1
    obtain ⟨oct2, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (Work.Message.answer_echo_work oct1 me id).run_le h10
    have haeNat := (Counted.message.answer_echo.erase oct1 me id oct2).mpr ⟨c10, h10⟩
    obtain ⟨ha4, ha6⟩ := hans1 me rfl sl1 hsl1Ah
    obtain ⟨oct2', hae', ho2l⟩ := Library.ok_of_spec (Effect.Message.answer_echo_spec oct1 me id
      (fun h => by have := ha4 h; omega) (fun h _ => by have := ha6 h; omega))
    obtain rfl := Library.ok_inj (haeNat.symm.trans hae')
    obtain ⟨hobl, hobb0, _, _, _⟩ := hobk1 oct2 (ho2l.trans ho1l)
    obtain ⟨b1m, hb1m, hback1⟩ := Queue.valid_at_hand_mut hSlots s1.queue s1.read_by_net hv1
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut1.symm.trans hb1m)
    obtain ⟨hset1, hv2⟩ := hback1 (obk1 oct2)
    have hmeta2 : AtHandMeta slotRoom
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) }
        sl0.len.val oct2.val[0]! := by
      intro slX hslX
      obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
      obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmut1.symm.trans hbM)
      obtain rfl := Library.ok_inj (hslX.symm.trans (Queue.at_hand_spec hSlots _ hv2.at_hand_lt))
      have hget : (slotsIn (back1 (obk1 oct2)).slots)[(back1 (obk1 oct2)).at_hand.val]'hv2.at_hand_lt = obk1 oct2 := by
        simp only [hbEq, (hspM (obk1 oct2)).2.2.2.2, (hspM (obk1 oct2)).1]
        exact List.getElem_set_self (by rw [List.length_set]; exact hv1.at_hand_lt)
      rw [hget]; exact ⟨by rw [hobl, hsl1L], hobb0⟩
    have hlen2 : (slotsIn (back1 (obk1 oct2)).slots).length = (slotsIn slots).length := by
      rw [hset1, List.length_set, hslen1]; exact hs.base.slots_len
    have hc11 : c11 ≤ 32670 + 28 * sl0.len.val + 40 * (slotsIn slots).length +
        488 * (portsIn s.table.ports).length + 42 * (routesIn s.table.routes).length := by
      have hs1Idx : Work.IndexBitsLe (routesIn s1.table.routes).length s1.table.index := by
        rw [ht1]; exact hsz.2.2
      by_cases ho2v4 : oct2.val[0]!.val / 16 = 4
      · have h1 := (glue_send_made_false_anyV4 driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots
          (s := { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) })
          hv2 hs1Idx hlen2 hmeta2 ho2v4 hpos hlen0 hmax0).run_le h11
        dsimp only at h1; rw [ht1] at h1; omega
      · have h1 := (glue_send_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots
          (s := { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) })
          hv2 hs1Idx hlen2 hmeta2 hpos hlen0 hmax0 (Or.inr ho2v4)).run_le h11
        have hne69 : oct2.val[0]! ≠ 69#u8 := fun h => ho2v4 (by rw [h]; decide)
        simp only [hne69, ↓reduceIte, ht1] at h1; omega
    dsimp only at hcJ; omega
  | Pass held =>
    obtain ⟨obet, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    obtain ⟨_, hc4⟩ := glue_better_hop_step driver portRoom routeRoom slotRoom portsIn rule
      hPorts hmeta1 hpos hlen0 h4
    simp only [hv4, ↓reduceIte, ht1] at hc4
    have hhop4 : sl0.octets.val[0]!.val / 16 = 4 →
        held.hop = .Host ∨ ∃ p a4, held.hop = .Port p (.V4 a4) := by
      intro _
      cases hh : held.hop with
      | Host => exact Or.inl rfl
      | Port p addr =>
        obtain ⟨_, hwv1⟩ := (hpass1 held rfl).2 _ (Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt)
        obtain ⟨_, hb1⟩ := hmeta1 _ (Queue.at_hand_spec hSlots s1.queue hv1.at_hand_lt)
        cases addr with
        | V4 a4 => exact Or.inr ⟨p, a4, rfl⟩
        | V6 a6 =>
          obtain ⟨_, ha⟩ := hwv1.v4_hop_v4 (by dsimp only; rw [hb1]; exact hv4) p (.V6 a6) hh
          cases ha
    cases obet with
    | none =>
      have hcL := glue_pass_false_leave_v4 driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hinv1 hfit1.1 hmeta1 (hpass1 held rfl).1 hv4 (hp20 held rfl) hlen0 hmax0 hhop4 h5
      dsimp only at hcJ
      cases hhp : held.hop <;> (rw [hhp] at hcJ hcL; dsimp only at hcJ hcL; omega)
    | some better =>
      unfold Counted.router.Router.leave_and_tell at h5
      obtain ⟨_, t0, t1, ht0, ht1', rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
      have hct0 := pollRunTickInv ht0
      obtain ⟨⟨told, s2, out⟩, t2, t3, ht2, ht3, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht1'
      obtain ⟨hq2, hl2, _, hidx2, hinv2, hfb2, hct2⟩ :=
        glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hinv1.reach (by rw [ht1]; exact hsz.2.2) hmeta1 hpos hlen0 ht2
      simp only [hv4, ↓reduceIte, ht1] at hct2
      rw [ht1] at hinv2
      obtain ⟨s3, t4, t5, ht4, ht5, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht3
      have hmeta2 : AtHandMeta slotRoom s2 sl0.len.val sl0.octets.val[0]! :=
        fun slX hslX => hmeta1 slX (hq2 ▸ hslX)
      have hv4o2 : AtHandV4Opts slotRoom s2 :=
        fun slX hslX => (hpass1 held rfl).1 slX (hq2 ▸ hslX)
      have hlt4 := (Counted.router.Router.leave.erase portRoom routeRoom slotRoom rule (recording driver)
        s2 sl.origin held false s3).mpr ⟨t4, ht4⟩
      obtain ⟨s3', hlv', hinv3, _⟩ :=
        leave_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots hWork hPlaces sl.origin held false hinv2
          ⟨hl2.trans hfit1.1, fun slX hslX => by obtain ⟨hL', _⟩ := hmeta2 slX hslX; exact ⟨by omega, by omega⟩⟩
          hv4o2
          (fun slX hslX => ((hpass1 held rfl).2 slX (hq2 ▸ hslX)).1)
          (fun slX hslX => ((hpass1 held rfl).2 slX (hq2 ▸ hslX)).2)
      obtain rfl := Library.ok_inj (hlt4.symm.trans hlv')
      have hcL := glue_pass_false_leave_v4 driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hinv2 (hl2.trans hfit1.1) hmeta2 hv4o2 hv4 (hp20 held rfl) hlen0 hmax0 hhop4 ht4
      cases told with
      | none =>
        have hc5 := (pollRunPureInv ht5).2
        dsimp only at hcJ
        cases hhp : held.hop with
        | Host => rw [hhp] at h4; cases better_hop_host_none driver portRoom routeRoom slotRoom rule h4
        | Port _ _ => rw [hhp] at hcJ hcL; dsimp only at hcJ hcL; omega
      | some rlen =>
        obtain ⟨oct1, t6, t7, ht6, ht7, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht5
        obtain ⟨hidx, hct6⟩ := pollRunLiftInv ht6
        obtain ⟨hrMtu, hr4, _⟩ := hfb2 rlen rfl
        obtain ⟨h28, h576, hb69⟩ := hr4 hv4
        obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
        have hs3Idx : Work.IndexBitsLe (routesIn s3.table.routes).length s3.table.index := by
          rw [hinv3.routes_eq, Effect.Router.leave_index hlt4, hidx2, ht1]; exact hsz.2.2
        have hc7 := (glue_pass_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hinv3.reach.base hs3Idx (by omega) (by omega) (by omega)
          (Or.inl (ho1b0.trans hb69))).run_le ht7
        simp only [ho1b0.trans hb69, ↓reduceIte, hinv3.ports_len, hinv3.routes_eq] at hc7
        dsimp only at hcJ
        cases hhp : held.hop with
        | Host => rw [hhp] at h4; cases better_hop_host_none driver portRoom routeRoom slotRoom rule h4
        | Port _ _ => rw [hhp] at hcJ hcL; dsimp only at hcJ hcL; omega

private theorem glue_pass_false_non4 (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn) (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {n : Sizes} {s sEnd : router.Router Ports Routes Slots R} {w0 fr0 : List Nat} {sl0 : memory.Slot MTU} {ctot : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hfit : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl → sl.len.val ≤ MTU.val ∧ sl.len.val ≤ 65575)
    (hsz : RouterSizedInv portsIn routesIn n s) (hv0 : Queue.Valid slotsIn s.queue s.read_by_net w0 fr0)
    (hmeta0 : AtHandMeta slotRoom s sl0.len.val sl0.octets.val[0]!)
    (hpos : 0 < sl0.len.val) (hlen0 : sl0.len.val ≤ MTU.val) (hmax0 : sl0.len.val ≤ 65575)
    (hv4 : sl0.octets.val[0]!.val / 16 ≠ 4)
    (htot : (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s false).run = ok (sEnd, ctot)) :
    ctot ≤ 128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000 := by
  have hfixP : 1 + Counted.queue.Queue.impl.at_hand.cost + Counted.queue.Queue.at_hand_mut.cost +
      Counted.memory.Slot.octets_mut.cost + Counted.table.Table.count.cost + 1 + 1 ≤ 60 := by
    cost_norm; omega
  have haeFix : Counted.options.quad.cost + Counted.message.outgoing.cost + 350 ≤ 380 := by
    cost_norm; omega
  have hP : (portsIn s.table.ports).length ≤ n.ports := hsz.1
  have hR : (routesIn s.table.routes).length ≤ n.routes := hsz.2.1
  unfold Counted.router.Router.pass at htot
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit htot
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨⟨f, s1⟩, cJ, cRem, hJ, hRem, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hJnat := (Counted.router.Router.judge.erase portRoom routeRoom slotRoom rule (recording driver)
    s false (f, s1)).mpr ⟨cJ, hJ⟩
  obtain ⟨f0, s10, hJ0, hinv1, hfit1, hpass1, hans1⟩ :=
    judge_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep false (PollInv.mk hs rfl rfl) ⟨hlent, hfit⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hJnat.symm.trans hJ0))
  obtain ⟨ht1, _, _, hslen1, hv1, _, hmeta1, hp20, hansFam1, hcJ⟩ :=
    glue_judge_non4_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts hRoutes hSlots hv0 hsz.2.2 hmeta0 hv4 hpos hlen0 hmax0 hJ
  cases f with
  | Drop e =>
    obtain ⟨_, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hc4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin e).run_le h4
    have hc5 := (pollRunPureInv h5).2
    dsimp only at hcJ; omega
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
    obtain ⟨_, _, _, hidx2, hinv2, hfb2, hc6⟩ :=
      glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hinvT1.reach ht1Idx hmeta1 hpos hlen0 h6
    simp only [hv4, ↓reduceIte, ht1P, ht1R] at hc6
    have hc6' : c6 ≤ 8058 + 32 * sl0.len.val + 2549 * (portsIn s.table.ports).length +
        42 * (routesIn s.table.routes).length := by
      cases rep with
      | Redirect _ => dsimp only at hc6; split at hc6 <;> omega
      | _ => dsimp only at hc6; omega
    cases told with
    | none => have hc7 := (pollRunPureInv h7).2; dsimp only at hcJ; omega
    | some rlen =>
      obtain ⟨oct1, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
      obtain ⟨hidx, hc8⟩ := pollRunLiftInv h8
      obtain ⟨hrMtu, _, hr6⟩ := hfb2 rlen rfl
      obtain ⟨h48, h1280, hb6⟩ := hr6 hv4
      obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
      have hne4' : oct1.val[0]!.val / 16 ≠ 4 := by rw [ho1b0]; omega
      have hne69' : oct1.val[0]! ≠ 69#u8 := fun h => hne4' (by rw [h]; decide)
      have hs2Idx : Work.IndexBitsLe (routesIn s2.table.routes).length s2.table.index := by
        rw [hinv2.routes_eq, hidx2]; exact ht1Idx
      have hc9 := (glue_pass_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hinv2.reach.base hs2Idx (by omega) (by omega) (by omega)
        (Or.inr hne4')).run_le h9
      simp only [hne69', ↓reduceIte, hinv2.ports_len, hinv2.routes_eq, ht1P, ht1R] at hc9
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
    obtain ⟨ho1l, ho1b0, hobk1⟩ := slot_octets_mut_meta hsl1L hsl1B0 hpos hlen0 homut1
    obtain ⟨oct2, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
    have hc10 := (Work.Message.answer_echo_work oct1 (.V6 a6) id).run_le h10
    have haeNat := (Counted.message.answer_echo.erase oct1 (.V6 a6) id oct2).mpr ⟨c10, h10⟩
    obtain ⟨_, ha6⟩ := hans1 (.V6 a6) rfl sl1 hsl1Ah
    obtain ⟨ho2l, _, ho2ne4⟩ := answer_echo_len_b0 oct1 oct2 (.V6 a6) id
      (fun ⟨_, hc⟩ => by cases hc) (fun _ _ => by have := ha6 ⟨a6, rfl⟩; omega) haeNat
    have hne4_2 : oct2.val[0]!.val / 16 ≠ 4 := ho2ne4 a6 rfl (by rw [ho1b0]; exact hv4)
    have hne69_2 : oct2.val[0]! ≠ 69#u8 := fun h => hne4_2 (by rw [h]; decide)
    obtain ⟨hobl, hobb0, _, _, _⟩ := hobk1 oct2 (ho2l.trans ho1l)
    obtain ⟨b1m, hb1m, hback1⟩ := Queue.valid_at_hand_mut hSlots s1.queue s1.read_by_net hv1
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut1.symm.trans hb1m)
    obtain ⟨hset1, hv2⟩ := hback1 (obk1 oct2)
    have hmeta2 : AtHandMeta slotRoom
        { s1 with table := { s1.table with identification := id }, queue := back1 (obk1 oct2) }
        sl0.len.val oct2.val[0]! := by
      intro slX hslX
      obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
      obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmut1.symm.trans hbM)
      obtain rfl := Library.ok_inj (hslX.symm.trans (Queue.at_hand_spec hSlots _ hv2.at_hand_lt))
      have hget : (slotsIn (back1 (obk1 oct2)).slots)[(back1 (obk1 oct2)).at_hand.val]'hv2.at_hand_lt = obk1 oct2 := by
        simp only [hbEq, (hspM (obk1 oct2)).2.2.2.2, (hspM (obk1 oct2)).1]
        exact List.getElem_set_self (by rw [List.length_set]; exact hv1.at_hand_lt)
      rw [hget]; exact ⟨by rw [hobl, hsl1L], hobb0⟩
    have hlen2 : (slotsIn (back1 (obk1 oct2)).slots).length = (slotsIn slots).length := by
      rw [hset1, List.length_set, hslen1]; exact hs.base.slots_len
    have hc11 := (glue_send_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hv2 (by rw [ht1]; exact hsz.2.2) hlen2 hmeta2 hpos hlen0 hmax0 (Or.inr hne4_2)).run_le h11
    simp only [hne69_2, ↓reduceIte, ht1] at hc11
    dsimp only at hcJ; omega
  | Pass held =>
    obtain ⟨obet, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    obtain ⟨hbet6, hc4⟩ := glue_better_hop_step driver portRoom routeRoom slotRoom portsIn rule
      hPorts hmeta1 hpos hlen0 h4
    simp only [hv4, ↓reduceIte, ht1] at hc4
    cases obet with
    | none =>
      have hcL := glue_pass_false_leave_non4 driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hinv1 hfit1.1 hmeta1 (hpass1 held rfl).1 hv4 (hp20 held rfl) hlen0 hmax0 h5
      dsimp only at hcJ
      cases hhp : held.hop <;> (rw [hhp] at hcJ; dsimp only at hcJ; omega)
    | some better =>
      obtain ⟨b6, hb6eq⟩ := hbet6 better rfl hv4
      unfold Counted.router.Router.leave_and_tell at h5
      obtain ⟨_, t0, t1, ht0, ht1', rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
      have hct0 := pollRunTickInv ht0
      obtain ⟨⟨told, s2, out⟩, t2, t3, ht2, ht3, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht1'
      obtain ⟨hq2, hl2, _, hidx2, hinv2, hfb2, hct2⟩ :=
        glue_report_step driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hinv1.reach (by rw [ht1]; exact hsz.2.2) hmeta1 hpos hlen0 ht2
      simp only [hv4, ↓reduceIte, show ∃ b6, better.address = .V6 b6 from ⟨b6, hb6eq⟩, ht1] at hct2
      rw [ht1] at hinv2
      obtain ⟨s3, t4, t5, ht4, ht5, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht3
      have hmeta2 : AtHandMeta slotRoom s2 sl0.len.val sl0.octets.val[0]! :=
        fun slX hslX => hmeta1 slX (hq2 ▸ hslX)
      have hv4o2 : AtHandV4Opts slotRoom s2 :=
        fun slX hslX => (hpass1 held rfl).1 slX (hq2 ▸ hslX)
      have hcL := glue_pass_false_leave_non4 driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
        hPorts hSlots hinv2 (hl2.trans hfit1.1) hmeta2 hv4o2 hv4 (hp20 held rfl) hlen0 hmax0 ht4
      have hlt4 := (Counted.router.Router.leave.erase portRoom routeRoom slotRoom rule (recording driver)
        s2 sl.origin held false s3).mpr ⟨t4, ht4⟩
      obtain ⟨s3', hlv', hinv3, _⟩ :=
        leave_poll_ok driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
          hPorts hSlots hWork hPlaces sl.origin held false hinv2
          ⟨hl2.trans hfit1.1, fun slX hslX => by obtain ⟨hL', _⟩ := hmeta2 slX hslX; exact ⟨by omega, by omega⟩⟩
          hv4o2
          (fun slX hslX => ((hpass1 held rfl).2 slX (hq2 ▸ hslX)).1)
          (fun slX hslX => ((hpass1 held rfl).2 slX (hq2 ▸ hslX)).2)
      obtain rfl := Library.ok_inj (hlt4.symm.trans hlv')
      cases told with
      | none =>
        have hc5 := (pollRunPureInv ht5).2
        dsimp only at hcJ
        cases hhp : held.hop with
        | Host => rw [hhp] at h4; cases better_hop_host_none driver portRoom routeRoom slotRoom rule h4
        | Port _ _ => rw [hhp] at hcJ; dsimp only at hcJ; omega
      | some rlen =>
        obtain ⟨oct1, t6, t7, ht6, ht7, rfl⟩ := _root_.Counted.run_bind_inv_explicit ht5
        obtain ⟨hidx, hct6⟩ := pollRunLiftInv ht6
        obtain ⟨hrMtu, _, hr6⟩ := hfb2 rlen rfl
        obtain ⟨h48, h1280, hb6⟩ := hr6 hv4
        obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out rlen oct1 hidx (by omega)
        have hne4' : oct1.val[0]!.val / 16 ≠ 4 := by rw [ho1b0]; omega
        have hne69' : oct1.val[0]! ≠ 69#u8 := fun h => hne4' (by rw [h]; decide)
        have hs3Idx : Work.IndexBitsLe (routesIn s3.table.routes).length s3.table.index := by
          rw [hinv3.routes_eq, Effect.Router.leave_index hlt4, hidx2, ht1]; exact hsz.2.2
        have hc7 := (glue_pass_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hinv3.reach.base hs3Idx (by omega) (by omega) (by omega)
          (Or.inr hne4')).run_le ht7
        simp only [hne69', ↓reduceIte, hinv3.ports_len, hinv3.routes_eq] at hc7
        dsimp only at hcJ
        cases hhp : held.hop with
        | Host => rw [hhp] at h4; cases better_hop_host_none driver portRoom routeRoom slotRoom rule h4
        | Port _ _ => rw [hhp] at hcJ; dsimp only at hcJ; omega

private theorem glue_pass_false_zero (hSlots : Keeps slotRoom slotsIn)
    {n : Sizes} {s sEnd : router.Router Ports Routes Slots R} {w0 fr0 : List Nat} {ctot : Nat}
    (hv0 : Queue.Valid slotsIn s.queue s.read_by_net w0 fr0)
    (hzero : ((slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt).len.val = 0)
    (htot : (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s false).run = ok (sEnd, ctot)) :
    ctot ≤ 128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000 := by
  have hfixZ : 10 + 3 * Counted.queue.Queue.impl.at_hand.cost + Counted.memory.Slot.impl.octets.cost +
      Counted.table.Table.count.cost + Counted.router.refused.cost ≤ 100 := by
    cost_norm; omega
  have hah0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  set sl0 := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt
  have hread0 : ∀ (oct : Slice U8), oct.length = 0 →
      (∀ o c, (Counted.header.read oct).run = ok (o, c) → o = none ∧ c ≤ 2) := by
    intro oct ho0 o c hr
    have hnat := (Counted.header.read.erase oct o).mpr ⟨c, hr⟩
    unfold header.read at hnat
    have hemp : core.slice.Slice.is_empty oct = ok true := by
      simp [core.slice.Slice.is_empty, Slice.length] at ho0 ⊢; exact ho0
    rw [hemp, Std.bind_ok] at hnat; simp only [↓reduceIte] at hnat
    have hnat' : o = none := (Library.ok_inj hnat).symm
    unfold Counted.header.read at hr
    obtain ⟨_, ca, cb, ha, hb, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr
    have hca := pollRunTickInv ha
    obtain ⟨b, cc, cd, hc', hd, rfl⟩ := _root_.Counted.run_bind_inv_explicit hb
    obtain ⟨hbok, hcc⟩ := pollRunLiftInv hc'
    obtain rfl : b = true := Library.ok_inj (hbok.symm.trans hemp)
    simp only [↓reduceIte] at hd; obtain ⟨_, hcd⟩ := pollRunPureInv hd
    exact ⟨hnat', by omega⟩
  unfold Counted.router.Router.pass at htot
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit htot
  have hc0 := pollRunTickInv h0
  obtain ⟨sl, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le h2
  obtain ⟨⟨f, s1⟩, cJ, cRem, hJ, hRem, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  unfold Counted.router.Router.judge at hJ
  obtain ⟨_, j0, j1, hj0, hj1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hJ
  have hcj0 := pollRunTickInv hj0
  obtain ⟨_, j2, j3, hj2, hj3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj1
  have hcj2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le hj2
  obtain ⟨⟨r1, sA⟩, j4, j5, hj4, hj5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj3
  have hzeroA : (∀ slX, queue.Queue.impl.at_hand slotRoom sA.queue = ok slX → slX.len.val = 0) ∧ j4 ≤ 3000 := by
    have hfixA : 6 + 2 * Counted.queue.Queue.impl.at_hand.cost + Counted.view.Packet.of.cost +
        Counted.view.Packet.impl.changed.cost + Counted.memory.Slot.impl.octets.cost +
        Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.octets_mut.cost + 2500 ≤ 3000 := by
      cost_norm; omega
    unfold Counted.router.Router.ask_received at hj4
    obtain ⟨_, a0, a1, ha0, ha1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj4
    have hca0 := pollRunTickInv ha0
    obtain ⟨_, a2, a3, ha2, ha3, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha1
    have hca2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le ha2
    obtain ⟨_, a4, a5, ha4, ha5, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha3
    have hca4 := (Counted.view.Packet.of.bounded _).run_le ha4
    obtain ⟨⟨_, t1, pkt1⟩, a6, a7, ha6, ha7, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha5
    have hca6 := (pollRunStorageInv ha6).2
    obtain ⟨cf, a8, a9, ha8, ha9, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha7
    have hca8 := (pollRunLiftInv ha8).2
    cases cf with
    | Break _ =>
      obtain ⟨_, a10, a11, ha10, ha11, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha9
      have hca10 := (pollRunLiftInv ha10).2
      obtain ⟨heq, hca11⟩ := pollRunPureInv ha11; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
      exact ⟨fun slX hslX => by obtain rfl := Library.ok_inj (hah0.symm.trans hslX); exact hzero, by omega⟩
    | Continue _ =>
      obtain ⟨oc, a10, a11, ha10, ha11, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha9
      have hca10 := (Counted.view.Packet.impl.changed.bounded pkt1).run_le ha10
      cases oc with
      | none =>
        obtain ⟨heq, hca11⟩ := pollRunPureInv ha11; obtain ⟨_, rfl⟩ := Prod.mk.inj heq
        exact ⟨fun slX hslX => by obtain rfl := Library.ok_inj (hah0.symm.trans hslX); exact hzero, by omega⟩
      | some fl =>
        unfold Counted.router.Router.change at ha11
        obtain ⟨_, k0, k1, hk0, hk1, rfl⟩ := _root_.Counted.run_bind_inv_explicit ha11
        have hck0 := pollRunTickInv hk0
        obtain ⟨slC, k2, k3, hk2, hk3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk1
        have hck2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s.queue).run_le hk2
        have hslCeq : slC = sl0 := Library.ok_inj ((Counted.queue.Queue.impl.at_hand.erase slotRoom s.queue slC).mpr ⟨k2, hk2⟩ |>.symm.trans hah0)
        obtain ⟨octC, k4, k5, hk4, hk5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk3
        have hck4 := (Counted.memory.Slot.impl.octets.bounded slC).run_le hk4
        have hoctC0 : octC.length = 0 := by
          have hnat := (Counted.memory.Slot.impl.octets.erase slC octC).mpr ⟨k4, hk4⟩
          obtain ⟨o', ho', _, hl'⟩ := Effect.Memory.slot_octets_ok slC (by rw [hslCeq, hzero]; omega)
          obtain rfl := Library.ok_inj (hnat.symm.trans ho'); rw [hl', hslCeq, hzero]
        obtain ⟨oC, k6, k7, hk6, hk7, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk5
        obtain ⟨rfl, hck6⟩ := hread0 octC hoctC0 oC k6 hk6
        obtain ⟨mbt, k8, k9, hk8, hk9, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk7
        have hck8 := (pollRunPureInv hk8).2
        obtain ⟨⟨slM, bkM⟩, k10, k11, hk10, hk11, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk9
        have hck10 := (Counted.queue.Queue.at_hand_mut.bounded slotRoom s.queue).run_le hk10
        have hmutM := (Counted.queue.Queue.at_hand_mut.erase slotRoom s.queue (slM, bkM)).mpr ⟨k10, hk10⟩
        have hslMeq : slM = sl0 := by
          obtain ⟨_, hm2, _⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
          exact (Library.ok_pair_inj (hmutM.symm.trans hm2)).1
        obtain ⟨⟨_, slM2⟩, k12, k13, hk12, hk13, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk11
        unfold Counted.memory.Slot.set_flow at hk12
        obtain ⟨_, f0, f1, hf0, hf1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hk12
        have hcf0 := pollRunTickInv hf0
        obtain ⟨⟨octM, obkM⟩, f2, f3, hf2, hf3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hf1
        have hcf2 := (Counted.memory.Slot.octets_mut.bounded _).run_le hf2
        have hoctM0 : octM.length = 0 := by
          have hnat := (Counted.memory.Slot.octets_mut.erase _ (octM, obkM)).mpr ⟨f2, hf2⟩
          obtain ⟨o', _, ho', _, hl', _⟩ := Effect.Memory.slot_octets_mut_ok
            { slM with is_silent := slM.is_silent || decide (¬ mbt = true) }
            (by dsimp only; rw [hslMeq, hzero]; omega)
          obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hnat.symm.trans ho'); rw [hl']; dsimp only; rw [hslMeq, hzero]
        obtain ⟨⟨_, octM2⟩, f4, f5, hf4, hf5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hf3
        have hcf4 := (Counted.flows.write.work octM fl).run_le hf4
        obtain ⟨heq5, hcf5⟩ := pollRunPureInv hf5; obtain ⟨_, rfl⟩ := Prod.mk.inj heq5
        obtain ⟨heq13, hck13⟩ := pollRunPureInv hk13; obtain ⟨_, rfl⟩ := Prod.mk.inj heq13
        have hlenM2 : (obkM octM2).len.val = 0 := by
          have hnat := (Counted.memory.Slot.octets_mut.erase _ (octM, obkM)).mpr ⟨f2, hf2⟩
          unfold memory.Slot.octets_mut at hnat
          obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hnat
          dsimp only at h1
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
          show slM.len.val = 0; rw [hslMeq, hzero]
        refine ⟨fun slX hslX => ?_, by omega⟩
        obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots s.queue hv0.at_hand_lt
        obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmutM.symm.trans hbM)
        have hltA : (bkM (obkM octM2)).at_hand.val < (slotsIn (bkM (obkM octM2)).slots).length := by
          rw [hbEq, (hspM (obkM octM2)).2.2.2.2, (hspM (obkM octM2)).1, List.length_set]; exact hv0.at_hand_lt
        obtain rfl := Library.ok_inj (hslX.symm.trans (Queue.at_hand_spec hSlots _ hltA))
        have hget : (slotsIn (bkM (obkM octM2)).slots)[(bkM (obkM octM2)).at_hand.val]'hltA = obkM octM2 := by
          simp only [hbEq, (hspM (obkM octM2)).2.2.2.2, (hspM (obkM octM2)).1]
          exact List.getElem_set_self (by rw [List.length_set]; exact hv0.at_hand_lt)
        rw [hget]; exact hlenM2
  cases r1 with
  | Err ref =>
    obtain ⟨f0, j6, j7, hj6, hj7, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj5
    have hcj6 := (Counted.router.refused.bounded ref).run_le hj6
    have hrefNat := (Counted.router.refused.erase ref f0).mpr ⟨j6, hj6⟩
    obtain ⟨heq, hcj7⟩ := pollRunPureInv hj7; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    unfold router.refused at hrefNat
    cases ref with
    | Drop =>
      obtain rfl := Library.ok_inj hrefNat
      obtain ⟨_, m4, m5, hm4, hm5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
      have hcm4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin _).run_le hm4
      have hcm5 := (pollRunPureInv hm5).2
      omega
    | Reject =>
      obtain rfl := Library.ok_inj hrefNat
      obtain ⟨t1, m4, m5, hm4, hm5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
      have hcm4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin _).run_le hm4
      obtain ⟨⟨told, s2, out⟩, rRep, rAfter, hRep, hAfter, rfl⟩ := _root_.Counted.run_bind_inv_explicit hm5
      unfold Counted.router.Router.report at hRep
      obtain ⟨_, r0, r1', hr0, hr1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRep
      have hcr0 := pollRunTickInv hr0
      obtain ⟨slR, r2, r3, hr2, hr3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr1
      have hcr2 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom s1.queue).run_le hr2
      have hslR0 : slR.len.val = 0 := hzeroA.1 slR ((Counted.queue.Queue.impl.at_hand.erase slotRoom s1.queue slR).mpr ⟨r2, hr2⟩)
      cases hslS : slR.is_silent with
      | true =>
        simp only [hslS, ↓reduceIte] at hr3
        obtain ⟨heq4, hcr4⟩ := pollRunPureInv hr3
        obtain rfl := (Prod.mk.inj heq4).1
        have hcr5 := (pollRunPureInv hAfter).2; omega
      | false =>
        simp only [hslS, Bool.false_eq_true, ↓reduceIte] at hr3
        obtain ⟨octR, q0, q1, hq0, hq1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hr3
        have hcq0 := (Counted.memory.Slot.impl.octets.bounded slR).run_le hq0
        have hoctR0 : octR.length = 0 := by
          have hnat := (Counted.memory.Slot.impl.octets.erase slR octR).mpr ⟨q0, hq0⟩
          obtain ⟨o', ho', _, hl'⟩ := Effect.Memory.slot_octets_ok slR (by rw [hslR0]; omega)
          obtain rfl := Library.ok_inj (hnat.symm.trans ho'); rw [hl', hslR0]
        obtain ⟨oR, q2, q3, hq2, hq3, rfl⟩ := _root_.Counted.run_bind_inv_explicit hq1
        obtain ⟨rfl, hcq2⟩ := hread0 octR hoctR0 oR q2 hq2
        obtain ⟨heq3, hcq3⟩ := pollRunPureInv hq3
        obtain rfl := (Prod.mk.inj heq3).1
        have hcr5 := (pollRunPureInv hAfter).2; omega
  | Ok _ =>
    obtain ⟨slA, j6, j7, hj6, hj7, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj5
    have hcj6 := (Counted.queue.Queue.impl.at_hand.bounded slotRoom sA.queue).run_le hj6
    have hslA0 : slA.len.val = 0 := hzeroA.1 slA ((Counted.queue.Queue.impl.at_hand.erase slotRoom sA.queue slA).mpr ⟨j6, hj6⟩)
    obtain ⟨octA, j8, j9, hj8, hj9, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj7
    have hcj8 := (Counted.memory.Slot.impl.octets.bounded slA).run_le hj8
    have hoctA0 : octA.length = 0 := by
      have hnat := (Counted.memory.Slot.impl.octets.erase slA octA).mpr ⟨j8, hj8⟩
      obtain ⟨o', ho', _, hl'⟩ := Effect.Memory.slot_octets_ok slA (by rw [hslA0]; omega)
      obtain rfl := Library.ok_inj (hnat.symm.trans ho'); rw [hl', hslA0]
    obtain ⟨oA, j10, j11, hj10, hj11, rfl⟩ := _root_.Counted.run_bind_inv_explicit hj9
    obtain ⟨rfl, hcj10⟩ := hread0 octA hoctA0 oA j10 hj10
    obtain ⟨heq11, hcj11⟩ := pollRunPureInv hj11; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq11
    obtain ⟨_, m4, m5, hm4, hm5, rfl⟩ := _root_.Counted.run_bind_inv_explicit hRem
    have hcm4 := (Counted.table.Table.count.bounded portRoom routeRoom s1.table sl.origin _).run_le hm4
    have hcm5 := (pollRunPureInv hm5).2
    omega

/-- Discharges `PollSendStateContract.pass_false_bound` for `Device::send`. -/
theorem glue_pass_false_work
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {n : Sizes} {s : router.Router Ports Routes Slots R}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hfit : ∀ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl →
      sl.len.val ≤ MTU.val ∧ sl.len.val ≤ 65575)
    (hsz : RouterSizedInv portsIn routesIn n s) :
    Bounded (Counted.router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s false)
      (128 * (slotsIn slots).length + 4096 * n.ports + 126 * n.routes + 60 * MTU.val + 115000) := by
  unfold Bounded
  intro sEnd ctot htot
  obtain ⟨w0, fr0, hv0, _⟩ := hs.base.queue_valid
  have hah0 := Queue.at_hand_spec hSlots s.queue hv0.at_hand_lt
  set sl0 := (slotsIn s.queue.slots)[s.queue.at_hand.val]'hv0.at_hand_lt
  obtain ⟨hlen0, hmax0⟩ := hfit sl0 hah0
  by_cases hpos : 0 < sl0.len.val
  · have hmeta0 : AtHandMeta slotRoom s sl0.len.val sl0.octets.val[0]! := fun slX hslX => by
      obtain rfl := Library.ok_inj (hah0.symm.trans hslX); exact ⟨rfl, rfl⟩
    by_cases hv4 : sl0.octets.val[0]!.val / 16 = 4
    · exact glue_pass_false_v4 driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces hs hlent hfit hsz hv0 hmeta0 hpos hlen0 hmax0 hv4 htot
    · exact glue_pass_false_non4 driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hRoutes hSlots hRep hWork hPlaces hs hlent hfit hsz hv0 hmeta0 hpos hlen0 hmax0 hv4 htot
  · exact glue_pass_false_zero driver portRoom routeRoom slotRoom slotsIn slots rule
      hSlots hv0 (by dsimp only [sl0] at hpos; omega) htot

end GlueSend

end RouterProofs.Top
