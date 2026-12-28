import RouterProofs.Top.GluePollPass
import RouterProofs.Top.BridgePollInv

/-! # `Router::fail` work bound and `glueAsked` decrease

Proves:
- `glue_fail_step`: discharges `PollSendStateContract.fail_step` with
  `c ≤ failCap n.ports n.routes S MTU.val` and `glueAsked s' + 1 ≤ glueAsked s`,
  showing that `pass_made(..., false)` only enqueues slots with `is_asked = false`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

section GlueFail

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

private theorem glue_settle_made_not_asked
    {t : table.Table Ports Routes} {from_ : rules.Origin} {seen : header.Seen}
    {found : table.Found} {hop : rules.Hop} {held : memory.Held}
    (hs : table.Table.settle portRoom routeRoom t from_ true seen found hop = ok (.Pass held)) :
    held.is_asked = false := by
  have hwnOut : ∀ port a f,
      table.Table.why_not_out portRoom routeRoom t none seen port a = ok (some f) →
      ∀ h, f ≠ .Pass h := by
    intro port a f hwn h; unfold table.Table.why_not_out at hwn
    obtain ⟨op, _, w1⟩ := Library.bind_ok_inv hwn
    cases op with
    | none => cases Option.some.inj (Library.ok_inj w1); intro hc; cases hc
    | some used =>
      obtain ⟨b, _, w2⟩ := Library.bind_ok_inv w1
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at w2; cases Option.some.inj (Library.ok_inj w2); intro hc; cases hc
      | true =>
        simp only [↓reduceIte] at w2
        obtain ⟨b1, _, w3⟩ := Library.bind_ok_inv w2
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at w3; cases Option.some.inj (Library.ok_inj w3); intro hc; cases hc
        | true =>
          simp only [↓reduceIte] at w3
          obtain ⟨_, _, w4⟩ := Library.bind_ok_inv w3
          obtain ⟨_, _, w5⟩ := Library.bind_ok_inv w4
          obtain ⟨_, _, w6⟩ := Library.bind_ok_inv w5
          split at w6
          · cases Option.some.inj (Library.ok_inj w6); intro hc; cases hc
          · cases Library.ok_inj w6
  unfold table.Table.settle at hs
  cases hop with
  | Host =>
    obtain ⟨why, hwn, h1⟩ := Library.bind_ok_inv hs
    cases why with
    | none => obtain ⟨rfl⟩ := table.Fate.Pass.inj (Library.ok_inj h1); rfl
    | some f =>
      obtain rfl := Library.ok_inj h1
      unfold table.Table.why_not_for_host at hwn; simp only [↓reduceIte] at hwn
      split at hwn <;> simp at hwn
  | Port port addr =>
    cases from_ with
    | Host =>
      obtain ⟨why, hwn, h2⟩ := Library.bind_ok_inv hs
      cases why with
      | none => obtain ⟨rfl⟩ := table.Fate.Pass.inj (Library.ok_inj h2); rfl
      | some f => exact absurd (Library.ok_inj h2) (hwnOut port addr f hwn held)
    | Port _ =>
      simp only [↓reduceIte] at hs
      obtain ⟨why, hwn, h2⟩ := Library.bind_ok_inv hs
      cases why with
      | none => obtain ⟨rfl⟩ := table.Fate.Pass.inj (Library.ok_inj h2); rfl
      | some f => exact absurd (Library.ok_inj h2) (hwnOut port addr f hwn held)

private theorem glue_pass_made_false_asked_le (hSlots : Keeps slotRoom slotsIn)
    {s s' : router.Router Ports Routes Slots R} {from_ : rules.Origin} {octets : Slice U8}
    {w fr : List Nat} (hv : Queue.Valid slotsIn s.queue s.read_by_net w fr)
    (hpm : router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octets false = ok s') :
    glueAsked slotsIn s' ≤ glueAsked slotsIn s := by
  have hfNext : ∀ (sl : memory.Slot MTU) nxt,
      (if ({ sl with next := nxt } : memory.Slot MTU).held.is_asked then 1 else 0) =
      (if sl.held.is_asked then 1 else 0) := fun _ _ => rfl
  unfold router.Router.pass_made at hpm
  obtain ⟨⟨sl, back⟩, hmut, p1⟩ := Library.bind_ok_inv hpm
  dsimp only at p1
  obtain ⟨sl1, _, p2⟩ := Library.bind_ok_inv p1
  have h1 := waitingSum_at_hand_mut hSlots (fun sl => if sl.held.is_asked then 1 else 0) hv hmut { sl1 with origin := from_ }
  obtain ⟨b0m, hb0m, hbk0⟩ := Queue.valid_at_hand_mut hSlots s.queue s.read_by_net hv
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut.symm.trans hb0m)
  obtain ⟨_, hv1⟩ := hbk0 { sl1 with origin := from_ }
  unfold router.Router.send_made at p2
  obtain ⟨⟨sl2, back2⟩, hmut2, p3⟩ := Library.bind_ok_inv p2
  have h2 := waitingSum_at_hand_mut hSlots (fun sl => if sl.held.is_asked then 1 else 0) hv1 hmut2 { sl2 with time := s.table.now }
  obtain ⟨b2m, hb2m, hbk2⟩ := Queue.valid_at_hand_mut hSlots _ s.read_by_net hv1
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmut2.symm.trans hb2m)
  obtain ⟨_, hv2⟩ := hbk2 { sl2 with time := s.table.now }
  obtain ⟨⟨f, sJ⟩, hJ, p4⟩ := Library.bind_ok_inv p3
  have hJinfo : Queue.Valid slotsIn sJ.queue sJ.read_by_net w fr ∧
      glueAsked slotsIn sJ = glueAsked slotsIn { s with queue := back2 { sl2 with time := s.table.now } } ∧
      (∀ held, f = .Pass held → held.is_asked = false) := by
    have hAskQ : ∀ (sx sy : router.Router Ports Routes Slots R) r,
        Queue.Valid slotsIn sx.queue sx.read_by_net w fr →
        router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) sx = ok (r, sy) →
        Queue.Valid slotsIn sy.queue sy.read_by_net w fr ∧ glueAsked slotsIn sy = glueAsked slotsIn sx := by
      intro sx sy r hvx ha
      unfold router.Router.ask_received at ha
      obtain ⟨_, _, a1⟩ := Library.bind_ok_inv ha; obtain ⟨_, _, a2⟩ := Library.bind_ok_inv a1
      obtain ⟨⟨_, _, _⟩, _, a3⟩ := Library.bind_ok_inv a2
      obtain ⟨cf, _, a4⟩ := Library.bind_ok_inv a3
      cases cf with
      | Break _ =>
        obtain ⟨_, _, a5⟩ := Library.bind_ok_inv a4
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj a5); exact ⟨hvx, rfl⟩
      | Continue _ =>
        obtain ⟨oc, _, a5⟩ := Library.bind_ok_inv a4
        cases oc with
        | none => obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj a5); exact ⟨hvx, rfl⟩
        | some _ =>
          unfold router.Router.change at a5
          obtain ⟨_, _, c1⟩ := Library.bind_ok_inv a5; obtain ⟨_, _, c2⟩ := Library.bind_ok_inv c1
          obtain ⟨_, _, c3⟩ := Library.bind_ok_inv c2; obtain ⟨_, _, c4⟩ := Library.bind_ok_inv c3
          obtain ⟨⟨_, bkC⟩, hmC, c5⟩ := Library.bind_ok_inv c4; dsimp only at c5
          obtain ⟨⟨_, slC⟩, _, c6⟩ := Library.bind_ok_inv c5
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj c6)
          obtain ⟨bCm, hbCm, hbkC⟩ := Queue.valid_at_hand_mut hSlots sx.queue sx.read_by_net hvx
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmC.symm.trans hbCm)
          exact ⟨(hbkC slC).2, waitingSum_at_hand_mut hSlots _ hvx hmC slC⟩
    unfold router.Router.judge at hJ
    obtain ⟨slJ0, _, j1⟩ := Library.bind_ok_inv hJ
    obtain ⟨⟨r1, sA⟩, hAR, j2⟩ := Library.bind_ok_inv j1
    obtain ⟨hvA, hgaA⟩ := hAskQ _ sA r1 hv2 hAR
    cases r1 with
    | Err ref =>
      obtain ⟨f0, href, j3⟩ := Library.bind_ok_inv j2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj j3)
      refine ⟨hvA, hgaA, fun held hf => ?_⟩
      unfold router.refused at href
      cases ref <;> (rw [hf] at href; cases Library.ok_inj href)
    | Ok _ =>
      obtain ⟨_, _, j3⟩ := Library.bind_ok_inv j2
      obtain ⟨_, _, j4⟩ := Library.bind_ok_inv j3
      obtain ⟨o, _, j5⟩ := Library.bind_ok_inv j4
      cases o with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj j5)
        exact ⟨hvA, hgaA, fun _ h => by cases h⟩
      | some seen =>
        obtain ⟨rf, hfind, j6⟩ := Library.bind_ok_inv j5
        cases rf with
        | Err fErr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj j6)
          exact ⟨hvA, hgaA, fun held hf =>
            absurd hf ((glue_find_err_not_pass_ans portRoom routeRoom hfind).1 held)⟩
        | Ok found =>
          obtain ⟨⟨r2, sR, hop⟩, hAR2, j7⟩ := Library.bind_ok_inv j6
          have hAR2q : Queue.Valid slotsIn sR.queue sR.read_by_net w fr ∧ glueAsked slotsIn sR = glueAsked slotsIn sA := by
            unfold router.Router.ask_routed at hAR2
            obtain ⟨_, _, r0⟩ := Library.bind_ok_inv hAR2; obtain ⟨_, _, r1'⟩ := Library.bind_ok_inv r0
            obtain ⟨⟨_, _, _, _⟩, _, r2'⟩ := Library.bind_ok_inv r1'
            obtain ⟨cf, _, r3'⟩ := Library.bind_ok_inv r2'
            cases cf with
            | Break _ =>
              obtain ⟨_, _, r4'⟩ := Library.bind_ok_inv r3'
              have hr4Eq := Prod.mk.inj (Prod.mk.inj (Library.ok_inj r4')).2
              obtain rfl := hr4Eq.1
              exact ⟨hvA, rfl⟩
            | Continue _ =>
              obtain ⟨oc, _, r4'⟩ := Library.bind_ok_inv r3'
              cases oc with
              | none =>
                have hr4Eq := Prod.mk.inj (Prod.mk.inj (Library.ok_inj r4')).2
                obtain rfl := hr4Eq.1
                exact ⟨hvA, rfl⟩
              | some _ =>
                obtain ⟨⟨_, sC⟩, hCh, r5'⟩ := Library.bind_ok_inv r4'
                have hr5Eq := Prod.mk.inj (Prod.mk.inj (Library.ok_inj r5')).2
                obtain rfl := hr5Eq.1
                unfold router.Router.change at hCh
                obtain ⟨_, _, c1⟩ := Library.bind_ok_inv hCh; obtain ⟨_, _, c2⟩ := Library.bind_ok_inv c1
                obtain ⟨_, _, c3⟩ := Library.bind_ok_inv c2; obtain ⟨_, _, c4⟩ := Library.bind_ok_inv c3
                obtain ⟨⟨_, bkC⟩, hmC, c5⟩ := Library.bind_ok_inv c4; dsimp only at c5
                obtain ⟨⟨_, slC⟩, _, c6⟩ := Library.bind_ok_inv c5
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj c6)
                obtain ⟨bCm, hbCm, hbkC⟩ := Queue.valid_at_hand_mut hSlots sA.queue sA.read_by_net hvA
                obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmC.symm.trans hbCm)
                exact ⟨(hbkC slC).2, waitingSum_at_hand_mut hSlots _ hvA hmC slC⟩
          cases r2 with
          | Err ref =>
            obtain ⟨f0, href, j8⟩ := Library.bind_ok_inv j7
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj j8)
            refine ⟨hAR2q.1, hAR2q.2.trans hgaA, fun held hf => ?_⟩
            unfold router.refused at href
            cases ref <;> (rw [hf] at href; cases Library.ok_inj href)
          | Ok _ =>
            obtain ⟨_, _, j8⟩ := Library.bind_ok_inv j7
            obtain ⟨_, _, j9⟩ := Library.bind_ok_inv j8
            obtain ⟨o1, _, j10⟩ := Library.bind_ok_inv j9
            cases o1 with
            | none =>
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj j10)
              exact ⟨hAR2q.1, hAR2q.2.trans hgaA, fun _ h => by cases h⟩
            | some seen1 =>
              obtain ⟨f0, hset, j11⟩ := Library.bind_ok_inv j10
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj j11)
              exact ⟨hAR2q.1, hAR2q.2.trans hgaA, fun held hf =>
                glue_settle_made_not_asked portRoom routeRoom (hf ▸ hset)⟩
  obtain ⟨hvJ, hgaJ, hnotAsked⟩ := hJinfo
  cases f with
  | Drop _ | Tell _ _ | Answer _ =>
    obtain rfl := Library.ok_inj p4
    exact le_of_eq (hgaJ.trans (h2.trans h1))
  | Pass held =>
    have hna : held.is_asked = false := hnotAsked held rfl
    unfold router.Router.go at p4
    obtain ⟨⟨slG, bkG⟩, hmutG, g1⟩ := Library.bind_ok_inv p4
    simp only [Std.uncurry_apply_pair] at g1
    have hgaG := waitingSum_at_hand_mut hSlots (fun sl => if sl.held.is_asked then 1 else 0) hvJ hmutG { slG with held }
    obtain ⟨bGm, hbGm, hbkG⟩ := Queue.valid_at_hand_mut hSlots sJ.queue sJ.read_by_net hvJ
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hmutG.symm.trans hbGm)
    obtain ⟨_, hvG⟩ := hbkG { slG with held }
    have hgetG : (slotsIn (bkG { slG with held }).slots)[(bkG { slG with held }).at_hand.val]? = some { slG with held } := by
      obtain ⟨bM, hbM, hspM⟩ := Queue.at_hand_mut_spec hSlots sJ.queue hvJ.at_hand_lt
      obtain ⟨_, hbEq⟩ := Library.ok_pair_inj (hmutG.symm.trans hbM)
      rw [List.getElem?_eq_getElem hvG.at_hand_lt]
      congr 1; simp only [hbEq, (hspM { slG with held }).2.2.2.2, (hspM { slG with held }).1]
      exact List.getElem_set_self (by rw [List.length_set]; exact hvJ.at_hand_lt)
    cases hhp : held.hop with
    | Host =>
      rw [hhp] at g1; dsimp only at g1
      have hgaE := waitingSum_enter_le hSlots (fun sl => if sl.held.is_asked then 1 else 0) hfNext
        (s := { sJ with queue := bkG { slG with held } }) hvG hgetG g1
      dsimp only [glueAsked] at hgaJ h2 ⊢
      rw [hna] at hgaE; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hgaE
      omega
    | Port port _ =>
      rw [hhp] at g1; dsimp only at g1
      obtain ⟨trn, hturn, g2⟩ := Library.bind_ok_inv g1
      have htrnEq : trn = router.Turn.Later := by
        unfold router.Router.turn at hturn
        obtain ⟨oT, _, t1⟩ := Library.bind_ok_inv hturn
        cases oT with
        | none => exact (Library.ok_inj t1).symm
        | some _ => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at t1; exact (Library.ok_inj t1).symm
      subst htrnEq; dsimp only at g2
      obtain ⟨sE, hent, g3⟩ := Library.bind_ok_inv g2
      have hgaE := waitingSum_enter_le hSlots (fun sl => if sl.held.is_asked then 1 else 0) hfNext
        (s := { sJ with queue := bkG { slG with held } }) hvG hgetG hent
      have hgaM : glueAsked slotsIn s' = glueAsked slotsIn sE := by
        unfold router.Router.may_go at g3
        obtain ⟨⟨om, _⟩, _, m1⟩ := Library.bind_ok_inv g3
        simp only [Std.uncurry_apply_pair] at m1
        cases om <;> (obtain rfl := Library.ok_inj m1; exact waitingSum_table_eq ..)
      rw [hgaM]
      dsimp only [glueAsked] at hgaJ h2 ⊢
      rw [hna] at hgaE; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hgaE
      omega

theorem glue_fail_step
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hRep : Replying rule) (hWork : Working driver) (hPlaces : PollPlacesContract)
    {n : Sizes} {s s' : router.Router Ports Routes Slots R}
    {place : queue.Place} {wa : Bool} {sl : memory.Slot MTU} {next1 : Option queue.Place} {c : Nat}
    (hs : PollReachInv portsIn slotsIn slots s) (hlent : s.is_lent = false)
    (hsz : RouterSizedInv portsIn routesIn n s)
    (hvp : ValidPlace slotsIn s place)
    (hget : (slotsIn s.queue.slots)[place.at.val]? = some sl)
    (hasked : sl.held.is_asked = true)
    (hrun : (Counted.router.Router.fail portRoom routeRoom slotRoom rule (recording driver) s place wa).run =
      ok ((next1, s'), c)) :
    PollReachInv portsIn slotsIn slots s' ∧ s'.is_lent = false ∧
    RouterSizedInv portsIn routesIn n s' ∧
    (∀ p, next1 = some p → ValidPlace slotsIn s' p) ∧
    c ≤ failCap n.ports n.routes (slotsIn slots).length MTU.val ∧
    glueAsked slotsIn s' + 1 ≤ glueAsked slotsIn s := by
  have hfailNat := (Counted.router.Router.fail.erase portRoom routeRoom slotRoom rule (recording driver)
    s place wa (next1, s')).mpr ⟨c, hrun⟩
  obtain ⟨next0, s0, hfail0, hinvEnd, hlEnd, hvpEnd⟩ :=
    fail_poll_ok driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hRoutes hSlots hRep hWork hPlaces place wa (PollInv.mk hs rfl rfl) hlent hvp
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hfailNat.symm.trans hfail0)
  have hszEnd : RouterSizedInv portsIn routesIn n s' :=
    ⟨by rw [hinvEnd.ports_len]; exact hsz.1, by rw [hinvEnd.routes_eq]; exact hsz.2⟩
  refine ⟨hinvEnd.reach, hlEnd, hszEnd, hvpEnd, ?_⟩
  have hfix : 1 + Counted.queue.Queue.slot.cost + Counted.memory.Slot.impl.octets.cost +
      Counted.router.Router.drop_for.cost ≤ 48 := by
    cost_norm; omega
  have hfNext : ∀ (sl : memory.Slot MTU) nxt,
      (if ({ sl with next := nxt } : memory.Slot MTU).held.is_asked then 1 else 0) =
      (if sl.held.is_asked then 1 else 0) := fun _ _ => rfl
  unfold Counted.router.Router.fail at hrun
  obtain ⟨_, c0, c1, h0, h1, rfl⟩ := _root_.Counted.run_bind_inv_explicit hrun
  have hc0 := pollRunTickInv h0
  obtain ⟨slR, c2, c3, h2, h3, rfl⟩ := _root_.Counted.run_bind_inv_explicit h1
  have hc2 := (Counted.queue.Queue.slot.bounded slotRoom s.queue place.at).run_le h2
  have hgetR := validPlace_slot_of_run slotRoom slotsIn hSlots hvp h2
  have hslEq : slR = sl := Option.some.inj (hgetR.symm.trans hget)
  subst slR
  obtain ⟨oct, c4, c5, h4, h5, rfl⟩ := _root_.Counted.run_bind_inv_explicit h3
  have hc4 := (Counted.memory.Slot.impl.octets.bounded sl).run_le h4
  have hoctNat := (Counted.memory.Slot.impl.octets.erase sl oct).mpr ⟨c4, h4⟩
  obtain ⟨w0, _, hv0, hfit0⟩ := hs.base.queue_valid
  have hmemAt : place.at.val ∈ w0 := by
    obtain ⟨w', _, _, hv', hpin'⟩ := hvp
    rw [poll_chain_det hv0.wait_chain hv'.wait_chain]
    exact poll_placeIn_at_mem hpin'
  have hltAt := Queue.chain_lt hv0.wait_chain _ hmemAt
  have hslAt : (slotsIn s.queue.slots)[place.at.val]'hltAt = sl := by
    have := List.getElem?_eq_getElem hltAt; rw [hget] at this; exact (Option.some.inj this).symm
  have hslMtu : sl.len.val ≤ MTU.val := hslAt ▸ hfit0.waiting_fit place.at.val hmemAt hltAt
  obtain ⟨oct', hoct', _, hoctLen⟩ := Effect.Memory.slot_octets_ok sl hslMtu
  obtain rfl := Library.ok_inj (hoctNat.symm.trans hoct')
  obtain ⟨o, c6, c7, h6, h7, rfl⟩ := _root_.Counted.run_bind_inv_explicit h5
  have hc6 := (header_read_tight_work oct).run_le h6
  have hrNat := (Counted.header.read.erase oct o).mpr ⟨c6, h6⟩
  obtain ⟨⟨t1, out1, told⟩, c8, c9, h8, h9, rfl⟩ := _root_.Counted.run_bind_inv_explicit h7
  have hrepInfo : PollInv portsIn slotsIn slots (portsIn s.table.ports).length s.table.routes { s with table := t1 } ∧
      (∀ rlen, told = some rlen →
        rlen.val ≤ MTU.val ∧
        ((28 ≤ rlen.val ∧ rlen.val ≤ 576 ∧ out1.val[0]! = 69#u8) ∨
         (48 ≤ rlen.val ∧ rlen.val ≤ 1280 ∧ out1.val[0]!.val / 16 = 6))) ∧
      c8 ≤ 5150 + 2 * MTU.val + 2549 * (portsIn s.table.ports).length + 32 * (routesIn s.table.routes).length := by
    cases o with
    | none =>
      obtain ⟨heq, hc8⟩ := pollRunPureInv h8
      obtain ⟨rfl, heq'⟩ := Prod.mk.inj heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
      exact ⟨PollInv.mk hs rfl rfl, (fun _ h => by cases h), by omega⟩
    | some seen =>
      dsimp only at h8
      by_cases hcond : ((wa && (¬ sl.held.is_made)) && (¬ sl.is_silent)) = true
      · rw [ite_eq_left hcond] at h8
        obtain ⟨⟨told1, t1', out1'⟩, r0, r1, hr0, hr1, rfl⟩ := _root_.Counted.run_bind_inv_explicit h8
        obtain ⟨heq, hcr1⟩ := pollRunPureInv hr1
        have hrepNat := (Counted.table.Table.report.erase portRoom routeRoom s.table sl.origin seen
          .NoAnswer MTU message.NOTHING (told1, t1', out1')).mpr ⟨r0, hr0⟩
        obtain ⟨rfl, heq'⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
        obtain ⟨o0, ho0, hsp0⟩ := header_read_total oct
        obtain ⟨hvs, hle, _, _, _, _⟩ := hsp0 seen (Library.ok_inj (ho0.symm.trans hrNat))
        obtain ⟨t', tb', o', hrep0, _, hinvT⟩ :=
          table_report_poll_ok portRoom routeRoom portsIn routesIn slotsIn slots hPorts hRoutes
            sl.origin seen .NoAnswer message.NOTHING (PollInv.mk hs rfl rfl) hvs
        have hrepEq := Library.ok_inj (hrepNat.symm.trans hrep0)
        obtain ⟨rfl, hrepEq'⟩ := Prod.mk.inj hrepEq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrepEq'
        refine ⟨hinvT, fun rlen hrl => ?_, ?_⟩
        · subst hrl
          obtain ⟨hmost, h4fb, h6fb⟩ := table_report_first_byte hrepNat
          refine ⟨hmost, ?_⟩
          rcases hvs with ⟨a4, _, hs4, _⟩ | ⟨a6, _, hs6, _⟩
          · exact Or.inl (h4fb a4 hs4)
          · exact Or.inr (h6fb a6 hs6)
        · rcases hvs with ⟨a4, _, hs4, _⟩ | _
          · have hr0' := (glue_table_report_v4_work portRoom routeRoom portsIn routesIn hPorts hRoutes
              s.table sl.origin seen .NoAnswer MTU message.NOTHING a4 hs4).run_le hr0
            omega
          · have hr0' := (glue_table_report_v6_noAnswer_work portRoom routeRoom portsIn routesIn hPorts hRoutes
              s.table sl.origin seen MTU message.NOTHING).run_le hr0
            omega
      · rw [ite_eq_right hcond] at h8
        obtain ⟨heq, hc8⟩ := pollRunPureInv h8
        obtain ⟨rfl, heq'⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
        exact ⟨PollInv.mk hs rfl rfl, (fun _ h => by cases h), by omega⟩
  obtain ⟨hinv1, hfb1, hc8⟩ := hrepInfo
  obtain ⟨⟨next2, s2⟩, c10, c11, h10, h11, rfl⟩ := _root_.Counted.run_bind_inv_explicit h9
  have hc10 := (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom rule (recording driver)
    { s with table := t1 } place .NoAnswer).run_le h10
  have hdfNat := (Counted.router.Router.drop_for.erase portRoom routeRoom slotRoom rule (recording driver)
    { s with table := t1 } place .NoAnswer (next2, s2)).mpr ⟨c10, h10⟩
  have hgaDrop := waitingSum_drop_for hSlots (fun sl => if sl.held.is_asked then 1 else 0) hfNext
    (s := { s with table := t1 }) hvp hget hdfNat
  rw [hasked] at hgaDrop; simp only [↓reduceIte] at hgaDrop
  have hgaT1 : glueAsked slotsIn { s with table := t1 } = glueAsked slotsIn s := waitingSum_table_eq ..
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := pollQueueStepContract driver portRoom routeRoom slotRoom portsIn slotsIn slots rule
    (numPorts := (portsIn s.table.ports).length) (routes := s.table.routes) hPorts hSlots hlen0
  obtain ⟨next2', s2', hdf', hinv2, _⟩ := hqc.drop_for { s with table := t1 } place .NoAnswer hinv1 hvp
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hdfNat.symm.trans hdf')
  unfold failCap
  have hP := hsz.1; have hR := hsz.2
  cases told with
  | none =>
    obtain ⟨heq, hc11⟩ := pollRunPureInv h11; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    dsimp only [glueAsked] at hgaT1 ⊢
    exact ⟨by omega, by omega⟩
  | some rlen =>
    obtain ⟨oct1, c12, c13, h12, h13, rfl⟩ := _root_.Counted.run_bind_inv_explicit h11
    obtain ⟨hidx, hc12⟩ := pollRunLiftInv h12
    obtain ⟨s3, c14, c15, h14, h15, rfl⟩ := _root_.Counted.run_bind_inv_explicit h13
    obtain ⟨heq, hc15⟩ := pollRunPureInv h15; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hpmNat := (Counted.router.Router.pass_made.erase portRoom routeRoom slotRoom rule (recording driver)
      s2 sl.origin oct1 false s').mpr ⟨c14, h14⟩
    obtain ⟨_, _, hv2, _⟩ := hinv2.reach.base.queue_valid
    have hga3 := glue_pass_made_false_asked_le driver portRoom routeRoom slotRoom slotsIn rule hSlots hv2 hpmNat
    obtain ⟨hrMtu, hrFam⟩ := hfb1 rlen rfl
    have hc14 : c14 ≤ 6620 + 29 * 1280 + 40 * (slotsIn slots).length +
        488 * (portsIn s.table.ports).length + 32 * (routesIn s.table.routes).length := by
      rcases hrFam with ⟨h28, h576, hb69⟩ | ⟨h48, h1280, hb6⟩
      · obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out1 rlen oct1 hidx (by omega)
        have h := (glue_pass_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hinv2.reach.base (by omega) (by omega) (by omega)
          (Or.inl (ho1b0.trans hb69))).run_le h14
        simp only [ho1b0.trans hb69, ↓reduceIte, hinv2.ports_len, hinv2.routes_eq] at h; omega
      · obtain ⟨ho1l, ho1b0⟩ := glue_array1280_index_range_to_meta out1 rlen oct1 hidx (by omega)
        have hne4 : oct1.val[0]!.val / 16 ≠ 4 := by rw [ho1b0]; omega
        have hne69 : oct1.val[0]! ≠ 69#u8 := fun h => hne4 (by rw [h]; decide)
        have h := (glue_pass_made_false_work driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
          hPorts hRoutes hSlots hinv2.reach.base (by omega) (by omega) (by omega)
          (Or.inr hne4)).run_le h14
        simp only [hne69, ↓reduceIte, hinv2.ports_len, hinv2.routes_eq] at h; omega
    dsimp only [glueAsked] at hgaT1 hga3 ⊢
    exact ⟨by omega, by omega⟩

end GlueFail

end RouterProofs.Top
