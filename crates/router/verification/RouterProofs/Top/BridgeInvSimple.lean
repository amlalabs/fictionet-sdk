import RouterProofs.Top.BridgeTable
import RouterProofs.Top.BridgeSimple
import RouterProofs.Effect.Router.IndexFrame

/-! # Top-level invariant bridge for non-poll, non-send router calls

Discharges `RouterInv.StepPreserves` (all ten non-poll, non-send obligations)
and `ReachableInv` for `RouterBaseInv` and `RouterSizedInv`, parameterized only
on `Link::call` preservation of `PlacesLinkInv` and `poll` / `send` invariant
preservation. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `RStateInv`: exact-count invariant preserving `PortInv`, `Queue.Valid`, and `read_by_net` -/

section InvBridge

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  {driver : fictionet_stack.device.Device D}
  {portRoom : room.Room Ports (Port (Recorded D))}
  {routeRoom : room.Room Routes RouteBy}
  {slotRoom : room.Room Slots (memory.Slot MTU)}
  {portsIn : Ports → List (Port (Recorded D))}
  {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}
  {slots : Slots}
  {rule : rules.Rule R}

/-- Full non-size-capped state invariant fixing port and route counts alongside `RouterBaseInv`. -/
structure RStateInv (portsIn : Ports → List (Port (Recorded D)))
    (routesIn : Routes → List RouteBy) (slotsIn : Slots → List (memory.Slot MTU))
    (slots : Slots) (numPorts numRoutes : Nat) (s : router.Router Ports Routes Slots R) : Prop where
  ports_len : (portsIn s.table.ports).length = numPorts
  routes_len : (routesIn s.table.routes).length = numRoutes
  slots_len : (slotsIn s.queue.slots).length = (slotsIn slots).length
  ports_inv : ∀ p ∈ portsIn s.table.ports, PortInv MTU p
  queue_valid : ∃ waiting free,
    Queue.Valid slotsIn s.queue s.read_by_net waiting free ∧
    LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net waiting

theorem RStateInv.toBase {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R}
    (h : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s) :
    RouterBaseInv portsIn slotsIn slots s :=
  ⟨h.slots_len, h.ports_inv, h.queue_valid⟩

theorem RStateInv.ofBase {s : router.Router Ports Routes Slots R}
    (h : RouterBaseInv portsIn slotsIn slots s) :
    RStateInv portsIn routesIn slotsIn slots
      (portsIn s.table.ports).length (routesIn s.table.routes).length s :=
  ⟨rfl, rfl, h.slots_len, h.ports_inv, h.queue_valid⟩

theorem RStateInv.toRouterInv {numPorts numRoutes numSlots : Nat} {n : Sizes}
    {s : router.Router Ports Routes Slots R}
    (h : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (hp : numPorts ≤ n.ports) (hr : numRoutes ≤ n.routes)
    (hs : (slotsIn slots).length = numSlots) :
    RouterInv portsIn routesIn slotsIn numPorts numSlots n s :=
  ⟨h.ports_len, hp, h.routes_len ▸ hr, h.slots_len.trans hs, h.ports_inv, h.queue_valid⟩

theorem RStateInv.ofRouterInv {numPorts numSlots : Nat} {n : Sizes}
    {s : router.Router Ports Routes Slots R}
    (h : RouterInv portsIn routesIn slotsIn numPorts numSlots n s)
    (hs : (slotsIn slots).length = numSlots) :
    RStateInv portsIn routesIn slotsIn slots numPorts (routesIn s.table.routes).length s :=
  ⟨h.ports_len, rfl, h.slots_len.trans hs.symm, h.ports_inv, h.queue_valid⟩

private def RStateInvRead (portsIn : Ports → List (Port (Recorded D)))
    (routesIn : Routes → List RouteBy) (slotsIn : Slots → List (memory.Slot MTU))
    (slots : Slots) (numPorts numRoutes : Nat) (read0 : Option Usize)
    (s : router.Router Ports Routes Slots R) : Prop :=
  RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s ∧ s.read_by_net = read0

private theorem rStateQueueStepContract
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {read0 : Option Usize} {nSlots : Usize}
    (hn : nSlots.val = (slotsIn slots).length) :
    Effect.Router.QueueStepContract portRoom routeRoom slotRoom rule (recording driver)
      (RStateInvRead portsIn routesIn slotsIn slots numPorts numRoutes read0)
      (ValidPlace slotsIn) nSlots where
  len s hs := by
    obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots s.queue
    rwa [(UScalar.eq_of_val_eq (by rw [hmv, hs.1.slots_len, hn]) : m = nSlots)] at hm
  first s hs := by
    obtain ⟨waiting, free, hv, _⟩ := hs.1.queue_valid
    rw [Queue.first_spec hSlots s.queue]
    refine ⟨_, rfl, fun p hp => ?_⟩
    by_cases hlt : s.queue.first.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      obtain ⟨suf, hwait, _⟩ := queue_chain_cons_of_lt hv.wait_chain hlt
      have hend : (slotsIn s.queue.slots).length ≤ queue.END.val := by
        have hmax := Room.length_le_max hSlots s.queue.slots
        have hE : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
        omega
      exact ⟨waiting, free, suf, hv,
        by rw [hwait]; exact Queue.PlaceIn.head (place := ⟨queue.END, s.queue.first⟩) (suf := suf) hend⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  slot s place _ hvp := by
    obtain ⟨_, _, _, hv, hpin⟩ := hvp
    exact ⟨_, Queue.slot_spec hSlots s.queue place.at (Queue.chain_lt hv.wait_chain _ (queue_placeIn_at_mem hpin))⟩
  after s place _ hvp := by
    obtain ⟨waiting, free, waiting', hv, hpin⟩ := hvp
    have hat := Queue.chain_lt hv.wait_chain _ (queue_placeIn_at_mem hpin)
    rw [Queue.after_spec hSlots s.queue place hat]
    refine ⟨_, rfl, fun p hp => ?_⟩
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      cases hpin with
      | head _ =>
        have ⟨_, hcn⟩ := queue_chain_split_after (pre := []) (a := place.at.val) hv.wait_chain
        obtain ⟨suf2, hsuf, _⟩ := queue_chain_cons_of_lt hcn hlt
        exact ⟨place.at.val :: waiting', free, [] ++ place.at.val :: suf2, hv,
          by rw [hsuf]; exact Queue.PlaceIn.after (pre := []) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl⟩
      | @after pre suf _ _ _ =>
        have hrew : pre ++ place.before.val :: place.at.val :: suf =
            (pre ++ [place.before.val]) ++ place.at.val :: suf := by simp [List.append_assoc]
        have ⟨_, hcn⟩ := queue_chain_split_after (hrew ▸ hv.wait_chain)
        obtain ⟨suf2, hsuf, _⟩ := queue_chain_cons_of_lt hcn hlt
        exact ⟨pre ++ place.before.val :: place.at.val :: suf, free,
          (pre ++ [place.before.val]) ++ place.at.val :: suf2, hv,
          by rw [hrew, hsuf]; exact Queue.PlaceIn.after (pre := pre ++ [place.before.val]) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  drop_for s place end_ hs hvp := by
    obtain ⟨_, _, hv, hfit⟩ := hs.1.queue_valid
    obtain ⟨w2, f2, waiting', hv2, hpin2⟩ := hvp
    have hat_mem2 := queue_placeIn_at_mem hpin2
    have hat_lt := Queue.chain_lt hv2.wait_chain _ hat_mem2
    have hslot := Queue.slot_spec hSlots s.queue place.at hat_lt
    set sl := (slotsIn s.queue.slots)[place.at.val]'hat_lt
    obtain ⟨t0, ht0_eq, hmeta0, hroutes0⟩ : ∃ t0,
        (if sl.held.is_made then ok s.table
         else table.Table.count portRoom routeRoom s.table sl.origin end_) = ok t0 ∧
        Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t0.ports) ∧
        (routesIn t0.routes).length = numRoutes := by
      cases sl.held.is_made with
      | true => exact ⟨s.table, by simp, Table.portsOnlyMeta_refl _, hs.1.routes_len⟩
      | false =>
        obtain ⟨t0, hc, hmeta, hr, _⟩ :=
          Table.count_frame hPorts routeRoom s.table sl.origin end_ (fun s' p => at_mut_frame_ok s' p)
        exact ⟨t0, by simp [hc], hmeta, by rw [hr]; exact hs.1.routes_len⟩
    obtain ⟨t1, hgoes, hmeta1, hroutes1, _⟩ := Table.one_goes_frame hPorts routeRoom t0 sl.origin
      (fun s' p => by obtain ⟨n, hn, _⟩ := Effect.Interface.waiting_ok s' p; exact ⟨n, hn⟩)
      (fun s' p => at_mut_frame_ok s' p)
    obtain ⟨out, q1, q2, hrem, hgb, hlen2, hv_after⟩ :=
      Queue.valid_remove_give_back hSlots s.queue s.read_by_net hv2 place waiting' hpin2
    obtain ⟨outR, q1R, hremR, houtR, _, hah1R, _, hlt_bef, hge_bef⟩ :=
      Queue.remove_spec hSlots s.queue place hat_lt
    obtain ⟨hout_eq, hq1_eq⟩ := Library.ok_pair_inj (hrem.symm.trans hremR)
    have hlen1 : (slotsIn q1.slots).length = (slotsIn s.queue.slots).length := by
      rw [hq1_eq]
      by_cases hb : place.before.val < (slotsIn s.queue.slots).length
      · rw [(hlt_bef hb).2, List.length_set]
      · rw [(hge_bef (by omega)).2]
    obtain ⟨q2G, hgbG, hslots2G, hfirst2G, _, _, hah2G⟩ := Queue.give_back_spec hSlots q1 place.at (by omega)
    have hq2_eq : q2 = q2G := Library.ok_inj (hgb.symm.trans hgbG)
    have hdrop : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
        s place end_ = ok (out, { s with table := t1, queue := q2 }) := by
      unfold router.Router.drop_for; rw [hslot, Std.bind_ok, ht0_eq, Std.bind_ok]
      exact Effect.Router.drop_packet_ok portRoom routeRoom slotRoom rule (recording driver)
        { s with table := t0 } place hslot hgoes hrem hgb
    have hsub := queue_placeIn_sub hpin2
    have hfit2 : LiveSlotsFit slotsIn q2 s.is_lent s.read_by_net waiting' := by
      have hfit0 : LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net w2 :=
        queue_chain_det hv2.wait_chain hv.wait_chain ▸ hfit
      have hfit1 : LiveSlotsFit slotsIn q1 s.is_lent s.read_by_net waiting' := by
        rw [hq1_eq]
        by_cases hb : place.before.val < (slotsIn s.queue.slots).length
        · exact RouterInv.liveSlotsFit_set_same_len hb hfit0 (hlt_bef hb).2 hah1R rfl hsub
        · have hsl := (hge_bef (by omega)).2
          exact ⟨fun i hi hl => by simpa only [hsl] using hfit0.waiting_fit i (hsub i hi) (by rwa [hsl] at hl),
            fun r hr hl => by simpa only [hsl] using hfit0.read_fit r hr (by rwa [hsl] at hl),
            fun hlt hl => by simpa only [hah1R, hsl] using hfit0.lent_fit hlt (by rw [hah1R, hsl] at hl; exact hl)⟩
      refine RouterInv.liveSlotsFit_set_outside hfit1
        (by rw [hq2_eq]; exact hslots2G) (by rw [hq2_eq]; exact hah2G)
        (fun hm => hv_after.disjoint_wf _ hm (List.mem_cons_self ..))
        (fun r hr heq => hv2.read_not_wait r hr (by rw [heq]; exact hat_mem2))
        (fun _ heq => hv2.at_hand_not_wait (by rw [hq1_eq, hah1R] at heq; rw [heq]; exact hat_mem2))
    refine ⟨out, { s with table := t1, queue := q2 }, hdrop,
      ⟨⟨hmeta1.1.trans (hmeta0.1.trans hs.1.ports_len), by rw [hroutes1]; exact hroutes0,
        hlen2.trans hs.1.slots_len,
        ports_inv_of_onlyMeta hmeta1 (ports_inv_of_onlyMeta hmeta0 hs.1.ports_inv),
        ⟨waiting', place.at.val :: f2, hv_after, hfit2⟩⟩, hs.2⟩, fun p hp => ?_⟩
    rw [hout_eq, houtR] at hp
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hlt2 : nxt.val < (slotsIn q2.slots).length := by omega
      cases hpin2 with
      | head hbef =>
        have hfirst2 : q2.first = nxt := by rw [hq2_eq, hfirst2G, hq1_eq, (hge_bef hbef).1]
        obtain ⟨suf2, hsuf, _⟩ := queue_chain_cons_of_lt (hfirst2 ▸ hv_after.wait_chain) hlt2
        have hbef2 : (slotsIn q2.slots).length ≤ place.before.val := by omega
        exact ⟨waiting', place.at.val :: f2, suf2, hv_after,
          by rw [hsuf]; exact Queue.PlaceIn.head (place := ⟨place.before, nxt⟩) (suf := suf2) hbef2⟩
      | @after pre suf _ hbef _ =>
        have hbef1 : place.before.val < (slotsIn q1.slots).length := by omega
        have hbef2 : place.before.val < (slotsIn q2.slots).length := by omega
        have hne : place.at.val ≠ place.before.val := fun eq =>
          hv_after.disjoint_wf place.before.val (by simp) (eq ▸ List.mem_cons_self ..)
        have hlink1 : ((slotsIn q1.slots)[place.before.val]'hbef1).next = nxt := by
          have hsl1 := hq1_eq.symm ▸ (hlt_bef hbef).2
          have hget : (slotsIn q1.slots)[place.before.val]'hbef1 =
              { (slotsIn s.queue.slots)[place.before.val] with next := nxt } := by
            simp only [hsl1]; exact List.getElem_set_self (by rw [List.length_set]; exact hbef)
          rw [hget]
        have hlink2 : ((slotsIn q2.slots)[place.before.val]'hbef2).next = nxt := by
          have hsl2 := hq2_eq.symm ▸ hslots2G
          have hget : (slotsIn q2.slots)[place.before.val]'hbef2 = (slotsIn q1.slots)[place.before.val]'hbef1 := by
            simp only [hsl2]; exact List.getElem_set_ne hne (by simpa only [hsl2] using hbef2)
          rw [hget, hlink1]
        have ⟨_, hcn⟩ := queue_chain_split_after hv_after.wait_chain
        rw [hlink2] at hcn
        obtain ⟨suf2, hsuf, _⟩ := queue_chain_cons_of_lt hcn hlt2
        exact ⟨pre ++ place.before.val :: suf, place.at.val :: f2,
          pre ++ place.before.val :: suf2, hv_after,
          by rw [hsuf]; exact Queue.PlaceIn.after (pre := pre) (suf := suf2) (place := ⟨place.before, nxt⟩) hbef2 hlink2⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp

theorem drop_changed_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after ∧ after.read_by_net = s.read_by_net := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  obtain ⟨_, hok', hinv'⟩ := Effect.Router.drop_changed_ok portRoom routeRoom slotRoom rule
    (recording driver) (rStateQueueStepContract hPorts hSlots hlen0)
    (fun s' sl _ => still_finds_total portRoom routeRoom portsIn routesIn hPorts hRoutes s'.table sl.origin sl.held) s ⟨hs, rfl⟩
  obtain rfl := Library.ok_inj (h.symm.trans hok'); exact hinv'

theorem empty_rinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R} {p : Usize}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.empty portRoom routeRoom slotRoom rule (recording driver) s p = ok after) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  obtain ⟨_, hok', hinv'⟩ := Effect.Router.empty_ok portRoom routeRoom slotRoom rule
    (recording driver) (rStateQueueStepContract hPorts hSlots hlen0) s p ⟨hs, rfl⟩
  obtain rfl := Library.ok_inj (h.symm.trans hok'); exact hinv'.1

theorem set_rule_rinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R} {program : R}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program = ok after) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  obtain ⟨_, hok', hinv'⟩ := Effect.Router.set_rule_ok portRoom routeRoom slotRoom rule
    (recording driver) (rStateQueueStepContract hPorts hSlots hlen0)
    s program ⟨hs, rfl⟩ ⟨⟨hs.ports_len, hs.routes_len, hs.slots_len, hs.ports_inv, hs.queue_valid⟩, rfl⟩
    (fun _ hv => hv)
  obtain rfl := Library.ok_inj (h.symm.trans hok'); exact hinv'.1

theorem advance_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R} {now : Instant}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok after) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after ∧ after.read_by_net = s.read_by_net := by
  obtain ⟨b, t, hadv, hfalse, htrue⟩ :=
    Effect.Router.advance_post portRoom routeRoom slotRoom rule (recording driver) s now h
  have hfr := Table.advance_frame portRoom routeRoom s.table now hadv
  have htInv : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes { s with table := t } :=
    ⟨by rw [hfr.1]; exact hs.ports_len, by rw [hfr.2.1]; exact hs.routes_len,
     hs.slots_len, by rw [hfr.1]; exact hs.ports_inv, hs.queue_valid⟩
  cases b with
  | false => rw [hfalse rfl]; exact ⟨htInv, rfl⟩
  | true =>
    obtain ⟨t1, hfe, hdc⟩ := htrue rfl
    have hfr1 := Table.find_expiry_frame portRoom hRoutes t t1 hfe
    have ht1Inv : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes { s with table := t1 } :=
      ⟨by rw [hfr1.1]; exact htInv.ports_len, by rw [hfr1.2.1]; exact htInv.routes_len,
       hs.slots_len, by rw [hfr1.1]; exact htInv.ports_inv, hs.queue_valid⟩
    obtain ⟨hafter, hread⟩ := drop_changed_rinv hPorts hRoutes hSlots ht1Inv hdc
    exact ⟨hafter, hread⟩

theorem free_read_rinv (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after ∧ after.read_by_net = none := by
  obtain ⟨waiting, free, hv, hfit⟩ := hs.queue_valid
  cases hread : s.read_by_net with
  | none =>
    obtain ⟨_, hfr, hnone, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun _ hc => by rw [hread] at hc; cases hc)
    rw [hnone hread] at hfr; rw [Library.ok_inj (h.symm.trans hfr)]
    have heq : ({ s with queue := s.queue, read_by_net := none } : router.Router Ports Routes Slots R) = s := by
      cases s; simp only [router.Router.mk.injEq, true_and] at hread ⊢; exact hread.symm
    exact ⟨by rw [heq]; exact hs, rfl⟩
  | some r =>
    have hv' : Queue.Valid slotsIn s.queue (some r) waiting free := hread ▸ hv
    have hfit' : LiveSlotsFit slotsIn s.queue s.is_lent (some r) waiting := hread ▸ hfit
    obtain ⟨q', hgb, hlen', hv_after⟩ := Queue.valid_free_read hSlots s.queue r hv'
    obtain ⟨q1, hgb1, hslots1, _, _, _, hah1⟩ := Queue.give_back_spec hSlots s.queue r (hv'.read_lt r rfl)
    have hq1 : q' = q1 := Library.ok_inj (hgb.symm.trans hgb1)
    obtain ⟨q2, hfr, _, hsome⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun _ hc => by rw [hread] at hc; obtain rfl := Option.some.inj hc; exact ⟨q', hgb⟩)
    rw [Library.ok_inj (h.symm.trans ((Library.ok_inj ((hsome r hread).symm.trans hgb) : q2 = q') ▸ hfr))]
    exact ⟨⟨hs.ports_len, hs.routes_len, hlen'.trans hs.slots_len, hs.ports_inv,
      ⟨waiting, r.val :: free, hv_after,
        RouterInv.liveSlotsFit_give_back_read hv' hfit'
          (by rw [hq1]; exact hslots1) (by rw [hq1]; exact hah1)⟩⟩, rfl⟩

/-! ## 2. Preservation across every non-poll, non-send public call -/

theorem made_new_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hcall0 : ∀ l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l 0#u64 call = ok (ans, l') →
      PlacesLinkInv l')
    {ports : List (NewPort D)} {routes : List RouteBy} {program : R}
    {made : router.Router Ports Routes Slots R} {taken : Nat}
    (hmade : MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      ports routes program (some made) taken) :
    RStateInv portsIn routesIn slotsIn slots ports.length routes.length made := by
  generalize ho : (some made : Option (router.Router Ports Routes Slots R)) = o at hmade
  cases hmade with
  | noPort _ => cases ho
  | @new held listed _ result _ _ _ hpm hroutes hset hcalled =>
    cases result with
    | Err _ => cases ho
    | Ok _ =>
      obtain rfl := Option.some.inj ho
      have hnat := new_of_built hset hcalled
      obtain ⟨_, hlent, hread, _, sPorts, sSlots, q, t0, t1, _, hP, hS, hlen2, hfitMtu,
        ht0p, ht0r, hprep, hfe, hqnew, hmq⟩ :=
        Effect.Router.new_post portRoom routeRoom slotRoom rule (recording driver)
          held listed program slots hnat
      obtain ⟨_, hP0, hP0v⟩ := hPorts.all held; obtain rfl := Library.ok_inj (hP.symm.trans hP0)
      obtain ⟨_, hS0, hS0v⟩ := hSlots.all slots; obtain rfl := Library.ok_inj (hS.symm.trans hS0)
      obtain ⟨t1', ht1', hp1, _, _, _, _, _, _, hidx1⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes t0
      obtain rfl := Library.ok_inj (hprep.symm.trans ht1')
      have hfr := Table.find_expiry_frame portRoom hRoutes t1 made.table hfe
      have hmp : made.table.ports = held := hfr.1.trans (hp1.trans ht0p)
      have hmr_len : (routesIn made.table.routes).length = routes.length := by
        rw [hfr.2.1, hidx1.stableSorted.length_eq, ht0r, hroutes]
      obtain ⟨q1, free, hq1, hq1len, hv1⟩ :=
        Queue.new_spec hSlots slots (by simpa only [Slice.length, hS0v] using hlen2)
      obtain rfl : q = q1 := Library.ok_inj (hqnew.symm.trans hq1)
      have hlinkAll := portsMade_link_inv hcall0 hpm
      refine ⟨by rw [hmp]; exact portsMade_length hpm, hmr_len,
        by rw [hmq]; exact hq1len, fun p hp used hused => by
          rw [hmp] at hp; exact ⟨hfitMtu p (by rw [hP0v]; exact hp) used hused, hlinkAll p hp used hused⟩,
        ⟨[], free, by rw [hmq, hread]; exact hv1,
          { waiting_fit := fun _ h => nomatch h
            read_fit := fun _ h => by rw [hread] at h; cases h
            lent_fit := fun h => by rw [hlent] at h; cases h }⟩⟩

theorem set_port_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hcall0 : ∀ l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l 0#u64 call = ok (ans, l') →
      PlacesLinkInv l')
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R}
    {p : Usize} {new : NewPort D} {port : Port (Recorded D)} {steps : Nat} {res : Answer Unit}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (hmade : PortMade driver new (some port) steps)
    (h : router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port = ok (res, after)) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after := by
  rcases Effect.Router.set_port_post portRoom routeRoom slotRoom rule (recording driver) s p port hPorts h with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hfit, s1, ports', hemp, hplen, hat, hother, hdc⟩
  · exact hs
  · exact hs
  · have hs1 := empty_rinv hPorts hSlots hs hemp
    have hportInv : PortInv MTU port := fun u hu => ⟨hfit u hu, portMade_link_inv hcall0 hmade u hu⟩
    have hs1' : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes
        { s1 with table := { s1.table with ports := ports' } } :=
      ⟨hplen.trans hs1.ports_len, hs1.routes_len, hs1.slots_len, fun q hq => by
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
        by_cases heq : j = p.val
        · subst heq; rw [hat] at hj; obtain rfl := Option.some.inj hj; exact hportInv
        · rw [hother j heq] at hj; exact hs1.ports_inv q (List.mem_of_getElem? hj),
       hs1.queue_valid⟩
    exact (drop_changed_rinv hPorts hRoutes hSlots hs1' hdc).1

theorem set_ip_addrs_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hcall : ∀ now l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l now call = ok (ans, l') →
      PlacesLinkInv l')
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R}
    {p : Usize} {addrs : Slice IpCidr} {res : Answer Unit}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs = ok (res, after)) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after := by
  obtain ⟨now, o, back, _, hpm, hnone, hsome⟩ :=
    Effect.Router.set_ip_addrs_post portRoom routeRoom slotRoom rule (recording driver) s p addrs h
  obtain ⟨_, _, _, _, _, _, _, ho0, hpm0, hback0⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table p (fun s' => at_mut_frame_ok s' p)
  obtain ⟨ho_eq, hback_eq⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
  cases o with
  | none =>
    rw [(hnone rfl).2, congrFun hback_eq none]
    obtain ⟨_, hlen, hne, heq⟩ := hback0 none
    have hmeta := Table.portsOnlyMeta_of_write ho0 hlen hne heq (Or.inl rfl)
    exact ⟨hmeta.1.trans hs.ports_len, hs.routes_len, hs.slots_len,
      ports_inv_of_onlyMeta hmeta hs.ports_inv, hs.queue_valid⟩
  | some used =>
    obtain ⟨b, used1, hset, hfalse, htrue⟩ := hsome used rfl
    have huInv : used.device_mtu.val ≤ MTU.val ∧ PlacesLinkInv used.link := by
      have ho' : some used = (portsIn s.table.ports)[p.val]?.bind (·.used) := ho_eq.trans ho0
      cases hg : (portsIn s.table.ports)[p.val]? with
      | none => rw [hg] at ho'; cases ho'
      | some prt => rw [hg, Option.bind_some] at ho'; exact hs.ports_inv prt (List.mem_of_getElem? hg) used ho'.symm
    have hu1Inv : PortInv MTU ⟨some used1⟩ := fun u hu => by
      obtain rfl := Option.some.inj hu.symm
      exact ⟨by rw [used_set_ip_addrs_device_mtu hset]; exact huInv.1,
        Effect.Interface.used_set_ip_addrs_inv huInv.2 (hcall now) hset⟩
    obtain ⟨_, hlen, hne, heq⟩ := hback0 (some used1)
    have hmid : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes
        { s with table := back (some used1) } := by
      rw [congrFun hback_eq (some used1)]
      refine ⟨hlen.trans hs.ports_len, hs.routes_len, hs.slots_len, fun q hq => ?_, hs.queue_valid⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
      by_cases hjp : j = p.val
      · subst hjp; rw [heq] at hj
        cases hg : (portsIn s.table.ports)[p.val]? with
        | none => rw [hg] at hj; cases hj
        | some prt =>
          rw [hg, Option.map_some] at hj
          cases hpu : prt.used with
          | none => rw [hpu] at hj; obtain rfl := Option.some.inj hj; exact portInv_none MTU
          | some _ => rw [hpu] at hj; obtain rfl := Option.some.inj hj; exact hu1Inv
      · rw [hne j hjp] at hj; exact hs.ports_inv q (List.mem_of_getElem? hj)
    cases b with
    | false => rw [(hfalse rfl).2]; exact hmid
    | true => exact (drop_changed_rinv hPorts hRoutes hSlots hmid (htrue rfl).2).1

theorem set_routes_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R}
    {listed : Routes} {res : Answer Unit}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed = ok (res, after)) :
    RStateInv portsIn routesIn slotsIn slots numPorts (routesIn after.table.routes).length after ∧
      ((routesIn after.table.routes).length = numRoutes ∨
       (routesIn after.table.routes).length = (routesIn listed).length) := by
  rcases Effect.Router.set_routes_post portRoom routeRoom slotRoom rule (recording driver) s listed h with
    ⟨_, _, rfl⟩ | ⟨_, t0, t, hprep, hfe, hdc⟩
  · exact ⟨hs.routes_len.symm ▸ hs, Or.inl hs.routes_len⟩
  · obtain ⟨t0', ht0', hp0, _, _, _, _, _, _, hidx0⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes { s.table with routes := listed }
    obtain rfl := Library.ok_inj (hprep.symm.trans ht0')
    have hfr := Table.find_expiry_frame portRoom hRoutes t0 t hfe
    have htInv : RStateInv portsIn routesIn slotsIn slots numPorts (routesIn listed).length { s with table := t } :=
      ⟨by rw [hfr.1, hp0]; exact hs.ports_len, by rw [hfr.2.1, hidx0.stableSorted.length_eq], hs.slots_len,
       by rw [hfr.1, hp0]; exact hs.ports_inv, hs.queue_valid⟩
    have hafter := (drop_changed_rinv hPorts hRoutes hSlots htInv hdc).1
    exact ⟨hafter.routes_len.symm ▸ hafter, Or.inr hafter.routes_len⟩

theorem receive_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s after : router.Router Ports Routes Slots R}
    {now : Instant} {pkt : Option (Slice U8)}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule (recording driver) s now = ok (pkt, after)) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes after := by
  obtain ⟨s1, s2, o, hfr, hadv, hfh, hnone, hsome⟩ :=
    Effect.Router.receive_post portRoom routeRoom slotRoom rule (recording driver) s now h
  have hs0 : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes
      { s with table := { s.table with has_net := true } } :=
    ⟨hs.ports_len, hs.routes_len, hs.slots_len, hs.ports_inv, hs.queue_valid⟩
  obtain ⟨hs1, hread1⟩ := free_read_rinv hSlots hs0 hfr
  obtain ⟨hs2, hread2⟩ := advance_rinv hPorts hRoutes hSlots hs1 hadv
  have hread2' : s2.read_by_net = none := hread2.trans hread1
  cases o with
  | none => rw [(hnone rfl).2]; exact hs2
  | some place =>
    obtain ⟨sl, t, q, _, _, _, _, hgoes, hrem, _, _, _, hafter⟩ := hsome place rfl
    obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
    have hc := rStateQueueStepContract (driver := driver) (routeRoom := routeRoom)
      (routesIn := routesIn) (rule := rule) (numPorts := numPorts) (numRoutes := numRoutes)
      (read0 := none) hPorts hSlots hlen0
    obtain ⟨⟨w2, f2, waiting', hv2, hpin2⟩, _⟩ := Effect.Host.first_for_host_post portRoom routeRoom
      slotRoom rule (recording driver) s2 (ValidPlace slotsIn s2) _
      ⟨hc.len s2 ⟨hs2, hread2'⟩, fun pl hpl => hc.slot s2 pl ⟨hs2, hread2'⟩ hpl,
       fun pl hpl => hc.after s2 pl ⟨hs2, hread2'⟩ hpl⟩ (hc.first s2 ⟨hs2, hread2'⟩) hfh
    obtain ⟨_, hgoes1, hmeta, hroutes1, _⟩ := Table.one_goes_frame hPorts routeRoom s2.table sl.origin
      (fun s' p => by obtain ⟨n, hn, _⟩ := Effect.Interface.waiting_ok s' p; exact ⟨n, hn⟩)
      (fun s' p => at_mut_frame_ok s' p)
    obtain rfl := Library.ok_inj (hgoes.symm.trans hgoes1)
    have hv2' : Queue.Valid slotsIn s2.queue none w2 f2 := hread2' ▸ hv2
    obtain ⟨_, q', hrem', hlen', hv_after⟩ := Queue.valid_remove_to_read hSlots s2.queue hv2' place waiting' hpin2
    obtain ⟨_, hq_eq⟩ := Library.ok_pair_inj (hrem.symm.trans hrem')
    have hat_mem : place.at.val ∈ w2 := queue_placeIn_at_mem hpin2
    have hat_lt : place.at.val < (slotsIn s2.queue.slots).length := Queue.chain_lt hv2'.wait_chain _ hat_mem
    obtain ⟨_, qR, hremR, _, _, hahR, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hSlots s2.queue place hat_lt
    obtain ⟨_, hqR⟩ := Library.ok_pair_inj (hrem.symm.trans hremR)
    obtain ⟨_, _, hv0, hfit0⟩ := hs2.queue_valid
    have hfit2 : LiveSlotsFit slotsIn s2.queue s2.is_lent none w2 :=
      hread2' ▸ (queue_chain_det hv2.wait_chain hv0.wait_chain ▸ hfit0)
    have hqlen : (slotsIn q.slots).length = (slotsIn s2.queue.slots).length := by rw [hq_eq]; exact hlen'
    have hslot_len : ∀ (j : Nat) (hj : j < (slotsIn q.slots).length),
        ((slotsIn q.slots)[j]'hj).len = ((slotsIn s2.queue.slots)[j]'(by omega)).len := by
      intro j hj
      by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
      · have hslq := hqR.symm ▸ (hlt_bef hb).2
        by_cases heq : place.before.val = j
        · subst heq
          have hget : (slotsIn q.slots)[place.before.val]'hj =
              { (slotsIn s2.queue.slots)[place.before.val]'hb with
                next := ((slotsIn s2.queue.slots)[place.at.val]'hat_lt).next } := by
            simp only [hslq]; exact List.getElem_set_self (by rw [List.length_set]; exact hb)
          rw [hget]
        · have hget : (slotsIn q.slots)[j]'hj = (slotsIn s2.queue.slots)[j]'(by omega) := by
            simp only [hslq]; exact List.getElem_set_ne heq (by simpa only [hslq] using hj)
          rw [hget]
      · have hslq := hqR.symm ▸ (hge_bef (by omega)).2; simp only [hslq]
    have hfit_after : LiveSlotsFit slotsIn q s2.is_lent (some place.at) waiting' :=
      ⟨fun i hi hl => by rw [hslot_len i hl]; exact hfit2.waiting_fit i (queue_placeIn_sub hpin2 i hi) (by omega),
       fun r hr hl => by
         obtain rfl := Option.some.inj hr
         rw [hslot_len place.at.val hl]; exact hfit2.waiting_fit place.at.val hat_mem (by omega),
       fun hlt hl => by
         rw [hslot_len q.at_hand.val hl]
         have hlt2 : s2.queue.at_hand.val < (slotsIn s2.queue.slots).length := by
           rw [← hqlen, ← hahR, ← hqR]; exact hl
         simpa only [hqR, hahR] using hfit2.lent_fit hlt hlt2⟩
    rw [hafter]
    exact ⟨hmeta.1.trans hs2.ports_len, by rw [hroutes1]; exact hs2.routes_len,
      hqlen.trans hs2.slots_len, ports_inv_of_onlyMeta hmeta hs2.ports_inv,
      ⟨waiting', f2, hq_eq.symm ▸ hv_after, hfit_after⟩⟩

theorem no_room_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R}
    {now : Instant} {len : Usize} {back : Option (Slice U8) → router.Router Ports Routes Slots R}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule (recording driver) s now len = ok (none, back)) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes (back none) := by
  obtain ⟨s1, hadv, hnone, _⟩ :=
    Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s now len h
  have hs1 := (advance_rinv hPorts hRoutes hSlots hs hadv).1
  obtain ⟨w, f, hv, hfit⟩ := hs1.queue_valid
  rw [hnone rfl none]
  exact ⟨hs1.ports_len, hs1.routes_len, hs1.slots_len, hs1.ports_inv,
    ⟨w, f, hv, ⟨hfit.waiting_fit, hfit.read_fit, fun hc => by cases hc⟩⟩⟩

theorem transmit_rinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R}
    {now : Instant} {packet lent : Slice U8}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R}
    (hs : RStateInv portsIn routesIn slotsIn slots numPorts numRoutes s)
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule (recording driver) s now packet.len = ok (some lent, back)) :
    RStateInv portsIn routesIn slotsIn slots numPorts numRoutes (back (some packet)) := by
  obtain ⟨s1, hadv, _, hsome⟩ :=
    Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s now packet.len h
  have hs1 := (advance_rinv hPorts hRoutes hSlots hs hadv).1
  obtain ⟨hle, _, qback, slot1, rback, hqmut, _, hroom, hback⟩ := hsome lent rfl
  obtain ⟨w, f, hv1, hfit1⟩ := hs1.queue_valid
  obtain ⟨_, hqmut0, hqback0⟩ := Queue.valid_at_hand_mut hSlots s1.queue s1.read_by_net hv1
  obtain ⟨_, hqb_eq⟩ := Library.ok_pair_inj (hqmut.symm.trans hqmut0)
  obtain ⟨_, hqmut1, hqback1⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
  obtain ⟨_, hqb1_eq⟩ := Library.ok_pair_inj (hqmut.symm.trans hqmut1)
  obtain ⟨_, rback0, hroom0, _, hrback0⟩ := Effect.Memory.slot_room_ok slot1 packet.len hle
  obtain ⟨_, hrb_eq⟩ := Library.ok_pair_inj (hroom.symm.trans hroom0)
  set v : memory.Slot MTU := rback packet
  have hv_len : v.len = packet.len := by
    rw [show v = rback0 packet from by dsimp only [v]; rw [hrb_eq]]
    exact (hrback0 packet (Slice.len_val packet).symm).2.1
  have hslots : slotsIn (qback v).slots = (slotsIn s1.queue.slots).set s1.queue.at_hand.val v := by
    rw [hqb_eq]; exact (hqback0 v).1
  have hv_after : Queue.Valid slotsIn (qback v) s1.read_by_net w f := by
    rw [hqb_eq]; exact (hqback0 v).2
  have hah : (qback v).at_hand = s1.queue.at_hand := by
    rw [hqb1_eq]; exact (hqback1 v).2.2.2.2
  have hqlen : (slotsIn (qback v).slots).length = (slotsIn s1.queue.slots).length := by rw [hslots, List.length_set]
  have hfit_after : LiveSlotsFit slotsIn (qback v) true s1.read_by_net w :=
    ⟨fun i hi hl => by
       have hne : s1.queue.at_hand.val ≠ i := fun eq => hv1.at_hand_not_wait (eq ▸ hi)
       have hget : (slotsIn (qback v).slots)[i]'hl = (slotsIn s1.queue.slots)[i]'(by omega) := by
         simp only [hslots]; exact List.getElem_set_ne hne (by simpa only [hslots] using hl)
       rw [hget]; exact hfit1.waiting_fit i hi (by omega),
     fun r hr hl => by
       have hne : s1.queue.at_hand.val ≠ r.val := (hv1.read_ne_at_hand r hr).symm
       have hget : (slotsIn (qback v).slots)[r.val]'hl = (slotsIn s1.queue.slots)[r.val]'(by omega) := by
         simp only [hslots]; exact List.getElem_set_ne hne (by simpa only [hslots] using hl)
       rw [hget]; exact hfit1.read_fit r hr (by omega),
     fun _ hl => by
       have hget : (slotsIn (qback v).slots)[(qback v).at_hand.val]'hl = v := by
         simp only [hslots, hah]; exact List.getElem_set_self (by rw [List.length_set]; exact hv1.at_hand_lt)
       rw [hget, hv_len]; exact hle⟩
  rw [hback (some packet)]
  exact ⟨hs1.ports_len, hs1.routes_len, hqlen.trans hs1.slots_len, hs1.ports_inv,
    ⟨w, f, hv_after, hfit_after⟩⟩

/-! ## 3. Assembled `RouterInv.StepPreserves` and `ReachableInv` -/

/-- Discharges all ten non-poll, non-send obligations of `RouterInv.StepPreserves`. -/
theorem stepPreserves_of_poll_send
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hcall : ∀ now l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l now call = ok (ans, l') →
      PlacesLinkInv l')
    {numPorts numSlots : Nat} {n : Sizes} (hslotsLen : (slotsIn slots).length = numSlots)
    (hpoll : ∀ {s after : router.Router Ports Routes Slots R} {now : Instant} {steps : Nat},
      RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
      (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
        ok (after, steps) →
      RouterInv portsIn routesIn slotsIn numPorts numSlots n after)
    (hsend : ∀ {s after : router.Router Ports Routes Slots R} {steps : Nat},
      RouterInv portsIn routesIn slotsIn numPorts numSlots n s →
      Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
        portRoom routeRoom slotRoom rule · s) after steps →
      RouterInv portsIn routesIn slotsIn numPorts numSlots n after) :
    RouterInv.StepPreserves driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      numPorts numSlots n where
  made_new hmade hsmall hp hs := by
    subst hp
    exact (made_new_rinv hPorts hRoutes hSlots (hcall 0#u64) hmade).toRouterInv hsmall.1 hsmall.2.1 hs
  at_mut_val sl p _ at_back hok next := by
    obtain ⟨_, _, hok0, _, hrest0⟩ := Effect.Interface.at_mut_ok sl p
    rw [(Library.ok_pair_inj (hok.symm.trans hok0)).2, (hrest0 next).2.1]
    congr 1; funext port; cases port.used <;> rfl
  release_eq_free_read s :=
    Effect.Router.release_eq_free_read portRoom routeRoom slotRoom rule (recording driver) s
  set_port h hmade hc :=
    (set_port_rinv hPorts hRoutes hSlots (hcall 0#u64) (RStateInv.ofRouterInv h hslotsLen) hmade
      (ok_of_counted (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule _ _ _ _)
        (hc (recording driver)))).toRouterInv h.ports_le h.routes_le hslotsLen
  set_ip_addrs h hc :=
    (set_ip_addrs_rinv hPorts hRoutes hSlots hcall (RStateInv.ofRouterInv h hslotsLen)
      (ok_of_counted (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule _ _ _ _)
        (hc (recording driver)))).toRouterInv h.ports_le h.routes_le hslotsLen
  set_routes h hle hc := by
    obtain ⟨hr, hcases⟩ := set_routes_rinv hPorts hRoutes hSlots (RStateInv.ofRouterInv h hslotsLen)
      (ok_of_counted (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule _ _ _)
        (hc (recording driver)))
    refine hr.toRouterInv h.ports_le ?_ hslotsLen
    rcases hcases with heq | heq
    · rw [heq]; exact h.routes_le
    · rw [heq]; exact hle
  set_rule h hc :=
    (set_rule_rinv hPorts hSlots (RStateInv.ofRouterInv h hslotsLen)
      (ok_of_counted (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule _ _ _)
        (hc (recording driver)))).toRouterInv h.ports_le h.routes_le hslotsLen
  poll := hpoll
  receive h hc :=
    (receive_rinv hPorts hRoutes hSlots (RStateInv.ofRouterInv h hslotsLen)
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase
        portRoom routeRoom slotRoom rule _ _ _) (hc (recording driver)))).toRouterInv
      h.ports_le h.routes_le hslotsLen
  no_room h hc :=
    (no_room_rinv hPorts hRoutes hSlots (RStateInv.ofRouterInv h hslotsLen)
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))).toRouterInv
      h.ports_le h.routes_le hslotsLen
  transmit h _ hc :=
    (transmit_rinv hPorts hRoutes hSlots (RStateInv.ofRouterInv h hslotsLen)
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))).toRouterInv
      h.ports_le h.routes_le hslotsLen
  send := hsend

private theorem doesSo_non_poll_send
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hcall : ∀ now l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l now call = ok (ans, l') →
      PlacesLinkInv l')
    {s after : router.Router Ports Routes Slots R} {call : Call D R} {seen : Seen}
    (hs : RouterBaseInv portsIn slotsIn slots s)
    (hdoes : DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen after)
    (hnp : ∀ now, call ≠ .poll now) (hns : call ≠ .send) :
    RouterBaseInv portsIn slotsIn slots after ∧
      (portsIn after.table.ports).length = (portsIn s.table.ports).length ∧
      ((routesIn after.table.routes).length ≤ (routesIn s.table.routes).length ∨
       ∃ rs, call = .setRoutes rs ∧ (routesIn after.table.routes).length ≤ rs.length) := by
  let h0 := RStateInv.ofBase (routesIn := routesIn) hs
  cases hdoes with
  | noPort _ | counts _ | addresses _ => exact ⟨hs, rfl, Or.inl (Nat.le_refl _)⟩
  | setPort hm hc =>
    have hr := set_port_rinv hPorts hRoutes hSlots (hcall 0#u64) h0 hm
      (ok_of_counted (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | setIpAddrs hc =>
    have hr := set_ip_addrs_rinv hPorts hRoutes hSlots hcall h0
      (ok_of_counted (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | setRoutes hc =>
    obtain ⟨hr, hcases⟩ := set_routes_rinv hPorts hRoutes hSlots h0
      (ok_of_counted (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, hcases.imp Nat.le_of_eq (fun h => ⟨_, rfl, Nat.le_of_eq h⟩)⟩
  | setRule hc =>
    have hr := set_rule_rinv hPorts hSlots h0
      (ok_of_counted (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | deviceMut hc =>
    rename_i _ dev _ _ _
    let n0 : Sizes := ⟨(portsIn s.table.ports).length, (routesIn s.table.routes).length, 0⟩
    have hr := RouterInv.preserves_deviceMut (device := dev) (n := n0)
      driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule
      hPorts ⟨rfl, Nat.le_refl _, Nat.le_refl _, hs.slots_len, hs.ports_inv, hs.queue_valid⟩
      (fun sl _ _ hok next => by
        obtain ⟨_, _, hok0, _, hrest0⟩ := Effect.Interface.at_mut_ok sl _
        rw [(Library.ok_pair_inj (hok.symm.trans hok0)).2, (hrest0 next).2.1]
        congr 1; funext port; cases port.used <;> rfl) hc
    exact ⟨ofRouterInvBase portsIn routesIn slotsIn slots hr, hr.ports_len, Or.inl hr.routes_le⟩
  | poll _ _ => exact absurd rfl (hnp _)
  | receive hc =>
    have hr := receive_rinv hPorts hRoutes hSlots h0
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase
        portRoom routeRoom slotRoom rule _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | release hc =>
    have hnat := ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase
      portRoom routeRoom slotRoom rule _ _) (hc (recording driver))
    rw [Effect.Router.release_eq_free_read] at hnat
    have hr := (free_read_rinv hSlots h0 hnat).1
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | noRoom hc =>
    have hr := no_room_rinv hPorts hRoutes hSlots h0
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | transmit _ hc =>
    have hr := transmit_rinv hPorts hRoutes hSlots h0
      (ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase
        portRoom routeRoom slotRoom rule _ _ _ _) (hc (recording driver)))
    exact ⟨hr.toBase, hr.ports_len, Or.inl (Nat.le_of_eq hr.routes_len)⟩
  | send _ => exact absurd rfl hns

/-- Discharges `ReachableInv` for `RouterBaseInv` and `RouterSizedInv` directly
for `Top/Connect`, parameterized only on `Link::call`, `poll`, and `send`. -/
theorem reachableInv_of_poll_send
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hcall : ∀ now l call ans l', PlacesLinkInv l →
      fictionet_layer_link.Link.call Effect.Places.placesMem l now call = ok (ans, l') →
      PlacesLinkInv l')
    (hpoll_base : ∀ {s after : router.Router Ports Routes Slots R} {now : Instant} {steps : Nat},
      RouterBaseInv portsIn slotsIn slots s →
      (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
        ok (after, steps) →
      RouterBaseInv portsIn slotsIn slots after)
    (hsend_base : ∀ {s after : router.Router Ports Routes Slots R} {steps : Nat},
      RouterBaseInv portsIn slotsIn slots s →
      Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
        portRoom routeRoom slotRoom rule · s) after steps →
      RouterBaseInv portsIn slotsIn slots after)
    (hpoll_sized : ∀ {s after : router.Router Ports Routes Slots R} {now : Instant} {steps : Nat} {n : Sizes},
      RouterBaseInv portsIn slotsIn slots s →
      RouterSizedInv portsIn routesIn n s →
      (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
        ok (after, steps) →
      RouterSizedInv portsIn routesIn n after)
    (hsend_sized : ∀ {s after : router.Router Ports Routes Slots R} {steps : Nat} {n : Sizes},
      RouterBaseInv portsIn slotsIn slots s →
      RouterSizedInv portsIn routesIn n s →
      Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
        portRoom routeRoom slotRoom rule · s) after steps →
      RouterSizedInv portsIn routesIn n after) :
    ReachableInv driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      (RouterBaseInv portsIn slotsIn slots) (RouterSizedInv portsIn routesIn) where
  madeInv hmade := (made_new_rinv hPorts hRoutes hSlots (hcall 0#u64) hmade).toBase
  doesInv := fun {_ call _ _} hs hdoes => by
    cases hc : call with
    | poll _ => rw [hc] at hdoes; cases hdoes with | poll hcalled _ => exact hpoll_base hs hcalled
    | send => rw [hc] at hdoes; cases hdoes with | send hcalled => exact hsend_base hs hcalled
    | _ =>
      exact (doesSo_non_poll_send hPorts hRoutes hSlots hcall hs hdoes
        (fun _ h => by rw [hc] at h; cases h) (fun h => by rw [hc] at h; cases h)).1
  madeSized hmade hsmall := by
    have hr := made_new_rinv hPorts hRoutes hSlots (hcall 0#u64) hmade
    refine ⟨hr.ports_len ▸ hsmall.1, hr.routes_len ▸ hsmall.2.1, ?_⟩
    generalize ho : (some _ : Option (router.Router Ports Routes Slots R)) = o at hmade
    cases hmade with
    | noPort _ => cases ho
    | @new held listed _ result _ _ _ _ _ hset hcalled =>
      cases result with
      | Err _ => cases ho
      | Ok _ =>
        obtain rfl := Option.some.inj ho
        have hnat := new_of_built hset hcalled
        obtain ⟨_, _, _, _, _, _, _, t0, t1, _, _, _, _, _, _, _, hprep, hfe, _, _⟩ :=
          Effect.Router.new_post portRoom routeRoom slotRoom rule (recording driver) held listed _ slots hnat
        obtain ⟨t1', ht1', _, _, _, _, _, _, _, hidx1⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes t0
        obtain rfl := Library.ok_inj (hprep.symm.trans ht1')
        have hfr := Table.find_expiry_frame portRoom hRoutes t1 _ hfe
        have hfi := Effect.Router.table_find_expiry_index hfe
        rw [hfr.2.1, hfi]
        exact Work.indexBitsLe_of_indexMatches hidx1.indexMatches
  doesSized := fun {s call seen s' n} hb hs hdoes hwin => by
    cases hc : call with
    | poll _ => rw [hc] at hdoes; cases hdoes with | poll hcalled _ => exact hpoll_sized hb hs hcalled
    | send => rw [hc] at hdoes; cases hdoes with | send hcalled => exact hsend_sized hb hs hcalled
    | _ =>
      have hidxAfter : Work.IndexBitsLe (routesIn s'.table.routes).length s'.table.index := by
        cases hdoes with
        | noPort _ | counts _ | addresses _ => exact hs.2.2
        | setPort hm hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule _ _ _ _) (hcalled (recording driver))
          have hr := set_port_rinv hPorts hRoutes hSlots (hcall 0#u64) (RStateInv.ofBase (routesIn := routesIn) hb) hm hnat
          rw [hr.routes_len, Effect.Router.set_port_index hnat]; exact hs.2.2
        | setIpAddrs hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule _ _ _ _) (hcalled (recording driver))
          have hr := set_ip_addrs_rinv hPorts hRoutes hSlots hcall (RStateInv.ofBase (routesIn := routesIn) hb) hnat
          rw [hr.routes_len, Effect.Router.set_ip_addrs_index hnat]; exact hs.2.2
        | setRoutes hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule _ _ _) (hcalled (recording driver))
          rcases Effect.Router.set_routes_post portRoom routeRoom slotRoom rule (recording driver) _ _ hnat with
            ⟨_, _, rfl⟩ | ⟨_, t0, t, hprep, hfe, hdc⟩
          · exact hs.2.2
          · obtain ⟨t0', ht0', hp0, _, _, _, _, _, _, hidx0⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes _
            obtain rfl := Library.ok_inj (hprep.symm.trans ht0')
            have hfr := Table.find_expiry_frame portRoom hRoutes t0 t hfe
            have hfi := Effect.Router.table_find_expiry_index hfe
            have hdi := Effect.Router.drop_changed_index hdc
            have htInv : RStateInv portsIn routesIn slotsIn slots (portsIn s.table.ports).length (routesIn t.routes).length { s with table := t } :=
              ⟨by rw [hfr.1, hp0], rfl, hb.slots_len, by rw [hfr.1, hp0]; exact hb.ports_inv, hb.queue_valid⟩
            have hd := (drop_changed_rinv hPorts hRoutes hSlots htInv hdc).1
            rw [hd.routes_len, hfr.2.1, hdi, hfi]
            exact Work.indexBitsLe_of_indexMatches hidx0.indexMatches
        | setRule hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule _ _ _) (hcalled (recording driver))
          have hr := set_rule_rinv hPorts hSlots (RStateInv.ofBase (routesIn := routesIn) hb) hnat
          rw [hr.routes_len, Effect.Router.set_rule_index hnat]; exact hs.2.2
        | @deviceMut _ _ _ _ back hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule _ _ _) (hcalled (recording driver))
          have hri := Effect.Router.device_mut_index hnat
          have hreq : ∀ d, (routesIn (back d).table.routes).length = (routesIn s.table.routes).length := by
            intro d
            unfold router.Router.device_mut at hnat
            obtain ⟨⟨o1, pback⟩, hpm, h1⟩ := Library.bind_ok_inv hnat
            have hpr : ∀ u, (pback u).routes = s.table.routes := by
              unfold table.Table.port_mut at hpm
              obtain ⟨⟨_, _⟩, _, hp1⟩ := Library.bind_ok_inv hpm
              obtain ⟨⟨_, _⟩, _, hp2⟩ := Library.bind_ok_inv hp1
              obtain ⟨_, rfl⟩ := Library.ok_pair_inj hp2; intro _; rfl
            cases o1 <;> obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1
            · rw [hpr]
            · cases d <;> rw [hpr]
          rw [hreq _, hri _]; exact hs.2.2
        | poll _ _ => cases hc
        | receive hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase portRoom routeRoom slotRoom rule _ _ _) (hcalled (recording driver))
          have hr := receive_rinv hPorts hRoutes hSlots (RStateInv.ofBase (routesIn := routesIn) hb) hnat
          rw [hr.routes_len, Effect.Router.receive_index hnat]; exact hs.2.2
        | release hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase portRoom routeRoom slotRoom rule _ _) (hcalled (recording driver))
          have hri := Effect.Router.release_index hnat
          rw [Effect.Router.release_eq_free_read] at hnat
          have hr := (free_read_rinv hSlots (RStateInv.ofBase (routesIn := routesIn) hb) hnat).1
          rw [hr.routes_len, hri]; exact hs.2.2
        | noRoom hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule _ _ _ _) (hcalled (recording driver))
          have hr := no_room_rinv hPorts hRoutes hSlots (RStateInv.ofBase (routesIn := routesIn) hb) hnat
          rw [hr.routes_len, Effect.Router.transmit_index hnat none]; exact hs.2.2
        | transmit _ hcalled =>
          have hnat := ok_of_counted (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule _ _ _ _) (hcalled (recording driver))
          have hr := transmit_rinv hPorts hRoutes hSlots (RStateInv.ofBase (routesIn := routesIn) hb) hnat
          rw [hr.routes_len, Effect.Router.transmit_index hnat _]; exact hs.2.2
        | send _ => cases hc
      obtain ⟨_, hplen, hrcases⟩ := doesSo_non_poll_send hPorts hRoutes hSlots hcall hb hdoes
        (fun _ h => by rw [hc] at h; cases h) (fun h => by rw [hc] at h; cases h)
      refine ⟨hplen ▸ hs.1, ?_, hidxAfter⟩
      rcases hrcases with hle | ⟨rs, hcallEq, hle⟩
      · exact Nat.le_trans hle hs.2.1
      · have hsm := (hwin _ List.mem_cons_self).1; rw [hcallEq] at hsm; exact Nat.le_trans hle hsm

end InvBridge

end RouterProofs.Top
