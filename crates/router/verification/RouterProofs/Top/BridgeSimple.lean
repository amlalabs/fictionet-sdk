import RouterProofs.Top.Connect
import RouterProofs.Effect.Kinds.Total
import RouterProofs.Effect.Memory.Slot
import RouterProofs.Effect.Queue.New
import RouterProofs.Effect.Queue.Len
import RouterProofs.Effect.Queue.First
import RouterProofs.Effect.Queue.Slot
import RouterProofs.Effect.Queue.After
import RouterProofs.Effect.Queue.Remove
import RouterProofs.Effect.Table.AreSound
import RouterProofs.Effect.Table.DefaultPort
import RouterProofs.Effect.Table.Busiest
import RouterProofs.Effect.Table.Way
import RouterProofs.Effect.Table.Count
import RouterProofs.Effect.Table.Waiting
import RouterProofs.Effect.Interface.Setup
import RouterProofs.Effect.Host.Addresses
import RouterProofs.Effect.Host.FirstForHost
import RouterProofs.Effect.Router.Config
import RouterProofs.Effect.Routes.Sort
import RouterProofs.Effect.Router.HostDevice
import RouterProofs.Effect.Router.PollAt
import RouterProofs.Effect.Router.QueueLoops

/-! # Top-level totality bridge for non-poll, non-send public router calls

Discharges the uncounted totality (`UncountedTotality`) obligations for all
thirteen non-poll, non-send public router operations (`Port::new`,
`Router::new`, `set_port`, `set_ip_addrs`, `set_routes`, `set_rule`,
`device_mut`, `receive`, `release`, `transmit`, `counts`, `addresses`, and
`poll_at`), together with the reusable `QStateInv` / `QueueStepContract`
machinery shared with `Top/BridgeSimpleBounds`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Minimal `RouterLink`-link contract and small helpers -/

/-- Minimal `RouterLink`-link obligations for `Port::new` and `Used::set_ip_addrs`
over reachable `PlacesLinkInv` ports. -/
structure SimplePlacesContract {D : Type} (driver : fictionet_stack.device.Device D)
    (KportNew Kset : Nat) : Prop where
  port_new_ok : ∀ (device : D) (set : PortSet) (addrs : Slice IpCidr),
    driver.capabilities device = ok set.device → addrs.val = set.addrs →
    ∃ res, interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok res
  set_ip_addrs_ok : ∀ (u : interface.Used (Recorded D)) (now : U64) (cidrs : Slice IpCidr),
    PlacesLinkInv u.link →
    ∃ b u', interface.Used.set_ip_addrs u now cidrs = ok (b, u')
  port_new_work : ∀ (device : D) (set : PortSet) (addrs : Slice IpCidr),
    driver.capabilities device = ok set.device → addrs.val = set.addrs →
    Counted.Bounded (Counted.interface.Port.new (recording driver) (.new device) set.hardware set.random addrs)
      KportNew
  set_ip_addrs_work : ∀ (u : interface.Used (Recorded D)) (now : U64) (cidrs : Slice IpCidr),
    PlacesLinkInv u.link →
    Counted.Bounded (Counted.interface.Used.set_ip_addrs u now cidrs) Kset

theorem used_own_ok {D : Type} (u : interface.Used D) :
    ∃ own, interface.Used.impl.own u = ok own := by
  obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice u.own; exact ⟨s, hs⟩

theorem used_own_len_le {D : Type} (u : interface.Used D)
    (own : Slice fictionet_core.addresses.Cidr) (c : Nat)
    (hrun : (Counted.interface.Used.impl.own u).run = ok (own, c)) : own.length ≤ 8 := by
  have hnat := (Counted.interface.Used.impl.own.erase u own).mpr ⟨c, hrun⟩
  obtain ⟨s, hs, hval⟩ := IpGiven.given_addrs_as_slice u.own
  obtain rfl : own = s := Library.ok_inj (hnat.symm.trans hs)
  rw [Slice.length, hval, fictionet_layer_ip.given.GivenAddrs.list, List.length_take]
  have h8 : u.own.view.val.length = 8 := u.own.view.property
  omega

private theorem chain_det {MTU : Usize} {slots : List (memory.Slot MTU)} {head : Usize}
    {xs ys : List Nat} (h1 : Queue.Chain slots head xs) (h2 : Queue.Chain slots head ys) :
    xs = ys := by
  induction h1 generalizing ys with
  | nil _ => cases h2 with | nil _ => rfl | cons _ _ => omega
  | cons _ _ ih => cases h2 with | nil _ => omega | cons _ t2 => exact congrArg _ (ih t2)

private theorem chain_split_after {MTU : Usize} :
    ∀ {slots : List (memory.Slot MTU)} {head : Usize} {pre suf : List Nat} {a : Nat},
      Queue.Chain slots head (pre ++ a :: suf) →
      ∃ ha : a < slots.length, Queue.Chain slots (slots[a]'ha).next suf
  | _, _, [], _, _, hc => by
    simp only [List.nil_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons lt tail => obtain ⟨rfl, rfl⟩ := List.cons.inj hxs; exact ⟨lt, tail⟩
  | _, _, _ :: _, _, _, hc => by
    simp only [List.cons_append] at hc
    generalize hxs : _ :: _ = xs at hc
    cases hc with
    | nil _ => cases hxs
    | cons _ tail => obtain ⟨_, rfl⟩ := List.cons.inj hxs; exact chain_split_after tail

private theorem chain_cons_of_lt {MTU : Usize} {slots : List (memory.Slot MTU)}
    {head : Usize} {xs : List Nat}
    (hc : Queue.Chain slots head xs) (hlt : head.val < slots.length) :
    ∃ suf, xs = head.val :: suf ∧ Queue.Chain slots (slots[head.val]'hlt).next suf := by
  cases hc with | nil _ => omega | cons _ tail => exact ⟨_, rfl, tail⟩

/-! ## 2. Queue-loop state invariant and `QueueStepContract` -/

section Bridge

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

/-- Queue-loop invariant fixing port/route/slot counts alongside `Queue.Valid`
and `LiveSlotsFit`. -/
structure QStateInv (numPorts numRoutes numSlots : Nat)
    (s : router.Router Ports Routes Slots R) : Prop where
  ports_len : (portsIn s.table.ports).length = numPorts
  routes_len : (routesIn s.table.routes).length = numRoutes
  slots_len : (slotsIn s.queue.slots).length = numSlots
  queue_valid : ∃ waiting free,
    Queue.Valid slotsIn s.queue s.read_by_net waiting free ∧
    LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net waiting

/-- A waiting-list cursor pointing to a valid node in `s.queue`. -/
def ValidPlace (s : router.Router Ports Routes Slots R) (place : queue.Place) : Prop :=
  ∃ waiting free waiting',
    Queue.Valid slotsIn s.queue s.read_by_net waiting free ∧
    Queue.PlaceIn (slotsIn s.queue.slots) waiting place waiting'

theorem qStateInv_of_base {s : router.Router Ports Routes Slots R}
    (hb : RouterBaseInv portsIn slotsIn slots s) :
    QStateInv portsIn routesIn slotsIn
      (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length s :=
  ⟨rfl, rfl, hb.slots_len, hb.queue_valid⟩

theorem at_mut_len_ok (sl : Slice (Port (Recorded D))) (p : Usize) :
    ∃ cur back, interface.at_mut sl p = ok (cur, back) ∧ ∀ o', (back o').length = sl.length := by
  obtain ⟨cur, back, hok, _, hrest⟩ := Effect.Interface.at_mut_ok sl p
  exact ⟨cur, back, hok, fun o' => (hrest o').1⟩

private theorem waiting_total (sl : Slice (Port (Recorded D))) (p : Usize) :
    ∃ n : Usize, interface.waiting sl p = ok n := by
  obtain ⟨n, hn, _⟩ := Effect.Interface.waiting_ok sl p; exact ⟨n, hn⟩

private theorem placeIn_sub {xs ys : List Nat} {sl : List (memory.Slot MTU)} {place : queue.Place}
    (h : Queue.PlaceIn sl xs place ys) : ∀ i ∈ ys, i ∈ xs := by
  cases h with
  | head _ => intro i hi; exact List.mem_cons_of_mem _ hi
  | after _ _ =>
    intro i hi; simp only [List.mem_append, List.mem_cons] at hi ⊢
    rcases hi with hp | rfl | hs
    · exact Or.inl hp
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr hs))

private theorem placeIn_at_mem {xs ys : List Nat} {sl : List (memory.Slot MTU)} {place : queue.Place}
    (h : Queue.PlaceIn sl xs place ys) : place.at.val ∈ xs := by
  cases h with | head _ => exact List.mem_cons_self .. | after _ _ => simp

theorem queueStepContract
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {nSlots : Usize}
    (hn : nSlots.val = (slotsIn slots).length) :
    Effect.Router.QueueStepContract portRoom routeRoom slotRoom rule (recording driver)
      (QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length)
      (ValidPlace slotsIn) nSlots where
  len s hs := by
    obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots s.queue
    have heq : m = nSlots := UScalar.eq_of_val_eq (by rw [hmv, hs.slots_len, hn])
    rwa [heq] at hm
  first s hs := by
    obtain ⟨waiting, free, hv, _⟩ := hs.queue_valid
    rw [Queue.first_spec hSlots s.queue]
    refine ⟨_, rfl, fun p hp => ?_⟩
    by_cases hlt : s.queue.first.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      obtain ⟨suf, hwait, _⟩ := chain_cons_of_lt hv.wait_chain hlt
      have hend : (slotsIn s.queue.slots).length ≤ queue.END.val := by
        have hmax := Room.length_le_max hSlots s.queue.slots
        have hE : queue.END.val = Usize.max := by unfold queue.END core.num.Usize.MAX; rfl
        omega
      exact ⟨waiting, free, suf, hv,
        by rw [hwait]; exact Queue.PlaceIn.head (place := ⟨queue.END, s.queue.first⟩) (suf := suf) hend⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  slot s place _ hvp := by
    obtain ⟨waiting, _, _, hv, hpin⟩ := hvp
    exact ⟨_, Queue.slot_spec hSlots s.queue place.at (Queue.chain_lt hv.wait_chain _ (placeIn_at_mem hpin))⟩
  after s place _ hvp := by
    obtain ⟨waiting, free, waiting', hv, hpin⟩ := hvp
    have hat := Queue.chain_lt hv.wait_chain _ (placeIn_at_mem hpin)
    rw [Queue.after_spec hSlots s.queue place hat]
    refine ⟨_, rfl, fun p hp => ?_⟩
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      cases hpin with
      | head _ =>
        have ⟨_, hcn⟩ := chain_split_after (pre := []) (a := place.at.val) hv.wait_chain
        obtain ⟨suf2, hsuf, _⟩ := chain_cons_of_lt hcn hlt
        exact ⟨place.at.val :: waiting', free, [] ++ place.at.val :: suf2, hv,
          by rw [hsuf]; exact Queue.PlaceIn.after (pre := []) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl⟩
      | @after pre suf _ _ _ =>
        have hrew : pre ++ place.before.val :: place.at.val :: suf =
            (pre ++ [place.before.val]) ++ place.at.val :: suf := by simp [List.append_assoc]
        have ⟨_, hcn⟩ := chain_split_after (hrew ▸ hv.wait_chain)
        obtain ⟨suf2, hsuf, _⟩ := chain_cons_of_lt hcn hlt
        exact ⟨pre ++ place.before.val :: place.at.val :: suf, free,
          (pre ++ [place.before.val]) ++ place.at.val :: suf2, hv,
          by rw [hrew, hsuf]; exact Queue.PlaceIn.after (pre := pre ++ [place.before.val]) (suf := suf2) (place := ⟨place.at, nxt⟩) hat rfl⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp
  drop_for s place end_ hs hvp := by
    obtain ⟨waiting, free, hv, hfit⟩ := hs.queue_valid
    obtain ⟨w2, f2, waiting', hv2, hpin2⟩ := hvp
    have hat_mem2 := placeIn_at_mem hpin2
    have hat_lt := Queue.chain_lt hv2.wait_chain _ hat_mem2
    have hslot := Queue.slot_spec hSlots s.queue place.at hat_lt
    set sl := (slotsIn s.queue.slots)[place.at.val]'hat_lt
    obtain ⟨t0, ht0_eq, hplen0, hroutes0⟩ : ∃ t0,
        (if sl.held.is_made then ok s.table
         else table.Table.count portRoom routeRoom s.table sl.origin end_) = ok t0 ∧
        (portsIn t0.ports).length = numPorts ∧ (routesIn t0.routes).length = numRoutes := by
      cases sl.held.is_made with
      | true => exact ⟨s.table, by simp, hs.ports_len, hs.routes_len⟩
      | false =>
        obtain ⟨t0, hc, hpl, hr, _⟩ := Table.count_spec hPorts routeRoom s.table sl.origin end_
          (at_mut_len_ok (D := D))
        exact ⟨t0, by simp [hc], hpl.trans hs.ports_len, by rw [hr]; exact hs.routes_len⟩
    obtain ⟨t1, hgoes, hplen1, hroutes1, _⟩ := Table.one_goes_spec hPorts routeRoom t0 sl.origin
      (waiting_total (D := D)) (at_mut_len_ok (D := D))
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
    obtain ⟨q2G, hgbG, hslots2G, hfirst2G, _, _, hah2G⟩ :=
      Queue.give_back_spec hSlots q1 place.at (by omega)
    have hq2_eq : q2 = q2G := Library.ok_inj (hgb.symm.trans hgbG)
    have hdrop : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
        s place end_ = ok (out, { s with table := t1, queue := q2 }) := by
      unfold router.Router.drop_for; rw [hslot, Std.bind_ok, ht0_eq, Std.bind_ok]
      exact Effect.Router.drop_packet_ok portRoom routeRoom slotRoom rule (recording driver)
        { s with table := t0 } place hslot hgoes hrem hgb
    have hsub := placeIn_sub hpin2
    have hfit2 : LiveSlotsFit slotsIn q2 s.is_lent s.read_by_net waiting' := by
      have hfit0 : LiveSlotsFit slotsIn s.queue s.is_lent s.read_by_net w2 :=
        chain_det hv2.wait_chain hv.wait_chain ▸ hfit
      have hfit1 : LiveSlotsFit slotsIn q1 s.is_lent s.read_by_net waiting' := by
        rw [hq1_eq]
        by_cases hb : place.before.val < (slotsIn s.queue.slots).length
        · exact RouterInv.liveSlotsFit_set_same_len hb hfit0 (hlt_bef hb).2 hah1R rfl hsub
        · have hsl := (hge_bef (by omega)).2
          exact
            { waiting_fit := fun i hi hl => by simpa only [hsl] using hfit0.waiting_fit i (hsub i hi) (by rwa [hsl] at hl)
              read_fit := fun r hr hl => by simpa only [hsl] using hfit0.read_fit r hr (by rwa [hsl] at hl)
              lent_fit := fun hlt hl => by simpa only [hah1R, hsl] using hfit0.lent_fit hlt (by rw [hah1R, hsl] at hl; exact hl) }
      refine RouterInv.liveSlotsFit_set_outside hfit1
        (by rw [hq2_eq]; exact hslots2G) (by rw [hq2_eq]; exact hah2G)
        (fun hm => hv_after.disjoint_wf _ hm (List.mem_cons_self ..))
        (fun r hr heq => hv2.read_not_wait r hr (by rw [heq]; exact hat_mem2))
        (fun _ heq => hv2.at_hand_not_wait (by rw [hq1_eq, hah1R] at heq; rw [heq]; exact hat_mem2))
    refine ⟨out, { s with table := t1, queue := q2 }, hdrop,
      ⟨hplen1.trans hplen0, by rw [hroutes1]; exact hroutes0, hlen2.trans hs.slots_len,
        ⟨waiting', place.at.val :: f2, hv_after, hfit2⟩⟩, fun p hp => ?_⟩
    rw [hout_eq, houtR] at hp
    set nxt := ((slotsIn s.queue.slots)[place.at.val]'hat_lt).next
    by_cases hlt : nxt.val < (slotsIn s.queue.slots).length
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hp; subst hp
      have hlt2 : nxt.val < (slotsIn q2.slots).length := by omega
      cases hpin2 with
      | head hbef =>
        have hfirst2 : q2.first = nxt := by rw [hq2_eq, hfirst2G, hq1_eq, (hge_bef hbef).1]
        obtain ⟨suf2, hsuf, _⟩ := chain_cons_of_lt (hfirst2 ▸ hv_after.wait_chain) hlt2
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
            simp only [hsl1]; exact List.getElem_set_self (by simpa only [hsl1] using hbef1)
          rw [hget]
        have hlink2 : ((slotsIn q2.slots)[place.before.val]'hbef2).next = nxt := by
          have hsl2 := hq2_eq.symm ▸ hslots2G
          have hget : (slotsIn q2.slots)[place.before.val]'hbef2 =
              (slotsIn q1.slots)[place.before.val]'hbef1 := by
            simp only [hsl2]; exact List.getElem_set_ne hne (by simpa only [hsl2] using hbef2)
          rw [hget, hlink1]
        have ⟨_, hcn⟩ := chain_split_after hv_after.wait_chain
        rw [hlink2] at hcn
        obtain ⟨suf2, hsuf, _⟩ := chain_cons_of_lt hcn hlt2
        exact ⟨pre ++ place.before.val :: suf, place.at.val :: f2,
          pre ++ place.before.val :: suf2, hv_after,
          by rw [hsuf]; exact Queue.PlaceIn.after (pre := pre) (suf := suf2) (place := ⟨place.before, nxt⟩) hbef2 hlink2⟩
    · simp only [hlt, ↓reduceIte] at hp; cases hp

theorem still_finds_total
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (orig : rules.Origin) (held : memory.Held) :
    ∃ b, table.Table.still_finds portRoom routeRoom t orig held = ok b :=
  Table.still_finds_ok portRoom routeRoom t orig held
    (Table.way_ok hPorts hRoutes t orig held.is_made held.stop
      Effect.Kinds.is_link_local_ok Effect.Kinds.is_v4_ok Effect.Kinds.is_group_ok
      Effect.Kinds.is_group_of_link_ok Effect.Kinds.is_unicast_ok
      (fun s f a => Effect.Interface.owns_ok Effect.Interface.kindsTotal s f a)
      (fun p r => Table.leads_ok hPorts routeRoom t p r held.stop
        Effect.Kinds.same_family_ok (fun s q => ⟨_, Effect.Interface.at_ok s q⟩))
      (fun s p => Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s p held.stop)
      (fun s p => Effect.Interface.network_of_ok Effect.Interface.kindsTotal s p held.stop))
    Effect.Kinds.same_ok

theorem drop_changed_qinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R}
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length s) :
    ∃ after, router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) s = ok after ∧
      QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  exact Effect.Router.drop_changed_ok portRoom routeRoom slotRoom rule (recording driver)
    (queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hSlots hlen0)
    (fun s' sl _ => still_finds_total portRoom routeRoom portsIn routesIn hPorts hRoutes s'.table sl.origin sl.held)
    s hs

theorem empty_qinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R} (port : Usize)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length s) :
    ∃ after, router.Router.empty portRoom routeRoom slotRoom rule (recording driver) s port = ok after ∧
      QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length after := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  exact Effect.Router.empty_ok portRoom routeRoom slotRoom rule (recording driver)
    (queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hSlots hlen0)
    s port hs

theorem advance_qinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R} (now : Instant)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length s) :
    ∃ after, router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok after ∧
      QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length after := by
  have hadv := Table.advance_spec portRoom routeRoom s.table now
  dsimp only at hadv
  set nextNow := if now.micros > s.table.now.micros then now else s.table.now
  cases hb : decide (s.table.expiry < nextNow.micros) with
  | false =>
    rw [hb] at hadv
    exact ⟨{ s with table := { s.table with now := nextNow } },
      by unfold router.Router.advance; simp [hadv],
      ⟨hs.ports_len, hs.routes_len, hs.slots_len, hs.queue_valid⟩⟩
  | true =>
    rw [hb] at hadv
    obtain ⟨first, hfe⟩ := Table.find_expiry_spec portRoom hRoutes { s.table with now := nextNow }
    obtain ⟨after, hdc, hafter⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
      slotsIn slots rule hPorts hRoutes hSlots
      (s := { s with table := { s.table with now := nextNow, expiry := first } })
      ⟨hs.ports_len, hs.routes_len, hs.slots_len, hs.queue_valid⟩
    exact ⟨after, by unfold router.Router.advance; simp [hadv, hfe, hdc], hafter⟩

theorem free_read_qinv
    (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} {s : router.Router Ports Routes Slots R}
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length s) :
    ∃ after, router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok after ∧
      QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length after := by
  obtain ⟨waiting, free, hv, hfit⟩ := hs.queue_valid
  cases hread : s.read_by_net with
  | none =>
    obtain ⟨q1, hfr, hnone, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun _ hc => by rw [hread] at hc; cases hc)
    rw [hnone hread] at hfr
    have heq : ({ s with queue := s.queue, read_by_net := none } : router.Router Ports Routes Slots R) = s := by
      cases s; dsimp only at hread; subst hread; rfl
    exact ⟨s, by rwa [heq] at hfr, hs⟩
  | some r =>
    have hv' : Queue.Valid slotsIn s.queue (some r) waiting free := hread ▸ hv
    have hfit' : LiveSlotsFit slotsIn s.queue s.is_lent (some r) waiting := hread ▸ hfit
    obtain ⟨q', hgb, hlen', hv_after⟩ := Queue.valid_free_read hSlots s.queue r hv'
    obtain ⟨q1, hgb1, hslots1, _, _, _, hah1⟩ := Queue.give_back_spec hSlots s.queue r (hv'.read_lt r rfl)
    have hq1 : q' = q1 := Library.ok_inj (hgb.symm.trans hgb1)
    obtain ⟨q2, hfr, _, hsome⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule
      (recording driver) s (fun at_ hc => by rw [hread] at hc; obtain rfl := Option.some.inj hc; exact ⟨q', hgb⟩)
    have hq2 : q2 = q' := Library.ok_inj ((hsome r hread).symm.trans hgb)
    exact ⟨{ s with queue := q', read_by_net := none }, by rwa [hq2] at hfr,
      ⟨hs.ports_len, hs.routes_len, hlen'.trans hs.slots_len,
        ⟨waiting, r.val :: free, hv_after,
          RouterInv.liveSlotsFit_give_back_read hv' hfit' (hq1 ▸ hslots1) (hq1 ▸ hah1)⟩⟩⟩

/-! ## 3. Uncounted totality for all 13 non-poll, non-send public calls -/

/-- Discharges all 13 non-poll, non-send fields of `UncountedTotality` from
`Keeps` + `SimplePlacesContract`, leaving only `poll` and `send`. -/
theorem uncountedTotality_of_poll_send
    {KportNew Kset : Nat}
    (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (hPlaces : SimplePlacesContract driver KportNew Kset)
    (hpoll : ∀ s now, RouterBaseInv portsIn slotsIn slots s →
      ∃ after, router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after)
    (hsend : ∀ s, RouterBaseInv portsIn slotsIn slots s →
      ∃ after, router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule
        (recording driver) s = ok after) :
    UncountedTotality driver portRoom routeRoom slotRoom portsIn routesIn slots rule
      (RouterBaseInv portsIn slotsIn slots) where
  portNew := hPlaces.port_new_ok
  routerNew := fun held listed program _ _ _ => by
    obtain ⟨sR, hR, _⟩ := hRoutes.all listed
    obtain ⟨sP, hP, _⟩ := hPorts.all held
    obtain ⟨sS, hS, hSval⟩ := hSlots.all slots
    exact Effect.Router.new_ok portRoom routeRoom slotRoom rule (recording driver)
      held listed program slots hR hP hS
      (Table.are_sound_ok sR (Slice.len sP) Effect.Kinds.same_family_ok
        Effect.Kinds.is_unicast_ok Effect.Kinds.is_group_ok)
      (fun t => by obtain ⟨t', ht', _⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes t; exact ⟨t', ht'⟩)
      (fun t => by obtain ⟨f, hf⟩ := Table.find_expiry_spec portRoom hRoutes t; exact ⟨_, hf⟩)
      (fun h2 => by obtain ⟨q, _, hq, _, _⟩ := Queue.new_spec hSlots slots (by simpa [Slice.length, hSval] using h2); exact ⟨q, hq⟩)
  setPort := fun s p port hs => by
    unfold router.Router.set_port
    obtain ⟨sl, hsl, _, hslLen, _⟩ := Room.all_spec hPorts s.table.ports
    rw [hsl, Std.bind_ok]
    by_cases hge : p >= Slice.len sl
    · rw [ite_eq_left hge]; exact ⟨.Err .NoPort, s, rfl⟩
    · rw [ite_eq_right hge]
      obtain ⟨bfit, hfit⟩ : ∃ b, router.fits port MTU = ok b := ⟨_, Effect.Router.fits_ok port MTU⟩
      rw [hfit, Std.bind_ok]
      cases bfit with
      | false => exact ⟨.Err .Slots, s, rfl⟩
      | true =>
        have hlt : p.val < (portsIn s.table.ports).length := by
          have : ¬ p.val ≥ (Slice.len sl).val := hge
          rw [Slice.len_val, hslLen] at this; omega
        obtain ⟨s1, hemp, hs1⟩ := empty_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hSlots p (qStateInv_of_base portsIn routesIn slotsIn slots hs)
        obtain ⟨s1sl, back, hmut, _, hs1len, _, hback⟩ := Room.change_spec hPorts s1.table.ports
        have hlt1 : p.val < s1sl.length := by rw [hs1len, hs1.ports_len]; exact hlt
        obtain ⟨⟨oldP, idxBack⟩, hidx, _, hb⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec s1sl p hlt1)
        have hlen2 : p.val < (idxBack oldP).length := by
          rw [hb]; simp [Slice.length, Slice.set_val_eq, List.length_set, hlt1]
        obtain ⟨s3, hupd, hs3eq⟩ := Library.ok_of_spec (Slice.update_spec (idxBack oldP) p port hlen2)
        have hs3len : s3.length = s1sl.length := by
          rw [hs3eq, hb]; simp [Slice.length, Slice.set_val_eq, List.length_set]
        have hplen3 : (portsIn (back s3)).length = (portsIn s.table.ports).length := by
          rw [hback s3 hs3len, ← Slice.length, hs3len, hs1len, hs1.ports_len]
        obtain ⟨s2, hdc, _⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hRoutes hSlots
          (s := { s1 with table := { s1.table with ports := back s3 } })
          ⟨hplen3, hs1.routes_len, hs1.slots_len, hs1.queue_valid⟩
        exact ⟨.Ok (), s2, by simp [hemp, hmut, hidx, hupd, hdc]⟩
  setIpAddrs := fun s p addrs hs => by
    unfold router.Router.set_ip_addrs
    obtain ⟨now, hnow, _⟩ := Table.now_ms_spec portRoom routeRoom s.table
    obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm, hpm_back⟩ :=
      Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => at_mut_len_ok sl' p)
    simp only [hnow, hpm, Std.bind_ok]
    cases hcur : cur with
    | none => exact ⟨.Err .NoPort, { s with table := { s.table with ports := all_back (at_back none) } }, by simp⟩
    | some used =>
      obtain ⟨c1, _, hok1, hc1, _⟩ := Effect.Interface.at_mut_ok sl p
      have hcur_eq : cur = ((portsIn s.table.ports)[p.val]?).bind (·.used) := by
        rw [(Library.ok_pair_inj (hat_ok.symm.trans hok1)).1, hc1, hslVal]
      have hlink : PlacesLinkInv used.link := by
        rw [hcur] at hcur_eq
        cases hg : (portsIn s.table.ports)[p.val]? with
        | none => rw [hg] at hcur_eq; cases hcur_eq
        | some prt =>
          rw [hg, Option.bind_some] at hcur_eq
          exact (hs.ports_inv prt (List.mem_of_getElem? hg) used hcur_eq.symm).2
      obtain ⟨b, used1, hset⟩ := hPlaces.set_ip_addrs_ok used now addrs hlink
      cases b with
      | false =>
        exact ⟨.Err .Address, { s with table := { s.table with ports := all_back (at_back (some used1)) } },
          by simp [hset]⟩
      | true =>
        obtain ⟨s1, hdc, _⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hRoutes hSlots
          (s := { s with table := { s.table with ports := all_back (at_back (some used1)) } })
          ⟨(hpm_back (some used1)).2, rfl, hs.slots_len, hs.queue_valid⟩
        exact ⟨.Ok (), s1, by simp [hset, hdc]⟩
  setRoutes := fun s listed hs => by
    obtain ⟨sR, hR, _⟩ := hRoutes.all listed
    obtain ⟨sP, hP, _⟩ := hPorts.all s.table.ports
    refine Effect.Router.set_routes_ok portRoom routeRoom slotRoom rule (recording driver) s listed hR hP
      (Table.are_sound_ok sR (Slice.len sP) Effect.Kinds.same_family_ok
        Effect.Kinds.is_unicast_ok Effect.Kinds.is_group_ok)
      (by obtain ⟨t', ht', _⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes { s.table with routes := listed }; exact ⟨t', ht'⟩)
      (fun t => by obtain ⟨f, hf⟩ := Table.find_expiry_spec portRoom hRoutes t; exact ⟨_, hf⟩)
      (fun t => by
        obtain ⟨s1, hdc, _⟩ := drop_changed_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hRoutes hSlots (s := { s with table := t })
          ⟨rfl, rfl, hs.slots_len, hs.queue_valid⟩
        exact ⟨s1, hdc⟩)
  setRule := fun s program hs => by
    obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
    have hq := qStateInv_of_base portsIn routesIn slotsIn slots hs
    obtain ⟨after, hok, _⟩ := Effect.Router.set_rule_ok portRoom routeRoom slotRoom rule (recording driver)
      (queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule hPorts hSlots hlen0)
      s program hq ⟨hq.ports_len, hq.routes_len, hq.slots_len, hq.queue_valid⟩ (fun _ h => h)
    exact ⟨after, hok⟩
  deviceMut := fun s p _ => by
    obtain ⟨_, _, _, _, _, _, _, hpm, _⟩ :=
      Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => at_mut_len_ok sl' p)
    obtain ⟨rback, hdm, _⟩ :=
      Effect.Router.device_mut_ok portRoom routeRoom slotRoom rule (recording driver) s p hpm
    exact ⟨_, rback, hdm⟩
  poll := hpoll
  receive := fun s now hs => by
    unfold router.Router.Insts.Fictionet_stackDeviceDevice.receive
    have h0 : QStateInv portsIn routesIn slotsIn
        (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length
        { s with table := { s.table with has_net := true } } := ⟨rfl, rfl, hs.slots_len, hs.queue_valid⟩
    obtain ⟨s1, hfr, hs1⟩ := free_read_qinv driver portRoom routeRoom slotRoom portsIn routesIn
      slotsIn slots rule hSlots h0
    obtain ⟨s2, hadv, hs2⟩ := advance_qinv driver portRoom routeRoom slotRoom portsIn routesIn
      slotsIn slots rule hPorts hRoutes hSlots now hs1
    obtain ⟨sl0, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
    have hc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      (numPorts := (portsIn s.table.ports).length) (numRoutes := (routesIn s.table.routes).length)
      hPorts hSlots hlen0
    obtain ⟨o, hfh, hfh_post⟩ := Effect.Host.first_for_host_ok portRoom routeRoom slotRoom rule
      (recording driver) s2 (ValidPlace slotsIn s2) (Slice.len sl0)
      ⟨hc.len s2 hs2, fun pl hpl => hc.slot s2 pl hs2 hpl, fun pl hpl => hc.after s2 pl hs2 hpl⟩
      (hc.first s2 hs2)
    simp only [hfr, hadv, hfh, Std.bind_ok]
    cases o with
    | none => exact ⟨none, s2, rfl⟩
    | some place =>
      obtain ⟨⟨w2, _, _, hv2', hpin2⟩, _, _, _⟩ := hfh_post place rfl
      obtain ⟨waiting, _, hv2, hfit2⟩ := hs2.queue_valid
      have hat_mem : place.at.val ∈ waiting := chain_det hv2'.wait_chain hv2.wait_chain ▸ placeIn_at_mem hpin2
      have hat_lt := Queue.chain_lt hv2.wait_chain _ hat_mem
      have hsl := Queue.slot_spec hSlots s2.queue place.at hat_lt
      obtain ⟨t, hgoes, _⟩ := Table.one_goes_spec hPorts routeRoom s2.table
        ((slotsIn s2.queue.slots)[place.at.val]'hat_lt).origin (waiting_total (D := D)) (at_mut_len_ok (D := D))
      obtain ⟨_, q, hrem, _, _, _, _, hlt_bef, hge_bef⟩ := Queue.remove_spec hSlots s2.queue place hat_lt
      have hlen_q : (slotsIn q.slots).length = (slotsIn s2.queue.slots).length := by
        by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
        · rw [(hlt_bef hb).2, List.length_set]
        · rw [(hge_bef (by omega)).2]
      have hat_lt_q : place.at.val < (slotsIn q.slots).length := by omega
      have hsl1 := Queue.slot_spec hSlots q place.at hat_lt_q
      have hfit_len : ((slotsIn q.slots)[place.at.val]'hat_lt_q).len.val ≤ MTU.val := by
        have horig := hfit2.waiting_fit place.at.val hat_mem hat_lt
        by_cases hb : place.before.val < (slotsIn s2.queue.slots).length
        · have hslq := (hlt_bef hb).2
          by_cases heq : place.before.val = place.at.val
          · have hget : (slotsIn q.slots)[place.at.val]'hat_lt_q =
                { (slotsIn s2.queue.slots)[place.before.val]'hb with
                  next := ((slotsIn s2.queue.slots)[place.at.val]'hat_lt).next } := by
              simp only [hslq, ← heq]; exact List.getElem_set_self (by rw [List.length_set]; exact hb)
            rw [hget]; simpa only [heq] using horig
          · have hget : (slotsIn q.slots)[place.at.val]'hat_lt_q =
                (slotsIn s2.queue.slots)[place.at.val]'hat_lt := by
              simp only [hslq]; exact List.getElem_set_ne heq (by simpa only [hslq] using hat_lt_q)
            rw [hget]; exact horig
        · simpa only [(hge_bef (by omega)).2] using horig
      obtain ⟨octs, hocts, _, _⟩ := Effect.Memory.slot_octets_ok _ hfit_len
      exact ⟨some octs, { s2 with table := t, queue := q, read_by_net := some place.at },
        by simp [hsl, hgoes, hrem, hsl1, hocts]⟩
  release := fun s hs => by
    obtain ⟨_, _, hv, _⟩ := hs.queue_valid
    obtain ⟨_, hrel⟩ := Effect.Router.release_ok portRoom routeRoom slotRoom rule (recording driver) s
      (fun at_ hat => by obtain ⟨q', hgb, _⟩ := Queue.give_back_spec hSlots s.queue at_ (hv.read_lt at_ hat); exact ⟨q', hgb⟩)
    exact ⟨_, hrel⟩
  transmit := fun s now packet hs => by
    unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit
    obtain ⟨s1, hadv, hs1⟩ := advance_qinv driver portRoom routeRoom slotRoom portsIn routesIn
      slotsIn slots rule hPorts hRoutes hSlots now (qStateInv_of_base portsIn routesIn slotsIn slots hs)
    rw [hadv, Std.bind_ok, Queue.has_free_spec hSlots s1.queue, Std.bind_ok]
    cases decide (s1.queue.free.val < (slotsIn s1.queue.slots).length) with
    | true =>
      simp only [↓reduceIte, Std.bind_ok]
      by_cases hcond : (true && decide (packet.len <= MTU)) = true
      · rw [ite_eq_left hcond]
        have hle : packet.len.val ≤ MTU.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
        obtain ⟨_, _, hv1, _⟩ := hs1.queue_valid
        obtain ⟨_, hmut, _⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
        obtain ⟨sl, _, hroom, _, _⟩ := Effect.Memory.slot_room_ok
          { (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv1.at_hand_lt with
            origin := rules.Origin.Host, time := s1.table.now, is_silent := false }
          packet.len hle
        simp only [hmut, Effect.Memory.slot_begin_ok, hroom, Std.bind_ok, Std.uncurry_apply_pair]
        exact ⟨some sl, _, rfl⟩
      · rw [ite_eq_right hcond]; exact ⟨none, _, rfl⟩
    | false =>
      obtain ⟨o, ho⟩ := Table.busiest_ok hPorts routeRoom s1.table rules.Origin.Host (waiting_total (D := D))
      cases o with
      | Host =>
        simp only [Bool.false_eq_true, ↓reduceIte, ho, Std.bind_ok, Bool.false_and]
        exact ⟨none, _, rfl⟩
      | Port _ =>
        simp only [Bool.false_eq_true, ↓reduceIte, ho, Std.bind_ok]
        by_cases hcond : (true && decide (packet.len <= MTU)) = true
        · rw [ite_eq_left hcond]
          have hle : packet.len.val ≤ MTU.val := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; scalar_tac
          obtain ⟨_, _, hv1, _⟩ := hs1.queue_valid
          obtain ⟨_, hmut, _⟩ := Queue.at_hand_mut_spec hSlots s1.queue hv1.at_hand_lt
          obtain ⟨sl, _, hroom, _, _⟩ := Effect.Memory.slot_room_ok
            { (slotsIn s1.queue.slots)[s1.queue.at_hand.val]'hv1.at_hand_lt with
              origin := rules.Origin.Host, time := s1.table.now, is_silent := false }
            packet.len hle
          simp only [hmut, Effect.Memory.slot_begin_ok, hroom, Std.bind_ok, Std.uncurry_apply_pair]
          exact ⟨some sl, _, rfl⟩
        · rw [ite_eq_right hcond]; exact ⟨none, _, rfl⟩
  send := hsend
  counts := fun s p _ => by
    obtain ⟨_, _, _, hport⟩ := Table.port_spec hPorts routeRoom s.table p
    rw [Effect.Interface.at_ok] at hport
    exact ⟨_, Effect.Router.counts_ok portRoom routeRoom slotRoom rule (recording driver) s p hport⟩
  addresses := fun s _ => by
    obtain ⟨sl, hsl, _⟩ := hPorts.all s.table.ports
    exact Effect.Host.addresses_ok portRoom routeRoom slotRoom rule (recording driver) s
      (by
        obtain ⟨o, ho⟩ := Table.default_port_ok hPorts hRoutes s.table
          (fun p r to_ => Table.leads_ok hPorts routeRoom s.table p r to_
            Effect.Kinds.same_family_ok (fun s' q => ⟨_, Effect.Interface.at_ok s' q⟩))
          (fun s' q => ⟨_, Effect.Interface.at_ok s' q⟩)
        exact ⟨o, ho, fun u _ => used_own_ok u⟩)
      ⟨sl, hsl, fun _ _ u _ => used_own_ok u⟩
  pollAt := fun s now _ => by
    obtain ⟨sl, hsl, _⟩ := hPorts.all s.table.ports
    exact Effect.Router.poll_at_ok portRoom routeRoom slotRoom rule (recording driver) s now
      ⟨sl, hsl, fun _ _ u _ => by obtain ⟨w, hw, _⟩ := Effect.Interface.next_poll_ok u; exact ⟨w, hw⟩⟩

end Bridge

end RouterProofs.Top
