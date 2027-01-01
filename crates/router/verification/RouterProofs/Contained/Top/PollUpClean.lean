import RouterProofs.Contained.Top.PollUpCleanBase
import RouterProofs.Top.Made
import FictionetRouter.Groups.router_Router_empty_loop
import FictionetRouter.Groups.router_Router_set_rule_loop
import FictionetRouter.Groups.table_Table_find_expiry_loop

/-! # Concrete `LinkUpCleanPoll` and `NoUnreach4` preservation across `poll` and `send`

Instantiates `SendLinkPres` from `PollUpCleanBase` with `Link.LinkUpCleanPoll`
and `Link.NoUnreach4`, proving `send_noUnreach4`, `poll_loop0_upCleanPoll`,
`take_all_upCleanPoll`, `poll_loop1_upCleanPoll`, and `poll_loop2_upCleanPoll`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

section ConcretePres

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  (hPorts : Keeps portRoom portsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)

include hPorts

/-! ## 2. Concrete `LinkUpCleanPoll` and `NoUnreach4` instances -/

omit hPorts in
private theorem sendLinkPres_upCleanPoll (ms : Nat) (hms_lt : ms + 5000 < U64.max) :
    SendLinkPres ms (Link.LinkUpCleanPoll ms) where
  advance := fun _ _ _ _ _ hc h => Link.places_upCleanPoll_advance hc h
  header := fun _ _ _ _ hr hc h => Link.places_upCleanPoll_header hr.1 hc h
  wrap := fun _ _ _ _ _ _ hr hms hc h => Link.places_upCleanPoll_wrap hr.1 hr.2.1 hc hr.2.2 hms hms_lt h
  want := fun _ _ _ _ hr hms hc h => Link.places_upCleanPoll_want hr.1 hr.2.1 hc hr.2.2 hms h
  deferred := fun _ _ _ _ _ hc h => Link.places_upCleanPoll_deferred hc h
  unblocked := fun _ _ _ hc h => Link.places_upCleanPoll_unblocked hc h

/-- `Router.send` preserves `PortsNoUnreach4`. -/
theorem send_noUnreach4 {s after : router.Router Ports Routes Slots R}
    {ms : Nat} (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (hready : PortsLinkPred (PortLinkReady ms) (portsIn s.table.ports))
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hrun : router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    PortsNoUnreach4 (portsIn after.table.ports) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send at hrun
  split at hrun
  · obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none => obtain rfl := Library.ok_inj h3; exact hnu4
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
      have hcomb : PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.NoUnreach4 l) (portsIn s.table.ports) :=
        fun p u hu => ⟨hready p u hu, hnu4 p u hu⟩
      have hres := pass_pres portRoom routeRoom slotRoom hPorts rule driver (P := Link.NoUnreach4) (ms := ms)
        (fun h => by cases h)
        (hnow := by dsimp only; exact hnow) (h := by dsimp only; exact hcomb) h4
      exact portsLinkPred_mono (fun _ h => h.2) hres.2
  · obtain rfl := Library.ok_inj hrun; exact hnu4

/-- `poll_loop0` establishes `PortsUpCleanPoll`, `PortLinkReady`, and `owed_up_len = 0` on all ports `< ports` at `s3.table.now`. -/
theorem poll_loop0_upCleanPoll {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv : RouterLinkInv}
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hlink : ∀ {R' : Type} {p : Nat} {set : PortSet} {v : View R'} {l : PLink},
      LinkInv p set v l → Link.PlacesLinkStateRel p set v l ∧ l.now.val ≤ v.ms)
    {ports : Usize} {s2 s3 : router.Router Ports Routes Slots R} {v2 v3 : View R}
    (hplen : ports.val = (portsIn s2.table.ports).length)
    (hrel2 : PollStateRel portsIn routesIn slotsIn LinkInv s2 v2)
    (hrel3 : PollStateRel portsIn routesIn slotsIn LinkInv s3 v3)
    (hl0 : router.Router.poll_loop0 portRoom routeRoom slotRoom rule (recording driver) s2 ports 0#usize = ok s3) :
    PortsUpCleanPoll (portsIn s3.table.ports) v3.ms ∧
      PortsLinkPred (PortLinkReady v3.ms) (portsIn s3.table.ports) ∧
      PortsLinkPred (fun l => l.owed_up_len = 0#usize) (portsIn s3.table.ports) := by
  have hrec := RouterProofs.Top.recordingTableContract hPorts hRoutes
  have hsettle : RouterProofs.Top.PlacesSettleLinkContract RouterProofs.Top.PlacesTimersSettled :=
    ⟨RouterProofs.Top.placesSettleExtraLinkContract.unanswered_none,
     RouterProofs.Top.placesSettleExtraLinkContract.unanswered_some,
     RouterProofs.Top.placesSettleExtraLinkContract.link_unblocked,
     RouterProofs.Top.placesSettleExtraLinkContract.link_advance,
     RouterProofs.Top.placesSettleExtraLinkContract.link_header,
     RouterProofs.Top.placesSettleExtraLinkContract.link_wrap,
     RouterProofs.Top.placesSettleExtraLinkContract.link_want,
     RouterProofs.Top.placesSettleExtraLinkContract.link_deferred,
     RouterProofs.Top.placesSettleExtraLinkContract.link_prepare_none,
     RouterProofs.Top.placesSettleExtraLinkContract.link_prepare_some,
     RouterProofs.Top.placesSettleExtraLinkContract.link_emit⟩
  have hsc := RouterProofs.Top.settleContract_of_places driver portRoom routeRoom slotRoom portsIn slotsIn rule hPorts hSlots hrec hsettle
  obtain ⟨msU, hmsU⟩ := hsc.now_ms_ok s2.table
  have hmsU_v2 : msU.val = v2.ms := now_ms_eq_view_ms portRoom routeRoom hrel2.core.now_eq hmsU
  have hpos : ∀ n, queue.Queue.len slotRoom s2.queue = ok n → 1 ≤ n.val := fun n hn => by
    unfold queue.Queue.len at hn; obtain ⟨sl, hsl, hok⟩ := Library.bind_ok_inv hn
    obtain ⟨sl', hsl', hsl'v⟩ := hSlots.all s2.queue.slots; obtain rfl := Library.ok_inj (hsl.symm.trans hsl')
    obtain rfl := Library.ok_inj hok; have := hrel2.core.at_hand_lt; rw [Slice.len_val, Slice.length, hsl'v]; omega
  have hready2 := portsLinkReady_of_pollStateRel hlink hrel2
  have hres := (_root_.Counted.okThen_iff _ _).mp
    (Effect.Router.poll_loop0_settled portRoom routeRoom slotRoom rule driver portsIn hsc ports msU s2 0#usize
      hmsU hpos (fun _ hj => absurd hj (by scalar_tac))
      (fun j _ _ pt u hpt hu => hmsU_v2.symm ▸ hready2 j u (by rw [hpt, Option.bind_some, hu]))) s3 hl0
  obtain ⟨hnow3, hlen3, _, hall⟩ := hres
  have hmsU_v3 : msU.val = v3.ms := by
    have hms3 : table.Table.now_ms portRoom routeRoom s3.table = ok msU := hsc.now_ms_of_now_eq s2.table s3.table msU hnow3.symm hmsU
    exact now_ms_eq_view_ms portRoom routeRoom hrel3.core.now_eq hms3
  refine ⟨fun p u hu => ?_, portsLinkReady_of_pollStateRel hlink hrel3, fun p u hu => ?_⟩
  · cases hp : (portsIn s3.table.ports)[p]? with
    | none => rw [hp] at hu; cases hu
    | some pt =>
      rw [hp, Option.bind_some] at hu
      have hplt : p < ports.val := by rw [hplen, ← hlen3]; exact (List.getElem?_eq_some_iff.mp hp).1
      have ht := hall p hplt pt u hp hu
      have hr := hrel3.core.ports_rel.2 p; rw [hp] at hr
      cases hv : v3.ports[p]? with
      | none => rw [hv] at hr; exact False.elim hr
      | some vp =>
        rw [hv] at hr; dsimp only at hr; rw [hu] at hr
        cases vp with
        | none => exact False.elim hr
        | some set =>
          exact hmsU_v3 ▸ Link.linkUpCleanPoll_of_settled (hlink (hrel3.links p u set (by rw [hp, Option.bind_some, hu]) hv)).1 ht
  · cases hp : (portsIn s3.table.ports)[p]? with
    | none => rw [hp] at hu; cases hu
    | some pt =>
      rw [hp, Option.bind_some] at hu
      have hplt : p < ports.val := by rw [hplen, ← hlen3]; exact (List.getElem?_eq_some_iff.mp hp).1
      exact UScalar.eq_of_val_eq (hall p hplt pt u hp hu).owed_up_zero

/-- `take` preserves `PortLinkReady ms ∧ LinkUpCleanPoll ms` on every active port. -/
theorem take_upCleanPoll {s after : router.Router Ports Routes Slots R} {port : Usize} {ms : Nat} {hm : Bool}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s.table.ports))
    (hrun : router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port = ok (hm, after)) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn after.table.ports) := by
  have hms_lt : ms + 5000 < U64.max := hnow ▸ Link.instant_ms_add_5000_lt_u64_max s.table.now
  have hrf : ∀ {s0 s1 : router.Router Ports Routes Slots R} {c}, s0.table.now = s.table.now →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s0.table.ports) →
      router.Router.receive_frame portRoom routeRoom slotRoom rule (recording driver) s0 port = ok (c, s1) →
      s1.table.now = s.table.now ∧ PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s1.table.ports) := by
    intro s0 s1 c hn0 h0 hr; unfold router.Router.receive_frame at hr
    obtain ⟨msU, hmsU, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨ms0, hms0, hmsv⟩ := Table.now_ms_spec portRoom routeRoom s0.table
    obtain rfl := Library.ok_inj (hmsU.symm.trans hms0)
    have hmsUv : msU.val = ms := by rw [hn0] at hmsv; exact hmsv.trans hnow
    obtain ⟨⟨o, back⟩, hpm, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
    obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h0
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hr; exact let ⟨hn, hp'⟩ := hbk none (fun _ hc => by cases hc); ⟨hn.trans hn0, hp'⟩
    | some u =>
      have hu := ho u rfl
      obtain ⟨⟨o1, _⟩, hdrv, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
      unfold recording at hdrv; dsimp only at hdrv
      obtain ⟨⟨o0, _⟩, _, hdrvOk⟩ := Library.bind_ok_inv hdrv; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hdrvOk
      cases o0 with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hr; exact let ⟨hn, hp'⟩ := hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hu); ⟨hn.trans hn0, hp'⟩
      | some _ =>
        obtain ⟨⟨_, _⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨⟨_, l1⟩, harr, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨⟨_, _⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hr
        obtain ⟨_, _, harr0, hi1, hx1, hn1⟩ := Link.places_arrive_bridge u.link msU _ hu.1.1 hu.1.2.1
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj (harr.symm.trans harr0)
        have hl1 : PortLinkReady ms l1 ∧ Link.LinkUpCleanPoll ms l1 :=
          ⟨⟨hi1, hx1, by have := hu.1.2.2; omega⟩, Link.places_arrive_upCleanPoll hu.1.1 hu.1.2.1 hu.2 hu.1.2.2 hmsUv hms_lt harr⟩
        exact let ⟨hn, hp'⟩ := hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl1); ⟨hn.trans hn0, hp'⟩
  unfold router.Router.take at hrun
  obtain ⟨⟨c, s2⟩, h1, h2⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h2
  have h1' := hrf rfl h h1
  cases c with
  | NoFrame => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact h1'
  | Nothing =>
    obtain ⟨_, hmg, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
    have h2' := may_go_pres portRoom routeRoom slotRoom hPorts rule driver h1'.2 hmg
    exact ⟨h2'.1.trans h1'.1, h2'.2⟩
  | Malformed =>
    obtain ⟨_, hcnt, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
    have h2' := table_count_pres portRoom routeRoom hPorts h1'.2 hcnt
    exact ⟨h2'.1.trans h1'.1, h2'.2⟩
  | Packet b =>
    cases b with
    | true =>
      simp only [↓reduceIte] at h2; obtain ⟨_, hp, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
      have h2' := pass_pres portRoom routeRoom slotRoom hPorts rule driver (fun _ => sendLinkPres_upCleanPoll ms hms_lt) (h1'.1.symm ▸ hnow) h1'.2 hp
      exact ⟨h2'.1.trans h1'.1, h2'.2⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2; obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h3; obtain ⟨_, hp, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
        have h2' := pass_pres portRoom routeRoom slotRoom hPorts rule driver (fun _ => sendLinkPres_upCleanPoll ms hms_lt) (h1'.1.symm ▸ hnow) h1'.2 hp
        exact ⟨h2'.1.trans h1'.1, h2'.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, hcnt, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
        have h2' := table_count_pres portRoom routeRoom hPorts h1'.2 hcnt
        exact ⟨h2'.1.trans h1'.1, h2'.2⟩

/-- `take_all` preserves `PortLinkReady ms ∧ LinkUpCleanPoll ms` on every active port. -/
theorem take_all_upCleanPoll {s after : router.Router Ports Routes Slots R} {port : Usize} {ms : Nat}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s.table.ports))
    (hrun : router.Router.take_all portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn after.table.ports) := by
  have hloop : ∀ (k : Nat) (s0 s1 : router.Router Ports Routes Slots R) (most taken : Usize) (hm hm' : Bool),
      most.val - taken.val = k → s0.table.now = s.table.now →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s0.table.ports) →
      router.Router.take_all_loop portRoom routeRoom slotRoom rule (recording driver) s0 port most taken hm = ok (s1, hm') →
      s1.table.now = s.table.now ∧ PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s1.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s0 s1 most taken hm hm' hk hn0 h0 hr; subst hk; rw [router.Router.take_all_loop.eq_def] at hr
      by_cases hlt : taken < most
      · rw [ite_eq_left hlt] at hr
        cases hm with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at hr; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hr; exact ⟨hn0, h0⟩
        | true =>
          simp only [↓reduceIte] at hr; obtain ⟨⟨hm1, s2⟩, ht, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
          obtain ⟨taken1, htk, _⟩ := Loop.loopIndex_next taken most hlt; rw [htk, bind_ok] at hr
          have h2 := take_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver (hn0.symm ▸ hnow) h0 ht
          exact ih (most.val - taken1.val) (by scalar_tac) s2 s1 most taken1 hm1 hm' rfl (h2.1.trans hn0) h2.2 hr
      · rw [ite_eq_right hlt] at hr; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hr; exact ⟨hn0, h0⟩
  unfold router.Router.take_all at hrun; obtain ⟨most, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨s1, hm⟩, hl, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
  have h1' := hloop _ s s1 most 0#usize true hm rfl rfl h hl
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h1'.2
  cases o with
  | none => obtain rfl := Library.ok_inj h2; exact let ⟨hn, hp'⟩ := hbk none (fun _ hc => by cases hc); ⟨hn.trans h1'.1, hp'⟩
  | some u => obtain rfl := Library.ok_inj h2; exact let ⟨hn, hp'⟩ := hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl); ⟨hn.trans h1'.1, hp'⟩

/-- `poll_loop1` preserves `PortLinkReady ms ∧ LinkUpCleanPoll ms`. -/
theorem poll_loop1_upCleanPoll (ports : Usize) {ms : Nat} :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (port : Usize),
      ports.val - port.val = k → s.table.now.micros.val.toNat / 1000 = ms →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s.table.ports) →
      router.Router.poll_loop1 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      after.table.now = s.table.now ∧
      PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn after.table.ports) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after port hk hnow h hr; subst hk; rw [router.Router.poll_loop1.eq_def] at hr
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hr; obtain ⟨s1, hta, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨port1, hport1, _⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at hr
      have h1 := take_all_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hnow h hta
      have h2 := ih (ports.val - port1.val) (by scalar_tac) s1 after port1 rfl (by rw [h1.1]; exact hnow) h1.2 hr
      exact ⟨h2.1.trans h1.1, h2.2⟩
    · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact ⟨rfl, h⟩

/-- `serve` preserves `PortLinkReady ms ∧ LinkUpCleanPoll ms`. -/
theorem serve_upCleanPoll {ms : Nat} {s0 s1 : router.Router Ports Routes Slots R} {port : Usize}
    (hn0 : s0.table.now.micros.val.toNat / 1000 = ms)
    (h0 : PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s0.table.ports))
    (hr : router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s0 port = ok s1) :
    s1.table.now = s0.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s1.table.ports) := by
  have hms_lt5 : ms + 5000 < U64.max := hn0 ▸ Link.instant_ms_add_5000_lt_u64_max s0.table.now
  have hms_lt : ms < U64.max - 1 := by omega
  have hown_loop : ∀ (portMutBack : Option (interface.Used (Recorded D)) → table.Table Ports Routes)
      (msU : U64) (now : Instant) (u0 : interface.Used (Recorded D)) (t' : table.Table Ports Routes),
      router.Router.send_own_loop (recording driver) portMutBack msU now u0 = ok t' →
      msU.val = ms →
      (PortLinkReady ms u0.link ∧ Link.LinkUpCleanPoll ms u0.link) →
      ∃ u1, t' = portMutBack (some u1) ∧ PortLinkReady ms u1.link ∧ Link.LinkUpCleanPoll ms u1.link := by
    intro portMutBack msU now
    apply router.Router.send_own_loop.fixpoint_induct (recording driver) portMutBack msU now
      (motive := fun f => ∀ u0 t', f u0 = ok t' → msU.val = ms →
        (PortLinkReady ms u0.link ∧ Link.LinkUpCleanPoll ms u0.link) →
        ∃ u1, t' = portMutBack (some u1) ∧ PortLinkReady ms u1.link ∧ Link.LinkUpCleanPoll ms u1.link)
    · exact Loop.answers_admissible1 _
    · intro _ ih u0 t' hr hmsU hu0
      obtain ⟨⟨o, l1⟩, hprep, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
      obtain ⟨o0, l0', hprep0, hi1, hx1, hn1, hemit0⟩ := Link.places_prepare_emit_bridge u0.link msU hu0.1.1 hu0.1.2.1
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hprep.symm.trans hprep0)
      have hl1 : PortLinkReady ms l1 ∧ Link.LinkUpCleanPoll ms l1 :=
        ⟨⟨hi1, hx1, by have := hu0.1.2.2; omega⟩, Link.places_upCleanPoll_prepare hu0.1.1 hu0.1.2.1 hu0.2 hu0.1.2.2 hmsU hprep⟩
      cases o with
      | none => obtain rfl := Library.ok_inj hr; exact ⟨{ u0 with link := l1 }, rfl, hl1⟩
      | some own =>
        obtain ⟨⟨o1, tback⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        cases o1 with
        | none =>
          obtain ⟨l2, hdef, hr⟩ := Library.bind_ok_inv hr; obtain rfl := Library.ok_inj hr
          exact ⟨{ u0 with device := tback none, link := l2 }, rfl,
            ready_deferred hl1.1 hmsU hdef, Link.places_upCleanPoll_deferred hl1.2 hdef⟩
        | some out =>
          dsimp only at hr
          by_cases hge : Slice.len out >= own.len
          · rw [ite_eq_left hge] at hr
            obtain ⟨⟨sub, _⟩, hidx, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
            obtain ⟨⟨l2, _⟩, hemit, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
            obtain ⟨t1, _, hr⟩ := Library.bind_ok_inv hr
            have hsub_len : sub.length = own.len.val := by
              have hle : own.len.val ≤ out.length := by have := Slice.len_val out; scalar_tac
              simp only [core.slice.index.Slice.index_mut,
                core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
                hle, ↓reduceIte] at hidx
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj hidx
              simp only [Slice.length, List.slice, Slice.from_val, List.length_take, List.length_drop, Nat.sub_zero]
              simpa only [Slice.length] using Nat.min_eq_left hle
            obtain ⟨l2', _, hemit0', hi2, hx2, hn2⟩ := hemit0 own rfl sub hsub_len
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hemit.symm.trans hemit0')
            have hl2 : PortLinkReady ms l2 ∧ Link.LinkUpCleanPoll ms l2 :=
              ⟨⟨hi2, hx2, by have := hl1.1.2.2; omega⟩, Link.places_upCleanPoll_emit hl1.1.1 hl1.2 hl1.1.2.2 hmsU hms_lt hemit⟩
            exact ih { u0 with device := t1, link := l2 } t' hr hmsU hl2
          · rw [ite_eq_right hge] at hr
            obtain ⟨l2, hdef, hr⟩ := Library.bind_ok_inv hr; obtain rfl := Library.ok_inj hr
            exact ⟨{ u0 with device := tback (some out), link := l2 }, rfl,
              ready_deferred hl1.1 hmsU hdef, Link.places_upCleanPoll_deferred hl1.2 hdef⟩
  unfold router.Router.serve at hr
  obtain ⟨⟨o0, back0⟩, hpm0, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
  obtain ⟨ho0, hbk0⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm0 h0
  cases o0 with
  | none => obtain rfl := Library.ok_inj hr; exact hbk0 none (fun _ hc => by cases hc)
  | some u0 =>
    obtain ⟨l', hunb, hr⟩ := Library.bind_ok_inv hr
    have hu0 := ho0 u0 rfl
    have hl' : PortLinkReady ms l' ∧ Link.LinkUpCleanPoll ms l' :=
      ⟨ready_unblocked hu0.1 hunb, Link.places_upCleanPoll_unblocked hu0.2 hunb⟩
    have h0' := hbk0 (some { u0 with link := l' }) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl')
    obtain ⟨sA, hsw, hr⟩ := Library.bind_ok_inv hr
    have hA := send_waiting_pres portRoom routeRoom slotRoom hPorts rule driver (sendLinkPres_upCleanPoll ms hms_lt5) (h0'.1.symm ▸ hn0) h0'.2 hsw
    unfold router.Router.send_own at hr
    obtain ⟨msU, hmsU, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨ms0, hms0, hmsv⟩ := Table.now_ms_spec portRoom routeRoom sA.table
    obtain rfl := Library.ok_inj (hmsU.symm.trans hms0)
    have hmsUv : msU.val = ms := by rw [hA.1, h0'.1] at hmsv; exact hmsv.trans hn0
    obtain ⟨⟨o, back⟩, hpm, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
    obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm hA.2
    cases o with
    | none => obtain rfl := Library.ok_inj hr; exact let ⟨hn, hp'⟩ := hbk none (fun _ hc => by cases hc); ⟨hn.trans (hA.1.trans h0'.1), hp'⟩
    | some u =>
      obtain ⟨t', hlo, hr⟩ := Library.bind_ok_inv hr; obtain rfl := Library.ok_inj hr
      obtain ⟨u1, rfl, hu1⟩ := hown_loop back msU sA.table.now u t' hlo hmsUv (ho u rfl)
      exact let ⟨hn, hp'⟩ := hbk (some u1) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hu1); ⟨hn.trans (hA.1.trans h0'.1), hp'⟩

/-- `poll_loop2` preserves `PortLinkReady ms ∧ LinkUpCleanPoll ms`. -/
theorem poll_loop2_upCleanPoll (ports : Usize) {ms : Nat} (_hms_lt : ms < U64.max - 1) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (port : Usize),
      ports.val - port.val = k → s.table.now.micros.val.toNat / 1000 = ms →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn s.table.ports) →
      router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      after.table.now = s.table.now ∧
      PortsLinkPred (fun l => PortLinkReady ms l ∧ Link.LinkUpCleanPoll ms l) (portsIn after.table.ports) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after port hk hnow h hr; subst hk; rw [router.Router.poll_loop2.eq_def] at hr
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hr; obtain ⟨s1, hs, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨port1, hport1, _⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at hr
      have h1 := serve_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hnow h hs
      have h2 := ih (ports.val - port1.val) (by scalar_tac) s1 after port1 rfl (by rw [h1.1]; exact hnow) h1.2 hr
      exact ⟨h2.1.trans h1.1, h2.2⟩
    · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact ⟨rfl, h⟩

end ConcretePres

/-! ## 3. `PortsNoUnreach4` across `Router.new` and all non-`poll` `DoesSo` calls -/

private theorem portMade_noUnreach4 {D : Type} {driver : fictionet_stack.device.Device D}
    {new : NewPort D} {port : interface.Port (Recorded D)} {steps : Nat}
    (hmade : PortMade driver new (some port) steps) :
    ∀ u, port.used = some u → Link.NoUnreach4 u.link := by
  intro u hu
  generalize ho : (some port : Option (interface.Port (Recorded D))) = opt at hmade
  cases hmade with
  | unused => obtain rfl := Option.some.inj ho; cases hu
  | @used device set addrs result st _ _ hcalled =>
    cases result with
    | Err _ => cases ho
    | Ok pt =>
      obtain rfl := Option.some.inj ho
      have hnew : interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok (.Ok port) :=
        (Counted.interface.Port.new.erase (recording driver) (.new device) set.hardware set.random addrs (.Ok port)).mpr ⟨_, hcalled⟩
      exact (Link.placesOwedUpInv_port_new (p := 0) (v := View.start (D := Unit) (R := Unit) [] [] ()) hnew hu).1

theorem portsMade_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    (driver : fictionet_stack.device.Device D) (rule : rules.Rule R) (slots : Slots)
    {specs : List (NewPort D)} {routes : List RouteBy} {program : R}
    {made : router.Router Ports Routes Slots R} {steps : Nat}
    (hmade : MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule specs routes program (some made) steps) :
    PortsNoUnreach4 (portsIn made.table.ports) := by
  generalize hm : (some made : Option (router.Router Ports Routes Slots R)) = om at hmade
  cases hmade with
  | noPort _ => cases hm
  | @new ps listed put res st asked more hps _ hset hcalled =>
    cases res with
    | Err _ => cases hm
    | Ok r =>
      obtain rfl := Option.some.inj hm
      have hrun : router.Router.new portRoom routeRoom slotRoom rule (recording driver) ps listed program slots = ok (.Ok made) :=
        RouterProofs.Top.new_of_built hset hcalled
      have hports_eq : made.table.ports = ps := by
        unfold router.Router.new at hrun
        obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
        cases cf with
        | Break res =>
          dsimp only at h4; unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h4
          cases res with
          | Ok x => cases x
          | Err _ => obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h4; cases Library.ok_inj h4
        | Continue _ =>
          obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; dsimp only at h5
          split at h5
          · cases Library.ok_inj h5
          · obtain ⟨b, _, h6⟩ := Library.bind_ok_inv h5
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h6; cases Library.ok_inj h6
            | true =>
              simp only [↓reduceIte] at h6
              obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6; obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
              obtain ⟨t0, hprep, h8'⟩ := Library.bind_ok_inv h8
              obtain ⟨tb, hfe, h9⟩ := Library.bind_ok_inv h8'; obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
              obtain rfl := core.result.Result.Ok.inj (Library.ok_inj h10)
              have hp0 : t0.ports = ps := by
                unfold table.Table.prepare_routes at hprep
                obtain ⟨⟨_, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep
                simp only [Std.uncurry_apply_pair] at hprep
                obtain ⟨⟨_, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep
                simp only [Std.uncurry_apply_pair] at hprep
                obtain rfl := Library.ok_inj hprep; rfl
              unfold table.Table.find_expiry at hfe
              obtain ⟨_, _, hfe⟩ := Library.bind_ok_inv hfe; obtain ⟨_, _, hfe⟩ := Library.bind_ok_inv hfe
              obtain rfl := Library.ok_inj hfe; exact hp0
      rw [hports_eq]
      have hall : ∀ (ss : List (NewPort D)) (ols : Option (List (interface.Port (Recorded D)))) (st0 : Nat),
          PortsMade driver ss ols st0 → ∀ ls, ols = some ls → PortsNoUnreach4 ls := by
        intro ss ols st0 h; induction h with
        | none => intro ls hls; obtain rfl := Option.some.inj hls; intro p u hu; cases hu
        | @next o ss0 op ols0 s0 s1 hpm _ ih =>
          intro ls hls
          cases op with
          | none => cases hls
          | some p0 =>
            cases ols0 with
            | none => cases hls
            | some ls0 =>
              simp only [Option.bind_some, Option.map_some] at hls
              obtain rfl := Option.some.inj hls
              intro j u hj
              cases j with
              | zero => exact portMade_noUnreach4 hpm u hj
              | succ j' => exact ih ls0 rfl j' u hj
      exact hall specs (some (portsIn ps)) st hps (portsIn ps) rfl

theorem drop_changed_pres {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {P : PLink → Prop} {s after : router.Router Ports Routes Slots R}
    (h : PortsLinkPred P (portsIn s.table.ports))
    (hrun : router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    after.table.now = s.table.now ∧ PortsLinkPred P (portsIn after.table.ports) := by
  have hloop : ∀ (k : Nat) (next : Option queue.Place) (x y : router.Router Ports Routes Slots R) (steps : Usize),
      Usize.max - steps.val = k → PortsLinkPred P (portsIn x.table.ports) →
      router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver) next x steps = ok y →
      y.table.now = x.table.now ∧ PortsLinkPred P (portsIn y.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next x y steps hk hx hr; subst hk; rw [router.Router.drop_changed_loop.eq_def] at hr
      cases next with
      | none => obtain rfl := Library.ok_inj hr; exact ⟨rfl, hx⟩
      | some _ =>
        dsimp only at hr; obtain ⟨i, _, hr⟩ := Library.bind_ok_inv hr
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨b, _, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨⟨x1, next1⟩, hstep, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
          obtain ⟨steps1, hst1, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next steps i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
          have h1 : x1.table.now = x.table.now ∧ PortsLinkPred P (portsIn x1.table.ports) := by
            cases b with
            | true => simp only [↓reduceIte] at hstep; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hstep; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact ⟨rfl, hx⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨⟨_, _⟩, hdf, hok⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hok
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok
              exact drop_for_pres portRoom routeRoom slotRoom hPorts rule driver hx hdf
          have h2 := ih (Usize.max - steps1.val) (by scalar_tac) next1 x1 y steps1 rfl h1.2 hr
          exact ⟨h2.1.trans h1.1, h2.2⟩
        · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact ⟨rfl, hx⟩
  unfold router.Router.drop_changed at hrun; obtain ⟨nxt, _, hrun⟩ := Library.bind_ok_inv hrun
  exact hloop _ nxt s after 0#usize rfl h hrun

theorem free_read_pres {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))}
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {P : PLink → Prop} {s after : router.Router Ports Routes Slots R}
    (h : PortsLinkPred P (portsIn s.table.ports))
    (hrun : router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    after.table = s.table ∧ PortsLinkPred P (portsIn after.table.ports) := by
  unfold router.Router.free_read at hrun
  cases hrb : s.read_by_net with
  | none => rw [hrb] at hrun; obtain rfl := Library.ok_inj hrun; exact ⟨rfl, h⟩
  | some _ =>
    rw [hrb] at hrun; dsimp only at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
    obtain rfl := Library.ok_inj h1; exact ⟨rfl, h⟩

theorem advance_pres {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {P : PLink → Prop} {s after : router.Router Ports Routes Slots R} {now : Instant}
    (h : PortsLinkPred P (portsIn s.table.ports))
    (hrun : router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok after) :
    PortsLinkPred P (portsIn after.table.ports) := by
  unfold router.Router.advance at hrun
  obtain ⟨⟨b, t⟩, hadv, h1⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h1
  have htp : t.ports = s.table.ports := by
    unfold table.Table.advance at hadv
    obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv; obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
    obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv; obtain ⟨_, _, hadv⟩ := Library.bind_ok_inv hadv
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hadv; rfl
  cases b with
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨t1, ht1, h2⟩ := Library.bind_ok_inv h1
    have ht1p : t1.ports = s.table.ports := by
      unfold table.Table.find_expiry at ht1; obtain ⟨_, _, ht1⟩ := Library.bind_ok_inv ht1
      obtain ⟨_, _, ht1⟩ := Library.bind_ok_inv ht1; obtain rfl := Library.ok_inj ht1; exact htp
    exact (drop_changed_pres portRoom routeRoom slotRoom hPorts rule driver (h := by dsimp only; rw [ht1p]; exact h) h2).2
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain rfl := Library.ok_inj h1
    dsimp only; rw [htp]; exact h

theorem setPort_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s after : router.Router Ports Routes Slots R} {p : Usize} {new : NewPort D}
    {port : interface.Port (Recorded D)} {steps more : Nat} {result : Answer Unit}
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hmade : PortMade driver new (some port) steps)
    (hcalled : Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port) (result, after) more) :
    PortsNoUnreach4 (portsIn after.table.ports) := by
  have hempty : ∀ {x y : router.Router Ports Routes Slots R}, PortsNoUnreach4 (portsIn x.table.ports) →
      router.Router.empty portRoom routeRoom slotRoom rule (recording driver) x p = ok y →
      PortsNoUnreach4 (portsIn y.table.ports) := by
    have hloop : ∀ (k : Nat) (next : Option queue.Place) (x y : router.Router Ports Routes Slots R) (steps : Usize),
        Usize.max - steps.val = k → PortsNoUnreach4 (portsIn x.table.ports) →
        router.Router.empty_loop portRoom routeRoom slotRoom rule (recording driver) next x p steps = ok y →
        PortsNoUnreach4 (portsIn y.table.ports) := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro next x y st hk hx hr; subst hk; rw [router.Router.empty_loop.eq_def] at hr
        cases next with
        | none => obtain rfl := Library.ok_inj hr; exact hx
        | some _ =>
          dsimp only at hr; obtain ⟨i, _, hr⟩ := Library.bind_ok_inv hr
          by_cases hlt : st < i
          · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨b, _, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨⟨x1, next1⟩, hstep, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
            obtain ⟨st1, hst1, hr⟩ := Library.bind_ok_inv hr
            obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next st i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
            have hx1 : PortsNoUnreach4 (portsIn x1.table.ports) := by
              cases b with
              | true =>
                simp only [↓reduceIte] at hstep
                obtain ⟨⟨_, _⟩, hdf, hok⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hok
                obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok
                exact (drop_for_pres portRoom routeRoom slotRoom hPorts rule driver hx hdf).2
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                obtain ⟨b1, _, hstep⟩ := Library.bind_ok_inv hstep
                cases b1 with
                | true =>
                  simp only [↓reduceIte] at hstep
                  obtain ⟨⟨_, _⟩, hdf, hok⟩ := Library.bind_ok_inv hstep; simp only [Std.uncurry_apply_pair] at hok
                  obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok
                  exact (drop_for_pres portRoom routeRoom slotRoom hPorts rule driver hx hdf).2
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                  obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hstep; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact hx
            exact ih (Usize.max - st1.val) (by scalar_tac) next1 x1 y st1 rfl hx1 hr
          · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hx
    intro x y hx hr; unfold router.Router.empty at hr
    obtain ⟨nxt, _, hr⟩ := Library.bind_ok_inv hr; exact hloop _ nxt x y 0#usize rfl hx hr
  have hrun : router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port = ok (result, after) :=
    (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule (recording driver) s p port (result, after)).mpr
      ⟨more, hcalled (recording driver)⟩
  rcases Effect.Router.set_port_post portRoom routeRoom slotRoom rule (recording driver) s p port hPorts hrun with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, s1, ports', he, _, hpeq, hne, hdrop⟩
  · exact hnu4
  · exact hnu4
  · have h1 := hempty hnu4 he
    have h2 : PortsNoUnreach4 (portsIn ports') := fun j u hu => by
      by_cases hj : j = p.val
      · subst hj; rw [hpeq, Option.bind_some] at hu; exact portMade_noUnreach4 hmade u hu
      · rw [hne j hj] at hu; exact h1 j u hu
    exact (drop_changed_pres portRoom routeRoom slotRoom hPorts rule driver h2 hdrop).2

theorem setIpAddrs_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s after : router.Router Ports Routes Slots R} {p : Usize} {addrs : Slice IpCidr}
    {steps : Nat} {result : Answer Unit}
    (hinv : PortsLinkPred PlacesLinkInv (portsIn s.table.ports))
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs) (result, after) steps) :
    PortsNoUnreach4 (portsIn after.table.ports) := by
  have hrun : router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs = ok (result, after) :=
    (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule (recording driver) s p addrs (result, after)).mpr
      ⟨steps, hcalled (recording driver)⟩
  obtain ⟨now, o, back, _, hpm, hnone, hsome⟩ :=
    Effect.Router.set_ip_addrs_post portRoom routeRoom slotRoom rule (recording driver) s p addrs hrun
  have hcomb : PortsLinkPred (fun l => PlacesLinkInv l ∧ Link.NoUnreach4 l) (portsIn s.table.ports) :=
    fun j u hu => ⟨hinv j u hu, hnu4 j u hu⟩
  obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm hcomb
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := hnone rfl
    exact portsLinkPred_mono (fun _ h => h.2) (hbk none (fun _ hc => by cases hc)).2
  | some u =>
    obtain ⟨b, u1, hset, hbf, hbt⟩ := hsome u rfl
    have hu := ho u rfl
    have hu1_4 : Link.NoUnreach4 u1.link :=
      (Link.placesOwedUpInv_used_set_ip_addrs_gen (p := p.val) (v := View.start (D := Unit) (R := Unit) [] [] ()) hu.1 hu.2 hset).1
    have hnu4_1 : PortsNoUnreach4 (portsIn (back (some u1)).ports) := by
      have ⟨_, hbk4⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm hnu4
      exact (hbk4 (some u1) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hu1_4)).2
    cases b with
    | false => obtain ⟨_, rfl⟩ := hbf rfl; exact hnu4_1
    | true =>
      obtain ⟨_, hdrop⟩ := hbt rfl
      exact (drop_changed_pres portRoom routeRoom slotRoom hPorts rule driver (h := by dsimp only; exact hnu4_1) hdrop).2

theorem setRoutes_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s after : router.Router Ports Routes Slots R} {listed : Routes}
    {steps : Nat} {result : Answer Unit}
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed) (result, after) steps) :
    PortsNoUnreach4 (portsIn after.table.ports) := by
  have hrun : router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed = ok (result, after) :=
    (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule (recording driver) s listed (result, after)).mpr
      ⟨steps, hcalled (recording driver)⟩
  rcases Effect.Router.set_routes_post portRoom routeRoom slotRoom rule (recording driver) s listed hrun with
    ⟨_, _, rfl⟩ | ⟨_, t0, t, hprep, hfe, hdrop⟩
  · exact hnu4
  · have htp : t.ports = s.table.ports := by
      have hp0 : t0.ports = s.table.ports := by
        unfold table.Table.prepare_routes at hprep
        obtain ⟨⟨_, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep
        simp only [Std.uncurry_apply_pair] at hprep
        obtain ⟨⟨_, _⟩, _, hprep⟩ := Library.bind_ok_inv hprep
        simp only [Std.uncurry_apply_pair] at hprep
        obtain rfl := Library.ok_inj hprep; rfl
      unfold table.Table.find_expiry at hfe; obtain ⟨_, _, hfe⟩ := Library.bind_ok_inv hfe
      obtain ⟨_, _, hfe⟩ := Library.bind_ok_inv hfe; obtain rfl := Library.ok_inj hfe; exact hp0
    exact (drop_changed_pres portRoom routeRoom slotRoom hPorts rule driver (by dsimp only; rw [htp]; exact hnu4) hdrop).2

theorem receive_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s after : router.Router Ports Routes Slots R} {now : Instant} {pkt : Option (Slice U8)} {steps : Nat}
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule · s now) (pkt, after) steps) :
    PortsNoUnreach4 (portsIn after.table.ports) := by
  have hrun : router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule (recording driver) s now = ok (pkt, after) :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase portRoom routeRoom slotRoom rule (recording driver) s now (pkt, after)).mpr
      ⟨steps, hcalled (recording driver)⟩
  obtain ⟨s1, s2, o, hfr, hadv, _, hnone, hsome⟩ :=
    Effect.Router.receive_post portRoom routeRoom slotRoom rule (recording driver) s now hrun
  have h1 := (free_read_pres portRoom routeRoom slotRoom rule driver (h := by dsimp only; exact hnu4) hfr).2
  have h2 := advance_pres portRoom routeRoom slotRoom hPorts rule driver h1 hadv
  cases o with
  | none => obtain ⟨_, rfl⟩ := hnone rfl; exact h2
  | some pl =>
    obtain ⟨_, _, _, _, _, _, _, hgoes, _, _, _, _, rfl⟩ := hsome pl rfl
    exact (table_one_goes_pres portRoom routeRoom hPorts h2 hgoes).2

theorem transmit_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s : router.Router Ports Routes Slots R} {now : Instant} {len : Usize}
    {lent : Option (Slice U8)} {back : Option (Slice U8) → router.Router Ports Routes Slots R} {steps : Nat}
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule · s now len) (lent, back) steps)
    (o : Option (Slice U8)) :
    PortsNoUnreach4 (portsIn (back o).table.ports) := by
  have hrun : router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule (recording driver) s now len = ok (lent, back) :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule (recording driver) s now len (lent, back)).mpr
      ⟨steps, hcalled (recording driver)⟩
  obtain ⟨s1, hadv, hnone, hsome⟩ :=
    Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s now len hrun
  have h1 := advance_pres portRoom routeRoom slotRoom hPorts rule driver hnu4 hadv
  cases lent with
  | none => rw [hnone rfl o]; exact h1
  | some s0 => obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := hsome s0 rfl; rw [hb o]; exact h1

theorem deviceMut_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s : router.Router Ports Routes Slots R} {p : Usize} {device : D}
    {lent : Option (Recorded D)} {back : Option (Recorded D) → router.Router Ports Routes Slots R} {steps : Nat}
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · s p) (lent, back) steps) :
    PortsNoUnreach4 (portsIn (back (lent.map ({ · with device }))).table.ports) := by
  have hrun : router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p = ok (lent, back) :=
    (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule (recording driver) s p (lent, back)).mpr
      ⟨steps, hcalled (recording driver)⟩
  unfold router.Router.device_mut at hrun
  obtain ⟨⟨o, pbk⟩, hpm, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm hnu4
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    exact (hbk none (fun _ hc => by cases hc)).2
  | some u =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    exact (hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl)).2

theorem setRule_noUnreach4 {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} (hPorts : Keeps portRoom portsIn)
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    {s after : router.Router Ports Routes Slots R} {program : R} {steps : Nat}
    (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps) :
    PortsNoUnreach4 (portsIn after.table.ports) := by
  have hloop : ∀ (k : Nat) (next : Option queue.Place) (x y : router.Router Ports Routes Slots R) (st : Usize),
      Usize.max - st.val = k → PortsNoUnreach4 (portsIn x.table.ports) →
      router.Router.set_rule_loop portRoom routeRoom slotRoom rule (recording driver) next x st = ok y →
      PortsNoUnreach4 (portsIn y.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next x y st hk hx hr; subst hk; rw [router.Router.set_rule_loop.eq_def] at hr
      cases next with
      | none => obtain rfl := Library.ok_inj hr; exact hx
      | some _ =>
        dsimp only at hr; obtain ⟨i, _, hr⟩ := Library.bind_ok_inv hr
        by_cases hlt : st < i
        · rw [ite_eq_left hlt] at hr
          obtain ⟨⟨next1, x1⟩, hdf, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
          obtain ⟨st1, hst1, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next st i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
          exact ih (Usize.max - st1.val) (by scalar_tac) next1 x1 y st1 rfl
            (drop_for_pres portRoom routeRoom slotRoom hPorts rule driver hx hdf).2 hr
        · rw [ite_eq_right hlt] at hr; obtain rfl := Library.ok_inj hr; exact hx
  have hrun : router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program = ok after :=
    (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule (recording driver) s program after).mpr
      ⟨steps, hcalled (recording driver)⟩
  unfold router.Router.set_rule at hrun; obtain ⟨nxt, _, hrun⟩ := Library.bind_ok_inv hrun
  exact hloop _ nxt { s with rule := program } after 0#usize rfl hnu4 hrun

/-- Mode-switching bridge connecting normal `LinkInv` to the per-port
snapshot mode (used during `run_timers`) and the backed mode (used during
`take_all` / `poll_loop1`). -/
structure PollModeBridge (LinkInv : RouterLinkInv) (opts : RouterLinkOpts) where
  SnapInv : Nat → List U128 → RouterLinkInv
  snapOpts : Nat → List U128 → RouterLinkOpts
  snap_contract : ∀ port ks,
    Link.LinkContainedContract Effect.Places.placesMem (SnapInv port ks) (snapOpts port ks)
  snap_canPull : ∀ port ks, (snapOpts port ks).canPull port
  snap_isKnown6 : ∀ port ks a, (snapOpts port ks).isKnown6 port a → a ∈ ks
  to_snap : ∀ {D R : Type} (port : Nat) (u : interface.Used D) (set : PortSet) (v : View R)
      (ks : Std.Array U128 8#usize),
      (u.link.owed_up_len ≠ 0#usize → interface.Used.known6 u = ok ks) →
      LinkInv port set v u.link → SnapInv port ks.val port set v u.link
  to_snap_other : ∀ {R : Type} (port : Nat) (ks : List U128) (q : Nat) (set : PortSet) (v : View R)
      (l : Effect.Places.PLink),
      q ≠ port → LinkInv q set v l → SnapInv port ks q set v l
  from_snap_zero : ∀ {R : Type} (port : Nat) (ks : List U128) (set : PortSet) (v : View R)
      (l : Effect.Places.PLink),
      l.owed_up_len = 0#usize → SnapInv port ks port set v l → LinkInv port set v l
  from_snap_other : ∀ {R : Type} (port : Nat) (ks : List U128) (q : Nat) (set : PortSet) (v : View R)
      (l : Effect.Places.PLink),
      q ≠ port → SnapInv port ks q set v l → LinkInv q set v l
  BackedInv : RouterLinkInv
  backedOpts : RouterLinkOpts
  backed_contract : Link.LinkContainedContract Effect.Places.placesMem BackedInv backedOpts
  backed_canArrive : ∀ p, backedOpts.canArrive p
  to_backed_zero : ∀ {R : Type} (p : Nat) (set : PortSet) (v : View R) (l : Effect.Places.PLink),
      l.owed_up_len = 0#usize → LinkInv p set v l → BackedInv p set v l
  from_backed : ∀ {R : Type} (p : Nat) (set : PortSet) (v : View R) (l : Effect.Places.PLink),
      BackedInv p set v l → LinkInv p set v l
  upClean_to_sendGuard : ∀ (p ms : Nat) (l : Effect.Places.PLink),
      Link.LinkUpCleanPoll ms l → opts.sendGuard p ms l

theorem pollStateRel_map_links {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv1 LinkInv2 : RouterLinkInv}
    {s : router.Router Ports Routes Slots R} {v : View R}
    (hmap : ∀ p u set, ((portsIn s.table.ports)[p]?).bind (·.used) = some u → v.At p set →
      LinkInv1 p set v u.link → LinkInv2 p set v u.link)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv1 s v) :
    PollStateRel portsIn routesIn slotsIn LinkInv2 s v :=
  ⟨hrel.core, fun p u set hu hat => hmap p u set hu hat (hrel.links p u set hu hat),
   hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits,
   hrel.waiting_ready, hrel.slots_base_ready⟩

theorem pollRun_of_backed {Ports Routes Slots R D : Type} {MTU : Usize}
    {rule : rules.Rule R} {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hmodes : PollModeBridge LinkInv opts)
    {s s' : router.Router Ports Routes Slots R} {v : View R}
    (hrun : PollRun rule portsIn routesIn slotsIn hmodes.BackedInv s s' v) :
    PollRun rule portsIn routesIn slotsIn LinkInv s s' v := fun rem =>
  let ⟨v', sent, hcom, hst⟩ := hrun rem
  ⟨v', sent, hcom, pollStateRel_map_links (fun p _ _ _ _ h => hmodes.from_backed p _ _ _ h) hst.rel,
   hst.moves, hst.no_hand, hst.came_eq, hst.went_eq⟩

end RouterProofs.Contained.Top
