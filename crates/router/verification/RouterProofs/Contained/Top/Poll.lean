import RouterProofs.Contained.Top.PollUpClean
import RouterProofs.Contained.Top.TableValid
import RouterProofs.Effect.Queue.Slot
import FictionetRouter.Groups.router_Router_poll_loop0
import FictionetRouter.Groups.router_Router_run_timers_loop
import FictionetRouter.Groups.router_Router_unanswered
import FictionetRouter.Groups.router_Router_take_all_loop
import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_receive_frame
import FictionetRouter.Groups.router_Router_may_go
import FictionetRouter.Groups.router_Router_serve
import CoreProofs.Lemmas.Loop.For

/-! # Containment for `router::Router::poll` and its polling phases

Refines `unanswered`, `run_timers`, `take`, `take_all`, `send_own`, `serve`,
and `poll` against `Link.LinkContainedContract`, `PassStepContract`, and
`SendWaitingContract`, and proves `RouterAccept.Allows` for `DoesSo.poll`
given the final timing postcondition. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Top

section Phases

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)}
  (hPorts : Keeps portRoom portsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
  {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
  (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)

include hPorts hc

/-! ## 1. Phase 1: `unanswered` and `run_timers` -/

/-- `Router.unanswered` pulls pending link timer events via zero-output `Moves`,
and any returned unreachable hop satisfies `View.Unanswered` whenever `Router.may_ask` returns `true`. -/
theorem unanswered_moves {s after : router.Router Ports Routes Slots R} {v : View R}
    {port : Usize} {ms : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    (hcan : opts.canPull port.val)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) (hms : ms.val = v.ms)
    (hrun : router.Router.unanswered portRoom routeRoom slotRoom rule (recording driver) s port ms = ok (o, after)) :
    ∃ v', PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' [] ∧
      (o = none → ∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u →
        u.link.owed_up_len = 0#usize) ∧
      ∀ lost reason, o = some (lost, reason) →
        match reason with
        | .NoAnswer => ∀ was_asked : Bool,
            router.Router.may_ask portRoom routeRoom slotRoom rule (recording driver) after port lost = ok was_asked →
            was_asked = true →
            ∃ lk ∈ v'.lookups, lk.hop = (port.val, octetsOf lost) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v'.ms
        | .NoSource => ∀ no_src : Bool,
            router.Router.no_source6 portRoom routeRoom slotRoom rule (recording driver) after port = ok no_src →
            no_src = true →
            ∃ a : Std.Array U8 16#usize, lost = .V6 a ∧
              core.num.U128.from_be_bytes a ≠ 0#u128 ∧
              (((∃ k ∈ v'.held, k.Asked (port.val, a.val)) →
                  ∃ lk ∈ v'.lookups, lk.hop = (port.val, a.val)) ∨
                opts.isKnown6 port.val (core.num.U128.from_be_bytes a)) ∧
              ∀ own ∈ v'.own port.val, own.length = 16 → (port.val, own) ∈ v'.failed
        | .PlaceNeeded => True := by
  unfold router.Router.unanswered at hrun
  obtain ⟨_, all_back, cur, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at hrun; dsimp only at hrun
  cases cur with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none
    refine ⟨v, pollQuietStep_of_port_onlyMeta rule hrel (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
      (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl,
      fun _ u hu => ?_, fun _ _ h => by cases h⟩
    rw [heq] at hu
    cases hp : (portsIn s.table.ports)[port.val]? with
    | none => rw [hp] at hu; cases hu
    | some pt =>
      rw [hp, Option.bind_some] at ho; rw [hp, Option.map_some, Option.bind_some] at hu
      cases hpt : pt.used with
      | none => rw [hpt] at hu; cases hu
      | some _ => rw [hpt] at ho; cases ho
  | some used =>
    obtain ⟨⟨_, used1⟩, hun, hok⟩ := Library.bind_ok_inv hrun
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok
    obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel.core.ports_rel) ho.symm
    unfold interface.Used.unanswered at hun
    obtain ⟨r, hloop, hrok⟩ := Library.bind_ok_inv hun
    obtain ⟨lookups', hdev, hown, hlim, hmv, hfr, hnd', hl', hzero, hunreach⟩ :=
      (Counted.okThen_iff _ _).mp (used_unanswered_loop_moves rule hc port.val hcan set ms used)
        r hloop v hms hrel.lookups_nodup (hrel.links port.val used set ho.symm hat)
    rcases r with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
    simp only [Std.uncurry_apply_pair] at hrok; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrok
    dsimp only at hdev hown hlim hl' hzero hunreach
    let u1 : interface.Used (Recorded D) :=
      { device := r1, link := r2, device_mtu := r3, own := r4, limit := r5,
        counts := r6, waiting := r7, wake := r8, is_blocked := r9, has_more := r10 }
    obtain ⟨_, hlen, hne, heq⟩ := hback (some u1)
    have hq := pollQuietStep_of_port_mut (v' := { v with lookups := lookups' }) (used' := u1) rule hc hrel ho hat hlen hne
      (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
      hown hlim ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hfr hl' hnd' hmv rfl
      (by dsimp only [u1]; rw [hdev]) (by dsimp only [u1]; rw [hdev, framesBy_nil, List.append_nil]) (fun _ _ => rfl)
    have hu1_at : ((portsIn (all_back (at_back (some u1))))[port.val]?).bind (·.used) = some u1 := by
      rw [heq]
      cases hp : (portsIn s.table.ports)[port.val]? with
      | none => rw [hp] at ho; cases ho
      | some pt =>
        rw [hp, Option.bind_some] at ho; rw [Option.map_some, Option.bind_some]
        cases hpt : pt.used with
        | none => rw [hpt] at ho; cases ho
        | some _ => rfl
    refine ⟨{ v with lookups := lookups' }, hq,
      fun hnone u hu => by
        rw [hu1_at] at hu; obtain rfl := Option.some.inj hu; exact hzero hnone,
      fun lost reason hlost => ?_⟩
    have hres := hunreach lost reason hlost
    cases reason with
    | PlaceNeeded => trivial
    | NoSource =>
      intro no_src hns hnst
      obtain ⟨hmed, a, rfl, hnz, hlk⟩ := hres
      unfold router.Router.no_source6 at hns
      obtain ⟨ps, _, hps_val, hport_eq⟩ := Table.port_spec hPorts routeRoom _ port
      rw [hport_eq, Effect.Interface.at_ok, hps_val, bind_ok, hu1_at] at hns; dsimp only at hns
      unfold interface.Used.no_source6 at hns
      obtain ⟨asrc, hasrc, hns⟩ := Library.bind_ok_inv hns
      obtain ⟨btent, hbtent, hns⟩ := Library.bind_ok_inv hns
      obtain rfl := Library.ok_inj hns
      have hasrc0 : asrc = 0#u128 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hnst).1
      have hbtentf : btent = false := by
        have h2 := (Bool.and_eq_true _ _ |>.mp hnst).2; cases btent <;> simp_all
      exact ⟨a, rfl, hnz, hlk, hc.nd_no_source6 hl' hmed (hasrc0 ▸ hasrc) (hbtentf ▸ hbtent)⟩
    | NoAnswer =>
      intro was_asked hmay hwt
      rcases hres with hlk | hnoOwn
      · exact hlk
      · exfalso
        unfold router.Router.may_ask at hmay
        obtain ⟨ps, _, hps_val, hport_eq⟩ := Table.port_spec hPorts routeRoom _ port
        rw [hport_eq, Effect.Interface.at_ok, hps_val, bind_ok, hu1_at] at hmay; dsimp only at hmay
        unfold interface.Used.may_ask at hmay
        cases lost with
        | V4 a =>
          obtain ⟨os, hos, hok_b⟩ := Library.bind_ok_inv hmay
          obtain ⟨os0, hos0, hsp⟩ := Ways.interface_used_source_for_spec u1 (.V4 a)
          obtain rfl := Library.ok_inj (hos.symm.trans hos0)
          obtain rfl := Library.ok_inj hok_b
          cases os with
          | none => cases hwt
          | some src =>
            obtain ⟨hsrc_len, gc, hgc, hgc_a⟩ := hsp src rfl
            have hown_eq := Ways.portsAddrsRel_own_of_used (corePortsRel_to_portsAddrsRel hq.rel.core.ports_rel) hu1_at
            exact hnoOwn (Ways.addrOctets gc.address) (hown_eq ▸ List.mem_map_of_mem hgc)
              (by rw [hgc_a, hsrc_len]; exact a.property)
        | V6 a =>
          obtain ⟨i, hi, hok_b⟩ := Library.bind_ok_inv hmay
          obtain rfl := Library.ok_inj hok_b
          have hzero : i = 0#u128 := Library.ok_inj (hi.symm.trans hnoOwn)
          rw [hzero] at hwt; cases hwt

private theorem run_timers_loop_moves
    (hpass : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv)
    (ms : U64) (port : Usize) (known6 : Array U128 8#usize)
    (hcan : opts.canPull port.val)
    (hknown_mem : ∀ a, opts.isKnown6 port.val a → a ∈ known6.val) :
    ∀ s : router.Router Ports Routes Slots R,
      Counted.OkThen (router.Router.run_timers_loop portRoom routeRoom slotRoom rule (recording driver) ms s port known6)
        (fun after => ∀ v : View R, s.is_lent = false → v.written = none → ms.val = v.ms →
          PollStateRel portsIn routesIn slotsIn LinkInv s v →
          ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent ∧
            (∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u → u.link.owed_up_len = 0#usize)) := by
  let P : router.Router Ports Routes Slots R → router.Router Ports Routes Slots R → Prop := fun s after =>
    ∀ v : View R, s.is_lent = false → v.written = none → ms.val = v.ms →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent ∧
        (∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u → u.link.owed_up_len = 0#usize)
  apply router.Router.run_timers_loop.fixpoint_induct (motive := fun f => ∀ s, Counted.OkThen (f s) (P s))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro f ih s
    rw [Counted.okThen_iff]
    intro after hrun v _ hwr hms hrel
    obtain ⟨⟨o, s1⟩, hun, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨v1, hq1, hzero1, hunans1⟩ := unanswered_moves portRoom routeRoom slotRoom hPorts rule driver hc hcan hrel hms hun
    have hst1 := movesPerm_preserves_static hq1.moves
    have hms1 : ms.val = v1.ms := by unfold View.ms; rw [hst1.2.2.1]; exact hms
    have hwr1 : v1.written = none := hst1.2.2.2.trans hwr
    have hlent1 : s1.is_lent = false := by have hw := hq1.rel.core.written_rel; rw [hwr1] at hw; exact hw
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact ⟨v1, [], hq1, hzero1 rfl⟩
    | some p =>
      obtain ⟨hop, reason⟩ := p
      obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h1
      have hdo_ew :
          (match (generalizing := false) reason with
           | .NoAnswer => ∀ was_asked : Bool,
              router.Router.may_ask portRoom routeRoom slotRoom rule (recording driver) s1 port hop = ok was_asked →
              was_asked = true →
              ∃ lk ∈ v1.lookups, lk.hop = (port.val, octetsOf hop) ∧ lk.left = 0 ∧ lk.last + 1000 ≤ v1.ms
           | .NoSource => ∀ no_src : Bool,
              router.Router.no_source6 portRoom routeRoom slotRoom rule (recording driver) s1 port = ok no_src →
              no_src = true →
              (octetsOf hop).length = 16 ∧
              ((∃ k ∈ v1.held, k.Asked (port.val, octetsOf hop)) →
                ∃ lk ∈ v1.lookups, lk.hop = (port.val, octetsOf hop)) ∧
              ∀ own ∈ v1.own port.val, own.length = 16 → (port.val, own) ∈ v1.failed
           | .PlaceNeeded => True) →
          (∀ s2, router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s1 port hop reason = ok s2 →
            f s2 = ok after →
            ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent ∧
              ∀ u, ((portsIn after.table.ports)[port.val]?).bind (·.used) = some u → u.link.owed_up_len = 0#usize) := by
        intro hprem s2 hew h2
        obtain ⟨v2, sent2, hq2⟩ := hpass.end_waits s1 s2 v1 port hop reason hlent1 hwr1 hq1.rel hprem hew
        have hst2 := movesPerm_preserves_static hq2.moves
        have hms2 : ms.val = v2.ms := by unfold View.ms; rw [hst2.2.2.1]; exact hms1
        have hwr2 : v2.written = none := hst2.2.2.2.trans hwr1
        have hlent2 : s2.is_lent = false := by have hw := hq2.rel.core.written_rel; rw [hwr2] at hw; exact hw
        obtain ⟨v3, sent3, hq3, hzero3⟩ := (Counted.okThen_iff _ _).mp (ih s2) after h2 v2 hlent2 hwr2 hms2 hq2.rel
        exact ⟨v3, ([] ++ sent2) ++ sent3, pollQuietStep_trans (pollQuietStep_trans hq1 hq2) hq3, hzero3⟩
      cases reason with
      | NoAnswer =>
        obtain rfl := Library.ok_inj hb
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
        exact hdo_ew (hunans1 hop .NoAnswer rfl) s2 hew h2
      | PlaceNeeded =>
        obtain rfl := Library.ok_inj hb
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
        exact hdo_ew trivial s2 hew h2
      | NoSource =>
        obtain rfl := Library.ok_inj hb
        simp only [↓reduceIte] at h1
        obtain ⟨b1, hb1, h1⟩ := Library.bind_ok_inv h1
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h1
          obtain ⟨v3, sent3, hq3, hzero3⟩ := (Counted.okThen_iff _ _).mp (ih s1) after h1 v1 hlent1 hwr1 hms1 hq1.rel
          exact ⟨v3, [] ++ sent3, pollQuietStep_trans hq1 hq3, hzero3⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
          refine hdo_ew (fun no_src hns hnst => ?_) s2 hew h2
          obtain ⟨a, ha_eq, hnz, hor, hfail⟩ := hunans1 hop .NoSource rfl no_src hns hnst
          subst ha_eq
          have hnot_mem : core.num.U128.from_be_bytes a ∉ known6.val :=
            Link.router_has6_false_not_mem hb1 hnz
          exact ⟨a.property, hor.elim id (fun hkn => False.elim (hnot_mem (hknown_mem _ hkn))), hfail⟩

/-- `Router.run_timers` clears blocked state, snapshots known IPv6 neighbors, pulls link timers, and ends failed waits. -/
theorem run_timers_moves
    (hmodes : PollModeBridge LinkInv opts)
    (hpass_snap : ∀ port ks, PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn (hmodes.SnapInv port ks))
    {s after : router.Router Ports Routes Slots R} {v : View R} {port : Usize}
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hrun : router.Router.run_timers portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  unfold router.Router.run_timers at hrun
  obtain ⟨ms, hms, h1⟩ := Library.bind_ok_inv hrun
  have hms_eq : ms.val = v.ms := now_ms_eq_view_ms portRoom routeRoom hrel.core.now_eq hms
  obtain ⟨_, all_back, cur, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at h1
  obtain ⟨⟨t1, known6⟩, ht1, hloop⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at hloop
  have hq0_snap : ∃ hq0 : PollQuietStep rule portsIn routesIn slotsIn LinkInv s { s with table := t1 } v v [],
      PollStateRel portsIn routesIn slotsIn (hmodes.SnapInv port.val known6.val) { s with table := t1 } v := by
    cases cur with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht1; obtain ⟨_, hlen, hne, heq⟩ := hback none
      have hq0 : PollQuietStep rule portsIn routesIn slotsIn LinkInv s
          { s with table := { s.table with ports := all_back (at_back none) } } v v [] :=
        pollQuietStep_of_port_onlyMeta rule hrel (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
          (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl
      refine ⟨hq0, pollStateRel_map_links (fun q u set hu _ hl => ?_) hq0.rel⟩
      have hqne : q ≠ port.val := by
        intro hq; subst hq; rw [heq] at hu
        cases hp : (portsIn s.table.ports)[port.val]? with
        | none => rw [hp] at hu; cases hu
        | some pt =>
          rw [hp, Option.bind_some] at ho; rw [hp, Option.map_some, Option.bind_some] at hu
          cases hpt : pt.used with | none => rw [hpt] at hu; cases hu | some _ => rw [hpt] at ho; cases ho
      exact hmodes.to_snap_other port.val _ q set v u.link hqne hl
    | some used =>
      obtain ⟨⟨i, b⟩, _, ht1⟩ := Library.bind_ok_inv ht1; simp only [Std.uncurry_apply_pair] at ht1
      let u1 : interface.Used (Recorded D) := { used with wake := i, is_blocked := b }
      obtain ⟨_, hlen, hne, heq⟩ := hback (some u1)
      obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel.core.ports_rel) ho.symm
      have ⟨ht1_eq, hk6_spec⟩ : t1 = { s.table with ports := all_back (at_back (some u1)) } ∧
          (u1.link.owed_up_len ≠ 0#usize → interface.Used.known6 u1 = ok known6) := by
        by_cases hnz : (used.link.owed_up_len != 0#usize) = true
        · rw [ite_eq_left hnz] at ht1
          obtain ⟨k6, hk6, ht1⟩ := Library.bind_ok_inv ht1
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht1
          exact ⟨rfl, fun _ => hk6⟩
        · rw [ite_eq_right hnz] at ht1
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht1
          have hz : used.link.owed_up_len = 0#usize := by
            simp [bne] at hnz; exact UScalar.eq_of_val_eq hnz
          exact ⟨rfl, fun hne0 => False.elim (hne0 hz)⟩
      subst ht1_eq
      have hq0 := pollQuietStep_of_port_mut (used' := u1) rule hc hrel ho hat hlen hne
        (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
        rfl rfl (viewCoreEq_refl v) (fun j _ => Link.portViewEq_refl j v) (hrel.links port.val used set ho.symm hat)
        hrel.lookups_nodup (Moves.none v) rfl rfl (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl)
      refine ⟨hq0, pollStateRel_map_links (fun q u set' hu hat' hl => ?_) hq0.rel⟩
      by_cases hqp : q = port.val
      · subst hqp
        have hu_eq : u = u1 := by
          rw [heq] at hu
          cases hp : (portsIn s.table.ports)[port.val]? with
          | none => rw [hp] at ho; cases ho
          | some pt =>
            rw [hp, Option.bind_some] at ho; rw [hp, Option.map_some, Option.bind_some] at hu
            cases hpt : pt.used with
            | none => rw [hpt] at ho; cases ho
            | some _ => rw [hpt] at hu; exact Option.some.inj hu.symm
        subst hu_eq
        exact hmodes.to_snap port.val u1 set' v known6 hk6_spec hl
      · exact hmodes.to_snap_other port.val known6.val q set' v u.link hqp hl
  obtain ⟨hq0, hrel_snap⟩ := hq0_snap
  obtain ⟨v', sent, hq1, hzero1⟩ :=
    (Counted.okThen_iff _ _).mp
      (run_timers_loop_moves portRoom routeRoom slotRoom hPorts rule driver
        (hmodes.snap_contract port.val known6.val) (hpass_snap port.val known6.val) ms port known6
        (hmodes.snap_canPull port.val known6.val) (hmodes.snap_isKnown6 port.val known6.val)
        { s with table := t1 })
      after hloop v hlent hwr hms_eq hrel_snap
  have hrel_back : PollStateRel portsIn routesIn slotsIn LinkInv after v' :=
    pollStateRel_map_links (fun q u set hu _ hl => by
      by_cases hqp : q = port.val
      · subst hqp; exact hmodes.from_snap_zero port.val known6.val set v' u.link (hzero1 u hu) hl
      · exact hmodes.from_snap_other port.val known6.val q set v' u.link hqp hl) hq1.rel
  exact ⟨v', [] ++ sent, pollQuietStep_trans hq0 ⟨hrel_back, hq1.moves, hq1.no_hand, hq1.coming_eq, hq1.came_eq, hq1.went_eq⟩⟩

/-! ## 2. Phase 2: `take` and `take_all` -/

private theorem may_go_quiet {s after : router.Router Ports Routes Slots R} {v : View R} {port : Usize}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hrun : router.Router.may_go portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v [] := by
  unfold router.Router.may_go at hrun
  obtain ⟨_, _, cur, _, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at hrun; dsimp only at hrun
  cases cur with
  | none =>
    obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none
    exact pollQuietStep_of_port_onlyMeta rule hrel (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
      (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl
  | some used =>
    obtain rfl := Library.ok_inj hrun
    let u1 : interface.Used (Recorded D) := { used with wake := 0#u64 }
    obtain ⟨_, hlen, hne, heq⟩ := hback (some u1)
    obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel.core.ports_rel) ho.symm
    exact pollQuietStep_of_port_mut (used' := u1) rule hc hrel ho hat hlen hne
      (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
      rfl rfl (viewCoreEq_refl v)
      (fun j _ => Link.portViewEq_refl j v) (hrel.links port.val used set ho.symm hat)
      hrel.lookups_nodup (Moves.none v) rfl rfl (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl)

/-- `Router.take` reads at most one incoming frame, executes `Move.reads`, and handles or passes it. -/
theorem take_moves (hSlots : Keeps slotRoom slotsIn)
    (hpass : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv)
    {s after : router.Router Ports Routes Slots R} {v : View R} {port : Usize} {hasMore : Bool}
    (hcan : opts.canArrive port.val)
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hclean : PortsLinkPred (fun l => PortLinkReady v.ms l ∧ Link.LinkUpCleanPoll v.ms l) (portsIn s.table.ports))
    (hrun : router.Router.take portRoom routeRoom slotRoom rule (recording driver) s port = ok (hasMore, after)) :
    PollRun rule portsIn routesIn slotsIn LinkInv s after v := by
  unfold router.Router.take at hrun
  obtain ⟨⟨came, s1⟩, hrf, htake⟩ := Library.bind_ok_inv hrun
  unfold router.Router.receive_frame at hrf
  obtain ⟨ms, hms, hrf1⟩ := Library.bind_ok_inv hrf
  have hms_eq : ms.val = v.ms := now_ms_eq_view_ms portRoom routeRoom hrel.core.now_eq hms
  obtain ⟨_, all_back, cur, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at hrf1; dsimp only at hrf1
  cases cur with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrf1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htake
    obtain ⟨_, hlen, hne, heq⟩ := hback none
    exact pollRun_of_quiet fun c => ⟨_, [], pollQuietStep_of_port_onlyMeta rule (pollStateRel_with_coming hc c hrel)
      (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
      (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl⟩
  | some used =>
    obtain ⟨⟨o1, tdev⟩, hdrv, hrf2⟩ := Library.bind_ok_inv hrf1
    unfold recording at hdrv; dsimp only at hdrv
    obtain ⟨⟨o1', d1⟩, _, hdrv_ok⟩ := Library.bind_ok_inv hdrv
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hdrv_ok
    obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel.core.ports_rel) ho.symm
    cases o1' with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrf2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj htake
      let dev0 : Recorded D :=
        { used.device with device := d1, came := used.device.came ++ List.map (·.val) (none : Option (Slice U8)).toList }
      let u0 : interface.Used (Recorded D) := { used with device := dev0 }
      obtain ⟨_, hlen, hne, heq⟩ := hback (some u0)
      exact pollRun_of_quiet fun c =>
        let hrelc := pollStateRel_with_coming hc c hrel
        ⟨{ v with coming := c }, [],
          pollQuietStep_of_port_mut (used' := u0) rule hc hrelc ho hat hlen hne
            (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
            rfl rfl (viewCoreEq_refl _)
            (fun j _ => Link.portViewEq_refl j _) (hrelc.links port.val used set ho.symm hat)
            hrelc.lookups_nodup (Moves.none _) rfl (List.append_nil _)
            (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl)⟩
    | some bytes =>
      obtain ⟨waiting, free, silents, hqrel⟩ := hrel.core.queue_rel
      obtain ⟨qback, hqmut0, hqback0⟩ := queueViewRel_at_hand_mut hSlots s.queue s.read_by_net hqrel
      obtain ⟨qback1, hqmut1, hqback1⟩ := Queue.at_hand_mut_spec hSlots s.queue hqrel.valid.at_hand_lt
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hqmut0.symm.trans hqmut1)
      simp only [Std.uncurry_apply_pair] at hrf2; rw [hqmut0, bind_ok] at hrf2; simp only [Std.uncurry_apply_pair] at hrf2
      obtain ⟨⟨arr, l'⟩, harr, hrf3⟩ := Library.bind_ok_inv hrf2; simp only [Std.uncurry_apply_pair] at hrf3
      obtain ⟨⟨came', sl1⟩, hkeep, hrf4⟩ := Library.bind_ok_inv hrf3; simp only [Std.uncurry_apply_pair] at hrf4
      obtain ⟨t1, hrelDev, hrf5⟩ := Library.bind_ok_inv hrf4
      unfold recording at hrelDev; dsimp only at hrelDev
      obtain ⟨d2, _, hrelDevOk⟩ := Library.bind_ok_inv hrelDev; obtain rfl := Library.ok_inj hrelDevOk
      obtain ⟨sl2, hbeg, hrf6⟩ := Library.bind_ok_inv hrf5
      obtain rfl := Library.ok_inj ((Effect.Memory.slot_begin_ok sl1 (.Port port) s.table.now).symm.trans hbeg)
      let used1 : interface.Used (Recorded D) :=
        { used with device := { used.device with device := d2, came := used.device.came ++ [bytes.val] }, link := l' }
      let sl2' : memory.Slot MTU := { sl1 with origin := .Port port, time := s.table.now, is_silent := false }
      let sMid : router.Router Ports Routes Slots R :=
        { s with table := { s.table with ports := all_back (at_back (some used1)) }, queue := qback sl2' }
      obtain ⟨hcameEq, hs1Eq⟩ := Library.ok_pair_inj hrf6
      have hs1Mid : s1 = sMid := hs1Eq.symm; subst hcameEq; subst hs1Mid
      obtain ⟨hslots2, hqrel2⟩ := hqback0 sl2'; have hah2 : (qback sl2').at_hand = s.queue.at_hand := (hqback1 sl2').2.2.2.2
      obtain ⟨_, hlen, hne, heq⟩ := hback (some used1)
      have hrec := recordAt_port_mut_update (used' := used1) ho hne
        (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
      have hrec1_came : ∀ p : Nat, (recordAt (portsIn sMid.table.ports) p).1 =
          (recordAt (portsIn s.table.ports) p).1 ++ (if p = port.val then [bytes.val] else []) := fun p => by
        by_cases hp : p = port.val
        · subst hp; rw [hrec.2.2, hrec.2.1, ite_eq_left rfl]
        · rw [ite_eq_right hp, List.append_nil]; exact congrArg Prod.fst (hrec.1 p hp)
      have hrec1_went : ∀ p : Nat, (recordAt (portsIn sMid.table.ports) p).2 =
          (recordAt (portsIn s.table.ports) p).2 := fun p => by
        by_cases hp : p = port.val
        · subst hp; rw [hrec.2.2, hrec.2.1]
        · exact congrArg Prod.snd (hrec.1 p hp)
      have hmk_arr : ∀ (rem : Nat → List Octets),
          let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
          let vArr := { v0 with
            coming := rem, heard := v0.heard ++ [(port.val, bytes.val)],
            owed := v0.owed ++ [(port.val, bytes.val)],
            failed := v0.failed ++ Link.readFailed v0 port.val set bytes.val }
          Link.ArrivalPayload set bytes.val arr ∧ PollStateRel portsIn routesIn slotsIn LinkInv sMid vArr ∧
          v0.coming port.val = bytes.val :: rem port.val ∧ Function.update v0.coming port.val (rem port.val) = rem := fun rem => by
        let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
        let vArr := { v0 with
          coming := rem, heard := v0.heard ++ [(port.val, bytes.val)],
          owed := v0.owed ++ [(port.val, bytes.val)],
          failed := v0.failed ++ Link.readFailed v0 port.val set bytes.val }
        have hcom0 : v0.coming port.val = bytes.val :: rem port.val := by
          change (if port.val = port.val then [bytes.val] else []) ++ rem port.val = _; rw [ite_eq_left rfl]; rfl
        have hupd : Function.update v0.coming port.val (rem port.val) = rem := funext fun p => by
          by_cases hp : p = port.val
          · subst hp; simp only [Function.update_self]
          · simp only [Function.update_of_ne hp]; change (if p = port.val then [bytes.val] else []) ++ rem p = rem p; rw [ite_eq_right hp]; rfl
        have hrel0 := pollStateRel_with_coming hc (fun p => (if p = port.val then [bytes.val] else []) ++ rem p) hrel
        obtain ⟨arr0, l0, harr0, hpay, hl0⟩ :=
          hc.arrive ms { bytes } (rem port.val) (hrel0.links port.val used set ho.symm hat) hcan
            (hclean port.val used ho.symm).2.1 (hclean port.val used ho.symm).2.2.1 hms_eq hcom0
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (harr.symm.trans harr0); rw [hupd] at hl0
        refine ⟨hpay, ⟨⟨corePortsRel_port_mut_update (used' := used1) hrel0.core.ports_rel ho hlen hne
            (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl) rfl,
          hrel0.core.routes_eq, hrel0.core.now_eq, hrel0.core.expiry_le, hrel0.core.rule_eq,
          hrel0.core.id_eq, hrel0.core.host_limit, hqrel2.valid.at_hand_lt,
          ⟨waiting, free, silents, hqrel2⟩, by unfold WrittenRel; dsimp only; rw [hwr]; exact hlent⟩,
          portsLinkRel_port_mut_update (used' := used1) hc hrel0.links hat rfl hne
            (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
            (fun j hj => portViewEq_arrive_ne v0 set bytes.val rem hj) hl0,
          hrel0.lookups_nodup, hrel0.now_nonneg, hrel0.ports_v4_unicast,
          pollPortLimits_of_limitEq hrel0.port_limits
            (portsLimitEq_of_write (o' := some used1) ho hne heq (fun u u' hu hu' => by
              obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; rfl)) le_rfl,
          pollWaitingReady_congr (v1 := v0) (v2 := vArr)
            rfl rfl (fun _ _ => rfl) rfl hrel0.waiting_ready,
          pollSlotsBaseReady_congr (v1 := v0) (v2 := vArr)
            rfl rfl (fun _ _ => rfl) rfl hrel0.slots_base_ready⟩, hcom0, hupd⟩
      have hfinish_none : (∀ (rem : Nat → List Octets),
          let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
          let vArr := { v0 with
            coming := rem, heard := v0.heard ++ [(port.val, bytes.val)],
            owed := v0.owed ++ [(port.val, bytes.val)],
            failed := v0.failed ++ Link.readFailed v0 port.val set bytes.val }
          PollStateRel portsIn routesIn slotsIn LinkInv sMid vArr →
          ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv sMid after vArr v' sent) →
          PollRun rule portsIn routesIn slotsIn LinkInv s after v := fun htail rem => by
        obtain ⟨_, hrelArr, hcom0, hupd⟩ := hmk_arr rem; obtain ⟨v', sent, hq⟩ := htail rem hrelArr
        have hcd : ∀ p, cameDiff portsIn s after p = if p = port.val then [bytes.val] else [] := fun p =>
          cameDiff_eq_of_append (by rw [hq.came_eq p, hrec1_came p])
        have hfun : (fun p => cameDiff portsIn s after p ++ rem p) =
            (fun p => (if p = port.val then [bytes.val] else []) ++ rem p) := funext fun p => by rw [hcd p]
        let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
        have hmvRead : Move rule v0 [] { v0 with
            coming := rem, heard := v0.heard ++ [(port.val, bytes.val)],
            owed := v0.owed ++ [(port.val, bytes.val)],
            failed := v0.failed ++ Link.readFailed v0 port.val set bytes.val } := by
          have hm := Move.reads (rule := rule) (v := v0) (port := port) (f := bytes.val)
            (more := rem port.val) (set := set) (packet := none) hcom0 hat (fun _ h => nomatch h)
          have hupd' : Function.update v0.coming port.val (rem port.val) = rem := hupd
          cases hmed : set.device.medium <;>
            simpa only [hupd', Option.toList_none, List.map_nil, List.append_nil, Link.readFailed, hmed] using hm
        refine ⟨v', sent, hq.coming_eq, ?_⟩; rw [hfun]
        exact ⟨hq.rel, movesPerm_cons rule hmvRead hq.moves, hq.no_hand,
          fun p => by rw [hcd p, hq.came_eq p, hrec1_came p], fun p => by rw [hq.went_eq p, hrec1_went p]⟩
      simp only [Std.uncurry_apply_pair] at htake
      cases came' with
      | NoFrame =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj htake
        exact hfinish_none fun _ hrelArr => ⟨_, [], pollQuietStep_refl hrelArr⟩
      | Nothing =>
        obtain ⟨s2, hmg, hok⟩ := Library.bind_ok_inv htake
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
        exact hfinish_none fun _ hrelArr => ⟨_, [], may_go_quiet portRoom routeRoom slotRoom hPorts rule driver hc hrelArr hmg⟩
      | Malformed =>
        obtain ⟨t', hcnt, hok⟩ := Library.bind_ok_inv htake
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
        obtain ⟨t0, hcnt0, hmeta, hrt, hnow, hexp, _, _, hlim, hid⟩ :=
          Table.count_frame hPorts routeRoom sMid.table (.Port port) .Malformed (fun ps p => interface_at_mut_frame ps p)
        obtain rfl := Library.ok_inj (hcnt.symm.trans hcnt0)
        exact hfinish_none fun _ hrelArr =>
          ⟨_, [], pollQuietStep_of_port_onlyMeta rule hrelArr hmeta
            (table_count_portsLimitEq hPorts routeRoom sMid.table (.Port port) .Malformed hcnt)
            hrt (Effect.Router.table_count_index hcnt) hnow hexp hlim hid⟩
      | Packet isForOne =>
        have hget_mid : ∀ (hat1 : sMid.queue.at_hand.val < (slotsIn sMid.queue.slots).length),
            (slotsIn sMid.queue.slots)[sMid.queue.at_hand.val]'hat1 = sl2' := fun hat1 => by
          change (slotsIn (qback sl2').slots)[(qback sl2').at_hand.val]'hat1 = sl2'
          simp only [hslots2, hah2, List.getElem_set_self (by simpa [List.length_set] using hqrel.valid.at_hand_lt)]
        have hfinish_pass : (∀ (rem : Nat → List Octets),
            let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
            Link.ArrivalPayload set bytes.val arr →
            ∃ pkt, Whole pkt ∧ v0.Carries set bytes.val pkt ∧ sl1.len.val ≤ MTU.val ∧ slotOctets sl1 = pkt) →
            router.Router.pass portRoom routeRoom slotRoom rule (recording driver) sMid true = ok after →
            PollRun rule portsIn routesIn slotsIn LinkInv s after v := fun hcar hpassRun rem => by
          obtain ⟨hpay, hrelArr, hcom0, hupd⟩ := hmk_arr rem
          obtain ⟨pkt, hwhole, hcar0, hlen1, hoct1⟩ := hcar rem hpay
          have hat_slot : ∀ (hat1 : sMid.queue.at_hand.val < (slotsIn sMid.queue.slots).length),
              let sl := (slotsIn sMid.queue.slots)[sMid.queue.at_hand.val]'hat1
              sl.origin = .Port port ∧ sl.time = sMid.table.now ∧ sl.is_silent = false ∧
              sl.len.val ≤ MTU.val ∧ slotOctets sl = pkt := fun hat1 => by
            rw [hget_mid hat1]; exact ⟨rfl, rfl, rfl, hlen1, hoct1⟩
          let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
          let vArr := { v0 with
            coming := rem
            heard := v0.heard ++ [(port.val, bytes.val)]
            owed := v0.owed ++ [(port.val, bytes.val)]
            failed := v0.failed ++ Link.readFailed v0 port.val set bytes.val }
          obtain ⟨v', sent, hq⟩ := hpass.pass_fresh sMid after vArr port pkt hlent hwr hwhole hrelArr hat_slot hpassRun
          have hcd : ∀ p, cameDiff portsIn s after p = if p = port.val then [bytes.val] else [] := fun p =>
            cameDiff_eq_of_append (by rw [hq.came_eq p, hrec1_came p])
          have hfun : (fun p => cameDiff portsIn s after p ++ rem p) =
              (fun p => (if p = port.val then [bytes.val] else []) ++ rem p) := funext fun p => by rw [hcd p]
          have hmvRead : Move rule v0 [] { v0 with
              coming := rem
              heard := v0.heard ++ [(port.val, bytes.val)]
              owed := v0.owed ++ [(port.val, bytes.val)]
              failed := v0.failed ++ Link.readFailed v0 port.val set bytes.val
              held := v0.held ++ [⟨.Port port, false, v0.now, pkt, .came, False⟩] } := by
            have hm := Move.reads (rule := rule) (v := v0) (port := port) (f := bytes.val)
              (more := rem port.val) (set := set) (packet := some pkt) hcom0 hat (fun p hp => by
                cases Option.some.inj hp; exact hcar0)
            have hupd' : Function.update v0.coming port.val (rem port.val) = rem := hupd
            cases hmed : set.device.medium <;>
              simpa only [hupd', Option.toList_some, List.map_singleton, Link.readFailed, hmed] using hm
          refine ⟨v', sent, hq.coming_eq, ?_⟩
          rw [hfun]
          exact ⟨hq.rel, movesPerm_cons rule hmvRead hq.moves, hq.no_hand,
            fun p => by rw [hcd p, hq.came_eq p, hrec1_came p],
            fun p => by rw [hq.went_eq p, hrec1_went p]⟩
        cases isForOne with
        | true =>
          simp only [↓reduceIte] at htake
          obtain ⟨s2, hpassRun, hok⟩ := Library.bind_ok_inv htake
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
          refine hfinish_pass (fun _ hpay => ?_) hpassRun
          obtain ⟨pkt, hwhole, hlen1, hoct1, hcar⟩ := keep_packet_spec hpay hkeep
          exact ⟨pkt, hwhole, hcar (fun h => by cases h), hlen1, hoct1⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htake
          obtain ⟨b, hbmany, htake1⟩ := Library.bind_ok_inv htake
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htake1
            obtain ⟨t', hcnt, hok⟩ := Library.bind_ok_inv htake1
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
            obtain ⟨t0, hcnt0, hmeta, hrt, hnow, hexp, _, _, hlim, hid⟩ :=
              Table.count_frame hPorts routeRoom sMid.table (.Port port) .Unrouted (fun ps p => interface_at_mut_frame ps p)
            obtain rfl := Library.ok_inj (hcnt.symm.trans hcnt0)
            exact hfinish_none fun _ hrelArr =>
              ⟨_, [], pollQuietStep_of_port_onlyMeta rule hrelArr hmeta
                (table_count_portsLimitEq hPorts routeRoom sMid.table (.Port port) .Unrouted hcnt)
                hrt (Effect.Router.table_count_index hcnt) hnow hexp hlim hid⟩
          | true =>
            simp only [↓reduceIte] at htake1
            obtain ⟨s2, hpassRun, hok⟩ := Library.bind_ok_inv htake1
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
            refine hfinish_pass (fun rem hpay => ?_) hpassRun
            let v0 := { v with coming := fun p => (if p = port.val then [bytes.val] else []) ++ rem p }
            obtain ⟨pkt, hwhole, hlen1, hoct1, hcar⟩ := keep_packet_spec (v := v0) hpay hkeep
            obtain ⟨_, hrelArr, _, _⟩ := hmk_arr rem
            unfold router.Router.is_for_many at hbmany
            rw [Queue.at_hand_spec hSlots sMid.queue hrelArr.core.at_hand_lt, bind_ok,
              hget_mid hrelArr.core.at_hand_lt] at hbmany
            obtain ⟨octs1, hocts1, hbmany1⟩ := Library.bind_ok_inv hbmany
            obtain ⟨o0, ho0, ho0v, _⟩ := Effect.Memory.slot_octets_ok sl2' hlen1
            obtain rfl := Library.ok_inj (hocts1.symm.trans ho0)
            have hoct_eq : octs1.val = pkt := ho0v.trans hoct1
            have hread2 := Packets.read_semantic octs1
            obtain ⟨o2, ho2, hbmany2⟩ := Library.bind_ok_inv hbmany1
            rw [ho2, WP.spec_ok] at hread2
            cases o2 with
            | none => cases Library.ok_inj hbmany2
            | some seen2 =>
              have hsoEq : seen2.octets.val = pkt :=
                (Packets.seenSpec_octets_eq_of_whole hread2 (hoct_eq.symm ▸ hwhole)).trans hoct_eq
              obtain ⟨r, hr, hriff⟩ := Ways.table_is_for_many_spec Ways.kindsSpec hPorts routeRoom sMid.table
                (corePortsRel_to_portsAddrsRel hrelArr.core.ports_rel) seen2
              obtain rfl := Library.ok_inj (hbmany2.symm.trans hr)
              have hres := hriff.mp rfl
              rw [ways_addrOctets_eq_packets, hread2.dest_eq, hsoEq] at hres
              exact ⟨pkt, hwhole, hcar (fun _ => hres), hlen1, hoct1⟩

private theorem take_all_loop_moves (hSlots : Keeps slotRoom slotsIn)
    (hpass : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv)
    (port most : Usize) (hcan : opts.canArrive port.val) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (v : View R)
      (taken : Usize) (hasMore hasMore' : Bool),
      most.val - taken.val = k → s.is_lent = false → v.written = none →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      PortsLinkPred (fun l => PortLinkReady v.ms l ∧ Link.LinkUpCleanPoll v.ms l) (portsIn s.table.ports) →
      router.Router.take_all_loop portRoom routeRoom slotRoom rule (recording driver) s port most taken hasMore =
        ok (after, hasMore') →
      PollRun rule portsIn routesIn slotsIn LinkInv s after v := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after v taken hasMore hasMore' hk hlent hwr hrel hclean hrun
    subst hk; rw [router.Router.take_all_loop.eq_def] at hrun
    by_cases hlt : taken < most
    · rw [ite_eq_left hlt] at hrun
      cases hasMore with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hrun; exact pollRun_refl hc hrel
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨⟨hm1, s1⟩, htake, h1⟩ := Library.bind_ok_inv hrun
        obtain ⟨taken1, htaken1, _⟩ := Loop.loopIndex_next taken most hlt
        simp only [Std.uncurry_apply_pair] at h1; rw [htaken1, bind_ok] at h1
        have hms_s : s.table.now.micros.val.toNat / 1000 = v.ms := by
          have hn := hrel.core.now_eq; have hnn := hrel.now_nonneg; unfold View.ms msOf; rw [hn]; omega
        have hc1 := take_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hms_s hclean htake
        refine pollRun_trans
          (take_moves portRoom routeRoom slotRoom hPorts rule driver hc hSlots hpass hcan hlent hwr hrel hclean htake)
          (fun v1 hwr1 hrel1 => ?_)
        have hwr1' : v1.written = none := hwr1.trans hwr
        have hlent1 : s1.is_lent = false := by have hw := hrel1.core.written_rel; rw [hwr1'] at hw; exact hw
        have hv1_ms : v1.ms = v.ms := by
          have h1n := hrel1.core.now_eq; have h1nn := hrel1.now_nonneg
          rw [← hms_s, ← hc1.1, h1n]; unfold View.ms msOf; omega
        exact ih (most.val - taken1.val) (by scalar_tac) s1 after v1 taken1 hm1 hasMore' rfl hlent1 hwr1' hrel1 (hv1_ms ▸ hc1.2) h1
    · rw [ite_eq_right hlt] at hrun; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hrun; exact pollRun_refl hc hrel

/-- `Router.take_all` drains up to `Queue.len` frames from `port` and records `has_more`. -/
theorem take_all_moves (hSlots : Keeps slotRoom slotsIn)
    (hpass : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv)
    {s after : router.Router Ports Routes Slots R} {v : View R} {port : Usize}
    (hcan : opts.canArrive port.val)
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hclean : PortsLinkPred (fun l => PortLinkReady v.ms l ∧ Link.LinkUpCleanPoll v.ms l) (portsIn s.table.ports))
    (hrun : router.Router.take_all portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PollRun rule portsIn routesIn slotsIn LinkInv s after v := by
  unfold router.Router.take_all at hrun
  obtain ⟨most, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨s1, hm⟩, hloop, h2⟩ := Library.bind_ok_inv h1
  refine pollRun_trans
    (take_all_loop_moves portRoom routeRoom slotRoom hPorts rule driver hc hSlots hpass port most hcan
      (most.val - (0#usize).val) s s1 v 0#usize true hm rfl hlent hwr hrel hclean hloop)
    (fun v1 _ hrel1 => ?_)
  obtain ⟨_, _, cur, _, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s1.table port (fun ps => interface_at_mut_frame ps port)
  simp only [Std.uncurry_apply_pair] at h2; rw [hpm, bind_ok] at h2; simp only [Std.uncurry_apply_pair] at h2
  cases cur with
  | none =>
    obtain rfl := Library.ok_inj h2; obtain ⟨_, hlen, hne, heq⟩ := hback none
    exact pollRun_of_quiet fun c => ⟨_, [], pollQuietStep_of_port_onlyMeta rule (pollStateRel_with_coming hc c hrel1)
      (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
      (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl⟩
  | some used =>
    obtain rfl := Library.ok_inj h2
    let u1 : interface.Used (Recorded D) := { used with has_more := hm }
    obtain ⟨_, hlen, hne, heq⟩ := hback (some u1)
    obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel1.core.ports_rel) ho.symm
    exact pollRun_of_quiet fun c =>
      let hrelc := pollStateRel_with_coming hc c hrel1
      ⟨{ v1 with coming := c }, [],
        pollQuietStep_of_port_mut (used' := u1) rule hc hrelc ho hat hlen hne
          (by rw [heq]; cases (portsIn s1.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
          rfl rfl (viewCoreEq_refl _)
          (fun j _ => Link.portViewEq_refl j _) (hrelc.links port.val used set ho.symm hat)
          hrelc.lookups_nodup (Moves.none _) rfl rfl
          (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl)⟩

/-! ## 3. Phase 3: `send_own` and `serve` -/

/-- `Router.send_own` emits pending link-layer control frames (`asks`, `tests`, `answers`). -/
theorem send_own_moves {s after : router.Router Ports Routes Slots R} {v : View R} {port : Usize}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hsg : ∀ u, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link)
    (hrun : router.Router.send_own portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  unfold router.Router.send_own at hrun
  obtain ⟨ms, hms, h1⟩ := Library.bind_ok_inv hrun
  have hms_eq : ms.val = v.ms := now_ms_eq_view_ms portRoom routeRoom hrel.core.now_eq hms
  obtain ⟨_, _, cur, _, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at h1; dsimp only at h1
  cases cur with
  | none =>
    obtain rfl := Library.ok_inj h1; obtain ⟨_, hlen, hne, heq⟩ := hback none
    exact ⟨v, [], pollQuietStep_of_port_onlyMeta rule hrel (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
      (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl⟩
  | some used =>
    obtain ⟨t', hloop, hok⟩ := Library.bind_ok_inv h1; obtain rfl := Library.ok_inj hok
    obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel.core.ports_rel) ho.symm
    obtain ⟨used', v', sent, ht', hown', hlim', hcame', hwent', hother', hnh', hmv', hcore', hfr', hnd', hl'⟩ :=
      (Counted.okThen_iff _ _).mp
        (send_own_loop_moves rule driver hc _ port.val set ms s.table.now used)
        t' hloop v hms_eq hrel.lookups_nodup (hrel.links port.val used set ho.symm hat) (hsg used ho.symm)
    subst ht'; obtain ⟨_, hlen, hne, heq⟩ := hback (some used')
    exact ⟨v', sent,
      pollQuietStep_of_port_mut (used' := used') rule hc hrel ho hat hlen hne
        (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
        hown' hlim' hcore' hfr' hl' hnd' hmv' hnh' hcame' hwent' hother'⟩

/-- `Router.serve` clears link deferral, transmits waiting packets, and sends own link frames. -/
theorem serve_moves
    (hwait : SendWaitingContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {port : Usize}
    (hlent : s.is_lent = false) (hwr : v.written = none)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hsg : ∀ u, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link)
    (hrun : router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  unfold router.Router.serve at hrun
  obtain ⟨_, all_back, cur, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom s.table port (fun ps => interface_at_mut_frame ps port)
  rw [hpm, bind_ok] at hrun; dsimp only at hrun
  cases cur with
  | none =>
    obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none
    exact ⟨v, [], pollQuietStep_of_port_onlyMeta rule hrel (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl))
      (portsLimitEq_of_write (o' := none) ho hne heq (fun _ _ h => by cases h)) rfl rfl rfl rfl rfl rfl⟩
  | some used =>
    obtain ⟨l', hlunb, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hrel.core.ports_rel) ho.symm
    obtain ⟨l0, hl0, hlinv0, hsg0⟩ := hc.unblocked (hrel.links port.val used set ho.symm hat)
    obtain rfl := Library.ok_inj (hlunb.symm.trans hl0)
    let u1 : interface.Used (Recorded D) := { used with link := l' }
    obtain ⟨_, hlen, hne, heq⟩ := hback (some u1)
    let s0 : router.Router Ports Routes Slots R :=
      { s with table := { s.table with ports := all_back (at_back (some u1)) } }
    have hq0 := pollQuietStep_of_port_mut (used' := u1) rule hc hrel ho hat hlen hne
      (by rw [heq]; cases (portsIn s.table.ports)[port.val]? with | none => rfl | some pt => cases pt with | mk u => cases u <;> rfl)
      rfl rfl (viewCoreEq_refl v)
      (fun j _ => Link.portViewEq_refl j v) hlinv0 hrel.lookups_nodup (Moves.none v) rfl rfl
      (by rw [framesBy_nil, List.append_nil]) (fun _ _ => rfl)
    have hsg_s0 : ∀ u, ((portsIn s0.table.ports)[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link := by
      intro u hu; dsimp only [s0] at hu; rw [heq] at hu
      cases hp : (portsIn s.table.ports)[port.val]? with
      | none => rw [hp] at ho; cases ho
      | some pt =>
        rw [hp, Option.bind_some] at ho; rw [hp, Option.map_some, Option.bind_some] at hu
        cases hpt : pt.used with
        | none => rw [hpt] at ho; cases ho
        | some _ => rw [hpt] at hu; obtain rfl := Option.some.inj hu; exact hsg0 (hsg used (by rw [hp, Option.bind_some]; exact ho.symm))
    obtain ⟨s1, hsw, hso⟩ := Library.bind_ok_inv h1
    obtain ⟨v1, sent1, hq1, hsg1⟩ := hwait.send_waiting s0 s1 v port hlent hwr hq0.rel hsg_s0 hsw
    obtain ⟨v2, sent2, hq2⟩ := send_own_moves portRoom routeRoom slotRoom hPorts rule driver hc hq1.rel hsg1 hso
    exact ⟨v2, ([] ++ sent1) ++ sent2, pollQuietStep_trans (pollQuietStep_trans hq0 hq1) hq2⟩

/-! ## 4. Top-level `poll` loops and `DoesSo.poll` -> `Allows` -/

theorem poll_loop0_moves
    (hmodes : PollModeBridge LinkInv opts)
    (hpass_snap : ∀ port ks, PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn (hmodes.SnapInv port ks))
    (ports : Usize) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (v : View R) (port : Usize),
      ports.val - port.val = k → s.is_lent = false → v.written = none →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll_loop0 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after v port hk hlent hwr hrel hrun; subst hk; rw [router.Router.poll_loop0.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨s1, hrt, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
      obtain ⟨v1, sent1, hq1⟩ := run_timers_moves portRoom routeRoom slotRoom hPorts rule driver hc hmodes hpass_snap hlent hwr hrel hrt
      have hwr1 : v1.written = none := (movesPerm_preserves_static hq1.moves).2.2.2.trans hwr
      obtain ⟨v2, sent2, hq2⟩ := ih (ports.val - port1.val) (by scalar_tac) s1 after v1 port1 rfl
        (by have hw := hq1.rel.core.written_rel; rw [hwr1] at hw; exact hw) hwr1 hq1.rel h1
      exact ⟨v2, sent1 ++ sent2, pollQuietStep_trans hq1 hq2⟩
    · rw [ite_eq_right hlt] at hrun; obtain rfl := Library.ok_inj hrun; exact ⟨v, [], pollQuietStep_refl hrel⟩

theorem poll_loop1_moves (hSlots : Keeps slotRoom slotsIn)
    (hpass : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv)
    (hcan : ∀ p, opts.canArrive p) (ports : Usize) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (v : View R) (port : Usize),
      ports.val - port.val = k → s.is_lent = false → v.written = none →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      PortsLinkPred (fun l => PortLinkReady v.ms l ∧ Link.LinkUpCleanPoll v.ms l) (portsIn s.table.ports) →
      router.Router.poll_loop1 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      PollRun rule portsIn routesIn slotsIn LinkInv s after v := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after v port hk hlent hwr hrel hclean hrun; subst hk; rw [router.Router.poll_loop1.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨s1, hta, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨port1, hport1, _⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
      have hms_s : s.table.now.micros.val.toNat / 1000 = v.ms := by
        have hn := hrel.core.now_eq; have hnn := hrel.now_nonneg; unfold View.ms msOf; rw [hn]; omega
      have hc1 := take_all_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hms_s hclean hta
      refine pollRun_trans (take_all_moves portRoom routeRoom slotRoom hPorts rule driver hc hSlots hpass (hcan port.val) hlent hwr hrel hclean hta)
        (fun v1 hwr1 hrel1 => ?_)
      have hwr1' : v1.written = none := hwr1.trans hwr
      have hv1_ms : v1.ms = v.ms := by
        have h1n := hrel1.core.now_eq; have h1nn := hrel1.now_nonneg
        rw [← hms_s, ← hc1.1, h1n]; unfold View.ms msOf; omega
      exact ih (ports.val - port1.val) (by scalar_tac) s1 after v1 port1 rfl
        (by have hw := hrel1.core.written_rel; rw [hwr1'] at hw; exact hw) hwr1' hrel1 (hv1_ms ▸ hc1.2) h1
    · rw [ite_eq_right hlt] at hrun; obtain rfl := Library.ok_inj hrun; exact pollRun_refl hc hrel

theorem poll_loop2_moves
    (hwait : SendWaitingContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    (hup_to_sg : ∀ p ms l, Link.LinkUpCleanPoll ms l → opts.sendGuard p ms l)
    (ports : Usize) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (v : View R) (port : Usize),
      ports.val - port.val = k → s.is_lent = false → v.written = none →
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      PortsLinkPred (fun l => PortLinkReady v.ms l ∧ Link.LinkUpCleanPoll v.ms l) (portsIn s.table.ports) →
      router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      ∃ v' sent, PollQuietStep rule portsIn routesIn slotsIn LinkInv s after v v' sent := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after v port hk hlent hwr hrel hclean hrun; subst hk; rw [router.Router.poll_loop2.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨s1, hsrv, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
      have hms_s : s.table.now.micros.val.toNat / 1000 = v.ms := by
        have hn := hrel.core.now_eq; have hnn := hrel.now_nonneg; unfold View.ms msOf; rw [hn]; omega
      have hc1 := serve_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hms_s hclean hsrv
      obtain ⟨v1, sent1, hq1⟩ := serve_moves portRoom routeRoom slotRoom hPorts rule driver hc hwait hlent hwr hrel
        (fun u hu => hup_to_sg port.val v.ms u.link (hclean port.val u hu).2) hsrv
      have hwr1 : v1.written = none := (movesPerm_preserves_static hq1.moves).2.2.2.trans hwr
      have hv1_ms : v1.ms = v.ms := by
        have h1n := hq1.rel.core.now_eq; have h1nn := hq1.rel.now_nonneg
        rw [← hms_s, ← hc1.1, h1n]; unfold View.ms msOf; omega
      obtain ⟨v2, sent2, hq2⟩ := ih (ports.val - port1.val) (by scalar_tac) s1 after v1 port1 rfl
        (by have hw := hq1.rel.core.written_rel; rw [hwr1] at hw; exact hw) hwr1 hq1.rel (hv1_ms ▸ hc1.2) h1
      exact ⟨v2, sent1 ++ sent2, pollQuietStep_trans hq1 hq2⟩
    · rw [ite_eq_right hlt] at hrun; obtain rfl := Library.ok_inj hrun; exact ⟨v, [], pollQuietStep_refl hrel⟩

/-- Full `Router.poll` refinement from `{ v.at now with written := none }`. -/
theorem poll_moves (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hmodes : PollModeBridge LinkInv opts)
    (hlink : ∀ {R' : Type} {p : Nat} {set : PortSet} {v : View R'} {l : Effect.Places.PLink}, LinkInv p set v l → Link.PlacesLinkStateRel p set v l ∧ l.now.val ≤ v.ms)
    (hLinkClock : ∀ {p : Nat} {set : PortSet} {v : View R} {l : Effect.Places.PLink} (now : Instant), LinkInv p set v l → LinkInv p set (v.at now) l)
    (hpass_snap : ∀ port ks, PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn (hmodes.SnapInv port ks))
    (hpass_backed : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn hmodes.BackedInv)
    (hwait : SendWaitingContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v : View R} {now : Instant}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hrun : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after) :
    PollRun rule portsIn routesIn slotsIn LinkInv s after { v.at now with written := none } ∧
    PortsUpCleanPoll (portsIn after.table.ports) (v.at now).ms := by
  unfold router.Router.poll at hrun
  obtain ⟨s1, hfree, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨sp, hsp, h3⟩ := Library.bind_ok_inv h2; obtain ⟨s3, hl0, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨s4, hl1, hl2⟩ := Library.bind_ok_inv h4
  have hsp_len : (Slice.len sp).val = (portsIn s2.table.ports).length := by
    obtain ⟨sp0, hsp0, hsp0v⟩ := hPorts.all s2.table.ports; obtain rfl := Library.ok_inj (hsp.symm.trans hsp0)
    rw [Slice.len_val, Slice.length, hsp0v]
  let v0 : View R := { v with written := none }
  have hrel0 : CoreViewRel portsIn routesIn slotsIn PollOwnRel { s with is_lent := false } v0 :=
    ⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le, hrel.core.rule_eq,
     hrel.core.id_eq, hrel.core.host_limit, hrel.core.at_hand_lt, hrel.core.queue_rel, rfl⟩
  have hcore1 : CoreViewRel portsIn routesIn slotsIn PollOwnRel s1 v0 :=
    (free_read_preserves portRoom routeRoom slotRoom hSlots PollOwnRel rule (recording driver) hrel0 hfree).2
  have hs1_table : s1.table = s.table := by
    obtain ⟨q', hfr0, _, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule (recording driver)
      { s with is_lent := false } (fun at_ hat => by
        obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
        obtain ⟨q', hgb, _, _, _, _⟩ := queueViewRel_free_read hSlots s.queue at_ (hat ▸ hqrel); exact ⟨q', hgb⟩)
    rw [Library.ok_inj (hfree.symm.trans hfr0)]
  have hready0 := pollWaitingReady_congr (v1 := v) (v2 := v0) rfl rfl (fun _ _ => rfl) rfl hrel.waiting_ready
  have hbase0 := pollSlotsBaseReady_congr (v1 := v) (v2 := v0) rfl rfl (fun _ _ => rfl) rfl hrel.slots_base_ready
  obtain ⟨held2, hsub2, hmeta2, hlimEq2, hlim2, hcore2, hready2, hbase2⟩ :=
    advance_poll_preserves portRoom routeRoom slotRoom hPorts rule driver hRoutes hSlots now rfl hcore1 hready0 hbase0 hadv
  rw [hs1_table] at hmeta2 hlimEq2 hlim2
  have hlinks_at : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn s.table.ports) (v0.at now) := fun p used set hu hat =>
    hLinkClock now (Link.portsLinkRel_of_frame hc hrel.links (fun q => Link.portViewEq_with_written q v none) p used set hu
      (by unfold View.At at hat ⊢; rw [view_at_ports] at hat; exact hat))
  have hnow_ge : v.now.micros.val ≤ (v0.at now).now.micros.val := view_at_now_ge_left v0 now
  have hms_le : msOf v.now ≤ msOf (v0.at now).now := by have hnn := hrel.now_nonneg; unfold msOf; omega
  have hrel2 : PollStateRel portsIn routesIn slotsIn LinkInv s2 { v0.at now with held := held2 } :=
    ⟨hcore2, Link.portsLinkRel_of_frame hc (Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hlinks_at hmeta2)
       (fun q => Link.portViewEq_with_held_sublist q (v0.at now) (by rw [view_at_held]; exact hsub2)),
     by have : (v0.at now).lookups = v.lookups := by unfold View.at; split <;> rfl
        rw [this]; exact hrel.lookups_nodup,
     le_trans hrel.now_nonneg hnow_ge,
     pollPortsV4Unicast_of_ports_eq (view_at_ports v0 now).symm hrel.ports_v4_unicast,
     by rw [hlim2, view_at_told]; exact pollPortLimits_of_limitEq hrel.port_limits hlimEq2 hms_le, hready2, hbase2⟩
  have hv0_at : v0.at now = { v.at now with written := none } := by unfold View.at; split <;> rfl
  have hwr2 : ({ v0.at now with held := held2 } : View R).written = none := by show (v0.at now).written = none; unfold View.at; split <;> rfl
  have hlent2 : s2.is_lent = false := by have hw := hrel2.core.written_rel; rw [hwr2] at hw; exact hw
  obtain ⟨v3_0, _, hq3_0⟩ := poll_loop0_moves portRoom routeRoom slotRoom hPorts rule driver hc hmodes hpass_snap (Slice.len sp)
    ((Slice.len sp).val - (0#usize).val) s2 s3 { v0.at now with held := held2 } 0#usize rfl hlent2 hwr2 hrel2 hl0
  obtain ⟨hup3_0, hready3_0, hzero3_0⟩ := poll_loop0_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver hRoutes hSlots hlink hsp_len hrel2 hq3_0.rel hl0
  have hv3_ms_at : v3_0.ms = (v.at now).ms := by
    show msOf v3_0.now = msOf (v.at now).now; rw [(movesPerm_preserves_static hq3_0.moves).2.2.1]; show msOf (v0.at now).now = _; rw [hv0_at]
  have hc3_at : PortsLinkPred (fun l => PortLinkReady (v.at now).ms l ∧ Link.LinkUpCleanPoll (v.at now).ms l) (portsIn s3.table.ports) :=
    fun p u hu => ⟨hv3_ms_at ▸ hready3_0 p u hu, hv3_ms_at ▸ hup3_0 p u hu⟩
  have hs3_ms : s3.table.now.micros.val.toNat / 1000 = (v.at now).ms := by
    have h1 := hq3_0.rel.core.now_eq; have hnn := hq3_0.rel.now_nonneg; rw [← hv3_ms_at]; unfold View.ms msOf; rw [h1]; omega
  have hms_lt : (v.at now).ms < U64.max - 1 := by
    have hb := (v.at now).now.micros.hBounds; simp only [IScalarTy.numBits] at hb
    have hu : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    unfold View.ms msOf; omega
  have hc4_at := poll_loop1_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s3 s4 0#usize rfl hs3_ms hc3_at hl1
  have hc5_at := poll_loop2_upCleanPoll portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) hms_lt _ s4 after 0#usize rfl (by rw [hc4_at.1]; exact hs3_ms) hc4_at.2 hl2
  refine ⟨?_, portsLinkPred_mono (fun _ h => h.2) hc5_at.2⟩
  have hstep_prep : PollRun rule portsIn routesIn slotsIn LinkInv s s2 { v.at now with written := none } :=
    pollRun_of_quiet fun c => ⟨{ { v0.at now with held := held2 } with coming := c }, [],
      pollStateRel_with_coming hc c hrel2, movesPerm_of_moves ((by rw [hv0_at] : { { { v.at now with written := none } with coming := c } with held := held2 } = { { v0.at now with held := held2 } with coming := c }) ▸ moves_drop_sublist rule _ (by show held2.Sublist (v.at now).held; rw [view_at_held]; exact hsub2)),
      rfl, rfl, fun p => congrArg Prod.fst (recordAt_of_onlyMeta hmeta2 p), fun p => by rw [framesBy_nil, List.append_nil]; exact congrArg Prod.snd (recordAt_of_onlyMeta hmeta2 p)⟩
  refine pollRun_trans hstep_prep fun v2 hwr2' hrel2' =>
    pollRun_trans (pollRun_of_quiet fun c => poll_loop0_moves portRoom routeRoom slotRoom hPorts rule driver hc hmodes hpass_snap (Slice.len sp)
      ((Slice.len sp).val - (0#usize).val) s2 s3 { v2 with coming := c } 0#usize rfl (by have hw := hrel2'.core.written_rel; rw [hwr2'] at hw; exact hw) hwr2' (pollStateRel_with_coming hc c hrel2') hl0) fun v3 hwr3 hrel3 =>
    pollRun_trans (pollRun_of_backed hmodes (poll_loop1_moves portRoom routeRoom slotRoom hPorts rule driver hmodes.backed_contract hSlots hpass_backed hmodes.backed_canArrive (Slice.len sp)
      ((Slice.len sp).val - (0#usize).val) s3 s4 v3 0#usize rfl (by have hw := hrel3.core.written_rel; rw [hwr3.trans hwr2'] at hw; exact hw) (hwr3.trans hwr2')
      (pollStateRel_map_links (fun p u set hu _ hl => hmodes.to_backed_zero p set v3 u.link (hzero3_0 p u hu) hl) hrel3)
      ((by have h1 := hrel3.core.now_eq; have hnn := hrel3.now_nonneg; rw [← hs3_ms, h1]; unfold View.ms msOf; omega : v3.ms = (v.at now).ms) ▸ hc3_at) hl1)) fun v4 hwr4 hrel4 =>
    pollRun_of_quiet fun c => poll_loop2_moves portRoom routeRoom slotRoom hPorts rule driver hc hwait hmodes.upClean_to_sendGuard (Slice.len sp)
      ((Slice.len sp).val - (0#usize).val) s4 after { v4 with coming := c } 0#usize rfl (by have hw := hrel4.core.written_rel; rw [hwr4.trans (hwr3.trans hwr2')] at hw; exact hw) (hwr4.trans (hwr3.trans hwr2')) (pollStateRel_with_coming hc c hrel4)
      ((by have h1 := hrel4.core.now_eq; have hnn := hrel4.now_nonneg; rw [← hs3_ms, ← hc4_at.1, h1]; unfold View.ms msOf; omega : v4.ms = (v.at now).ms) ▸ hc4_at.2) hl2

end Phases

end RouterProofs.Contained.Top
