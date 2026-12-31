import RouterProofs.Contained.Top.PollRefusals
import FictionetRouter.Groups.router_Router_poll_loop0
import FictionetRouter.Groups.router_Router_run_timers_loop
import FictionetRouter.Groups.router_Router_unanswered
import FictionetRouter.Groups.router_Router_end_waits_loop
import FictionetRouter.Groups.router_Router_fail
import FictionetRouter.Groups.router_Router_take_all_loop
import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_receive_frame
import FictionetRouter.Groups.router_Router_may_go
import FictionetRouter.Groups.router_Router_pass
import FictionetRouter.Groups.router_Router_pass_made
import FictionetRouter.Groups.router_Router_send_made
import FictionetRouter.Groups.router_Router_leave
import FictionetRouter.Groups.router_Router_leave_and_tell
import FictionetRouter.Groups.router_Router_go
import FictionetRouter.Groups.router_Router_go_a_hop
import FictionetRouter.Groups.router_Router_enter
import FictionetRouter.Groups.router_Router_make_room_loop
import FictionetRouter.Groups.router_Router_report
import FictionetRouter.Groups.router_Router_judge
import FictionetRouter.Groups.router_Router_ask_received
import FictionetRouter.Groups.router_Router_ask_routed
import FictionetRouter.Groups.router_Router_change
import FictionetRouter.Groups.router_Router_drop_changed_loop
import FictionetRouter.Groups.router_Router_advance
import FictionetRouter.Groups.router_Router_free_read
import FictionetRouter.Groups.table_Table_find_expiry_loop
import FictionetRouter.Groups.interface_Used_unanswered_loop

/-! # Post-poll timeliness (`PollInTimeObl`)

Completes refusal monotonicity and post-poll `Link.prepare = none` tracking across
`Router.poll`, then discharges `PollInTimeObl` unconditionally across host packets,
refused ports, waits under one second, bare-IP ports, IPv4 hops, and both
non-tentative and tentative-only IPv6 ports. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

section PollRefusals

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  (hPorts : Keeps portRoom portsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)

include hPorts

private theorem make_room_refusalsMono {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin} {o : Option Usize}
    (hrun : router.Router.make_room portRoom routeRoom slotRoom rule (recording driver) s from_ = ok (o, after)) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hloop : ∀ (k : Nat) (next : Option queue.Place) (t : table.Table Ports Routes) (q : queue.Queue Slots)
      (r : R) (b : Bool) (o0 : Option Usize) (bus : rules.Origin) (steps : Usize)
      {o1 : Option Usize} {t' : table.Table Ports Routes} {q' : queue.Queue Slots} {r' : R} {b' : Bool} {o2 : Option Usize},
      Usize.max - steps.val = k →
      router.Router.make_room_loop portRoom routeRoom slotRoom rule (recording driver) next t q r b o0 bus steps =
        ok (o1, t', q', r', b', o2) →
      PortsRefusalsMono (portsIn t.ports) (portsIn t'.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next t q r b o0 bus steps o1 t' q' r' b' o2 hk h; subst hk
      rw [router.Router.make_room_loop.eq_def] at h
      cases next with
      | none => have h6 := Library.ok_inj h; simp only [Prod.mk.injEq] at h6; rw [h6.2.1]; exact portsRefusalsMono_refl _
      | some _ =>
        dsimp only at h; obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h3; obtain ⟨⟨_, _⟩, hdf, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
            obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
            have h6 := Library.ok_inj h5; simp only [Prod.mk.injEq] at h6; rw [← h6.2.1]
            exact portsRefusalsMono_of_onlyMeta (drop_for_onlyMeta portRoom routeRoom slotRoom hPorts rule driver hdf).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3
            obtain ⟨steps1, hst1, h5⟩ := Library.bind_ok_inv h4
            obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next steps i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
            exact ih (Usize.max - steps1.val) (by scalar_tac) next1 t q r b o0 bus steps1 rfl h5
        · rw [ite_eq_right hlt] at h1; have h6 := Library.ok_inj h1; simp only [Prod.mk.injEq] at h6; rw [h6.2.1]; exact portsRefusalsMono_refl _
  unfold router.Router.make_room at hrun; obtain ⟨⟨o0, q0⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  cases o0 with
  | some _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact portsRefusalsMono_refl _
  | none =>
    dsimp only at h1; obtain ⟨bus, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨nxt, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨_, _, _, _, _, _⟩, hl, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4; exact hloop _ nxt s.table q0 s.rule s.is_lent s.read_by_net bus 0#usize rfl hl

private theorem enter_refusalsMono {s after : router.Router Ports Routes Slots R}
    (hrun : router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.enter at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨o, s1⟩, hmr, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have hm1 := make_room_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hmr
  cases o with
  | none => obtain rfl := Library.ok_inj h2; exact hm1
  | some _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, how, h4⟩ := Library.bind_ok_inv h3
    obtain rfl := Library.ok_inj h4
    exact portsRefusalsMono_trans hm1 (portsRefusalsMono_of_onlyMeta (table_one_waits_onlyMeta portRoom routeRoom hPorts how).1)

private theorem may_go_refusalsMono {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.may_go portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.may_go at hrun
  obtain ⟨_, o, _, _, hpm, hsr, _⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
  rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  cases o with
  | none => obtain rfl := Library.ok_inj hrun; exact (hsr none (fun _ _ h => by cases h)).1
  | some _ => obtain rfl := Library.ok_inj hrun; exact (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)).1

private theorem go_refusalsMono {s after : router.Router Ports Routes Slots R} {held : memory.Held} {atOnce : Bool}
    (hrun : router.Router.go portRoom routeRoom slotRoom rule (recording driver) s held atOnce = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.go at hrun; obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  cases hh : held.hop with
  | Host =>
    rw [hh] at h1; dsimp only at h1
    have h := enter_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h1; exact h
  | Port port _ =>
    rw [hh] at h1; dsimp only at h1
    obtain ⟨turn, _, h2⟩ := Library.bind_ok_inv h1
    cases turn with
    | Now =>
      obtain ⟨⟨s1, self1⟩, hsf, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
      have hm1 := send_from_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hsf
      cases s1 with
      | Ended _ =>
        cases hm : held.is_made with
        | true => simp only [hm, ↓reduceIte] at h3; obtain rfl := Library.ok_inj h3; exact hm1
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨_, hcnt, h5⟩ := Library.bind_ok_inv h4; obtain rfl := Library.ok_inj h5
          exact portsRefusalsMono_trans hm1 (portsRefusalsMono_of_onlyMeta (table_count_onlyMeta portRoom routeRoom hPorts hcnt).1)
      | Waits | Blocked => exact portsRefusalsMono_trans hm1 (enter_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h3)
      | Ask =>
        obtain ⟨⟨b, s2⟩, hsw, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
        have hm2 := portsRefusalsMono_trans hm1 (send_waiting_for_serveRel portRoom routeRoom slotRoom hPorts rule driver hsw).1.1
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; exact portsRefusalsMono_trans hm2 (enter_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h4)
        | true =>
          simp only [↓reduceIte] at h4; obtain ⟨⟨s2r, s3⟩, hsf2, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
          have hm3 := portsRefusalsMono_trans hm2 (send_from_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hsf2)
          cases s2r with
          | Ended _ =>
            cases hm : held.is_made with
            | true => simp only [hm, ↓reduceIte] at h5; obtain rfl := Library.ok_inj h5; exact hm3
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at h5; obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
              obtain ⟨_, hcnt, h7⟩ := Library.bind_ok_inv h6; obtain rfl := Library.ok_inj h7
              exact portsRefusalsMono_trans hm3 (portsRefusalsMono_of_onlyMeta (table_count_onlyMeta portRoom routeRoom hPorts hcnt).1)
          | Waits | Ask | Blocked => exact portsRefusalsMono_trans hm3 (enter_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h5)
    | AfterOthers =>
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      have h1' := enter_refusalsMono portRoom routeRoom slotRoom hPorts rule driver he
      exact portsRefusalsMono_trans h1' (send_waiting_serveRel portRoom routeRoom slotRoom hPorts rule driver h3).1.1
    | Later =>
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      have h1' := enter_refusalsMono portRoom routeRoom slotRoom hPorts rule driver he
      exact portsRefusalsMono_trans h1' (may_go_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h3)

omit hPorts in
private theorem change_table_eq {s after : router.Router Ports Routes Slots R} {flow : flows.Flow}
    {res : core.result.Result Unit rules.Refusal}
    (hrun : router.Router.change portRoom routeRoom slotRoom rule (recording driver) s flow = ok (res, after)) :
    after.table = s.table := by
  unfold router.Router.change at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
  obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5; simp only [uncurry_apply_pair] at h6
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6; rfl

omit hPorts in
private theorem judge_table_eq {s after : router.Router Ports Routes Slots R} {isMade : Bool} {f : table.Fate}
    (hrun : router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade = ok (f, after)) :
    after.table = s.table := by
  have har : ∀ {s0 s1 : router.Router Ports Routes Slots R} {r},
      router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) s0 = ok (r, s1) → s1.table = s0.table := by
    intro s0 s1 r h; unfold router.Router.ask_received at h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨_, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
    cases cf with
    | Break _ => obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; rfl
    | Continue _ =>
      obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
      cases o with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; rfl
      | some _ => dsimp only at h5; have hc := change_table_eq portRoom routeRoom slotRoom rule driver h5; exact hc
  have haro : ∀ {s0 s1 : router.Router Ports Routes Slots R} {hop hop1 r},
      router.Router.ask_routed portRoom routeRoom slotRoom rule (recording driver) s0 hop = ok (r, s1, hop1) → s1.table = s0.table := by
    intro s0 s1 hop hop1 r h; unfold router.Router.ask_routed at h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨_, _, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
    cases cf with
    | Break _ => obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; rfl
    | Continue _ =>
      obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
      cases o with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; rfl
      | some _ =>
        obtain ⟨⟨_, _⟩, hch, h6⟩ := Library.bind_ok_inv h5; simp only [uncurry_apply_pair] at h6
        obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6
        have hc := change_table_eq portRoom routeRoom slotRoom rule driver hch; exact hc
  unfold router.Router.judge at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨r, s1⟩, hrec, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2; have ht1 := har hrec
  cases r with
  | Err _ => obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact ht1
  | Ok _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact ht1
    | some _ =>
      obtain ⟨r1, _, h6⟩ := Library.bind_ok_inv h5
      cases r1 with
      | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6; exact ht1
      | Ok _ =>
        obtain ⟨⟨r2, s2, _⟩, hro, h7⟩ := Library.bind_ok_inv h6; simp only [uncurry_apply_pair] at h7; have ht2 := (haro hro).trans ht1
        cases r2 with
        | Err _ => obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h8; exact ht2
        | Ok _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o1, _, h10⟩ := Library.bind_ok_inv h9
          cases o1 with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h10; exact ht2
          | some _ => obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h11; exact ht2

private theorem send_made_refusalsMono {s after : router.Router Ports Routes Slots R} {atOnce : Bool}
    (hrun : router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s atOnce = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_made at hrun; obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have ht1 : s1.table = s.table := by have h := judge_table_eq portRoom routeRoom slotRoom rule driver hj; exact h
  cases f with
  | Pass _ => rw [← ht1]; exact go_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h2
  | Answer _ | Tell _ _ | Drop _ => obtain rfl := Library.ok_inj h2; rw [ht1]; exact portsRefusalsMono_refl _

private theorem pass_made_refusalsMono {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin}
    {octs : Slice U8} {atOnce : Bool}
    (hrun : router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s from_ octs atOnce = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.pass_made at hrun; obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  have hm := send_made_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h2; exact hm

private theorem leave_refusalsMono {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin}
    {held : memory.Held} {atOnce : Bool}
    (hrun : router.Router.leave portRoom routeRoom slotRoom rule (recording driver) s from_ held atOnce = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hgah : ∀ {s0 s1 : router.Router Ports Routes Slots R},
      router.Router.go_a_hop portRoom routeRoom slotRoom rule (recording driver) s0 from_ held.hop = ok s1 → s1.table = s0.table := by
    intro s0 s1 h; unfold router.Router.go_a_hop at h
    obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h1
    obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    split at h4
    · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; simp only [lift, bind_ok] at h5
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; obtain rfl := Library.ok_inj h6; rfl
    · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; simp only [lift, bind_ok] at h5
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨⟨_, _⟩, _, h9⟩ := Library.bind_ok_inv h8
      simp only [uncurry_apply_pair] at h9; obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; obtain rfl := Library.ok_inj h10; rfl
  unfold router.Router.leave at hrun; obtain ⟨b, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨s1, hs1, h2⟩ := Library.bind_ok_inv h1
  have ht1 : s1.table = s.table := by
    cases b with
    | true => simp only [↓reduceIte] at hs1; exact hgah hs1
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; rfl
  rw [← ht1]; exact go_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h2

private theorem report_refusalsMono {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin}
    {rep : message.Report} {out out' : Array U8 1280#usize} {res : Option Usize}
    (hrun : router.Router.report portRoom routeRoom slotRoom rule (recording driver) s from_ rep out = ok (res, after, out')) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.report at hrun; obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv hrun
  split at h1
  · obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h1; exact portsRefusalsMono_refl _
  · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h3; exact portsRefusalsMono_refl _
    | some _ =>
      obtain ⟨⟨_, _, _⟩, hr, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
      obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h4
      exact portsRefusalsMono_of_onlyMeta (table_report_onlyMeta portRoom routeRoom hPorts hr)

private theorem pass_refusalsMono {s after : router.Router Ports Routes Slots R} {atOnce : Bool}
    (hrun : router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s atOnce = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.pass at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have ht1 : s1.table = s.table := judge_table_eq portRoom routeRoom slotRoom rule driver hj
  rw [← ht1]
  cases f with
  | Pass _ =>
    obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none => exact leave_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h3
    | some _ =>
      unfold router.Router.leave_and_tell at h3
      obtain ⟨⟨told, s2, _⟩, hrep, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
      obtain ⟨s3, hlv, h5⟩ := Library.bind_ok_inv h4
      have hm12 := portsRefusalsMono_trans (report_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hrep)
        (leave_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hlv)
      cases told with
      | none => obtain rfl := Library.ok_inj h5; exact hm12
      | some _ =>
        obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
        exact portsRefusalsMono_trans hm12 (pass_made_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h6)
  | Answer _ =>
    simp only [lift, bind_ok] at h2; obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    have hm := send_made_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h5; exact hm
  | Tell _ _ =>
    obtain ⟨_, hcnt, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨o, s2, _⟩, hrep, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
    have hm12 := portsRefusalsMono_trans
      (portsRefusalsMono_of_onlyMeta (table_count_onlyMeta portRoom routeRoom hPorts hcnt).1)
      (report_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hrep)
    cases o with
    | none => obtain rfl := Library.ok_inj h4; exact hm12
    | some _ =>
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
      exact portsRefusalsMono_trans hm12 (pass_made_refusalsMono portRoom routeRoom slotRoom hPorts rule driver h5)
  | Drop _ =>
    obtain ⟨_, hcnt, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3
    exact portsRefusalsMono_of_onlyMeta (table_count_onlyMeta portRoom routeRoom hPorts hcnt).1

theorem run_timers_refusalsMono {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.run_timers portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hun_dev : ∀ (ms : U64) (u : interface.Used (Recorded D)) r,
      interface.Used.unanswered_loop ms u = ok r → r.2.1 = u.device := by
    intro ms
    apply interface.Used.unanswered_loop.fixpoint_induct (motive := fun f => ∀ u r, f u = ok r → r.2.1 = u.device)
    · exact Loop.answers_admissible1 _
    · intro _ ih u r h; obtain ⟨⟨p, _⟩, _, h1⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h1
      cases p with
      | Taken | Nothing => obtain rfl := Library.ok_inj h1; rfl
      | Up rep =>
        cases rep with
        | Unreachable _ => obtain rfl := Library.ok_inj h1; rfl
        | Packet _ | Address _ | Parameters _ => dsimp only at h1; have h' := ih _ r h1; exact h'
  have hun : ∀ {s0 s1 : router.Router Ports Routes Slots R} {ms o},
      router.Router.unanswered portRoom routeRoom slotRoom rule (recording driver) s0 port ms = ok (o, s1) →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro s0 s1 ms o h; unfold router.Router.unanswered at h
    obtain ⟨_, ou, _, _, hpm, hsr, _⟩ := portsServeRel_of_portMut hPorts routeRoom s0.table port
    rw [hpm, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases ou with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact (hsr none (fun _ _ h0 => by cases h0)).1
    | some u =>
      obtain ⟨⟨_, u1⟩, hu1, hok⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
      unfold interface.Used.unanswered at hu1; obtain ⟨r, hr, hrok⟩ := Library.bind_ok_inv hu1
      have hdev := hun_dev ms u r hr; rcases r with ⟨_, r1, _, _, _, _, _, _, _, _, _⟩
      simp only [uncurry_apply_pair] at hrok; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hrok
      exact (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; dsimp only at hdev ⊢; rw [hdev])).1
  have hfail : ∀ {s0 s1 : router.Router Ports Routes Slots R} {pl wa nxt},
      router.Router.fail portRoom routeRoom slotRoom rule (recording driver) s0 pl wa = ok (nxt, s1) →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro s0 s1 pl wa nxt h; unfold router.Router.fail at h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨⟨t, _, told⟩, htr, h4⟩ := Library.bind_ok_inv h3
    simp only [uncurry_apply_pair] at h4
    have hm0 : PortsRefusalsMono (portsIn s0.table.ports) (portsIn t.ports) := by
      cases o with
      | none => dsimp only at htr; obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj htr; exact portsRefusalsMono_refl _
      | some _ =>
        dsimp only at htr; split at htr
        · obtain ⟨⟨_, _, _⟩, hr, hok⟩ := Library.bind_ok_inv htr; simp only [uncurry_apply_pair] at hok
          obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj hok
          exact portsRefusalsMono_of_onlyMeta (table_report_onlyMeta portRoom routeRoom hPorts hr)
        · obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj htr; exact portsRefusalsMono_refl _
    obtain ⟨⟨_, s2⟩, hdf, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
    have hm1 := portsRefusalsMono_trans hm0 (portsRefusalsMono_of_onlyMeta (drop_for_onlyMeta portRoom routeRoom slotRoom hPorts rule driver hdf).1)
    cases told with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact hm1
    | some _ =>
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; obtain ⟨_, hpm, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h7
      exact portsRefusalsMono_trans hm1 (pass_made_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hpm)
  have hew_loop : ∀ (k : Nat) (next : Option queue.Place) (s0 s1 : router.Router Ports Routes Slots R)
      (lost : fictionet_core.addresses.Address) (wa : Bool) (steps : Usize),
      Usize.max - steps.val = k →
      router.Router.end_waits_loop portRoom routeRoom slotRoom rule (recording driver) next s0 port lost wa steps = ok s1 →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next s0 s1 lost wa steps hk h; subst hk; rw [router.Router.end_waits_loop.eq_def] at h
      cases next with
      | none => obtain rfl := Library.ok_inj h; exact portsRefusalsMono_refl _
      | some _ =>
        dsimp only at h; obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨s2, next1⟩, hp, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
          obtain ⟨steps1, hst1, h5⟩ := Library.bind_ok_inv h4
          obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next steps i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
          have hm1 : PortsRefusalsMono (portsIn s0.table.ports) (portsIn s2.table.ports) := by
            split at hp
            · obtain ⟨b1, _, hp1⟩ := Library.bind_ok_inv hp
              cases b1 with
              | true => simp only [↓reduceIte] at hp1; obtain ⟨⟨_, _⟩, hf, hok⟩ := Library.bind_ok_inv hp1; simp only [uncurry_apply_pair] at hok; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact hfail hf
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hp1; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hp1; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact portsRefusalsMono_refl _
            · obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hp; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact portsRefusalsMono_refl _
          exact portsRefusalsMono_trans hm1 (ih (Usize.max - steps1.val) (by scalar_tac) next1 s2 s1 lost wa steps1 rfl h5)
        · rw [ite_eq_right hlt] at h1; obtain rfl := Library.ok_inj h1; exact portsRefusalsMono_refl _
  have hrt_loop : ∀ (ms : U64) (known6 : Array U128 8#usize) (s0 s1 : router.Router Ports Routes Slots R),
      router.Router.run_timers_loop portRoom routeRoom slotRoom rule (recording driver) ms s0 port known6 = ok s1 →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro ms known6
    apply router.Router.run_timers_loop.fixpoint_induct
      (motive := fun f => ∀ s0 s1, f s0 = ok s1 → PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports))
    · exact Loop.answers_admissible1 _
    · intro f ih s0 s1 h; obtain ⟨⟨o, s2⟩, hu, h1⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h1
      have hm1 := hun hu
      cases o with
      | none => obtain rfl := Library.ok_inj h1; exact hm1
      | some p =>
        obtain ⟨lost, reason⟩ := p
        obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h1
        have hdo_ew : ∀ s3, router.Router.end_waits portRoom routeRoom slotRoom rule (recording driver) s2 port lost reason = ok s3 →
            f s3 = ok s1 → PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
          intro s3 hew h2
          unfold router.Router.end_waits at hew; obtain ⟨wa, _, he1⟩ := Library.bind_ok_inv hew
          obtain ⟨nxt, _, he2⟩ := Library.bind_ok_inv he1
          exact portsRefusalsMono_trans (portsRefusalsMono_trans hm1 (hew_loop _ nxt s2 s3 lost wa 0#usize rfl he2)) (ih s3 s1 h2)
        cases b with
        | true =>
          simp only [↓reduceIte] at h1; obtain ⟨b1, _, h1⟩ := Library.bind_ok_inv h1
          cases b1 with
          | true => simp only [↓reduceIte] at h1; exact portsRefusalsMono_trans hm1 (ih s2 s1 h1)
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨s3, hew, h2⟩ := Library.bind_ok_inv h1; exact hdo_ew s3 hew h2
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨s3, hew, h2⟩ := Library.bind_ok_inv h1; exact hdo_ew s3 hew h2
  unfold router.Router.run_timers at hrun; obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨_, ou, _, _, hpm, hsr, _⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
  rw [hpm, bind_ok] at h1; simp only [uncurry_apply_pair] at h1
  obtain ⟨⟨t1, known6⟩, ht1, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have hm0 : PortsRefusalsMono (portsIn s.table.ports) (portsIn t1.ports) := by
    cases ou with
    | none => dsimp only at ht1; obtain ⟨rfl, _⟩ := Library.ok_pair_inj ht1; exact (hsr none (fun _ _ h0 => by cases h0)).1
    | some _ =>
      dsimp only at ht1
      obtain ⟨⟨_, _⟩, _, ht1⟩ := Library.bind_ok_inv ht1; simp only [uncurry_apply_pair] at ht1
      split at ht1
      · obtain ⟨_, _, ht1⟩ := Library.bind_ok_inv ht1; obtain ⟨rfl, _⟩ := Library.ok_pair_inj ht1
        exact (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)).1
      · obtain ⟨rfl, _⟩ := Library.ok_pair_inj ht1
        exact (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)).1
  exact portsRefusalsMono_trans hm0 (hrt_loop ms known6 { s with table := t1 } after h2)

theorem take_all_refusalsMono {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.take_all portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hrf : ∀ {s0 s1 : router.Router Ports Routes Slots R} {c},
      router.Router.receive_frame portRoom routeRoom slotRoom rule (recording driver) s0 port = ok (c, s1) →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro s0 s1 c h; unfold router.Router.receive_frame at h; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
    obtain ⟨_, ou, _, _, hpm, hsr, _⟩ := portsServeRel_of_portMut hPorts routeRoom s0.table port
    rw [hpm, bind_ok] at h1; simp only [uncurry_apply_pair] at h1
    cases ou with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact (hsr none (fun _ _ h0 => by cases h0)).1
    | some used =>
      obtain ⟨⟨o1, tdev⟩, hdrv, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
      unfold recording at hdrv; dsimp only at hdrv
      obtain ⟨⟨o0, _⟩, _, hdrvOk⟩ := Library.bind_ok_inv hdrv; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hdrvOk
      cases o0 with
      | none =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2
        exact (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)).1
      | some _ =>
        obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
        obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
        obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5
        obtain ⟨t1, hrel, h6⟩ := Library.bind_ok_inv h5; obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h7
        unfold recording at hrel; dsimp only at hrel
        obtain ⟨_, _, hrelOk⟩ := Library.bind_ok_inv hrel; obtain rfl := Library.ok_inj hrelOk
        exact (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)).1
  have htake : ∀ {s0 s1 : router.Router Ports Routes Slots R} {hm},
      router.Router.take portRoom routeRoom slotRoom rule (recording driver) s0 port = ok (hm, s1) →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro s0 s1 hm h; unfold router.Router.take at h
    obtain ⟨⟨c, s2⟩, h1, h2⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h2
    have hm1 := hrf h1
    cases c with
    | NoFrame => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact hm1
    | Nothing =>
      obtain ⟨_, hmg, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
      exact portsRefusalsMono_trans hm1 (may_go_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hmg)
    | Malformed =>
      obtain ⟨_, hcnt, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
      exact portsRefusalsMono_trans hm1 (portsRefusalsMono_of_onlyMeta (table_count_onlyMeta portRoom routeRoom hPorts hcnt).1)
    | Packet b =>
      cases b with
      | true =>
        simp only [↓reduceIte] at h2; obtain ⟨_, hp, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
        exact portsRefusalsMono_trans hm1 (pass_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2; obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h3; obtain ⟨_, hp, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
          exact portsRefusalsMono_trans hm1 (pass_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hp)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, hcnt, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
          exact portsRefusalsMono_trans hm1 (portsRefusalsMono_of_onlyMeta (table_count_onlyMeta portRoom routeRoom hPorts hcnt).1)
  have hloop : ∀ (k : Nat) (s0 s1 : router.Router Ports Routes Slots R) (most taken : Usize) (hm hm' : Bool),
      most.val - taken.val = k →
      router.Router.take_all_loop portRoom routeRoom slotRoom rule (recording driver) s0 port most taken hm = ok (s1, hm') →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s0 s1 most taken hm hm' hk h; subst hk; rw [router.Router.take_all_loop.eq_def] at h
      by_cases hlt : taken < most
      · rw [ite_eq_left hlt] at h
        cases hm with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact portsRefusalsMono_refl _
        | true =>
          simp only [↓reduceIte] at h; obtain ⟨⟨hm1, s2⟩, ht, h1⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at h1
          obtain ⟨taken1, htk, _⟩ := Loop.loopIndex_next taken most hlt; rw [htk, bind_ok] at h1
          exact portsRefusalsMono_trans (htake ht) (ih (most.val - taken1.val) (by scalar_tac) s2 s1 most taken1 hm1 hm' rfl h1)
      · rw [ite_eq_right hlt] at h; obtain ⟨rfl, _⟩ := Library.ok_pair_inj h; exact portsRefusalsMono_refl _
  unfold router.Router.take_all at hrun; obtain ⟨most, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨s1, hm⟩, hl, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have hm1 := hloop _ s s1 most 0#usize true hm rfl hl
  obtain ⟨_, ou, _, _, hpm, hsr, _⟩ := portsServeRel_of_portMut hPorts routeRoom s1.table port
  rw [hpm, bind_ok] at h2; simp only [uncurry_apply_pair] at h2
  cases ou with
  | none => obtain rfl := Library.ok_inj h2; exact portsRefusalsMono_trans hm1 (hsr none (fun _ _ h0 => by cases h0)).1
  | some _ => obtain rfl := Library.ok_inj h2; exact portsRefusalsMono_trans hm1 (hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)).1

theorem poll_loop2_refusals_and_prepare (ports : Usize) :
    ∀ (k : Nat) (s after : router.Router Ports Routes Slots R) (port : Usize),
      ports.val - port.val = k →
      router.Router.poll_loop2 portRoom routeRoom slotRoom rule (recording driver) s ports port = ok after →
      PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) ∧
      after.table.now = s.table.now ∧
      (∀ j, j < port.val → match (portsIn s.table.ports)[j]?, (portsIn after.table.ports)[j]? with
        | some p1, some p2 => match p1.used, p2.used with
            | some u1, some u2 => u2.link = u1.link ∧ u2.device.refusals = u1.device.refusals
            | u1, u2 => u1 = u2
        | p1, p2 => p1 = p2) ∧
      (∀ p, port.val ≤ p → p < ports.val →
        refusalsAt (portsIn after.table.ports) p = refusalsAt (portsIn s.table.ports) p →
        ∀ used', ((portsIn after.table.ports)[p]?).bind (·.used) = some used' →
          ∃ l0 ms, ms.val = after.table.now.micros.val.toNat / 1000 ∧
            linkPrepare l0 ms = ok (none, used'.link) ∧ used'.link.deferred = .Never) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s after port hk hrun; subst hk; rw [router.Router.poll_loop2.eq_def] at hrun
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at hrun
      obtain ⟨s1, hsrv, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨port1, hport1, hport1v⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
      obtain ⟨hsr1, hnow1, hprep1⟩ := serve_serveRel_and_prepare portRoom routeRoom slotRoom hPorts rule driver hsrv
      obtain ⟨hmono2, hnow2, hlt2, hprep2⟩ := ih (ports.val - port1.val) (by scalar_tac) s1 after port1 rfl h1
      refine ⟨portsRefusalsMono_trans hsr1.1 hmono2, hnow2.trans hnow1, fun j hj => ?_, fun p hge hplt heq used' hu' => ?_⟩
      · have m1 := hsr1.2 j (by omega); have m2 := hlt2 j (by omega)
        cases a1 : (portsIn s.table.ports)[j]? with
        | none =>
          cases a2 : (portsIn s1.table.ports)[j]? with
          | none =>
            cases a3 : (portsIn after.table.ports)[j]? with
            | none => rfl
            | some _ => simp only [a2, a3] at m2; cases m2
          | some _ => simp only [a1, a2] at m1; cases m1
        | some p1 =>
          cases a2 : (portsIn s1.table.ports)[j]? with
          | none => simp only [a1, a2] at m1; cases m1
          | some p2 =>
            cases a3 : (portsIn after.table.ports)[j]? with
            | none => simp only [a2, a3] at m2; cases m2
            | some p3 =>
              simp only [a1, a2] at m1; simp only [a2, a3] at m2; dsimp only
              cases u1 : p1.used with
              | none =>
                cases u2 : p2.used with
                | none =>
                  cases u3 : p3.used with
                  | none => rfl
                  | some _ => simp only [u2, u3] at m2; cases m2
                | some _ => simp only [u1, u2] at m1; cases m1
              | some x1 =>
                cases u2 : p2.used with
                | none => simp only [u1, u2] at m1; cases m1
                | some x2 =>
                  cases u3 : p3.used with
                  | none => simp only [u2, u3] at m2; cases m2
                  | some x3 =>
                    simp only [u1, u2] at m1; simp only [u2, u3] at m2; dsimp only
                    exact ⟨m2.1.trans m1.1, m2.2.trans m1.2⟩
      · by_cases hp : p = port.val
        · subst hp
          have m2 := hlt2 port.val (by omega)
          have hsame : ∃ u1, ((portsIn s1.table.ports)[port.val]?).bind (·.used) = some u1 ∧
              used'.link = u1.link ∧ refusalsAt (portsIn after.table.ports) port.val = refusalsAt (portsIn s1.table.ports) port.val := by
            unfold refusalsAt
            cases a1 : (portsIn s1.table.ports)[port.val]? <;> cases a2 : (portsIn after.table.ports)[port.val]? <;>
              simp only [a1, a2] at m2 hu'
            · cases hu'
            · cases m2
            · cases m2
            · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
              cases o1 <;> cases o2 <;> simp only [Option.bind_some] at m2 hu'
              · cases hu'
              · cases m2
              · cases hu'
              · rename_i u1 u2; obtain rfl := Option.some.inj hu'; exact ⟨u1, rfl, m2.1, m2.2⟩
          obtain ⟨u1, hu1, hlinkEq, hrefEq⟩ := hsame
          obtain ⟨l0, ms, hmsv, hlp, hdef⟩ := hprep1 (hrefEq.symm.trans heq) u1 hu1
          exact ⟨l0, ms, by rw [hnow2]; exact hmsv, by rw [hlinkEq]; exact hlp, by rw [hlinkEq]; exact hdef⟩
        · have href1 := portsServeRel_ne_refusals hsr1 hp
          exact hprep2 p (by omega) hplt (heq.trans href1.symm) used' hu'
    · rw [ite_eq_right hlt] at hrun; obtain rfl := Library.ok_inj hrun
      refine ⟨portsRefusalsMono_refl _, rfl, fun j _ => ?_, fun p hge hplt => by scalar_tac⟩
      cases (portsIn s.table.ports)[j]? with
      | none => rfl
      | some pt => cases pt with | mk u => cases u with | none => rfl | some _ => exact ⟨rfl, rfl⟩

theorem poll_loop0_refusalsMono (ports : Usize) :
    ∀ (k : Nat) (s0 s1 : router.Router Ports Routes Slots R) (port : Usize),
      ports.val - port.val = k →
      router.Router.poll_loop0 portRoom routeRoom slotRoom rule (recording driver) s0 ports port = ok s1 →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  intro s0 s1 port hk h; subst hk; rw [router.Router.poll_loop0.eq_def] at h
  by_cases hlt : port < ports
  · rw [ite_eq_left hlt] at h; obtain ⟨s2, hrt, h1⟩ := Library.bind_ok_inv h
    obtain ⟨port1, hport1, _⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
    exact portsRefusalsMono_trans (run_timers_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hrt)
      (ih (ports.val - port1.val) (by scalar_tac) s2 s1 port1 rfl h1)
  · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h; exact portsRefusalsMono_refl _

theorem poll_loop1_refusalsMono (ports : Usize) :
    ∀ (k : Nat) (s0 s1 : router.Router Ports Routes Slots R) (port : Usize),
      ports.val - port.val = k →
      router.Router.poll_loop1 portRoom routeRoom slotRoom rule (recording driver) s0 ports port = ok s1 →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
  intro k; induction k using Nat.strong_induction_on with | _ k ih =>
  intro s0 s1 port hk h; subst hk; rw [router.Router.poll_loop1.eq_def] at h
  by_cases hlt : port < ports
  · rw [ite_eq_left hlt] at h; obtain ⟨s2, hta, h1⟩ := Library.bind_ok_inv h
    obtain ⟨port1, hport1, _⟩ := Loop.loopIndex_next port ports hlt; rw [hport1, bind_ok] at h1
    exact portsRefusalsMono_trans (take_all_refusalsMono portRoom routeRoom slotRoom hPorts rule driver hta)
      (ih (ports.val - port1.val) (by scalar_tac) s2 s1 port1 rfl h1)
  · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h; exact portsRefusalsMono_refl _

/-- Concrete post-poll theorem: across `Router.poll`, device refusals never decrease on
any port, and every active port whose refusal count did not increase finishes with
`Link.prepare` returning `none` at the current millisecond clock. -/
theorem poll_refusals_and_prepare {s after : router.Router Ports Routes Slots R} {now : Instant}
    (hrun : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) ∧
    ∀ (p : Nat) (used : interface.Used (Recorded D)),
      ((portsIn after.table.ports)[p]?).bind (·.used) = some used →
      ¬ (refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p) →
      ∃ l0 ms, ms.val = after.table.now.micros.val.toNat / 1000 ∧
        linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never := by
  have hdc_loop : ∀ (k : Nat) (next : Option queue.Place) (s0 s1 : router.Router Ports Routes Slots R) (steps : Usize),
      Usize.max - steps.val = k →
      router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver) next s0 steps = ok s1 →
      PortsRefusalsMono (portsIn s0.table.ports) (portsIn s1.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next s0 s1 steps hk h; subst hk; rw [router.Router.drop_changed_loop.eq_def] at h
      cases next with
      | none => obtain rfl := Library.ok_inj h; exact portsRefusalsMono_refl _
      | some _ =>
        dsimp only at h; obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨s2, next1⟩, hp, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
          obtain ⟨steps1, hst1, h5⟩ := Library.bind_ok_inv h4
          obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next steps i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
          have hm1 : PortsRefusalsMono (portsIn s0.table.ports) (portsIn s2.table.ports) := by
            cases b with
            | true => simp only [↓reduceIte] at hp; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hp; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact portsRefusalsMono_refl _
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hp; obtain ⟨⟨_, _⟩, hdf, hok⟩ := Library.bind_ok_inv hp; simp only [uncurry_apply_pair] at hok; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hok; exact portsRefusalsMono_of_onlyMeta (drop_for_onlyMeta portRoom routeRoom slotRoom hPorts rule driver hdf).1
          exact portsRefusalsMono_trans hm1 (ih (Usize.max - steps1.val) (by scalar_tac) next1 s2 s1 steps1 rfl h5)
        · rw [ite_eq_right hlt] at h1; obtain rfl := Library.ok_inj h1; exact portsRefusalsMono_refl _
  unfold router.Router.poll at hrun
  obtain ⟨s1, hfree, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨sp, hsp, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨s3, hl0, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨s4, hl1, hl2⟩ := Library.bind_ok_inv h4
  have h1_ports : s1.table.ports = s.table.ports := by
    unfold router.Router.free_read at hfree
    cases hrb : s.read_by_net with
    | none => rw [hrb] at hfree; obtain rfl := Library.ok_inj hfree; rfl
    | some _ => rw [hrb] at hfree; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hfree; obtain rfl := Library.ok_inj hok; rfl
  have hm_adv : PortsRefusalsMono (portsIn s.table.ports) (portsIn s2.table.ports) := by
    rw [← h1_ports]; unfold router.Router.advance at hadv
    obtain ⟨⟨b, t⟩, hta, ha1⟩ := Library.bind_ok_inv hadv; simp only [uncurry_apply_pair] at ha1
    have htp := (Table.advance_frame portRoom routeRoom s1.table now hta).1
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at ha1; obtain rfl := Library.ok_inj ha1; rw [htp]; exact portsRefusalsMono_refl _
    | true =>
      simp only [↓reduceIte] at ha1; obtain ⟨t1, hfe, hdc⟩ := Library.bind_ok_inv ha1
      unfold table.Table.find_expiry at hfe; obtain ⟨_, _, hf1⟩ := Library.bind_ok_inv hfe
      obtain ⟨exp1, _, hf2⟩ := Library.bind_ok_inv hf1; obtain rfl := Library.ok_inj hf2
      unfold router.Router.drop_changed at hdc; obtain ⟨nxt, _, hd1⟩ := Library.bind_ok_inv hdc
      rw [← htp]; exact hdc_loop _ nxt { s1 with table := { t with expiry := exp1 } } s2 0#usize rfl hd1
  obtain ⟨sp0, hsp0, hspv⟩ := hPorts.all s2.table.ports
  obtain rfl := Library.ok_inj (hsp.symm.trans hsp0)
  have hm0 := poll_loop0_refusalsMono portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s2 s3 0#usize rfl hl0
  have hm1 := poll_loop1_refusalsMono portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s3 s4 0#usize rfl hl1
  obtain ⟨hm2, _, _, hprep2⟩ := poll_loop2_refusals_and_prepare portRoom routeRoom slotRoom hPorts rule driver (Slice.len sp) _ s4 after 0#usize rfl hl2
  have hm_pre := portsRefusalsMono_trans (portsRefusalsMono_trans hm_adv hm0) hm1
  have hm_all := portsRefusalsMono_trans hm_pre hm2
  refine ⟨hm_all, fun p used hu hnotlt => ?_⟩
  have hp_lt_after : p < (portsIn after.table.ports).length := by
    cases hget : (portsIn after.table.ports)[p]? with
    | none => rw [hget] at hu; cases hu
    | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
  have hp_lt : p < (Slice.len sp).val := by
    have hlen_sp : (Slice.len sp).val = (portsIn s2.table.ports).length := by rw [Slice.len_val, ← hspv]
    have hlen_eq : (portsIn after.table.ports).length = (portsIn s2.table.ports).length := (portsRefusalsMono_trans (portsRefusalsMono_trans hm0 hm1) hm2).1
    omega
  have hle_pre := refusalsAt_le_of_mono hm_pre p
  have hle_2 := refusalsAt_le_of_mono hm2 p
  exact hprep2 p (Nat.zero_le p) hp_lt (by omega) used hu

end PollRefusals

/-! ## 3. Per-port timeliness bridge and `PollInTimeObl` discharge -/

/-- Per-port link-invariant timeliness bridge connecting `LinkInv` and the
post-poll `Link.prepare = none` fact to `v'.lookups` and waiting packets. -/
structure LinkInTimeBridge {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    (portsIn : Ports → List (interface.Port (Recorded D)))
    (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU))
    (LinkInv : RouterLinkInv)
    (Keep : Nat → PLink → Lookup → Prop) : Prop where
  shrink_lookups :
    ∀ {after : router.Router Ports Routes Slots R} {v' : View R},
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      PortsUpCleanPoll (portsIn after.table.ports) v'.ms →
      ∃ v'', Moves rule v' [] v'' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v'' ∧
        ∀ lk ∈ v''.lookups, ∀ used,
          ((portsIn after.table.ports)[lk.hop.1]?).bind (·.used) = some used →
          (∃ k ∈ v''.held, k.Asked lk.hop) ∨ Keep lk.hop.1 used.link lk
  kept_bare_ip_absent :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {k : Kept} {stop : Octets} {found : rules.Hop} {p : Usize} {ip : fictionet_core.addresses.Address}
      {gone : Nat} {asked : Bool} {used : interface.Used (Recorded D)} {set : PortSet},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      k ∈ v'.held → k.stage = .waits stop found (.Port p ip) gone asked →
      ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used →
      v'.At p.val set → used.link.medium = .Ip →
      ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val) →
      (∃ l0 ms, ms.val = v'.ms ∧ linkPrepare l0 ms = ok (none, used.link)) →
      msOf k.time + 1000 ≤ v'.ms → False
  kept_v4_in_time :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {k : Kept} {stop : Octets} {found : rules.Hop} {p : Usize} {ip : Array U8 4#usize}
      {gone : Nat} {asked : Bool} {used : interface.Used (Recorded D)} {set : PortSet},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      k ∈ v'.held → k.stage = .waits stop found (.Port p (.V4 ip)) gone asked →
      ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used →
      v'.At p.val set → used.link.medium = .Ethernet →
      ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val) →
      (∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never) →
      msOf k.time + 1000 ≤ v'.ms →
      ∃ l ∈ v'.lookups, k.Asked l.hop ∧ v'.ms < l.last + 1000
  kept_v6_non_tentative_in_time :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {k : Kept} {stop : Octets} {found : rules.Hop} {p : Usize} {ip : Array U8 16#usize}
      {gone : Nat} {asked : Bool} {used : interface.Used (Recorded D)} {set : PortSet},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      k ∈ v'.held → k.stage = .waits stop found (.Port p (.V6 ip)) gone asked →
      ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used →
      v'.At p.val set → used.link.medium = .Ethernet →
      ¬ IsIpv6TentativeOnly used.link →
      ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val) →
      (∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never) →
      msOf k.time + 1000 ≤ v'.ms →
      ∃ l ∈ v'.lookups, k.Asked l.hop ∧ v'.ms < l.last + 1000
  kept_v6_tentative_in_time :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {k : Kept} {stop : Octets} {found : rules.Hop} {p : Usize} {ip : Array U8 16#usize}
      {gone : Nat} {asked : Bool} {used : interface.Used (Recorded D)} {set : PortSet},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      k ∈ v'.held → k.stage = .waits stop found (.Port p (.V6 ip)) gone asked →
      ((portsIn after.table.ports)[p.val]?).bind (·.used) = some used →
      v'.At p.val set → IsIpv6TentativeOnly used.link →
      ¬ (refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val) →
      (∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never) →
      msOf k.time + 1000 ≤ v'.ms →
      ∃ l ∈ v'.lookups, k.Asked l.hop ∧ l.hop.2.length = 16 ∧ v'.NoSourceNow6 l.hop.1 ∧ v'.ms < l.last + 3000
  lookup_bare_ip_absent :
    ∀ {v' : View R} {p : Nat} {set : PortSet} {l : PLink} {lk : Lookup},
      LinkInv p set v' l → l.medium = .Ip → lk ∈ v'.lookups → lk.hop.1 ≠ p
  lookup_v4_in_time :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {p : Nat} {set : PortSet} {used : interface.Used (Recorded D)} {lk : Lookup},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      ((portsIn after.table.ports)[p]?).bind (·.used) = some used →
      LinkInv p set v' used.link → used.link.medium = .Ethernet →
      ¬ (refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p) →
      (∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never) →
      (v'.lookups.map Lookup.hop).Nodup →
      lk ∈ v'.lookups → lk.hop.1 = p → lk.hop.2.length = 4 →
      ((∃ k ∈ v'.held, k.Asked lk.hop) ∨ Keep p used.link lk) →
      (∃ own ∈ v'.own p, own.length = 4) → v'.ms < lk.last + 1000
  lookup_v6_non_tentative_in_time :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {p : Nat} {set : PortSet} {used : interface.Used (Recorded D)} {lk : Lookup},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      ((portsIn after.table.ports)[p]?).bind (·.used) = some used →
      LinkInv p set v' used.link → used.link.medium = .Ethernet → ¬ IsIpv6TentativeOnly used.link →
      ¬ (refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p) →
      (∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never) →
      (v'.lookups.map Lookup.hop).Nodup →
      lk ∈ v'.lookups → lk.hop.1 = p → lk.hop.2.length = 16 →
      ((∃ k ∈ v'.held, k.Asked lk.hop) ∨ Keep p used.link lk) →
      (∃ own ∈ v'.own p, own.length = 16) → v'.ms < lk.last + 1000
  lookup_v6_tentative_in_time :
    ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant}
      {p : Nat} {set : PortSet} {used : interface.Used (Recorded D)} {lk : Lookup},
      PollStateRel portsIn routesIn slotsIn LinkInv s v →
      router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after →
      PollStateRel portsIn routesIn slotsIn LinkInv after v' →
      ((portsIn after.table.ports)[p]?).bind (·.used) = some used →
      LinkInv p set v' used.link → IsIpv6TentativeOnly used.link →
      ¬ (refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p) →
      (∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never) →
      (v'.lookups.map Lookup.hop).Nodup →
      lk ∈ v'.lookups → lk.hop.1 = p → lk.hop.2.length = 16 →
      ((∃ k ∈ v'.held, k.Asked lk.hop) ∨ Keep p used.link lk) →
      (∃ own ∈ v'.own p, own.length = 16) → v'.NoSourceNow6 p ∧ v'.ms < lk.last + 3000

private theorem own_mem_at_and_len {R : Type} {v : View R} {p : Nat} {own : Octets}
    (h : own ∈ v.own p) :
    (∃ set, v.At p set) ∧ (own.length = 4 ∨ own.length = 16) := by
  unfold View.own at h
  cases hp : v.ports[p]? with
  | none => rw [hp] at h; cases h
  | some opt =>
    rw [hp] at h
    cases opt with
    | none => cases h
    | some set =>
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp h
      refine ⟨⟨set, hp⟩, ?_⟩
      cases ha : c.address with
      | V4 o => exact Or.inl o.property
      | V6 o => exact Or.inr o.property

private theorem used_of_corePortsRel_at {D : Type} {ps : List (interface.Port D)}
    {vports : List (Option PortSet)} {p : Nat} {set : PortSet}
    (hrel : CorePortsRel PollOwnRel ps vports) (hat : vports[p]? = some (some set)) :
    ∃ used, (ps[p]?).bind (·.used) = some used := by
  have hr := hrel.2 p; rw [hat] at hr
  cases hp : ps[p]? with
  | none => rw [hp] at hr; exact False.elim hr
  | some pt =>
    rw [hp] at hr; dsimp only at hr; cases hpu : pt.used with
    | none => rw [hpu] at hr; exact False.elim hr
    | some used => exact ⟨used, by rw [Option.bind_some, hpu]⟩

private theorem ms_eq_of_now_eq {R : Type} {tnow : Instant} {v : View R}
    (hnow : tnow = v.now) (hnn : 0 ≤ v.now.micros.val) :
    tnow.micros.val.toNat / 1000 = v.ms := by
  subst hnow; unfold View.ms msOf; omega

/-- Discharges `PollInTimeObl` unconditionally from `LinkInTimeBridge`. -/
theorem pollInTime_of_bridge {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)}
    {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv : RouterLinkInv} {Keep : Nat → PLink → Lookup → Prop}
    (hPorts : Keeps portRoom portsIn)
    (hbridge : LinkInTimeBridge portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv Keep) :
    PollInTimeObl portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv := by
  intro s after v v0' now steps came went hrel hcalled _ hrel0' hup0'
  obtain ⟨v', hmv', hrel', hkept_lk⟩ := hbridge.shrink_lookups hrel0' hup0'
  have hrun : router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now = ok after :=
    (Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule (recording driver) s now after).mpr ⟨steps, hcalled⟩
  obtain ⟨_, hprep⟩ := poll_refusals_and_prepare portRoom routeRoom slotRoom hPorts rule driver hrun
  have hms_eq : after.table.now.micros.val.toNat / 1000 = v'.ms :=
    ms_eq_of_now_eq hrel'.core.now_eq hrel'.now_nonneg
  have hms_lt : after.table.now.micros.val.toNat / 1000 < U64.max - 1 := by
    have hb := after.table.now.micros.hBounds
    simp only [IScalarTy.numBits] at hb
    have hu : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
    omega
  refine ⟨v', hmv', hrel', ?_, ?_⟩
  · intro k hk
    obtain ⟨waiting, _, silents, hqrel⟩ := hrel'.core.queue_rel
    rw [hqrel.held_eq] at hk
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have hilt := Queue.chain_lt hqrel.valid.wait_chain i hi
    rw [slotAtKept_of_lt hilt]
    set sl := (slotsIn after.queue.slots)[i]'hilt
    unfold Kept.InTime; dsimp only [slotKept]
    cases hhop : sl.held.hop with
    | Host => trivial
    | Port p ip =>
      by_cases href : refusalsAt (portsIn s.table.ports) p.val < refusalsAt (portsIn after.table.ports) p.val
      · exact Or.inl (decide_eq_true href)
      · by_cases hlt : v'.ms < msOf sl.time + 1000
        · exact Or.inr (Or.inl hlt)
        · refine Or.inr (Or.inr ?_)
          have hge : msOf sl.time + 1000 ≤ v'.ms := Nat.le_of_not_lt hlt
          have hmem : slotKept sl (silents i) ∈ v'.held := by
            rw [hqrel.held_eq]; unfold heldOfChain; rw [← slotAtKept_of_lt (silents := silents) hilt]; exact List.mem_map_of_mem hi
          have hst : (slotKept sl (silents i)).stage =
              .waits (Packets.addrOctets sl.held.stop) sl.held.found (.Port p ip) sl.held.sent.val sl.held.is_asked := by
            simp only [slotKept, hhop]
          obtain ⟨set, hat⟩ := (hrel'.slots_base_ready _ hmem _ _ _ _ _ hst).hop_port_active p ip rfl
          obtain ⟨used, hu⟩ := used_of_corePortsRel_at hrel'.core.ports_rel hat
          obtain ⟨l0, ms, hmsv, hlp, hdef⟩ := hprep p.val used hu href
          have hprep_ms : ∃ l0 ms, ms.val = v'.ms ∧ linkPrepare l0 ms = ok (none, used.link) :=
            ⟨l0, ms, hmsv.trans hms_eq, hlp⟩
          have hprep_full : ∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never :=
            ⟨l0, ms, hmsv.trans hms_eq, hmsv ▸ hms_lt, hlp, hdef⟩
          have hkeq :
              ({ source := sl.origin, made := sl.held.is_made, time := sl.time, octets := slotOctets sl,
                 stage := .waits (Packets.addrOctets sl.held.stop) sl.held.found (.Port p ip) sl.held.sent.val sl.held.is_asked,
                 silent := silents i } : Kept) = slotKept sl (silents i) := by simp only [slotKept, hhop]
          rw [hkeq]
          cases hmed : used.link.medium with
          | Ip => exact False.elim (hbridge.kept_bare_ip_absent hrel hrun hrel' hmem hst hu hat hmed href hprep_ms hge)
          | Ethernet =>
            cases ip with
            | V4 ip4 =>
              obtain ⟨l, hlm, hask, hlt1⟩ := hbridge.kept_v4_in_time hrel hrun hrel' hmem hst hu hat hmed href hprep_full hge
              exact ⟨l, hlm, hask, Or.inl hlt1⟩
            | V6 ip6 =>
              by_cases htent : IsIpv6TentativeOnly used.link
              · obtain ⟨l, hlm, hask, h16, hns, hlt3⟩ :=
                  hbridge.kept_v6_tentative_in_time hrel hrun hrel' hmem hst hu hat htent href hprep_full hge
                exact ⟨l, hlm, hask, Or.inr ⟨h16, hns, hlt3⟩⟩
              · obtain ⟨l, hlm, hask, hlt1⟩ :=
                  hbridge.kept_v6_non_tentative_in_time hrel hrun hrel' hmem hst hu hat hmed htent href hprep_full hge
                exact ⟨l, hlm, hask, Or.inl hlt1⟩
  · intro lk hlk
    unfold Lookup.InTime
    by_cases href : refusalsAt (portsIn s.table.ports) lk.hop.1 < refusalsAt (portsIn after.table.ports) lk.hop.1
    · exact Or.inl (decide_eq_true href)
    · by_cases hlt : v'.ms < lk.last + 1000
      · exact Or.inr (Or.inl hlt)
      · by_cases hnoOwn : ∀ own ∈ v'.own lk.hop.1, own.length ≠ lk.hop.2.length
        · exact Or.inr (Or.inr (Or.inr hnoOwn))
        · obtain ⟨own, hown_mem, hown_len⟩ : ∃ own ∈ v'.own lk.hop.1, own.length = lk.hop.2.length := by
            by_contra hnone; exact hnoOwn fun own hmem heq => hnone ⟨own, hmem, heq⟩
          obtain ⟨⟨set, hat⟩, hlen416⟩ := own_mem_at_and_len hown_mem
          obtain ⟨used, hu⟩ := used_of_corePortsRel_at hrel'.core.ports_rel hat
          have hlinv := hrel'.links lk.hop.1 used set hu hat
          obtain ⟨l0, ms, hmsv, hlp, hdef⟩ := hprep lk.hop.1 used hu href
          have hprep_ms : ∃ l0 ms, ms.val = v'.ms ∧ ms.val < U64.max - 1 ∧ linkPrepare l0 ms = ok (none, used.link) ∧ used.link.deferred = .Never :=
            ⟨l0, ms, hmsv.trans hms_eq, hmsv ▸ hms_lt, hlp, hdef⟩
          have hlk_kept := hkept_lk lk hlk used hu
          cases hmed : used.link.medium with
          | Ip => exact False.elim (hbridge.lookup_bare_ip_absent hlinv hmed hlk rfl)
          | Ethernet =>
            rcases hlen416 with h4 | h16
            · exact Or.inr (Or.inl (hbridge.lookup_v4_in_time hrel hrun hrel' hu hlinv hmed href hprep_ms hrel'.lookups_nodup hlk rfl (hown_len.symm.trans h4) hlk_kept ⟨own, hown_mem, h4⟩))
            · by_cases htent : IsIpv6TentativeOnly used.link
              · obtain ⟨hns, hlt3⟩ := hbridge.lookup_v6_tentative_in_time hrel hrun hrel' hu hlinv htent href hprep_ms hrel'.lookups_nodup hlk rfl (hown_len.symm.trans h16) hlk_kept ⟨own, hown_mem, h16⟩
                exact Or.inr (Or.inr (Or.inl ⟨hown_len.symm.trans h16, hns, hlt3⟩))
              · exact Or.inr (Or.inl (hbridge.lookup_v6_non_tentative_in_time hrel hrun hrel' hu hlinv hmed htent href hprep_ms hrel'.lookups_nodup hlk rfl (hown_len.symm.trans h16) hlk_kept ⟨own, hown_mem, h16⟩))

end RouterProofs.Contained.Top
