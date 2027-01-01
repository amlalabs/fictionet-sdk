import CoreProofs.Lemmas.Counted
import Library
import FictionetRouter.Groups.table_Table_advance
import FictionetRouter.Groups.table_Table_find_expiry_loop
import FictionetRouter.Groups.table_Table_port_mut
import FictionetRouter.Groups.table_Table_set_waiting
import FictionetRouter.Groups.table_Table_one_waits
import FictionetRouter.Groups.table_Table_one_goes
import FictionetRouter.Groups.table_End
import FictionetRouter.Groups.table_Table_may_tell
import FictionetRouter.Groups.table_Table_report
import FictionetRouter.Groups.router_Router_drop_packet
import FictionetRouter.Groups.router_Router_drop_for
import FictionetRouter.Groups.router_Router_drop_changed_loop
import FictionetRouter.Groups.router_Router_empty_loop
import FictionetRouter.Groups.router_Router_set_rule_loop
import FictionetRouter.Groups.router_Router_advance
import FictionetRouter.Groups.router_Router_free_read
import FictionetRouter.Groups.router_Router_set_port
import FictionetRouter.Groups.router_Router_set_ip_addrs
import FictionetRouter.Groups.router_Router_device_mut
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_receive
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_release
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_transmit
import FictionetRouter.Groups.router_Router_change
import FictionetRouter.Groups.router_Router_ask_received
import FictionetRouter.Groups.router_Router_ask_routed
import FictionetRouter.Groups.router_Router_judge
import FictionetRouter.Groups.router_Router_report
import FictionetRouter.Groups.router_Router_may_go
import FictionetRouter.Groups.router_Router_go_a_hop
import FictionetRouter.Groups.router_Router_make_room_loop
import FictionetRouter.Groups.router_Router_enter
import FictionetRouter.Groups.router_Router_send_own_loop

/-! # Unconditional `Table.index` frame lemmas (table and non-poll router ops)

Proves that every `Table` operation other than `Table::prepare_routes` and the
core `Router` helpers leave `table.index` unchanged. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section TableIndexFrame

variable {Ports RouteStore D : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {routeRoom : room.Room RouteStore (Usize × fictionet_net.iface.types.Route)}

theorem table_port_mut_index {t : table.Table Ports RouteStore} {port : Usize}
    {o : Option (interface.Used D)} {back : Option (interface.Used D) → table.Table Ports RouteStore}
    (h : table.Table.port_mut portRoom routeRoom t port = ok (o, back)) :
    ∀ u, (back u).index = t.index := by
  unfold table.Table.port_mut at h
  obtain ⟨⟨s, all_back⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨⟨o', at_back⟩, _, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2
  intro u; rfl

theorem table_advance_index {t t' : table.Table Ports RouteStore} {now : fictionet_stack.time.Instant}
    {b : Bool} (h : table.Table.advance portRoom routeRoom t now = ok (b, t')) :
    t'.index = t.index := by
  unfold table.Table.advance at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4; rfl

theorem table_find_expiry_index {t t' : table.Table Ports RouteStore}
    (h : table.Table.find_expiry portRoom routeRoom t = ok t') :
    t'.index = t.index := by
  unfold table.Table.find_expiry at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain rfl := Library.ok_inj h2; rfl

theorem table_set_waiting_index {t t' : table.Table Ports RouteStore} {orig : rules.Origin}
    {c : Usize} (h : table.Table.set_waiting portRoom routeRoom t orig c = ok t') :
    t'.index = t.index := by
  unfold table.Table.set_waiting at h
  cases orig with
  | Host => obtain rfl := Library.ok_inj h; rfl
  | Port p =>
    obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h1
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact table_port_mut_index hpm none
    | some u => obtain rfl := Library.ok_inj h1; exact table_port_mut_index hpm _

theorem table_one_waits_index {t t' : table.Table Ports RouteStore} {orig : rules.Origin}
    (h : table.Table.one_waits portRoom routeRoom t orig = ok t') :
    t'.index = t.index := by
  unfold table.Table.one_waits at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  exact table_set_waiting_index h2

theorem table_one_goes_index {t t' : table.Table Ports RouteStore} {orig : rules.Origin}
    (h : table.Table.one_goes portRoom routeRoom t orig = ok t') :
    t'.index = t.index := by
  unfold table.Table.one_goes at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  exact table_set_waiting_index h2

theorem table_count_index {t t' : table.Table Ports RouteStore} {orig : rules.Origin}
    {e : table.End} (h : table.Table.count portRoom routeRoom t orig e = ok t') :
    t'.index = t.index := by
  unfold table.Table.count at h
  cases orig with
  | Host => obtain rfl := Library.ok_inj h; rfl
  | Port p =>
    obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h1
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact table_port_mut_index hpm none
    | some u =>
      obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
      obtain rfl := Library.ok_inj h3
      exact table_port_mut_index hpm _

theorem table_may_tell_index {t t' : table.Table Ports RouteStore} {orig : rules.Origin}
    {b : Bool} (h : table.Table.may_tell portRoom routeRoom t orig = ok (b, t')) :
    t'.index = t.index := by
  unfold table.Table.may_tell at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  cases orig with
  | Host =>
    obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; rfl
  | Port p =>
    obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact table_port_mut_index hpm none
    | some u =>
      obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
      simp only [Std.uncurry_apply_pair] at h3
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact table_port_mut_index hpm _

theorem table_report_index {t t' : table.Table Ports RouteStore} {orig : rules.Origin}
    {seen : header.Seen} {rep : message.Report} {most : Usize} {out out' : Array U8 1280#usize}
    {o : Option Usize} (h : table.Table.report portRoom routeRoom t orig seen rep most out = ok (o, t', out')) :
    t'.index = t.index := by
  unfold table.Table.report at h
  obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h1; rfl
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨w, _, h2⟩ := Library.bind_ok_inv h1
    cases w with
    | NoRoute | Never => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h2; rfl
    | Hop hop =>
      obtain ⟨os, _, h3⟩ := Library.bind_ok_inv h2
      cases os with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h3; rfl
      | some _ =>
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
        obtain ⟨⟨b1, t1⟩, hmt, h5⟩ := Library.bind_ok_inv h4
        simp only [Std.uncurry_apply_pair] at h5
        have h1i := table_may_tell_index hmt
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; exact h1i
        | true =>
          simp only [↓reduceIte] at h5
          obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨⟨o1, _⟩, _, h7⟩ := Library.bind_ok_inv h6
          simp only [Std.uncurry_apply_pair] at h7
          cases o1 with
          | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h7; exact h1i
          | some _ =>
            dsimp only at h7
            split at h7 <;> (obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h7; exact h1i)

end TableIndexFrame

section RouterIndexFrameBase

variable {Ports RouteStore Slots R D : Type} {MTU : Usize}
  {portRoom : room.Room Ports (interface.Port D)}
  {routeRoom : room.Room RouteStore (Usize × fictionet_net.iface.types.Route)}
  {slotRoom : room.Room Slots (memory.Slot MTU)}
  {rule : rules.Rule R}
  {driver : fictionet_stack.device.Device D}

theorem drop_packet_index {s s' : router.Router Ports RouteStore Slots R} {place : queue.Place}
    {o : Option queue.Place}
    (h : router.Router.drop_packet portRoom routeRoom slotRoom rule driver s place = ok (o, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.drop_packet at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
  exact table_one_goes_index ht

theorem drop_for_index {s s' : router.Router Ports RouteStore Slots R} {place : queue.Place}
    {e : table.End} {o : Option queue.Place}
    (h : router.Router.drop_for portRoom routeRoom slotRoom rule driver s place e = ok (o, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.drop_for at h
  obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  have hti : t.index = s.table.index := by
    split at ht
    · obtain rfl := Library.ok_inj ht; rfl
    · exact table_count_index ht
  exact (drop_packet_index h2).trans hti

theorem drop_changed_loop_index :
    ∀ next (s : router.Router Ports RouteStore Slots R) steps,
      Counted.OkThen
        (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule driver next s steps)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.drop_changed_loop.fixpoint_induct
    (motive := fun f => ∀ next s steps, Counted.OkThen (f next s steps) (fun s' => s'.table.index = s.table.index))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih next s steps
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    cases next with
    | none => obtain rfl := Library.ok_inj hrun; rfl
    | some place =>
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv hrun
      split at h1
      · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨⟨s1, next1⟩, hs1, h4⟩ := Library.bind_ok_inv h3
        simp only [Std.uncurry_apply_pair] at h4
        obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
        have h1i : s1.table.index = s.table.index := by
          cases b with
          | true =>
            simp only [↓reduceIte] at hs1
            obtain ⟨_, _, h6⟩ := Library.bind_ok_inv hs1
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6; rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            obtain ⟨⟨_, s2⟩, hd, h6⟩ := Library.bind_ok_inv hs1
            simp only [Std.uncurry_apply_pair] at h6
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6; exact drop_for_index hd
        exact ((Counted.okThen_iff _ _).mp (ih next1 s1 steps1) s' h5).trans h1i
      · obtain rfl := Library.ok_inj h1; rfl

theorem drop_changed_index {s s' : router.Router Ports RouteStore Slots R}
    (h : router.Router.drop_changed portRoom routeRoom slotRoom rule driver s = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.drop_changed at h
  obtain ⟨next, _, h1⟩ := Library.bind_ok_inv h
  exact (Counted.okThen_iff _ _).mp (drop_changed_loop_index next s 0#usize) s' h1

theorem empty_loop_index (port : Usize) :
    ∀ next (s : router.Router Ports RouteStore Slots R) steps,
      Counted.OkThen
        (router.Router.empty_loop portRoom routeRoom slotRoom rule driver next s port steps)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.empty_loop.fixpoint_induct
    (motive := fun f => ∀ next s steps, Counted.OkThen (f next s steps) (fun s' => s'.table.index = s.table.index))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih next s steps
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    cases next with
    | none => obtain rfl := Library.ok_inj hrun; rfl
    | some place =>
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv hrun
      split at h1
      · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨⟨s1, next1⟩, hs1, h4⟩ := Library.bind_ok_inv h3
        simp only [Std.uncurry_apply_pair] at h4
        obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
        have h1i : s1.table.index = s.table.index := by
          cases b with
          | true =>
            simp only [↓reduceIte] at hs1
            obtain ⟨⟨_, s2⟩, hd, h6⟩ := Library.bind_ok_inv hs1
            simp only [Std.uncurry_apply_pair] at h6
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6; exact drop_for_index hd
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1
            obtain ⟨b1, _, h6⟩ := Library.bind_ok_inv hs1
            cases b1 with
            | true =>
              simp only [↓reduceIte] at h6
              obtain ⟨⟨_, s2⟩, hd, h7⟩ := Library.bind_ok_inv h6
              simp only [Std.uncurry_apply_pair] at h7
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj h7; exact drop_for_index hd
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h6
              obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj h7; rfl
        exact ((Counted.okThen_iff _ _).mp (ih next1 s1 steps1) s' h5).trans h1i
      · obtain rfl := Library.ok_inj h1; rfl

theorem empty_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.empty portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.empty at h
  obtain ⟨next, _, h1⟩ := Library.bind_ok_inv h
  exact (Counted.okThen_iff _ _).mp (empty_loop_index port next s 0#usize) s' h1

theorem set_rule_loop_index :
    ∀ next (s : router.Router Ports RouteStore Slots R) steps,
      Counted.OkThen
        (router.Router.set_rule_loop portRoom routeRoom slotRoom rule driver next s steps)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.set_rule_loop.fixpoint_induct
    (motive := fun f => ∀ next s steps, Counted.OkThen (f next s steps) (fun s' => s'.table.index = s.table.index))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih next s steps
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    cases next with
    | none => obtain rfl := Library.ok_inj hrun; rfl
    | some place =>
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv hrun
      split at h1
      · obtain ⟨⟨next1, s1⟩, hd, h2⟩ := Library.bind_ok_inv h1
        simp only [Std.uncurry_apply_pair] at h2
        obtain ⟨steps1, _, h3⟩ := Library.bind_ok_inv h2
        exact ((Counted.okThen_iff _ _).mp (ih next1 s1 steps1) s' h3).trans (drop_for_index hd)
      · obtain rfl := Library.ok_inj h1; rfl

theorem set_rule_index {s s' : router.Router Ports RouteStore Slots R} {program : R}
    (h : router.Router.set_rule portRoom routeRoom slotRoom rule driver s program = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.set_rule at h
  obtain ⟨next, _, h1⟩ := Library.bind_ok_inv h
  exact (Counted.okThen_iff _ _).mp (set_rule_loop_index next { s with rule := program } 0#usize) s' h1

theorem advance_index {s s' : router.Router Ports RouteStore Slots R} {now : fictionet_stack.time.Instant}
    (h : router.Router.advance portRoom routeRoom slotRoom rule driver s now = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.advance at h
  obtain ⟨⟨b, t⟩, hadv, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  have hti := table_advance_index hadv
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain rfl := Library.ok_inj h1; exact hti
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨t1, hfe, h2⟩ := Library.bind_ok_inv h1
    exact (drop_changed_index h2).trans ((table_find_expiry_index hfe).trans hti)

theorem free_read_index {s s' : router.Router Ports RouteStore Slots R}
    (h : router.Router.free_read portRoom routeRoom slotRoom rule driver s = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.free_read at h
  cases hrb : s.read_by_net with
  | none => rw [hrb] at h; dsimp only at h; obtain rfl := Library.ok_inj h; rfl
  | some _ =>
    rw [hrb] at h; dsimp only at h
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
    obtain rfl := Library.ok_inj h1; rfl

theorem set_port_index {s s' : router.Router Ports RouteStore Slots R} {p : Usize}
    {port : interface.Port D} {res : core.result.Result Unit fictionet_router.Error}
    (h : router.Router.set_port portRoom routeRoom slotRoom rule driver s p port = ok (res, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.set_port at h
  obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv h
  dsimp only at h1
  split at h1
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; rfl
  · obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; rfl
    | true =>
      simp only [↓reduceIte] at h2
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
      simp only [Std.uncurry_apply_pair] at h4
      obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
      simp only [Std.uncurry_apply_pair] at h5
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨s2, hd, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h7
      have h2i := drop_changed_index hd
      have h1i : s1.table.index = s.table.index := empty_index he
      exact h2i.trans h1i

theorem set_ip_addrs_index {s s' : router.Router Ports RouteStore Slots R} {p : Usize}
    {addrs : Slice fictionet_core.addresses.Cidr} {res : core.result.Result Unit fictionet_router.Error}
    (h : router.Router.set_ip_addrs portRoom routeRoom slotRoom rule driver s p addrs = ok (res, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.set_ip_addrs at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact table_port_mut_index hpm none
  | some _ =>
    obtain ⟨⟨b, _⟩, _, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact table_port_mut_index hpm _
    | true =>
      simp only [↓reduceIte] at h3
      obtain ⟨s1, hd, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
      exact (drop_changed_index hd).trans (table_port_mut_index hpm _)

theorem device_mut_index {s : router.Router Ports RouteStore Slots R} {p : Usize}
    {o : Option D} {back : Option D → router.Router Ports RouteStore Slots R}
    (h : router.Router.device_mut portRoom routeRoom slotRoom rule driver s p = ok (o, back)) :
    ∀ d, (back d).table.index = s.table.index := by
  unfold router.Router.device_mut at h
  obtain ⟨⟨o1, pback⟩, hpm, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1
    intro d; exact table_port_mut_index hpm none
  | some _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1
    intro d
    cases d with
    | none => exact table_port_mut_index hpm _
    | some _ => exact table_port_mut_index hpm _

theorem receive_index {s s' : router.Router Ports RouteStore Slots R} {now : fictionet_stack.time.Instant}
    {o : Option (Slice U8)}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule driver s now = ok (o, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.receive at h
  obtain ⟨s1, hfr, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨op, _, h3⟩ := Library.bind_ok_inv h2
  have h1i := free_read_index hfr
  have h2i : s2.table.index = s.table.index := (advance_index hadv).trans h1i
  cases op with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact h2i
  | some _ =>
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨t, ht, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
    simp only [Std.uncurry_apply_pair] at h6
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h8
    exact (table_one_goes_index ht).trans h2i

theorem release_index {s s' : router.Router Ports RouteStore Slots R}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.release portRoom routeRoom slotRoom rule driver s = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.release at h
  exact free_read_index h

theorem transmit_index {s : router.Router Ports RouteStore Slots R} {now : fictionet_stack.time.Instant}
    {len : Usize} {o : Option (Slice U8)} {back : Option (Slice U8) → router.Router Ports RouteStore Slots R}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule driver s now len = ok (o, back)) :
    ∀ x, (back x).table.index = s.table.index := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit at h
  obtain ⟨s1, hadv, h1⟩ := Library.bind_ok_inv h
  have h1i : s1.table.index = s.table.index := advance_index hadv
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  split at h3
  · obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
    simp only [Std.uncurry_apply_pair] at h4
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
    simp only [Std.uncurry_apply_pair] at h6
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6
    intro x; cases x <;> exact h1i
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
    intro _; exact h1i

theorem change_index {s s' : router.Router Ports RouteStore Slots R} {flow : flows.Flow}
    {r : core.result.Result Unit rules.Refusal}
    (h : router.Router.change portRoom routeRoom slotRoom rule driver s flow = ok (r, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.change at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
  simp only [Std.uncurry_apply_pair] at h5
  obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
  simp only [Std.uncurry_apply_pair] at h6
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6; rfl

theorem ask_received_index {s s' : router.Router Ports RouteStore Slots R}
    {r : core.result.Result Unit rules.Refusal}
    (h : router.Router.ask_received portRoom routeRoom slotRoom rule driver s = ok (r, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.ask_received at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break _ =>
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; rfl
  | Continue _ =>
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; rfl
    | some _ => dsimp only at h5; have := change_index h5; exact this

theorem ask_routed_index {s s' : router.Router Ports RouteStore Slots R} {hop hop' : rules.Hop}
    {r : core.result.Result Unit rules.Refusal}
    (h : router.Router.ask_routed portRoom routeRoom slotRoom rule driver s hop = ok (r, s', hop')) :
    s'.table.index = s.table.index := by
  unfold router.Router.ask_routed at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _, _, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break _ =>
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; rfl
  | Continue _ =>
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; rfl
    | some _ =>
      dsimp only at h5
      obtain ⟨⟨_, s1⟩, hc, h6⟩ := Library.bind_ok_inv h5
      simp only [Std.uncurry_apply_pair] at h6
      obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6; have := change_index hc; exact this

theorem judge_index {s s' : router.Router Ports RouteStore Slots R} {is_made : Bool} {f : table.Fate}
    (h : router.Router.judge portRoom routeRoom slotRoom rule driver s is_made = ok (f, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.judge at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨r, s1⟩, har, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  have h1i := ask_received_index har
  cases r with
  | Err _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact h1i
  | Ok _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact h1i
    | some _ =>
      obtain ⟨r1, _, h6⟩ := Library.bind_ok_inv h5
      cases r1 with
      | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6; exact h1i
      | Ok _ =>
        obtain ⟨⟨r2, s2, _⟩, ha2, h7⟩ := Library.bind_ok_inv h6
        simp only [Std.uncurry_apply_pair] at h7
        have h2i := (ask_routed_index ha2).trans h1i
        cases r2 with
        | Err _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj h8; exact h2i
        | Ok _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
          obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o1, _, h10⟩ := Library.bind_ok_inv h9
          cases o1 with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h10; exact h2i
          | some _ =>
            obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj h11; exact h2i

theorem report_index {s s' : router.Router Ports RouteStore Slots R} {orig : rules.Origin}
    {rep : message.Report} {out out' : Array U8 1280#usize} {o : Option Usize}
    (h : router.Router.report portRoom routeRoom slotRoom rule driver s orig rep out = ok (o, s', out')) :
    s'.table.index = s.table.index := by
  unfold router.Router.report at h
  obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv h
  split at h1
  · obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h1; rfl
  · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨o0, _, h3⟩ := Library.bind_ok_inv h2
    cases o0 with
    | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h3; rfl
    | some _ =>
      obtain ⟨⟨_, t, _⟩, hrep, h4⟩ := Library.bind_ok_inv h3
      simp only [Std.uncurry_apply_pair] at h4
      obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h4
      exact table_report_index hrep

theorem may_go_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.may_go portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.may_go at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases o with
  | none => obtain rfl := Library.ok_inj h1; exact table_port_mut_index hpm none
  | some _ => obtain rfl := Library.ok_inj h1; exact table_port_mut_index hpm _

theorem go_a_hop_index {s s' : router.Router Ports RouteStore Slots R} {orig : rules.Origin}
    {hop : rules.Hop}
    (h : router.Router.go_a_hop portRoom routeRoom slotRoom rule driver s orig hop = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.go_a_hop at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨i1, _, h4⟩ := Library.bind_ok_inv h3
  split at h4
  · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    obtain rfl := Library.ok_inj h7; rfl
  · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
    obtain ⟨⟨_, _⟩, _, h10⟩ := Library.bind_ok_inv h9
    simp only [Std.uncurry_apply_pair] at h10
    obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
    obtain rfl := Library.ok_inj h11; rfl

theorem make_room_loop_index (t : table.Table Ports RouteStore) (q : queue.Queue Slots)
    (r : R) (b : Bool) (o : Option Usize) (busiest : rules.Origin) :
    ∀ next (steps : Usize),
      Counted.OkThen
        (router.Router.make_room_loop portRoom routeRoom slotRoom rule driver next t q r b o busiest steps)
        (fun res => res.2.1.index = t.index) := by
  apply router.Router.make_room_loop.fixpoint_induct
    (motive := fun f => ∀ next steps, Counted.OkThen (f next steps) (fun res => res.2.1.index = t.index))
  · count_curry_admissible; repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih next steps
    rw [Counted.okThen_iff]; intro res hrun; dsimp only at hrun
    cases next with
    | none => obtain rfl := Library.ok_inj hrun; rfl
    | some place =>
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv hrun
      split at h1
      · obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h3
          obtain ⟨⟨_, s1⟩, hd, h4⟩ := Library.bind_ok_inv h3
          simp only [Std.uncurry_apply_pair] at h4
          obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
          simp only [Std.uncurry_apply_pair] at h5
          obtain rfl := Library.ok_inj h5; exact drop_for_index hd
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨steps1, _, h5⟩ := Library.bind_ok_inv h4
          exact (Counted.okThen_iff _ _).mp (ih next1 steps1) res h5
      · obtain rfl := Library.ok_inj h1; rfl

theorem make_room_index {s s' : router.Router Ports RouteStore Slots R} {orig : rules.Origin}
    {o : Option Usize}
    (h : router.Router.make_room portRoom routeRoom slotRoom rule driver s orig = ok (o, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.make_room at h
  obtain ⟨⟨o0, q⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases o0 with
  | some _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; rfl
  | none =>
    obtain ⟨busiest, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨next, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨_, _, _, _, _, _⟩, hmr, h4⟩ := Library.bind_ok_inv h3
    simp only [Std.uncurry_apply_pair] at h4
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
    exact (Counted.okThen_iff _ _).mp
      (make_room_loop_index s.table q s.rule s.is_lent s.read_by_net busiest next 0#usize) _ hmr

theorem enter_index {s s' : router.Router Ports RouteStore Slots R}
    (h : router.Router.enter portRoom routeRoom slotRoom rule driver s = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.enter at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, s1⟩, hmr, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  have h1i := make_room_index hmr
  cases o with
  | none => obtain rfl := Library.ok_inj h2; exact h1i
  | some _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨t, ht, h4⟩ := Library.bind_ok_inv h3
    obtain rfl := Library.ok_inj h4
    exact (table_one_waits_index ht).trans h1i

theorem send_own_loop_index {back : Option (interface.Used D) → table.Table Ports RouteStore}
    {idx : order.RouteIndex} (hback : ∀ u, (back u).index = idx)
    (ms : U64) (now : fictionet_stack.time.Instant) :
    ∀ used, Counted.OkThen
      (router.Router.send_own_loop driver back ms now used)
      (fun t => t.index = idx) := by
  apply router.Router.send_own_loop.fixpoint_induct
    (motive := fun f => ∀ used, Counted.OkThen (f used) (fun t => t.index = idx))
  · apply Lean.Order.admissible_pi; intro; apply Counted.okThen_func_admissible
  · intro _ ih used
    rw [Counted.okThen_iff]; intro t hrun; dsimp only at hrun
    obtain ⟨⟨o, _⟩, _, h1⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at h1
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact hback _
    | some _ =>
      obtain ⟨⟨o1, _⟩, _, h2⟩ := Library.bind_ok_inv h1
      simp only [Std.uncurry_apply_pair] at h2
      cases o1 with
      | none =>
        obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
        obtain rfl := Library.ok_inj h3; exact hback _
      | some _ =>
        dsimp only at h2
        split at h2
        · obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
          simp only [Std.uncurry_apply_pair] at h3
          obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
          simp only [Std.uncurry_apply_pair] at h4
          obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
          exact (Counted.okThen_iff _ _).mp (ih _) t h5
        · obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
          obtain rfl := Library.ok_inj h3; exact hback _

theorem send_own_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.send_own portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.send_own at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  cases o with
  | none => obtain rfl := Library.ok_inj h2; exact table_port_mut_index hpm none
  | some u =>
    obtain ⟨t, ht, h3⟩ := Library.bind_ok_inv h2
    obtain rfl := Library.ok_inj h3
    exact (Counted.okThen_iff _ _).mp
      (send_own_loop_index (table_port_mut_index hpm) ms s.table.now u) t ht

end RouterIndexFrameBase

end RouterProofs.Effect.Router
