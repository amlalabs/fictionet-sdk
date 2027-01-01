import RouterProofs.Effect.Router.IndexFrameTable
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_send
import FictionetRouter.Groups.router_Router_send_from_loop
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import FictionetRouter.Groups.router_Router_send_waiting
import FictionetRouter.Groups.router_Router_go
import FictionetRouter.Groups.router_Router_send_made
import FictionetRouter.Groups.router_Router_pass_made
import FictionetRouter.Groups.router_Router_leave
import FictionetRouter.Groups.router_Router_leave_and_tell
import FictionetRouter.Groups.router_Router_pass
import FictionetRouter.Groups.router_Router_fail
import FictionetRouter.Groups.router_Router_end_waits_loop
import FictionetRouter.Groups.router_Router_unanswered
import FictionetRouter.Groups.router_Router_run_timers_loop
import FictionetRouter.Groups.router_Router_receive_frame
import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_take_all_loop
import FictionetRouter.Groups.router_Router_serve
import FictionetRouter.Groups.router_Router_poll_loop0

/-! # Unconditional `Table.index` frame lemmas (poll and send paths)

Continues `IndexFrameTable`: proves that `send_from`, `send_waiting`, `go`,
`pass`, `fail`, `end_waits`, `run_timers`, `take`, `serve`, `poll`, and `send`
all leave `table.index` unchanged. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section RouterIndexFramePoll

variable {Ports RouteStore Slots R D : Type} {MTU : Usize}
  {portRoom : room.Room Ports (interface.Port D)}
  {routeRoom : room.Room RouteStore (Usize × fictionet_net.iface.types.Route)}
  {slotRoom : room.Room Slots (memory.Slot MTU)}
  {rule : rules.Rule R}
  {driver : fictionet_stack.device.Device D}

theorem send_from_loop_index (at_ : Usize) (b allow_fresh : Bool)
    (now : fictionet_stack.time.Instant) (ms : U64) (port : Usize)
    (next_hop : fictionet_core.addresses.Address) :
    ∀ (t : table.Table Ports RouteStore) (q : queue.Queue Slots) (sent : Usize),
      Counted.OkThen
        (router.Router.send_from_loop portRoom routeRoom slotRoom driver t q at_ b allow_fresh now ms port next_hop sent)
        (fun res => res.2.1.index = t.index) := by
  apply router.Router.send_from_loop.fixpoint_induct
    (motive := fun f => ∀ t q sent, Counted.OkThen (f t q sent) (fun res => res.2.1.index = t.index))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih t q sent
    rw [Counted.okThen_iff]; intro res hrun; dsimp only at hrun
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    have hbi := table_port_mut_index hpm
    cases o with
    | none => obtain rfl := Library.ok_inj h3; exact hbi none
    | some _ =>
      obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨piece, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨⟨st, _⟩, _, h9⟩ := Library.bind_ok_inv h8
      simp only [Std.uncurry_apply_pair] at h9
      cases st with
      | Now link =>
        obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
        obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨⟨o1, _⟩, _, h13⟩ := Library.bind_ok_inv h12
        simp only [Std.uncurry_apply_pair] at h13
        cases o1 with
        | none =>
          obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
          obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
          obtain rfl := Library.ok_inj h15; exact hbi _
        | some _ =>
          dsimp only at h13
          split at h13
          · obtain ⟨⟨_, _⟩, _, h14⟩ := Library.bind_ok_inv h13
            simp only [Std.uncurry_apply_pair] at h14
            obtain ⟨⟨_, _⟩, _, h15⟩ := Library.bind_ok_inv h14
            simp only [Std.uncurry_apply_pair] at h15
            obtain ⟨_, _, h16⟩ := Library.bind_ok_inv h15
            obtain ⟨⟨_, _⟩, _, h17⟩ := Library.bind_ok_inv h16
            simp only [Std.uncurry_apply_pair] at h17
            obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17
            obtain ⟨_, _, h19⟩ := Library.bind_ok_inv h18
            split at h19
            · obtain ⟨sent1, _, h20⟩ := Library.bind_ok_inv h19
              obtain ⟨q1, _, h21⟩ := Library.bind_ok_inv h20
              exact ((Counted.okThen_iff _ _).mp (ih _ q1 sent1) res h21).trans (hbi _)
            · obtain rfl := Library.ok_inj h19; exact hbi _
          · obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
            obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
            obtain rfl := Library.ok_inj h15; exact hbi _
      | Later =>
        dsimp only at h9
        cases b with
        | true =>
          simp only [↓reduceIte] at h9
          obtain ⟨b1, _, h10⟩ := Library.bind_ok_inv h9
          split at h10
          · obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
            obtain rfl := Library.ok_inj h11; exact hbi _
          · obtain rfl := Library.ok_inj h10; exact hbi _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          cases allow_fresh with
          | true =>
            simp only [↓reduceIte] at h9
            obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
            obtain ⟨b1, _, h11⟩ := Library.bind_ok_inv h10
            split at h11
            · obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
              obtain rfl := Library.ok_inj h12; exact hbi _
            · obtain rfl := Library.ok_inj h11; exact hbi _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9
            split at h9
            · obtain ⟨b1, _, h10⟩ := Library.bind_ok_inv h9
              split at h10
              · obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
                obtain ⟨b2, _, h12⟩ := Library.bind_ok_inv h11
                split at h12
                · obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12
                  obtain rfl := Library.ok_inj h13; exact hbi _
                · obtain rfl := Library.ok_inj h12; exact hbi _
              · obtain rfl := Library.ok_inj h10; exact hbi _
            · obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
              obtain ⟨b1, _, h11⟩ := Library.bind_ok_inv h10
              split at h11
              · obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
                obtain rfl := Library.ok_inj h12; exact hbi _
              · obtain rfl := Library.ok_inj h11; exact hbi _
      | Never _ =>
        dsimp only at h9
        cases b with
        | true => simp only [↓reduceIte] at h9; obtain rfl := Library.ok_inj h9; exact hbi _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h9
          obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9
          obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10
          obtain ⟨_, _, h12⟩ := Library.bind_ok_inv h11
          split at h12
          · obtain ⟨b1, _, h13⟩ := Library.bind_ok_inv h12
            split at h13
            · obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13
              obtain rfl := Library.ok_inj h14; exact hbi _
            · obtain rfl := Library.ok_inj h13; exact hbi _
          · obtain rfl := Library.ok_inj h12; exact hbi _

theorem send_from_index {s s' : router.Router Ports RouteStore Slots R} {at_ : Usize}
    {held : memory.Held} {allow_fresh : Bool} {sent : router.Sent}
    (h : router.Router.send_from portRoom routeRoom slotRoom rule driver s at_ held allow_fresh = ok (sent, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.send_from at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  cases hhp : held.hop with
  | Host => rw [hhp] at h1; dsimp only at h1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; rfl
  | Port port addr =>
    rw [hhp] at h1; dsimp only at h1
    obtain ⟨⟨a, t1, q1⟩, hsf, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2
    exact (Counted.okThen_iff _ _).mp
      (send_from_loop_index at_ held.is_asked allow_fresh s.table.now ms port addr s.table s.queue held.sent) (a, t1, q1) hsf

theorem send_waiting_for_loop_index (port : Usize) (asked : Bool) :
    ∀ next (s : router.Router Ports RouteStore Slots R) (steps : Usize),
      Counted.OkThen
        (router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule driver next s port asked steps)
        (fun res => res.2.table.index = s.table.index) := by
  apply router.Router.send_waiting_for_loop.fixpoint_induct
    (motive := fun f => ∀ next s steps, Counted.OkThen (f next s steps) (fun res => res.2.table.index = s.table.index))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih next s steps
    rw [Counted.okThen_iff]; intro res hrun; dsimp only at hrun
    cases next with
    | none => obtain rfl := Library.ok_inj hrun; rfl
    | some place =>
      obtain ⟨i, _, h1⟩ := Library.bind_ok_inv hrun
      split at h1
      · obtain ⟨steps1, _, h2⟩ := Library.bind_ok_inv h1
        obtain ⟨sl, _, h3⟩ := Library.bind_ok_inv h2
        split at h3
        · obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3
          exact (Counted.okThen_iff _ _).mp (ih next1 s steps1) res h4
        · obtain ⟨b, _, h4⟩ := Library.bind_ok_inv h3
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h4
            obtain ⟨next1, _, h5⟩ := Library.bind_ok_inv h4
            exact (Counted.okThen_iff _ _).mp (ih next1 s steps1) res h5
          | true =>
            simp only [↓reduceIte] at h4
            obtain ⟨⟨st, s1⟩, hsf, h5⟩ := Library.bind_ok_inv h4
            simp only [Std.uncurry_apply_pair] at h5
            have h1i := send_from_index hsf
            cases st with
            | Ended _ =>
              obtain ⟨⟨next1, s2⟩, hd, h6⟩ := Library.bind_ok_inv h5
              simp only [Std.uncurry_apply_pair] at h6
              exact ((Counted.okThen_iff _ _).mp (ih next1 s2 steps1) res h6).trans
                ((drop_for_index hd).trans h1i)
            | Waits | Ask =>
              obtain ⟨next1, _, h6⟩ := Library.bind_ok_inv h5
              exact ((Counted.okThen_iff _ _).mp (ih next1 s1 steps1) res h6).trans h1i
            | Blocked => obtain rfl := Library.ok_inj h5; exact h1i
      · obtain rfl := Library.ok_inj h1; rfl

theorem send_waiting_for_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    {asked b : Bool}
    (h : router.Router.send_waiting_for portRoom routeRoom slotRoom rule driver s port asked = ok (b, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.send_waiting_for at h
  obtain ⟨next, _, h1⟩ := Library.bind_ok_inv h
  exact (Counted.okThen_iff _ _).mp (send_waiting_for_loop_index port asked next s 0#usize) (b, s') h1

theorem send_waiting_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.send_waiting portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.send_waiting at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  have hti : t.index = s.table.index := by
    cases o with
    | none => obtain rfl := Library.ok_inj ht; exact table_port_mut_index hpm none
    | some _ => obtain rfl := Library.ok_inj ht; exact table_port_mut_index hpm _
  obtain ⟨⟨b, s1⟩, hsw1, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  have h1i := (send_waiting_for_index hsw1).trans hti
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain rfl := Library.ok_inj h3; exact h1i
  | true =>
    simp only [↓reduceIte] at h3
    obtain ⟨⟨_, s2⟩, hsw2, h4⟩ := Library.bind_ok_inv h3
    simp only [Std.uncurry_apply_pair] at h4
    obtain rfl := Library.ok_inj h4
    exact (send_waiting_for_index hsw2).trans h1i

theorem go_index {s s' : router.Router Ports RouteStore Slots R} {held : memory.Held} {at_once : Bool}
    (h : router.Router.go portRoom routeRoom slotRoom rule driver s held at_once = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.go at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases hhp : held.hop with
  | Host =>
    rw [hhp] at h1; dsimp only at h1
    have hi := enter_index h1
    exact hi
  | Port port _ =>
    rw [hhp] at h1; dsimp only at h1
    obtain ⟨trn, _, h2⟩ := Library.bind_ok_inv h1
    cases trn with
    | Now =>
      obtain ⟨⟨st, s1⟩, hsf, h3⟩ := Library.bind_ok_inv h2
      simp only [Std.uncurry_apply_pair] at h3
      have h1i := send_from_index hsf; dsimp only at h1i
      cases st with
      | Ended _ =>
        dsimp only at h3
        split at h3
        · obtain rfl := Library.ok_inj h3; exact h1i
        · obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨t, ht, h5⟩ := Library.bind_ok_inv h4
          obtain rfl := Library.ok_inj h5
          exact (table_count_index ht).trans h1i
      | Waits => exact (enter_index h3).trans h1i
      | Ask =>
        obtain ⟨⟨b, s2⟩, hsw, h4⟩ := Library.bind_ok_inv h3
        simp only [Std.uncurry_apply_pair] at h4
        have h2i := (send_waiting_for_index hsw).trans h1i
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; exact (enter_index h4).trans h2i
        | true =>
          simp only [↓reduceIte] at h4
          obtain ⟨⟨st2, s3⟩, hsf2, h5⟩ := Library.bind_ok_inv h4
          simp only [Std.uncurry_apply_pair] at h5
          have h3i := (send_from_index hsf2).trans h2i
          cases st2 with
          | Ended _ =>
            dsimp only at h5
            split at h5
            · obtain rfl := Library.ok_inj h5; exact h3i
            · obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
              obtain ⟨t, ht, h7⟩ := Library.bind_ok_inv h6
              obtain rfl := Library.ok_inj h7
              exact (table_count_index ht).trans h3i
          | Waits | Ask | Blocked => exact (enter_index h5).trans h3i
      | Blocked => exact (enter_index h3).trans h1i
    | AfterOthers =>
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      have h1i := enter_index he; dsimp only at h1i
      exact (send_waiting_index h3).trans h1i
    | Later =>
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      have h1i := enter_index he; dsimp only at h1i
      exact (may_go_index h3).trans h1i

theorem send_made_index {s s' : router.Router Ports RouteStore Slots R} {at_once : Bool}
    (h : router.Router.send_made portRoom routeRoom slotRoom rule driver s at_once = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.send_made at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  have h1i := judge_index hj; dsimp only at h1i
  cases f with
  | Pass _ => exact (go_index h2).trans h1i
  | Answer _ | Tell _ _ | Drop _ => obtain rfl := Library.ok_inj h2; exact h1i

theorem pass_made_index {s s' : router.Router Ports RouteStore Slots R} {orig : rules.Origin}
    {octets : Slice U8} {at_once : Bool}
    (h : router.Router.pass_made portRoom routeRoom slotRoom rule driver s orig octets at_once = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.pass_made at h
  obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  have hi := send_made_index h2
  exact hi

theorem leave_index {s s' : router.Router Ports RouteStore Slots R} {orig : rules.Origin}
    {held : memory.Held} {at_once : Bool}
    (h : router.Router.leave portRoom routeRoom slotRoom rule driver s orig held at_once = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.leave at h
  obtain ⟨b, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s1, hs1, h2⟩ := Library.bind_ok_inv h1
  have h1i : s1.table.index = s.table.index := by
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1; rfl
    | true => simp only [↓reduceIte] at hs1; exact go_a_hop_index hs1
  exact (go_index h2).trans h1i

theorem leave_and_tell_index {s s' : router.Router Ports RouteStore Slots R} {orig : rules.Origin}
    {held : memory.Held} {better : message.Neighbor} {at_once : Bool}
    (h : router.Router.leave_and_tell portRoom routeRoom slotRoom rule driver s orig held better at_once = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.leave_and_tell at h
  obtain ⟨⟨told, s1, _⟩, hrep, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨s2, hl, h2⟩ := Library.bind_ok_inv h1
  have h2i := (leave_index hl).trans (report_index hrep)
  cases told with
  | none => obtain rfl := Library.ok_inj h2; exact h2i
  | some _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    exact (pass_made_index h3).trans h2i

theorem pass_index {s s' : router.Router Ports RouteStore Slots R} {at_once : Bool}
    (h : router.Router.pass portRoom routeRoom slotRoom rule driver s at_once = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.pass at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  have h1i := judge_index hj
  cases f with
  | Pass _ =>
    obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none => exact (leave_index h3).trans h1i
    | some _ => exact (leave_and_tell_index h3).trans h1i
  | Answer _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
    simp only [Std.uncurry_apply_pair] at h4
    obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
    simp only [Std.uncurry_apply_pair] at h5
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    exact (send_made_index h6).trans h1i
  | Tell _ _ =>
    obtain ⟨t, ht, h3⟩ := Library.bind_ok_inv h2
    obtain ⟨⟨o, s2, _⟩, hrep, h4⟩ := Library.bind_ok_inv h3
    simp only [Std.uncurry_apply_pair] at h4
    have h2i : s2.table.index = s.table.index := (report_index hrep).trans ((table_count_index ht).trans h1i)
    cases o with
    | none => obtain rfl := Library.ok_inj h4; exact h2i
    | some _ =>
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
      exact (pass_made_index h5).trans h2i
  | Drop _ =>
    obtain ⟨t, ht, h3⟩ := Library.bind_ok_inv h2
    obtain rfl := Library.ok_inj h3
    exact (table_count_index ht).trans h1i

theorem fail_index {s s' : router.Router Ports RouteStore Slots R} {place : queue.Place}
    {was_asked : Bool} {next : Option queue.Place}
    (h : router.Router.fail portRoom routeRoom slotRoom rule driver s place was_asked = ok (next, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.fail at h
  obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨t, _, told⟩, ht, h4⟩ := Library.bind_ok_inv h3
  simp only [Std.uncurry_apply_pair] at h4
  have hti : t.index = s.table.index := by
    cases o with
    | none => obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj ht; rfl
    | some _ =>
      dsimp only at ht
      split at ht
      · obtain ⟨⟨_, t1, _⟩, hrep, ht'⟩ := Library.bind_ok_inv ht
        simp only [Std.uncurry_apply_pair] at ht'
        obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj ht'
        exact table_report_index hrep
      · obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj ht; rfl
  obtain ⟨⟨_, s1⟩, hd, h5⟩ := Library.bind_ok_inv h4
  simp only [Std.uncurry_apply_pair] at h5
  have h1i : s1.table.index = s.table.index := (drop_for_index hd).trans hti
  cases told with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact h1i
  | some _ =>
    obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨s2, hpm, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h7
    exact (pass_made_index hpm).trans h1i

theorem end_waits_loop_index (port : Usize) (lost : fictionet_core.addresses.Address) (tell : Bool) :
    ∀ next (s : router.Router Ports RouteStore Slots R) (steps : Usize),
      Counted.OkThen
        (router.Router.end_waits_loop portRoom routeRoom slotRoom rule driver next s port lost tell steps)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.end_waits_loop.fixpoint_induct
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
          split at hs1
          · obtain ⟨b1, _, h6⟩ := Library.bind_ok_inv hs1
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h6
              obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj h7; rfl
            | true =>
              simp only [↓reduceIte] at h6
              obtain ⟨⟨_, s2⟩, hf, h7⟩ := Library.bind_ok_inv h6
              simp only [Std.uncurry_apply_pair] at h7
              obtain ⟨rfl, _⟩ := Library.ok_pair_inj h7; exact fail_index hf
          · obtain ⟨_, _, h6⟩ := Library.bind_ok_inv hs1
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj h6; rfl
        exact ((Counted.okThen_iff _ _).mp (ih next1 s1 steps1) s' h5).trans h1i
      · obtain rfl := Library.ok_inj h1; rfl

theorem end_waits_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    {lost : fictionet_core.addresses.Address} {reason : fictionet_interface_packets.UnreachableReason}
    (h : router.Router.end_waits portRoom routeRoom slotRoom rule driver s port lost reason = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.end_waits at h
  obtain ⟨tell, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨next, _, h2⟩ := Library.bind_ok_inv h1
  exact (Counted.okThen_iff _ _).mp (end_waits_loop_index port lost tell next s 0#usize) s' h2

theorem unanswered_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize} {ms : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    (h : router.Router.unanswered portRoom routeRoom slotRoom rule driver s port ms = ok (o, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.unanswered at h
  obtain ⟨⟨o0, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases o0 with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact table_port_mut_index hpm none
  | some _ =>
    obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact table_port_mut_index hpm _

theorem run_timers_loop_index (ms : U64) (port : Usize) (known6 : Array U128 8#usize) :
    ∀ (s : router.Router Ports RouteStore Slots R),
      Counted.OkThen
        (router.Router.run_timers_loop portRoom routeRoom slotRoom rule driver ms s port known6)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.run_timers_loop.fixpoint_induct
    (motive := fun f => ∀ s, Counted.OkThen (f s) (fun s' => s'.table.index = s.table.index))
  · apply Lean.Order.admissible_pi; intro; apply Counted.okThen_func_admissible
  · intro _ ih s
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    obtain ⟨⟨o, s1⟩, hu, h1⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at h1
    have h1i := unanswered_index hu
    cases o with
    | none => obtain rfl := Library.ok_inj h1; exact h1i
    | some _ =>
      obtain ⟨b, _, h2⟩ := Library.bind_ok_inv h1
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨s2, hew, h3⟩ := Library.bind_ok_inv h2
        exact ((Counted.okThen_iff _ _).mp (ih s2) s' h3).trans ((end_waits_index hew).trans h1i)
      | true =>
        simp only [↓reduceIte] at h2
        obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
        cases b1 with
        | true => simp only [↓reduceIte] at h3; exact ((Counted.okThen_iff _ _).mp (ih s1) s' h3).trans h1i
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h3
          obtain ⟨s2, hew, h4⟩ := Library.bind_ok_inv h3
          exact ((Counted.okThen_iff _ _).mp (ih s2) s' h4).trans ((end_waits_index hew).trans h1i)

theorem run_timers_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.run_timers portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.run_timers at h
  obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨⟨t, known6⟩, ht, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  have hti : t.index = s.table.index := by
    cases o with
    | none => obtain ⟨rfl, _⟩ := Library.ok_pair_inj ht; exact table_port_mut_index hpm none
    | some _ =>
      dsimp only at ht
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv ht
      simp only [Std.uncurry_apply_pair] at h4
      split at h4
      · obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj h5; exact table_port_mut_index hpm _
      · obtain ⟨rfl, _⟩ := Library.ok_pair_inj h4; exact table_port_mut_index hpm _
  exact ((Counted.okThen_iff _ _).mp (run_timers_loop_index ms port known6 { s with table := t }) s' h3).trans hti

theorem receive_frame_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize} {c : router.Came}
    (h : router.Router.receive_frame portRoom routeRoom slotRoom rule driver s port = ok (c, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.receive_frame at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact table_port_mut_index hpm none
  | some _ =>
    obtain ⟨⟨o1, _⟩, _, h3⟩ := Library.bind_ok_inv h2
    simp only [Std.uncurry_apply_pair] at h3
    cases o1 with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact table_port_mut_index hpm _
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
      simp only [Std.uncurry_apply_pair] at h4
      obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4
      simp only [Std.uncurry_apply_pair] at h5
      obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
      simp only [Std.uncurry_apply_pair] at h6
      obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h8; exact table_port_mut_index hpm _

theorem take_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize} {b : Bool}
    (h : router.Router.take portRoom routeRoom slotRoom rule driver s port = ok (b, s')) :
    s'.table.index = s.table.index := by
  unfold router.Router.take at h
  obtain ⟨⟨c, s1⟩, hrf, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  have h1i := receive_frame_index hrf
  cases c with
  | NoFrame => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact h1i
  | Nothing =>
    obtain ⟨s2, hmg, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact (may_go_index hmg).trans h1i
  | Malformed =>
    obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact (table_count_index ht).trans h1i
  | Packet one =>
    cases one with
    | true =>
      simp only [↓reduceIte] at h1
      obtain ⟨s2, hp, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact (pass_index hp).trans h1i
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨bm, _, h2⟩ := Library.bind_ok_inv h1
      cases bm with
      | true =>
        simp only [↓reduceIte] at h2
        obtain ⟨s2, hp, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact (pass_index hp).trans h1i
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨t, ht, h3⟩ := Library.bind_ok_inv h2
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact (table_count_index ht).trans h1i

theorem take_all_loop_index (port most : Usize) :
    ∀ (s : router.Router Ports RouteStore Slots R) (taken : Usize) (has_more : Bool),
      Counted.OkThen
        (router.Router.take_all_loop portRoom routeRoom slotRoom rule driver s port most taken has_more)
        (fun res => res.1.table.index = s.table.index) := by
  apply router.Router.take_all_loop.fixpoint_induct
    (motive := fun f => ∀ s taken has_more, Counted.OkThen (f s taken has_more) (fun res => res.1.table.index = s.table.index))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih s taken has_more
    rw [Counted.okThen_iff]; intro res hrun; dsimp only at hrun
    split at hrun
    · cases has_more with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun; rfl
      | true =>
        simp only [↓reduceIte] at hrun
        obtain ⟨⟨hm1, s1⟩, ht, h1⟩ := Library.bind_ok_inv hrun
        simp only [Std.uncurry_apply_pair] at h1
        obtain ⟨taken1, _, h2⟩ := Library.bind_ok_inv h1
        exact ((Counted.okThen_iff _ _).mp (ih s1 taken1 hm1) res h2).trans (take_index ht)
    · obtain rfl := Library.ok_inj hrun; rfl

theorem take_all_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.take_all portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.take_all at h
  obtain ⟨most, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨s1, _⟩, hta, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  have h1i : s1.table.index = s.table.index :=
    (Counted.okThen_iff _ _).mp (take_all_loop_index port most s 0#usize true) (s1, _) hta
  obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
  simp only [Std.uncurry_apply_pair] at h3
  cases o with
  | none => obtain rfl := Library.ok_inj h3; exact (table_port_mut_index hpm none).trans h1i
  | some _ => obtain rfl := Library.ok_inj h3; exact (table_port_mut_index hpm _).trans h1i

theorem serve_index {s s' : router.Router Ports RouteStore Slots R} {port : Usize}
    (h : router.Router.serve portRoom routeRoom slotRoom rule driver s port = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.serve at h
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h1
  cases o with
  | none => obtain rfl := Library.ok_inj h1; exact table_port_mut_index hpm none
  | some _ =>
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨s1, hsw, h3⟩ := Library.bind_ok_inv h2
    exact (send_own_index h3).trans ((send_waiting_index hsw).trans (table_port_mut_index hpm _))

theorem poll_loop0_index (ports : Usize) :
    ∀ (s : router.Router Ports RouteStore Slots R) (port : Usize),
      Counted.OkThen
        (router.Router.poll_loop0 portRoom routeRoom slotRoom rule driver s ports port)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.poll_loop0.fixpoint_induct
    (motive := fun f => ∀ s port, Counted.OkThen (f s port) (fun s' => s'.table.index = s.table.index))
  · count_curry_admissible; repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih s port
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    split at hrun
    · obtain ⟨s1, hrt, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨p1, _, h2⟩ := Library.bind_ok_inv h1
      exact ((Counted.okThen_iff _ _).mp (ih s1 p1) s' h2).trans (run_timers_index hrt)
    · obtain rfl := Library.ok_inj hrun; rfl

theorem poll_loop1_index (ports : Usize) :
    ∀ (s : router.Router Ports RouteStore Slots R) (port : Usize),
      Counted.OkThen
        (router.Router.poll_loop1 portRoom routeRoom slotRoom rule driver s ports port)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.poll_loop1.fixpoint_induct
    (motive := fun f => ∀ s port, Counted.OkThen (f s port) (fun s' => s'.table.index = s.table.index))
  · count_curry_admissible; repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih s port
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    split at hrun
    · obtain ⟨s1, hta, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨p1, _, h2⟩ := Library.bind_ok_inv h1
      exact ((Counted.okThen_iff _ _).mp (ih s1 p1) s' h2).trans (take_all_index hta)
    · obtain rfl := Library.ok_inj hrun; rfl

theorem poll_loop2_index (ports : Usize) :
    ∀ (s : router.Router Ports RouteStore Slots R) (port : Usize),
      Counted.OkThen
        (router.Router.poll_loop2 portRoom routeRoom slotRoom rule driver s ports port)
        (fun s' => s'.table.index = s.table.index) := by
  apply router.Router.poll_loop2.fixpoint_induct
    (motive := fun f => ∀ s port, Counted.OkThen (f s port) (fun s' => s'.table.index = s.table.index))
  · count_curry_admissible; repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro _ ih s port
    rw [Counted.okThen_iff]; intro s' hrun; dsimp only at hrun
    split at hrun
    · obtain ⟨s1, hsv, h1⟩ := Library.bind_ok_inv hrun
      obtain ⟨p1, _, h2⟩ := Library.bind_ok_inv h1
      exact ((Counted.okThen_iff _ _).mp (ih s1 p1) s' h2).trans (serve_index hsv)
    · obtain rfl := Library.ok_inj hrun; rfl

theorem poll_index {s s' : router.Router Ports RouteStore Slots R} {now : fictionet_stack.time.Instant}
    (h : router.Router.poll portRoom routeRoom slotRoom rule driver s now = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.poll at h
  obtain ⟨s1, hfr, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s2, hadv, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨ports, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨s3, hp0, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨s4, hp1, h5⟩ := Library.bind_ok_inv h4
  have h1i := free_read_index hfr; dsimp only at h1i
  have h2i : s2.table.index = s.table.index := (advance_index hadv).trans h1i
  have h3i : s3.table.index = s.table.index :=
    ((Counted.okThen_iff _ _).mp (poll_loop0_index (Slice.len ports) s2 0#usize) s3 hp0).trans h2i
  have h4i : s4.table.index = s.table.index :=
    ((Counted.okThen_iff _ _).mp (poll_loop1_index (Slice.len ports) s3 0#usize) s4 hp1).trans h3i
  exact ((Counted.okThen_iff _ _).mp (poll_loop2_index (Slice.len ports) s4 0#usize) s' h5).trans h4i

theorem send_index {s s' : router.Router Ports RouteStore Slots R}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule driver s = ok s') :
    s'.table.index = s.table.index := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send at h
  split at h
  · obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h1
    obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none => obtain rfl := Library.ok_inj h3; rfl
    | some _ =>
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
      simp only [Std.uncurry_apply_pair] at h4
      have hi := pass_index h4
      exact hi
  · obtain rfl := Library.ok_inj h; rfl

end RouterIndexFramePoll

end RouterProofs.Effect.Router
