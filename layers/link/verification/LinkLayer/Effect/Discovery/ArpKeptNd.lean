import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Top.Deps.Now
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Nd.SetDest

/-! # Neighbor Discovery's timers and cache changes keep the ARP table and a ready link

`apply6`, `confirm6`, `sending6`, the timers, `resolve6` and the prune. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerReady
open LinkLayerNdCore (LinkStateFields linkOfFields)

set_option autoImplicit false

namespace LinkLayerArp

/-! ## Public ND mutators (`discovery.Link.*`) -/

theorem give_up_place_step_kept {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) : StepKept s s' := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | resolving _ _ capacity queue => exact queue_up_step_kept queue fun _ => up_capacity_places capacity
  | idle => exact .kept rfl

theorem apply6_step_kept {s s' : ArrayLink} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now address after1 actions confirmed = ok s') :
    StepKept s s' := by
  have routersKept {s1 : ArrayLink}
      (routers : LinkEffect.Apply6Routers Mem s address actions.routers s1) :
      StepKept s s1 := by
    cases routers with
    | keep => exact StepKept.refl s
    | remove _ run => exact remove_router_step_kept run
  have evictionKept {before after : ArrayLink} {fresh : Bool} {row : nd.Neighbour6}
      (eviction : LinkEffect.Apply6Evict Mem before fresh row after) :
      StepKept before after := by
    cases eviction with
    | keep => exact StepKept.refl before
    | note _ _ giveUp note =>
      exact (give_up_place_step_kept giveUp).trans (note_ns_evicted_step_kept note)
  cases (LinkEffect.apply6_effect Mem s now address after1 actions confirmed s').mp h with
  | unreachable routers _ fail =>
    exact (routersKept routers).trans (fail_resolution6_step_kept fail)
  | kept settle rest =>
    have routerStep := routersKept settle.routers
    cases rest with
    | absent _ | full _ _ _ | exhaustedFresh | exhaustedUpdate => exact routerStep
    | forget _ _ _ note _ _ =>
      have resetKept := note_ns_evicted_step_kept note
      exact (routerStep.trans resetKept).before
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact routerStep.trans (give_up_place_step_kept giveUp)
    | fresh _ _ _ _ place | update _ place =>
      have finished := finish_apply6_step_kept place.finish
      rw [LinkEffect.resolution_for_state Mem place.allocation] at finished
      exact (routerStep.trans (evictionKept place.evict)).trans finished.after

theorem neighbour_timer_step_kept {s s' : ArrayLink} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer Mem s now n = ok s') : StepKept s s' := by
  unfold discovery.Link.neighbour_timer at h
  split at h
  · exact apply6_step_kept h
  · cases hr : n.entry.reach <;> rw [hr] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_step_kept h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_step_kept h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
    · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_step_kept h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact apply6_step_kept h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl

theorem confirm6_step_kept {s s' : ArrayLink} {now : U64}
    {confirm : fictionet_interface_packets.Confirm}
    (h : discovery.Link.confirm6 Mem s now confirm = ok s') : StepKept s s' := by
  unfold discovery.Link.confirm6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    exact apply6_step_kept h

theorem sending6_step_kept {s s' : ArrayLink} {now : U64} {address destination : U128}
    (h : discovery.Link.sending6 Mem s now address destination = ok s') :
    StepKept s s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : StepKept s s1 := by
      split at hs1
      · obtain ⟨_, named, hs1⟩ := bind_ok_elim hs1
        rw [ok.injEq] at hs1; rw [← hs1]; exact .kept (by rw [set_dest_frame Mem named]; rfl)
      · rw [ok.injEq] at hs1; rw [← hs1]; exact .kept rfl
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · rw [ok.injEq] at h; rw [← h]; exact h1
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
      have h2 : StepKept s1 s2 := by
        split at hs2
        · exact neighbour_timer_step_kept hs2
        · rw [ok.injEq] at hs2; rw [← hs2]; exact .kept rfl
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        exact (h1.trans h2).trans (apply6_step_kept h)
      · rw [ok.injEq] at h; rw [← h]; exact h1.trans h2

theorem dad_timer_step_kept {s s' : ArrayLink} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer Mem s now at_ = ok s') : StepKept s s' := by
  unfold discovery.Link.dad_timer at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, _, asMut, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, read, h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, asMut', h⟩ := bind_pair_ok_elim h
    obtain ⟨_, _, read', h⟩ := bind_pair_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, s1, howe, h⟩ := bind_pair_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    refine StepKept.trans ?_ (owe_up_step_kept howe)
    exact .rows ((write_row asMut' read' (by rfl)).trans (write_row asMut read (by rfl))) rfl
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl

theorem timers_step_kept {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : StepKept s s' := by
  have hloop0 : ∀ (st : ArrayLink) (at_ : Usize) (res : LinkTuple38),
      discovery.Link.timers_loop0 Mem st now at_ = ok res → StepKept st (linkOfFields43 res) := by
    delta discovery.Link.timers_loop0
    unfold discovery.Link.timers_loop0.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkTuple38) =>
        ∀ st at_ res, f st at_ = ok res → StepKept st (linkOfFields43 res))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkTuple38 => StepKept st (linkOfFields43 res)))
      ?_
    intro f ih st at_ res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : StepKept st st1 := by
        split at hst1
        · exact dad_timer_step_kept hst1
        · rw [ok.injEq] at hst1; rw [← hst1]; exact .kept rfl
      obtain ⟨at1, -, hres⟩ := bind_ok_elim hres
      exact StepKept.trans h1 (ih st1 at1 res hres)
    · rw [ok.injEq] at hres; rw [← hres]; exact .refl _
  have hloop1 : ∀ (st : ArrayLink) (place : Usize) (res : LinkStateFields),
      discovery.Link.timers_loop1 Mem st now place = ok res → StepKept st (linkOfFields res) := by
    delta discovery.Link.timers_loop1
    unfold discovery.Link.timers_loop1.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkStateFields) =>
        ∀ st place res, f st place = ok res → StepKept st (linkOfFields res))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkStateFields => StepKept st (linkOfFields res)))
      ?_
    intro f ih st place res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨st1, hst1, hres⟩ := bind_ok_elim hres
      have h1 : StepKept st st1 := by
        split at hst1
        · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
          obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
          split at hst1
          · obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            obtain ⟨_, _, -, hst1⟩ := bind_pair_ok_elim hst1
            rw [ok.injEq] at hst1; rw [← hst1]; exact .kept rfl
          · obtain ⟨_, -, hst1⟩ := bind_ok_elim hst1
            split at hst1
            · exact neighbour_timer_step_kept hst1
            · rw [ok.injEq] at hst1; rw [← hst1]; exact .kept rfl
        · rw [ok.injEq] at hst1; rw [← hst1]; exact .kept rfl
      obtain ⟨place1, -, hres⟩ := bind_ok_elim hres
      exact StepKept.trans h1 (ih st1 place1 res hres)
    · rw [ok.injEq] at hres; rw [← hres]; exact .refl _
  have hloop2 : ∀ (st : ArrayLink) (r : Usize) (res : LinkStateFields),
      discovery.Link.timers_loop2 Mem st now r = ok res → StepKept st (linkOfFields res) := by
    delta discovery.Link.timers_loop2
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkStateFields) =>
        ∀ st r res, f st r = ok res → StepKept st (linkOfFields res))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkStateFields => StepKept st (linkOfFields res))) ?_
    intro f ih st r res hres
    dsimp only at hres
    obtain ⟨_, -, hres⟩ := bind_ok_elim hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨next, hnext, hres⟩ := bind_ok_elim hres
      have kept : StepKept st next := by
        split at hnext
        · obtain ⟨_, _, -, hnext⟩ := bind_pair_ok_elim hnext
          obtain ⟨_, -, hnext⟩ := bind_ok_elim hnext
          obtain ⟨_, dropped, hnext⟩ := bind_ok_elim hnext
          have kept := routers_changed_step_kept hnext
          exact kept.after (by rw [drop_router_frame Mem dropped]; rfl)
        · rw [ok.injEq] at hnext
          subst next
          exact .kept rfl
      obtain ⟨r1, -, hres⟩ := bind_ok_elim hres
      exact StepKept.trans kept (ih next r1 res hres)
    · rw [ok.injEq] at hres
      subst res
      exact .refl _
  unfold discovery.Link.timers at h
  obtain ⟨r0, hr0, h⟩ := bind_ok_elim h
  have ht0 := hloop0 s 0#usize r0 hr0
  obtain ⟨r1, hr1, h⟩ := bind_ok_elim h
  have ht1 := hloop1 _ 0#usize r1 hr1
  obtain ⟨r2, hr2, h⟩ := bind_ok_elim h
  have ht2 := hloop2 _ 0#usize r2 hr2
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]
  exact ((ht0.trans ht1).trans ht2).before

theorem resolve6_now_step_kept {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : StepKept s s' := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
          have h1 := note_ns_evicted_step_kept hs1
          obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact h1.before
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact h1.before
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact h1.trans (StepKept.after (apply6_step_kept h))
        · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      split at h
      · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
          · obtain ⟨_, -, h⟩ := bind_ok_elim h
            obtain ⟨_, -, h⟩ := bind_ok_elim h
            split at h
            · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
            · obtain ⟨_, -, h⟩ := bind_ok_elim h
              obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
              exact apply6_step_kept h
        · rw [ok.injEq] at h; rw [← h]; exact .kept rfl

theorem resolve6_step_kept {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 Mem s now address = ok s') : StepKept s s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have h1 : StepKept s s1 := by
      split at hs1
      · exact timers_step_kept hs1
      · rw [ok.injEq] at hs1; rw [← hs1]; exact .kept rfl
    exact h1.trans (resolve6_now_step_kept h)

theorem prune_owed_step_kept {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.prune_owed Mem s now = ok s') : StepKept s s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : StepKept s s1 := by
    split at hs1
    · exact timers_step_kept hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact .kept rfl
  exact h1.trans (expire_anycast_owed_step_kept h)

end LinkLayerArp
