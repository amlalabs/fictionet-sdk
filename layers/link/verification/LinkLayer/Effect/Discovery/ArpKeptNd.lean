import LinkLayer.Effect.Discovery.Sending6
import LinkLayer.Effect.Discovery.TimersWalk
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
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Nd.SetDest

/-! # Neighbor Discovery's timers and cache changes keep the ARP table and a ready link

`apply6`, `confirm6`, `sending6`, the timers, `resolve6` and the prune. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerTop LinkLayerReady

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
    | forget _ forgotten => exact routerStep.trans (forget6_step_kept forgotten)
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact routerStep.trans (give_up_place_step_kept giveUp)
    | fresh _ _ _ _ place | update _ place =>
      have finished := finish_apply6_step_kept place.finish
      rw [LinkEffect.resolution_for_state Mem place.allocation] at finished
      exact (routerStep.trans (evictionKept place.evict)).trans finished.after

theorem unsendable6_step_kept {s s' : ArrayLink} {now : U64} {place : Usize}
    (h : discovery.Link.unsendable6 Mem s now place = ok s') : StepKept s s' := by
  unfold discovery.Link.unsendable6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · obtain ⟨_, _, gaveUp, h⟩ := bind_pair_ok_elim h
    refine (give_up_place_step_kept gaveUp).trans ?_
    split at h
    · exact forget6_step_kept h
    · rw [ok.injEq] at h; rw [← h]; exact .refl _
  · rw [ok.injEq] at h; rw [← h]; exact .refl s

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
  obtain ⟨s1, dest, steps⟩ := sending6_steps h
  have first : StepKept s s1 := by
    cases dest with
    | remembered run => exact .kept (by rw [set_dest_frame Mem run]; rfl)
    | passed => exact .refl s
  refine first.trans ?_
  cases steps with
  | unheld => exact .refl _
  | @held _ _ _ s2 _ _ _ timer _ use =>
    have second : StepKept s1 s2 := by
      cases timer with
      | reachable _ _ run => exact neighbour_timer_step_kept run
      | passed => exact .refl s1
    refine second.trans ?_
    cases use with
    | stale _ _ run => exact apply6_step_kept run
    | passed => exact .refl _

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

/-- A step that writes the Neighbor Cache alone. -/
theorem StepKept.of_cache {a b : ArrayLink} (kept : LinkRecord.Keeps [.ndCache] a b) : StepKept a b :=
  .kept (by simp only [keptParts, heldParts, settingParts, broadcastParts, addressParts, readyParts, kept.device_mtu,
    kept.addresses, kept.addresses_len, kept.broadcasts_capacity, kept.ipv4_broadcasts, kept.broadcasts_len,
    kept.neighbours, kept.neighbours_used, kept.neighbour_hint, kept.now, kept.nd_own, kept.nd_own_len,
    kept.nd_dad_transmits, kept.nd_random, kept.nd_nonces, kept.owed_start, kept.owed_len, kept.owed_up_start,
    kept.owed_up_len, kept.upward_notices])

theorem TimerStep.step_kept {now : U64} {s s' : ArrayLink} (step : TimerStep now s s') : StepKept s s' := by
  cases step with
  | dad _ _ _ run => exact dad_timer_step_kept run
  | unsendable run => exact unsendable6_step_kept run
  | neighbour _ _ run => exact neighbour_timer_step_kept run
  | router _ _ _ _ drop run => exact (routers_changed_step_kept run).after (by rw [drop_router_frame Mem drop]; rfl)
  | due => exact .kept rfl

theorem timers_step_kept {s s' : ArrayLink} {now : U64}
    (h : discovery.Link.timers Mem s now = ok s') : StepKept s s' := by
  have walk := timers_walk h
  clear h
  induction walk with
  | refl => exact .refl s
  | tail _ step before => exact before.trans step.step_kept

theorem resolve6_now_step_kept {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : StepKept s s' := by
  cases (LinkEffect.resolve6_now_effect Mem s now address s').mp h with
  | stays _ => exact .kept rfl
  | asks _ _ _ _ _ run => exact apply6_step_kept run

theorem resolve6_step_kept {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 Mem s now address = ok s') : StepKept s s' := by
  rcases resolve6_steps h with rfl | ⟨timed, timers, look⟩
  · exact .refl _
  refine StepKept.trans ?_ (resolve6_now_step_kept look)
  split at timers
  · exact timers_step_kept timers
  · obtain rfl := Library.ok_inj timers
    exact .refl _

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
