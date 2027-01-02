import LinkLayer.Effect.Discovery.Sending6
import LinkLayer.Effect.Discovery.TimersLoop1
import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Effect.Discovery.Unsendable6
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.NeighbourTimer
import LinkLayer.Effect.Discovery.ArpKeptCore
import LinkLayer.Effect.Discovery.DadTimer
import LinkLayer.Effect.ArpKept
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.ArpFrame
import LinkLayer.Lemmas.Nd.NowRs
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

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Public ND mutators (`discovery.Link.*`) -/

theorem give_up_place_step_kept {s s' : lm.State} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place lm.mem s ev = ok (b, s')) : StepKept s s' := by
  cases (LinkEffect.give_up_place_effect lm.mem s ev b s').mp h with
  | resolving _ _ capacity queue => exact queue_up_step_kept queue fun _ => up_capacity_places capacity
  | idle => exact .kept rfl

theorem no_source_place_step_kept {s s' : lm.State} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.no_source_place lm.mem s ev = ok (b, s')) : StepKept s s' := by
  cases (LinkEffect.no_source_place_effect lm.mem s ev b s').mp h with
  | resolving _ _ capacity queue => exact queue_up_step_kept queue fun _ => up_capacity_places capacity
  | idle => exact .kept rfl

theorem apply6_step_kept {s s' : lm.State} {now : U64} {address : U128}
    {after1 : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (h : discovery.Link.apply6 lm.mem s now address after1 actions confirmed = ok s') :
    StepKept s s' := by
  have routersKept {s1 : lm.State}
      (routers : LinkEffect.Apply6Routers lm.mem s address actions.routers s1) :
      StepKept s s1 := by
    cases routers with
    | keep => exact StepKept.refl s
    | remove _ run => exact remove_router_step_kept run
  have evictionKept {before after : lm.State} {fresh : Bool} {row : nd.Neighbour6}
      (eviction : LinkEffect.Apply6Evict lm.mem before fresh row after) :
      StepKept before after := by
    cases eviction with
    | keep => exact StepKept.refl before
    | note _ _ giveUp note =>
      exact (give_up_place_step_kept giveUp).trans (note_ns_evicted_step_kept note)
  cases (LinkEffect.apply6_effect lm.mem s now address after1 actions confirmed s').mp h with
  | unreachable routers _ fail =>
    exact (routersKept routers).trans (fail_resolution6_step_kept fail)
  | kept settle rest =>
    have routerStep := routersKept settle.routers
    cases rest with
    | absent _ | full _ _ _ => exact routerStep
    | forget _ forgotten => exact routerStep.trans (forget6_step_kept forgotten)
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact routerStep.trans (give_up_place_step_kept giveUp)
    | fresh _ _ _ _ place | update _ place =>
      exact (routerStep.trans (evictionKept place.evict)).trans (finish_apply6_step_kept place.finish).after

theorem unsendable6_step_kept {s s' : lm.State} {now : U64} {place : Usize}
    (h : discovery.Link.unsendable6 lm.mem s now place = ok s') : StepKept s s' := by
  obtain ⟨_, -, run⟩ := LinkEffect.unsendable6_run h
  cases run with
  | stays _ | full _ _ => exact .refl s
  | ends _ giveUp forget => exact (no_source_place_step_kept giveUp).trans (forget6_step_kept forget)

theorem neighbour_timer_step_kept {s s' : lm.State} {now : U64} {n : nd.Neighbour6}
    (h : discovery.Link.neighbour_timer lm.mem s now n = ok s') : StepKept s s' := by
  rcases neighbour_timer_applies h with rfl | ⟨-, _, -, run⟩ | ⟨-, _, _, run⟩
  · exact .refl _
  · exact forget6_step_kept run
  · exact apply6_step_kept run

theorem row_timers_step_kept {s s' : lm.State} {now : U64} {place : Usize} {row : nd.Neighbour6}
    (h : rowTimers s now place row = ok s') : StepKept s s' := by
  unfold rowTimers at h
  split at h
  · rw [Library.ok_inj h]; exact .refl _
  · obtain ⟨_, timer, ends⟩ := bind_ok_elim h
    refine .trans ?_ (unsendable6_step_kept ends)
    split at timer
    · exact neighbour_timer_step_kept timer
    · rw [Library.ok_inj timer]; exact .refl _

theorem confirm6_step_kept {s s' : lm.State} {now : U64}
    {confirm : fictionet_interface_packets.Confirm}
    (h : discovery.Link.confirm6 lm.mem s now confirm = ok s') : StepKept s s' := by
  unfold discovery.Link.confirm6 at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact .kept rfl
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
    exact apply6_step_kept h

theorem sending6_step_kept {s s' : lm.State} {now : U64} {address destination : U128}
    (h : discovery.Link.sending6 lm.mem s now address destination = ok s') :
    StepKept s s' := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps h
  have first : StepKept s s1 := by
    cases dest with
    | remembered run => exact .kept (by rw [set_dest_frame lm.mem run]; rfl)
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

theorem dad_timer_step_kept {s s' : lm.State} {now : U64} {at_ : Usize}
    (h : discovery.Link.dad_timer lm.mem s now at_ = ok s') : StepKept s s' := by
  obtain ⟨own, read, ran⟩ := dad_timer_run h
  cases ran with
  | waits _ _ => exact .refl s
  | ends _ owe =>
    refine (StepKept.rows (a := s) (b := assignOwn s at_ own) ?_ rfl).trans (owe_up_step_kept owe)
    obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
    have same : (assignedRow own).address = (s.nd.own.val.map nd.Own.address)[at_.val]'(by simpa using inside) := by
      rw [List.getElem_map, value]; rfl
    change (s.nd.own.set at_ (assignedRow own)).val.map _ = _
    rw [Array.set_val_eq, List.map_set, same, List.set_getElem_self]

theorem TimerStep.step_kept {now : U64} {s s' : lm.State} (step : TimerStep now s s') : StepKept s s' := by
  cases step with
  | dad _ _ _ run => exact dad_timer_step_kept run
  | neighbour _ _ timer run =>
    refine .trans ?_ (unsendable6_step_kept run)
    rcases timer with rfl | ⟨-, timer⟩
    · exact .refl _
    · exact neighbour_timer_step_kept timer
  | router _ _ _ _ drop run => exact (routers_changed_step_kept run).after (by rw [drop_router_frame lm.mem drop]; rfl)
  | due => exact .kept rfl

theorem timers_step_kept {s s' : lm.State} {now : U64}
    (h : discovery.Link.timers lm.mem s now = ok s') : StepKept s s' := by
  have walk := timers_walk h
  clear h
  induction walk with
  | refl => exact .refl s
  | tail _ step before => exact before.trans step.step_kept

theorem resolve6_now_step_kept {s s' : lm.State} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now lm.mem s now address = ok s') : StepKept s s' := by
  cases (LinkEffect.resolve6_now_effect lm.mem s now address s').mp h with
  | stays _ => exact .kept rfl
  | asks _ _ _ _ _ run => exact apply6_step_kept run

theorem resolve6_step_kept {s s' : lm.State} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 lm.mem s now address = ok s') : StepKept s s' := by
  rcases resolve6_steps h with rfl | ⟨timed, timers, look⟩
  · exact .refl _
  refine StepKept.trans ?_ (resolve6_now_step_kept look)
  split at timers
  · exact timers_step_kept timers
  · obtain rfl := Library.ok_inj timers
    exact .refl _

theorem prune_owed_step_kept {s s' : lm.State} {now : U64}
    (h : discovery.Link.prune_owed lm.mem s now = ok s') : StepKept s s' := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have h1 : StepKept s s1 := by
    split at hs1
    · exact timers_step_kept hs1
    · rw [ok.injEq] at hs1; rw [← hs1]; exact .kept rfl
  exact h1.trans (expire_anycast_owed_step_kept h)

end LinkLayerArp
