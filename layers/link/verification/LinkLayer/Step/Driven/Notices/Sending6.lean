import LinkLayer.Step.Driven.Notices.Lookup
import LinkLayer.Step.Driven.Notices.Timers
import LinkLayer.Effect.Discovery.Sending6

/-! # Looking up and using an IPv6 next hop leaves no more notices -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

theorem Told.none {a b : ArrayLink} (told : Told a b 0) : CountKept a b := ⟨fun _ => told.kept.now, told.counted, told.due⟩

/-- A lookup starts for an address without an entry. -/
theorem lookup_kept {s s' : ArrayLink} {address : U128} {listed : Bool} (held : address ≠ 0#u128)
    (absent : nd.Nd.place Mem s.nd address = ok 8#usize) (source : noSource s.nd = false)
    (run : discovery.Link.apply6 Mem s s.now address (some (lookupEntry listed)) lookupActions .No = ok s') :
    CountKept s s' := by
  have ready := (LinkLayerArp.apply6_step_kept run).ready
  cases lookup_steps absent run with
  | full | exhaustedFresh => exact .refl _
  | exhaustedUpdate found | update found => exact absurd rfl found
  | evictRefused _ _ _ _ _ _ _ _ _ giveUp =>
    have told := (give_up_told giveUp).2
    rw [ite_eq_right (by simp)] at told
    exact told.none
  | fresh _ claimed victim _ new =>
    exact fresh_kept claimed victim new ready (absent_of_place held absent) held (by simp [lookupActions]) rfl source

theorem resolve6_kept {s s' : ArrayLink} {address : U128}
    (run : discovery.Link.resolve6 Mem s s.now address = ok s') : CountKept s s' := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact .refl _
  have first : CountKept s timed := by
    split at timers
    · exact timers_kept timers
    · obtain rfl := Library.ok_inj timers
      exact .refl _
  refine .of fun counted => first.trans ?_
  rw [← first.now counted] at look
  cases (resolve6_now_effect Mem _ _ _ _).mp look with
  | stays => exact .refl _
  | asks allowed _ _ _ _ run =>
    obtain ⟨src, assigned, nonzero⟩ := allowed.source
    have hasSrc : noSource timed.nd = false := by
      have eq := Library.ok_inj ((assigned_source_eq timed.nd (first.counted counted).ready.own_len).symm.trans assigned)
      unfold noSource
      rw [eq]
      exact decide_eq_false nonzero
    exact lookup_kept allowed.wanted.specified (wanted_absent allowed.wanted) hasSrc run

theorem sending6_kept {s s' : ArrayLink} {address destination : U128}
    (run : discovery.Link.sending6 Mem s s.now address destination = ok s') : CountKept s s' := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have first : LinkRecord.Keeps [.ndDests, .ndDestNext] s s1 ∧ CountKept s s1 := by
    cases dest with
    | @remembered n set =>
      have frame := set_dest_frame Mem set
      have kept : LinkRecord.Keeps [.ndDests, .ndDestNext] s { s with nd := n } := by frame_same [frame]
      exact ⟨kept, .unread kept.mono (·.unread (by rw [frame]; rfl))⟩
    | passed => exact ⟨.refl _ _, .refl s⟩
  refine .of fun counted => first.2.trans ?_
  have counted := first.2.counted counted
  rw [← first.1.now] at steps
  cases steps with
  | unheld => exact .refl _
  | @held at_ _ _ s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd address
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row, read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    obtain ⟨second, new, read2, named⟩ : CountKept s1 s2 ∧
        ∃ new, s2.nd.cache.val[at_.val]? = some new ∧ new.address = row.address := by
      cases timer with
      | reachable state _ run =>
        exact ⟨neighbour_timer_kept read live run, neighbour_timer_named counted read live state run⟩
      | passed => exact ⟨.refl s1, row, read, rfl⟩
    obtain rfl := Option.some.inj (read2.symm.trans reread)
    refine second.trans ?_
    rw [← second.now counted, ← named] at use
    cases use with
    | passed => exact .refl _
    | stale state step run =>
      exact apply6_held_kept reread (named ▸ live) (stale_quiet state step)
        (by rw [LinkEffect.nud_step_send_stale _ state, ok.injEq, Prod.mk.injEq] at step; rw [← step.2, no_actions_eq]; nofun)
        run

end LinkDriven
