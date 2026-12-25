import LinkLayer.Step.Driven.Notices.Fresh
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Elapsed
import LinkLayer.Effect.Constants

/-! # A neighbour's timer leaves no more notices -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

theorem CountKept.of {a b : ArrayLink} (kept : CacheCounted a → CountKept a b) : CountKept a b :=
  ⟨fun counted => (kept counted).now counted, fun counted => (kept counted).counted counted,
    fun counted => (kept counted).due counted⟩

/-- What the state machine makes of a neighbour's entry when no message came from it: the entry goes when it
failed or its timer ran out, its packets are given up only with a lookup whose timer ran out, and an entry
that stays starts its timer anew and is looked up as before. -/
structure Quietly (n : ArrayNd) (now : U64) (row : nd.Neighbour6) (after : Option nd.Entry) (actions : nd.Actions) :
    Prop where
  routers : actions.routers = .Keep
  gone : after = none → row.failed = true ∨ ranOut n now row = true
  givenUp : actions.queued = .Unreachable →
    row.failed = false ∧ row.entry.reach = .Incomplete ∧ ranOut n now row = true
  stays : ∀ en, after = some en → (row.entry.reach = .Incomplete ↔ en.reach = .Incomplete) ∧
    (discovery.same_reach row.entry.reach en.reach = ok false ∨ actions.solicit ≠ .Nothing)

/-- `apply6` for an address the cache holds, with no router removed: it finds the address's place. -/
theorem apply6_held_settle {s s1 : ArrayLink} {slot : Nat} {row : nd.Neighbour6} {actions : nd.Actions} {at_ len : Usize}
    (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (keeps : actions.routers = .Keep) (settle : Apply6Settle Mem s row.address actions s1 at_ len) :
    s1 = s ∧ at_.val = slot ∧ slot < 8 ∧ len.val = 8 := by
  have eight : slot < 8 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨routers, _, place, size⟩ := settle
  cases routers with
  | remove removed => rw [keeps] at removed; cases removed
  | keep =>
    rw [cache_len_eq, ok.injEq] at size
    rw [place_eq_of_nodup distinct eight read rfl held, ok.injEq] at place
    exact ⟨rfl, by rw [← place]; simp, eight, by rw [← size]; rfl⟩

/-- `apply6` for an address the cache holds. -/
theorem apply6_held_kept {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6} {after : Option nd.Entry}
    {actions : nd.Actions} (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (quiet : Quietly s.nd s.now row after actions)
    (run : discovery.Link.apply6 Mem s s.now row.address after actions .No = ok s') : CountKept s s' := by
  refine .of fun counted => ?_
  have ready := (LinkLayerArp.apply6_step_kept run).ready
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable routers givenUp fail =>
    cases routers with
    | remove removed => rw [quiet.routers] at removed; cases removed
    | keep =>
      obtain ⟨live, waits, out⟩ := quiet.givenUp givenUp
      exact fail_kept read held live waits out fail
  | kept settle rest =>
    obtain ⟨rfl, rfl, eight, size⟩ := apply6_held_settle counted.distinct read held quiet.routers settle
    have found {e : nd.Neighbour6} (index : s.nd.cache.to_slice.index_usize _ = ok e) : e = row :=
      Option.some.inj ((slice_index_ok_bounds _ _ _ index).2.symm.trans read)
    cases rest with
    | absent => exact .refl s
    | full missing | exhaustedFresh missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | exhaustedUpdate => exact .refl s
    | forget _ slice index note borrow clear =>
      obtain rfl := Library.ok_inj slice
      obtain rfl := found index
      obtain ⟨spaced, _⟩ := note_ns_evicted_kept note
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj borrow)
      refine forget_kept ⟨read, (slice_update_ok_bounds _ _ _ _ clear).2.trans (by rw [spaced.nd_cache]), ?_⟩ ready
        ((quiet.gone rfl).imp_right fun out => ⟨held, out⟩)
      exact (spaced.trans (cs₂ := [.ndCache]) (by frame_same)).mono
    | update _ place =>
      have slice := place.slice
      obtain rfl := Library.ok_inj slice
      obtain rfl := found place.row
      obtain ⟨looks, anew⟩ := quiet.stays _ rfl
      refine update_kept place ready ?_ held rfl looks
      rcases anew with moved | asks
      · have same := place.sameReach
        rw [moved, ok.injEq] at same
        subst same
        simp [apply6Restamp, apply6Moved]
      · cases solicits : actions.solicit <;>
          grind [apply6Restamp, apply6Moved, apply6Solicits]

/-- An entry that moves to another state keeps its place. -/
theorem apply6_held_named {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6} {en : nd.Entry}
    (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (moves : discovery.same_reach row.entry.reach en.reach = ok false)
    (run : discovery.Link.apply6 Mem s s.now row.address (some en) nd.NO_ACTIONS .No = ok s') :
    ∃ new, s'.nd.cache.val[slot]? = some new ∧ new.address = row.address := by
  have quiet : nd.NO_ACTIONS.routers = .Keep ∧ nd.NO_ACTIONS.queued ≠ .Unreachable := by simp [no_actions_eq]
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable _ givenUp => exact absurd givenUp quiet.2
  | kept settle rest =>
    obtain ⟨rfl, rfl, eight, size⟩ := apply6_held_settle distinct read held quiet.1 settle
    cases rest with
    | full missing | exhaustedFresh missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | exhaustedUpdate => exact ⟨row, read, rfl⟩
    | update _ place =>
      have stays : _ = s := by
        cases place.evict with
        | keep => rfl
        | note isFresh => cases isFresh
      subst stays
      have slice := place.slice
      obtain rfl := Library.ok_inj slice
      obtain rfl := Option.some.inj ((slice_index_ok_bounds _ _ _ place.row).2.symm.trans read)
      have same := place.sameReach
      rw [moves, ok.injEq] at same
      subst same
      obtain ⟨new, w, named, _⟩ := placed place rfl (by simp [apply6Restamp, apply6Moved])
      exact ⟨new, by rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1], named⟩

/-- The retransmission timer that ran out. -/
theorem retrans_quiet {n : ArrayNd} {now : U64} {row : nd.Neighbour6} {sent : U8} {after : Option nd.Entry}
    {actions : nd.Actions} (live : row.failed = false) (out : ranOut n now row = true)
    (asked : row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe)
    (run : RetransRun row.entry sent (after, actions)) : Quietly n now row after actions := by
  cases run with
  | incompleteResend _ _ solicit | probeResend _ _ solicit =>
    rw [soliciting_eq, ok.injEq] at solicit
    subst solicit
    exact ⟨by rw [no_actions_eq], fun _ => .inr out, fun no => by simp [no_actions_eq] at no, by rintro _ ⟨⟩; exact ⟨.rfl, .inr (by simp)⟩⟩
  | incompleteUnreachable waits => exact ⟨by rw [no_actions_eq], fun _ => .inr out, fun _ => ⟨live, waits, out⟩, by rintro _ ⟨⟩⟩
  | probeUnreachable => exact ⟨by rw [no_actions_eq], fun _ => .inr out, fun no => by simp [no_actions_eq] at no, by rintro _ ⟨⟩⟩
  | idle still =>
    rcases asked with is | is <;> simp [is] at still

theorem neighbour_timer_kept {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6} {want : nd.Solicit}
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (run : discovery.Link.neighbour_timer Mem s s.now { row with want_ns := want } = ok s') : CountKept s s' := by
  unfold discovery.Link.neighbour_timer at run
  by_cases failed : row.failed = true
  · rw [ite_eq_left failed] at run
    refine apply6_held_kept read held ⟨by rw [no_actions_eq], fun _ => .inl failed, ?_, ?_⟩ run
    · intro no; simp [no_actions_eq] at no
    · intro _ no; cases no
  rw [ite_eq_right failed] at run
  have live := Bool.eq_false_iff.mpr failed
  have timer {time : U64} {x : Result ArrayLink} (lasting : lasts s.nd row.entry.reach = some time.val)
      (run : (do let over ← elapsed s.now row.since time; if over then x else ok s) = ok s') :
      s' = s ∨ (ranOut s.nd s.now row = true ∧ x = ok s') := by
    rw [elapsed_spec, Std.bind_ok] at run
    split at run
    · rename_i over
      exact .inr ⟨by unfold ranOut; rw [lasting]; exact over, run⟩
    · exact .inl (Library.ok_inj run).symm
  cases state : row.entry.reach with
  | Stale =>
    simp only [state] at run
    rw [← Library.ok_inj run]
    exact .refl s
  | Reachable =>
    simp only [state] at run
    rcases timer (by rw [state]; rfl) run with rfl | ⟨out, run⟩
    · exact .refl _
    · rw [nud_step_reachable_timeout state, Std.bind_ok, uncurry_apply_pair] at run
      refine apply6_held_kept read held ⟨by rw [no_actions_eq], ?_, ?_, ?_⟩ run
      · intro no; cases no
      · intro no; simp [no_actions_eq] at no
      · rintro _ ⟨⟩; exact ⟨by simp [state], .inl (by rw [state]; rfl)⟩
  | Delay =>
    simp only [state] at run
    rcases timer (by rw [state]; rfl) run with rfl | ⟨out, run⟩
    · exact .refl _
    · rw [nud_step_delay_timeout state, Std.bind_ok, uncurry_apply_pair] at run
      refine apply6_held_kept read held ⟨by rw [no_actions_eq], ?_, ?_, ?_⟩ run
      · intro no; cases no
      · intro no; simp [no_actions_eq] at no
      · rintro _ ⟨⟩; exact ⟨by simp [state], .inl (by rw [state]; rfl)⟩
  | Incomplete | Probe =>
    simp only [state] at run
    rcases timer (by rw [state]; rfl) run with rfl | ⟨out, run⟩
    · exact .refl _
    · obtain ⟨⟨after, actions⟩, step, run⟩ := Library.bind_ok_inv run
      cases (nud_step_effect _ _ _).mp step with
      | retrans again => exact apply6_held_kept read held (retrans_quiet live out (by simp [state]) (retrans_timeout_to_run _ _ _ again)) run

/-- The timer of a REACHABLE entry keeps the entry in its place. -/
theorem neighbour_timer_named {s s' : ArrayLink} {slot : Nat} {row : nd.Neighbour6} (counted : CacheCounted s)
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (reachable : row.entry.reach = .Reachable)
    (run : discovery.Link.neighbour_timer Mem s s.now row = ok s') :
    ∃ new, s'.nd.cache.val[slot]? = some new ∧ new.address = row.address := by
  have live : ¬ row.failed = true := fun failed => by
    have waits := counted.failed row (List.mem_of_getElem? read) held failed
    rw [reachable] at waits
    cases waits
  unfold discovery.Link.neighbour_timer at run
  rw [ite_eq_right live] at run
  simp only [reachable] at run
  rw [elapsed_spec, Std.bind_ok] at run
  split at run
  · rw [nud_step_reachable_timeout reachable, Std.bind_ok, uncurry_apply_pair] at run
    exact apply6_held_named counted.distinct read held (by rw [reachable]; rfl) run
  · obtain rfl := Library.ok_inj run
    exact ⟨row, read, rfl⟩

end LinkDriven
