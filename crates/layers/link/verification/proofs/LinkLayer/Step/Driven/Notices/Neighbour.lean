import LinkLayer.Step.Driven.Notices.Fresh
import LinkLayer.Lemmas.Nd.Core.TimerRow
import LinkLayer.Effect.Elapsed
import LinkLayer.Effect.Constants

/-! # A neighbour's timer leaves no more notices -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady LinkEffect

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

theorem CountKept.of {a b : lm.State} (kept : CacheCounted a → CountKept a b) : CountKept a b :=
  ⟨fun counted => (kept counted).now counted, fun counted => (kept counted).counted counted,
    fun counted => (kept counted).due counted⟩

/-- What the state machine makes of a neighbour's entry when no message came from it: the entry goes when it
failed or the timer of its last probe ran out, its packets are given up only with a lookup whose timer ran out, and an entry
that stays starts its timer anew and is looked up as before. -/
structure Quietly (n : lm.NdState) (now : U64) (row : nd.Neighbour6) (after : Option nd.Entry) (actions : nd.Actions) :
    Prop where
  routers : actions.routers = .Keep
  gone : after = none → row.failed = true ∨
    ranOut n now row = true ∧ (row.entry.reach = .Probe ∧ ¬ row.sent < nd.MAX_UNICAST_SOLICIT ∨ actions.queued = .Unreachable)
  givenUp : actions.queued = .Unreachable →
    row.failed = false ∧ row.entry.reach = .Incomplete ∧ ranOut n now row = true ∧ ¬ row.sent < nd.MAX_MULTICAST_SOLICIT
  stays : ∀ en, after = some en → (row.entry.reach = .Incomplete ↔ en.reach = .Incomplete) ∧
    (discovery.same_reach row.entry.reach en.reach = ok false ∨
      actions.solicit ≠ .Nothing ∧ (row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe))
  solicits : actions.solicit ≠ .Nothing → row.failed = false ∧ ranOut n now row = true

/-- What a step of the state machine makes of the entry `row` in the place `slot` when no message came from it. -/
inductive RowStep (s : lm.State) (now : U64) (slot : Nat) (row : nd.Neighbour6) (s' : lm.State) : Prop
  | same (is : s' = s)
  | fails (looks : LooksUp row) (out : ranOut s.nd now row = true) (spent : ¬ row.sent < nd.MAX_MULTICAST_SOLICIT)
      (run : discovery.Link.fail_resolution6 lm.mem s now row.address = ok s')
  | forgets (w : RowWritten s s' slot row nd.NO_NEIGHBOUR6) (idle : ¬ LooksUp row)
      (over : row.failed = true ∨
        ranOut s.nd now row = true ∧ row.entry.reach = .Probe ∧ ¬ row.sent < nd.MAX_UNICAST_SOLICIT)
  | restarts {new : nd.Neighbour6} (w : RowWritten s s' slot row new) (named : new.address = row.address)
      (live : new.failed = false) (since : new.since = now)
      (known : row.entry.reach = .Incomplete ↔ new.entry.reach = .Incomplete)
      (turns : new.want_ns ≠ .Nothing →
        row.failed = false ∧ ranOut s.nd now row = true ∧ new.ns_spaced_from = row.ns_spaced_from)
      (sent : new.sent = 0#u8 ∨
        new.sent = row.sent ∧ new.ns_spaced_from = row.ns_spaced_from ∧ ranOut s.nd now row = true ∧
          (row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe))

/-- `apply6` for an address the cache holds. -/
theorem apply6_held {s s' : lm.State} {now : U64} {slot : Nat} {row : nd.Neighbour6} {after : Option nd.Entry}
    {actions : nd.Actions} (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row)
    (held : row.address ≠ 0#u128) (quiet : Quietly s.nd now row after actions)
    (run : discovery.Link.apply6 lm.mem s now row.address after actions .No = ok s') : RowStep s now slot row s' := by
  cases (apply6_effect lm.mem _ _ _ _ _ _ _).mp run with
  | unreachable routers givenUp fail =>
    cases routers with
    | remove removed => rw [quiet.routers] at removed; cases removed
    | keep =>
      obtain ⟨live, waits, out, spent⟩ := quiet.givenUp givenUp
      exact .fails ⟨waits, live⟩ out spent fail
  | kept settle rest =>
    obtain ⟨rfl, rfl, slotInside, size⟩ := apply6_held_settle distinct read held quiet.routers settle
    cases rest with
    | absent => exact .same rfl
    | full missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | forget _ forgotten =>
      obtain ⟨_, _, emptied, spaced⟩ := forget6_fields forgotten
      have over := (quiet.gone rfl).imp_right (·.imp_right (·.resolve_right settle.kept))
      exact .forgets ⟨read, emptied, spaced.mono⟩
        (fun looks => over.elim (by simp [looks.2]) fun out => by simp [looks.1] at out) over
    | update _ place =>
      obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans place.slice)
      obtain rfl := Option.some.inj ((cache_index_bounds _ _ _ place.row).2.symm.trans read)
      obtain rfl := update_evicts_none place
      obtain ⟨known, anew⟩ := quiet.stays _ rfl
      obtain ⟨new, w, named, entry, live, since, wantNs, spaced, sentEq⟩ := placed_ns place rfl <| by
        rcases anew with moved | ⟨asks, -⟩
        · have same := place.sameReach
          rw [moved, ok.injEq] at same
          subst same
          simp [apply6Restamp, apply6Moved]
        · cases solicits : actions.solicit <;> grind [apply6Restamp, apply6Moved, apply6Solicits]
      refine .restarts w named live since (entry ▸ known) (fun wants => ?_) ?_
      · have ⟨live, out⟩ := quiet.solicits fun ask => wants (by
          have moved := place.sameReach
          rw [anew.resolve_right (·.1 ask), ok.injEq] at moved
          subst moved
          simp [wantNs, apply6WantNs, apply6Solicits, apply6Moved, ask])
        exact ⟨live, out, spaced rfl⟩
      · split at sentEq
        · exact .inl sentEq
        · rename_i hmov
          have hsr := place.sameReach
          have hsame : ∀ (b : nd.Neighbour6) (s : Bool), ¬ (apply6Moved false b s = true) → s = true := by
            intro b s hs; cases s <;> simp [apply6Moved] at hs ⊢
          rw [hsame _ _ hmov] at hsr
          have ⟨asks, reach⟩ := anew.resolve_left fun hno =>
            Bool.noConfusion (Library.ok_inj (hno.symm.trans hsr))
          exact .inr ⟨sentEq, spaced rfl, (quiet.solicits asks).2, reach⟩

theorem apply6_held_kept {s s' : lm.State} {slot : Nat} {row : nd.Neighbour6} {after : Option nd.Entry}
    {actions : nd.Actions} (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (quiet : Quietly s.nd s.now row after actions)
    (run : discovery.Link.apply6 lm.mem s s.now row.address after actions .No = ok s') : CountKept s s' := by
  refine .of fun counted => ?_
  have ready := (LinkLayerArp.apply6_step_kept run).ready
  cases (apply6_effect lm.mem _ _ _ _ _ _ _).mp run with
  | unreachable routers givenUp fail =>
    cases routers with
    | remove removed => rw [quiet.routers] at removed; cases removed
    | keep =>
      obtain ⟨live, waits, out, -⟩ := quiet.givenUp givenUp
      exact fail_kept read held live waits out fail
  | kept settle rest =>
    obtain ⟨rfl, rfl, slotInside, size⟩ := apply6_held_settle counted.distinct read held quiet.routers settle
    cases rest with
    | absent => exact .refl _
    | full missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | forget _ forgotten =>
      obtain ⟨_, _, emptied, spaced⟩ := forget6_fields forgotten
      exact forget_kept ⟨read, emptied, spaced.mono⟩ ready ((quiet.gone rfl).imp_right fun out => ⟨held, out.1⟩)
    | update _ place =>
      obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans place.slice)
      obtain rfl := Option.some.inj ((cache_index_bounds _ _ _ place.row).2.symm.trans read)
      obtain rfl := update_evicts_none place
      obtain ⟨known, anew⟩ := quiet.stays _ rfl
      obtain ⟨new, w, named, entry, live, since, wantNs, -, -⟩ := placed_ns place rfl <| by
        rcases anew with moved | ⟨asks, -⟩
        · have same := place.sameReach
          rw [moved, ok.injEq] at same
          subst same
          simp [apply6Restamp, apply6Moved]
        · cases ask : actions.solicit <;> grind [apply6Restamp, apply6Moved, apply6Solicits]
      refine update_kept w ready held named live since (entry ▸ known) fun wants => ?_
      cases ask : actions.solicit with
      | Nothing =>
        rcases anew with moved | ⟨asks, -⟩
        · have same := place.sameReach
          rw [moved, ok.injEq] at same
          subst same
          simp [wantNs, apply6WantNs, apply6Solicits, apply6Moved, ask, wantsNs] at wants
        · exact absurd ask asks
      | Multicast | Unicast => exact quiet.solicits (by rw [ask]; nofun)

/-- An entry that moves to another state keeps its place. -/
theorem apply6_held_named {s s' : lm.State} {slot : Nat} {row : nd.Neighbour6} {en : nd.Entry}
    (distinct : CacheNodup s) (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (moves : discovery.same_reach row.entry.reach en.reach = ok false)
    (run : discovery.Link.apply6 lm.mem s s.now row.address (some en) nd.NO_ACTIONS .No = ok s') :
    ∃ new, s'.nd.cache.val[slot]? = some new ∧ new.address = row.address := by
  have quiet : nd.NO_ACTIONS.routers = .Keep ∧ nd.NO_ACTIONS.queued ≠ .Unreachable := by simp [no_actions_eq]
  cases (apply6_effect lm.mem _ _ _ _ _ _ _).mp run with
  | unreachable _ givenUp => exact absurd givenUp quiet.2
  | kept settle rest =>
    obtain ⟨rfl, rfl, slotInside, size⟩ := apply6_held_settle distinct read held quiet.1 settle
    cases rest with
    | full missing | evictRefused missing | fresh missing =>
      exact absurd (congrArg UScalar.val missing) (by omega)
    | update _ place =>
      obtain rfl := update_evicts_none place
      obtain rfl := Library.ok_inj ((mem_cache_ref _).symm.trans place.slice)
      obtain rfl := Option.some.inj ((cache_index_bounds _ _ _ place.row).2.symm.trans read)
      have same := place.sameReach
      rw [moves, ok.injEq] at same
      subst same
      obtain ⟨new, w, named, _⟩ := placed place rfl (by simp [apply6Restamp, apply6Moved])
      exact ⟨new, by rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1], named⟩

/-- The retransmission timer that ran out. -/
theorem retrans_quiet {n : lm.NdState} {now : U64} {row : nd.Neighbour6} {after : Option nd.Entry}
    {actions : nd.Actions} (live : row.failed = false) (out : ranOut n now row = true)
    (asked : row.entry.reach = .Incomplete ∨ row.entry.reach = .Probe)
    (run : RetransRun row.entry row.sent (after, actions)) : Quietly n now row after actions := by
  cases run with
  | incompleteResend _ _ solicit | probeResend _ _ solicit =>
    rw [soliciting_eq, ok.injEq] at solicit
    subst solicit
    exact ⟨by rw [no_actions_eq], nofun, fun no => by simp [no_actions_eq] at no, by rintro _ ⟨⟩; exact ⟨.rfl, .inr ⟨by simp, asked⟩⟩,
      fun _ => ⟨live, out⟩⟩
  | incompleteUnreachable waits spent =>
    exact ⟨by rw [no_actions_eq], fun _ => .inr ⟨out, .inr rfl⟩, fun _ => ⟨live, waits, out, spent⟩, by rintro _ ⟨⟩,
      fun _ => ⟨live, out⟩⟩
  | probeUnreachable probes spent =>
    exact ⟨by rw [no_actions_eq], fun _ => .inr ⟨out, .inl ⟨probes, spent⟩⟩, fun no => by simp [no_actions_eq] at no, by rintro _ ⟨⟩,
      fun _ => ⟨live, out⟩⟩
  | idle still =>
    rcases asked with is | is <;> simp [is] at still

/-- The timer of a live entry changes nothing, or it ran out and is a step of the state machine. -/
theorem neighbour_timer_quiet {s s' : lm.State} {now : U64} {row : nd.Neighbour6} (live : row.failed = false)
    (run : discovery.Link.neighbour_timer lm.mem s now row = ok s') :
    s' = s ∨ ranOut s.nd now row = true ∧ ∃ after actions, Quietly s.nd now row after actions ∧
      discovery.Link.apply6 lm.mem s now row.address after actions .No = ok s' := by
  unfold discovery.Link.neighbour_timer at run
  rw [ite_eq_right (by simp [live])] at run
  have timer {time : U64} {x : Result lm.State} (lasting : lasts s.nd row.entry.reach = some time.val)
      (run : (do let over ← elapsed now row.since time; if over then x else ok s) = ok s') :
      s' = s ∨ (ranOut s.nd now row = true ∧ x = ok s') := by
    rw [elapsed_spec, Std.bind_ok] at run
    split at run
    · rename_i over
      exact .inr ⟨by unfold ranOut; rw [lasting]; exact over, run⟩
    · exact .inl (Library.ok_inj run).symm
  cases state : row.entry.reach with
  | Stale =>
    simp only [state] at run
    exact .inl (Library.ok_inj run).symm
  | Reachable =>
    simp only [state] at run
    refine (timer (by rw [state]; rfl) run).imp_right fun ⟨out, run⟩ => ⟨out, ?_⟩
    rw [nud_step_reachable_timeout state, Std.bind_ok, uncurry_apply_pair] at run
    refine ⟨_, _, ?_, run⟩
    exact ⟨by rw [no_actions_eq], nofun, fun no => by simp [no_actions_eq] at no,
      by rintro _ ⟨⟩; exact ⟨by simp [state], .inl (by rw [state]; rfl)⟩, fun asks => by simp [no_actions_eq] at asks⟩
  | Delay =>
    simp only [state] at run
    refine (timer (by rw [state]; rfl) run).imp_right fun ⟨out, run⟩ => ⟨out, ?_⟩
    rw [nud_step_delay_timeout state, Std.bind_ok, uncurry_apply_pair] at run
    refine ⟨_, _, ?_, run⟩
    exact ⟨by rw [no_actions_eq], nofun, fun no => by simp [no_actions_eq] at no,
      by rintro _ ⟨⟩; exact ⟨by simp [state], .inl (by rw [state]; rfl)⟩, fun _ => ⟨live, out⟩⟩
  | Incomplete | Probe =>
    simp only [state] at run
    refine (timer (by rw [state]; rfl) run).imp_right fun ⟨out, run⟩ => ⟨out, ?_⟩
    obtain ⟨⟨after, actions⟩, step, run⟩ := Library.bind_ok_inv run
    cases (nud_step_effect _ _ _).mp step with
    | retrans again =>
      exact ⟨after, actions, retrans_quiet live out (by simp [state]) (retrans_timeout_to_run _ _ _ again), run⟩

/-- The timer of a held entry changes at most its row. -/
theorem neighbour_timer_held {s s' : lm.State} {now : U64} {slot : Nat} {row : nd.Neighbour6} (distinct : CacheNodup s)
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (run : discovery.Link.neighbour_timer lm.mem s now row = ok s') : RowStep s now slot row s' := by
  cases failed : row.failed with
  | true =>
    obtain ⟨emptied, kept⟩ := failed_timer distinct read held failed run
    exact .forgets ⟨read, emptied, kept.mono⟩ (fun looks => by simp [looks.2] at failed) (.inl failed)
  | false =>
    rcases neighbour_timer_quiet failed run with rfl | ⟨-, _, _, quiet, run⟩
    · exact .same rfl
    · exact apply6_held distinct read held quiet run

theorem neighbour_timer_kept {s s' : lm.State} {slot : Nat} {row : nd.Neighbour6}
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (run : discovery.Link.neighbour_timer lm.mem s s.now row = ok s') : CountKept s s' := by
  by_cases failed : row.failed = true
  · refine .of fun counted => ?_
    obtain ⟨emptied, kept⟩ := failed_timer counted.distinct read held failed run
    exact forget_kept ⟨read, emptied, kept.mono⟩ (LinkLayerArp.neighbour_timer_step_kept run).ready (.inl failed)
  rcases neighbour_timer_quiet (Bool.eq_false_iff.mpr failed) run with rfl | ⟨-, _, _, quiet, run⟩
  · exact .refl _
  · exact apply6_held_kept read held quiet run

/-- The use of a STALE entry. -/
theorem stale_quiet {n : lm.NdState} {now : U64} {row : nd.Neighbour6} {after : Option nd.Entry} {actions : nd.Actions}
    (state : row.entry.reach = .Stale)
    (step : nd.nud_step (some row.entry) (.Send row.entry.router) = ok (after, actions)) : Quietly n now row after actions := by
  rw [LinkEffect.nud_step_send_stale _ state, ok.injEq, Prod.mk.injEq] at step
  obtain ⟨rfl, rfl⟩ := step
  exact ⟨by rw [no_actions_eq], nofun, fun no => by simp [no_actions_eq] at no,
    by rintro _ ⟨⟩; exact ⟨by simp [state], .inl (by rw [state]; rfl)⟩, fun asks => by simp [no_actions_eq] at asks⟩

/-- The timer of a REACHABLE entry keeps the entry in its place. -/
theorem neighbour_timer_named {s s' : lm.State} {slot : Nat} {row : nd.Neighbour6} (counted : CacheCounted s)
    (read : s.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128) (reachable : row.entry.reach = .Reachable)
    (run : discovery.Link.neighbour_timer lm.mem s s.now row = ok s') :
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
