import RfcFormLinkWorth.Runs
import StackProofs.Acceptance.LinkRules

/-! # Only a message teaches Link the address of a neighbor

Over a piece of Link's record that takes in no Neighbor Discovery message, a neighbor whose link address Link has at the end
is one whose link address it had at each point before (`runs_know`). So no event of that piece gave its place away. -/

open _root_.Link.Calls _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackAccept

/-- The Neighbor Cache has the link address of `a`: its entry is not INCOMPLETE. -/
def HasLinkAddress (cache : Ip6 → Option Entry) (a : Ip6) : Prop := ∃ entry, cache a = some entry ∧ entry.reach ≠ .incomplete

/-- No address is learned on the way from the cache `old` to the cache `new`. -/
structure LearnsNone (old new : Ip6 → Option Entry) : Prop where
  known : ∀ a, HasLinkAddress new a → HasLinkAddress old a

/-- The event gives the place of `a` away. -/
def GivesPlace (e : Ev) (a : Ip6) : Prop := ∃ t, e = .collect t a ∨ ∃ claim, e = .evict t claim a

/-- The event takes in no Neighbor Discovery message. -/
def NoMessage : Ev → Prop
  | .nd .. => False
  | _ => True

namespace LearnsNone

variable {n n' : NdState}

theorem same {old new : Ip6 → Option Entry} (is : new = old) : LearnsNone old new := ⟨fun _ => is ▸ id⟩

/-- An event of an entry's own state machine that is no message gives an entry an address only when it had one. -/
theorem nudStep_knows {old : Option Entry} {ev : Event} {entry : Entry} (is : (nudStep old ev).1 = some entry)
    (known : entry.reach ≠ .incomplete) : ∃ was, old = some was ∧ was.reach ≠ .incomplete := by
  cases old with
  | none => cases ev <;> simp_all [nudStep]; subst is; simp at known
  | some was =>
    refine ⟨was, rfl, fun incomplete => known ?_⟩
    cases ev <;> simp only [nudStep, incomplete, reduceCtorEq, ↓reduceIte] at is <;> (try split at is) <;> cases is <;>
      exact incomplete

theorem entry (old : Ip6 → Option Entry) (b : Ip6) (ev : Event) :
    LearnsNone old fun x => if x = b then (nudStep (old b) ev).1 else old x := by
  refine ⟨?_⟩
  rintro a ⟨entry, at_, known⟩
  by_cases same : a = b
  · subst same
    exact nudStep_knows (by simpa using at_) known
  · exact ⟨entry, by simpa [same] using at_, known⟩

theorem gone (old : Ip6 → Option Entry) (b : Ip6) : LearnsNone old fun x => if x = b then none else old x := by
  refine ⟨?_⟩
  rintro a ⟨entry, at_, known⟩
  by_cases same : a = b
  · simp [same] at at_
  · exact ⟨entry, by simpa [same] using at_, known⟩

theorem ends {c : Config} {a : Ip6} {v : DadVerdict} (is : n.Ends c a v n') : LearnsNone n.cache n'.cache := by
  obtain ⟨_, _, -, rfl⟩ := is
  refine ⟨?_⟩
  rintro b ⟨entry, at_, known⟩
  dsimp only at at_
  split at at_
  · cases at_
  · exact ⟨entry, at_, known⟩

theorem tell_cache (n : NdState) (cap : Option Nat) (d : Option Ip6) : (n.tell cap d).cache = n.cache := by
  unfold NdState.tell; split <;> rfl

theorem changed {cap : Option Nat} {d : Option Ip6} (is : n.RoutersChanged cap d n') : n'.cache = n.cache := by
  obtain ⟨-, rfl⟩ := is
  split
  · rfl
  · exact tell_cache ..

theorem nud (n : NdState) (c : Config) (t : Nat) (a : Ip6) (ev : Event) (router : Option Ip6) :
    LearnsNone n.cache (n.afterNud c t a ev router).cache := by
  have told : (n.afterNud c t a ev router).cache = (n.applyNud c.resolutionOwedUp c.unreachableMs t a ev).cache := by
    simp only [NdState.afterNud, NdState.passedNud]
    split <;> split <;> simp only [tell_cache]
  rw [told]
  simp only [NdState.applyNud]
  split
  · exact same rfl
  · split <;> cases ev <;> exact entry ..

end LearnsNone

open LearnsNone in
theorem step_learns_none {c : Config} {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q') (quiet : NoMessage e) :
    LearnsNone q.nd.cache q'.nd.cache := by
  cases e
  case nd => exact quiet.elim
  case nsEnds =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step <;> exact gone ..
  case dadEnd =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, -, _, _, ended, -, rfl⟩ := step
    have ended := ends ended
    exact ended
  case nud =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, _, -, -, rfl⟩ := step
    exact nud ..
  case resolve t a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, none_, -, -, -, -, -, _, -, rfl⟩ := step
    have := entry q.nd.cache a (.send (q.nd.routers a).isSome)
    rwa [none_] at this
  case send6 t _ hop _ _ =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, -, -, -, -, _, -, is⟩ := step
    split at is
    · rw [is]; split <;> exact same rfl
    · obtain ⟨en, _, at_, -, -, -, is⟩ := is
      rw [is]
      have := entry q.nd.cache hop (.send en.isRouter)
      rw [at_] at this
      split <;> exact this
  case collect =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, _, _, -, -, -, rfl⟩ := step
    exact gone ..
  case evict t claim a =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, _, -, removed⟩ := step
    cases claim <;> simp only [EvictClaim.Removes] at removed
    case router =>
      obtain ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨-, -, rfl⟩ := removed
      · exact gone ..
      · exact gone ..
      · exact same rfl
    all_goals
      obtain ⟨_, -, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ := removed
      · exact gone ..
      · exact same rfl
  case collectRouter =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, _, -, _, is, rfl⟩ := step
    have kept := changed is
    exact same kept
  case routerExpires =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, -, _, -, _, is, rfl⟩ := step
    have kept := changed is
    exact same kept
  case confirm t cf =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, _, -, ⟨_, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · exact entry ..
    · exact same rfl
  case deviceRefusedOwn f dropped =>
    simp only [_root_.Link.Calls.Step] at step
    cases dropped <;> simp only [StepOwn] at step <;> refine same ?_ <;> aesop
  case up =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨_, _, -, step⟩ := step
    refine same ?_
    split at step
    · obtain ⟨-, rfl⟩ := step
      dsimp only
      split
      · rfl
      · exact tell_cache ..
    · rw [step]
  all_goals
    simp only [_root_.Link.Calls.Step] at step
    exact same (by aesop)

/-- Once its place is given away, a neighbor has no entry. -/
theorem gives_place {c : Config} {q q' : State} {e : Ev} {a : Ip6} (step : _root_.Link.Calls.Step c q e q')
    (gives : GivesPlace e a) : q'.nd.cache a = none := by
  obtain ⟨t, rfl | ⟨claim, rfl⟩⟩ := gives <;> simp only [_root_.Link.Calls.Step] at step
  · obtain ⟨-, -, _, _, -, -, -, rfl⟩ := step
    simp [NdState.setEntry]
  · obtain ⟨-, -, -, -, _, -, removed⟩ := step
    cases claim <;> simp only [EvictClaim.Removes] at removed
    case router =>
      obtain ⟨_, -, -, -, rfl⟩ | ⟨_, -, -, rfl⟩ | ⟨none_, -, rfl⟩ := removed
      · simp [NdState.setEntry]
      · simp [NdState.setEntry]
      · exact none_
    all_goals
      obtain ⟨_, -, -, -, -, rfl⟩ | ⟨none_, -, rfl⟩ := removed
      · simp [NdState.setEntry]
      · exact none_

/-- The event takes in no message. A setting takes in none. -/
def Untaught (e : LinkEvent) : Prop := ∀ own, e = .rule own → NoMessage own

theorem link_step_learns_none {c : Config} {q q' : LinkHost} {e : LinkEvent} (step : LinkStep c q e q') (quiet : Untaught e) :
    LearnsNone q.state.nd.cache q'.state.nd.cache := by
  cases e with
  | rule own => obtain ⟨-, _, step, rfl⟩ := step; exact step_learns_none step (quiet own rfl)
  | address4 | address6 => obtain ⟨_, step, rfl⟩ := step; exact step_learns_none step trivial
  | broadcasts | station | neighbour => subst step; exact .same rfl
  | dropped => obtain ⟨-, rfl⟩ := step; exact .same rfl

theorem runs_learn_none {c : Config} {q q' : LinkHost} {es : List LinkEvent} (run : Machines.Rfc.Runs (· = q) (LinkStep c) es q')
    (quiet : ∀ e ∈ es, Untaught e) : LearnsNone q.state.nd.cache q'.state.nd.cache := by
  induction run with
  | nil first => subst first; exact .same rfl
  | snoc _ step ih =>
    have last := link_step_learns_none step (quiet _ (List.mem_append_right _ (List.mem_singleton_self _)))
    exact ⟨fun a known => (ih fun e member => quiet e (List.mem_append_left _ member)).known a
      (last.known a known)⟩

/-- **A neighbor whose address Link has kept its place**, over a piece of the record that takes in no message. -/
theorem place_kept {c : Config} {init : LinkHost → Prop} {log after : List LinkEvent} {e : Ev} {q : LinkHost} {a : Ip6}
    (run : Machines.Rfc.Runs init (LinkStep c) (log ++ .rule e :: after) q) (quiet : ∀ e ∈ after, Untaught e)
    (known : HasLinkAddress q.state.nd.cache a) : ¬ GivesPlace e a := by
  intro gives
  rw [List.append_cons] at run
  obtain ⟨_, first, rest⟩ := _root_.Link.Calls.Logs.runs_split run
  obtain ⟨_, -, -, _, step, rfl⟩ := _root_.Link.Calls.Logs.runs_last first
  obtain ⟨_, at_, -⟩ := (runs_learn_none rest quiet).known a known
  exact nomatch at_.symm.trans (gives_place step gives)

end StackAccept
