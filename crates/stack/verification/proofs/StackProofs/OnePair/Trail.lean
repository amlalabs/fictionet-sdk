import StackProofs.Acceptance.OnePair

/-! # The states of a replay, one after each call -/

open fictionet_stack
open Machines.Streams (Side)

set_option autoImplicit false

namespace StackAccept.OnePair

open StackGlue.Poll

variable {o : Offsets} {s : Settings}

/-- The states of a replay: what the program knows and the records, before the first call and after each one. -/
structure Trail (o : Offsets) (s : Settings) (steps : List Step) (states : List (Program × Records)) : Prop where
  length : states.length = steps.length + 1
  replay : ∀ k state, states[k]? = some state → Replay o s (steps.take k) state.1 state.2
  next : ∀ k step state, steps[k]? = some step → states[k]? = some state → ∃ more told now,
    Tells o s state.2 more state.1 told step ∧ (setsTcpClock step.call = false → CallsOnly more) ∧
      states[k + 1]? = some (told.after o s step (state.2.and more) more now, state.2.and more)

/-- The records only grow. -/
theorem Trail.grows {steps : List Step} {states : List (Program × Records)} (trail : Trail o s steps states) {i j : Nat} (le : i ≤ j)
    {a b : Program × Records} (first : states[i]? = some a) (last : states[j]? = some b) : a.2.tcpLog <+: b.2.tcpLog := by
  induction j, le using Nat.le_induction generalizing b with
  | base => rw [Option.some.inj (first.symm.trans last)]
  | succ j _ ih =>
    have within := (List.getElem?_eq_some_iff.mp last).1
    have long := trail.length
    have before := List.getElem?_eq_getElem (l := states) (i := j) (by omega)
    obtain ⟨more, _, _, -, -, after⟩ := trail.next j _ _ (List.getElem?_eq_getElem (by omega)) before
    obtain rfl := Option.some.inj (last.symm.trans after)
    exact (ih before).trans (List.prefix_append _ _)

theorem Trail.start : Trail o s [] [({ limit := s.receiveLimit, now := s.started }, {})] where
  length := rfl
  replay k state at_ := by
    cases k with
    | zero =>
      obtain rfl := Option.some.inj at_
      exact .nil
    | succ k => simp at at_
  next k step state at_ := by simp at at_

/-- The state after one call more is the last. -/
theorem Trail.last_state {steps : List Step} {states : List (Program × Records)} (trail : Trail o s steps states) {step : Step}
    {state : Program × Records} : (states ++ [state])[(steps ++ [step]).length]? = some state := by
  rw [List.length_append, List.length_singleton, ← trail.length, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- One more call. -/
theorem Trail.step {steps : List Step} {states : List (Program × Records)} {g : Program} {r : Records} (trail : Trail o s steps states)
    (last : states[steps.length]? = some (g, r)) (step : Step) (more : Records) (told : Program) (now : Nat)
    (hold : RecordsHold o s (r.and more)) (shown : CallShows o s g told r more step now) (tells : Tells o s r more g told step)
    (does : sends step.call = true → PollDoes o s (told.after o s step (r.and more) more now) r more step) :
    Trail o s (steps ++ [step]) (states ++ [(told.after o s step (r.and more) more now, r.and more)]) where
  length := by simp [trail.length]
  replay k state at_ := by
    have long := trail.length
    by_cases old : k < states.length
    · rw [List.getElem?_append_left old] at at_
      rw [List.take_append_of_le_length (by omega)]
      exact trail.replay k state at_
    · obtain rfl : k = states.length := by
        have := (List.getElem?_eq_some_iff.mp at_).1
        rw [List.length_append, List.length_singleton] at this
        omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at_
      obtain rfl := Option.some.inj at_
      have before := trail.replay _ _ last
      rw [List.take_length] at before
      rw [long, List.take_of_length_le (by simp)]
      exact before.next step more told now hold shown tells does
  next k step' state at₁ at₂ := by
    have long := trail.length
    by_cases old : k < steps.length
    · rw [List.getElem?_append_left old] at at₁
      rw [List.getElem?_append_left (by omega)] at at₂
      obtain ⟨more', told', now', tells', bare', after⟩ := trail.next k step' state at₁ at₂
      exact ⟨more', told', now', tells', bare', by rw [List.getElem?_append_left (by omega)]; exact after⟩
    · obtain rfl : k = steps.length := by
        have := (List.getElem?_eq_some_iff.mp at₁).1
        rw [List.length_append, List.length_singleton] at this
        omega
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at at₁
      obtain rfl := Option.some.inj at₁
      rw [List.getElem?_append_left (by omega), last] at at₂
      obtain rfl := Option.some.inj at₂
      exact ⟨more, told, now, tells, shown.calls, by rw [List.getElem?_append_right (by omega), long, Nat.sub_self]; rfl⟩

/-- The calls of one end are those among the first calls of the run, and the later ones. -/
theorem callsOf_take (run : Run) (e : Side) (i : Nat) : ∃ later, callsOf run e = callsOf (run.take i) e ++ later :=
  ⟨callsOf (run.drop i) e, by simp only [callsOf, ← List.filterMap_append, List.take_append_drop]⟩

theorem callsOf_succ {run : Run} {i : Nat} {d : Side} {step : Step} (turn : run[i]? = some (d, step)) (e : Side) :
    callsOf (run.take (i + 1)) e = callsOf (run.take i) e ++ if d = e then [step] else [] := by
  by_cases mine : d = e <;> simp [callsOf, List.take_add_one, turn, mine]

end StackAccept.OnePair
