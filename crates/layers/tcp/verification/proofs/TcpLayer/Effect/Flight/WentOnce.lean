import FictionetLayerTcp.Groups.flight_Flight_went_once_loop
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # `Flight::went_once`, the one place proofs read it

Walks the groups from `offset` on, each taking up where the one before it
ended, and answers whether they hold every octet of `at..finish`, each sent
once. `flight_went_once_effect` states a run as `WentOnceRun`; it is the only
proof that unfolds `flight.Flight.went_once`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {E : Type _}
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `Flight::went_once` answers. -/
inductive WentOnceRun (self : flight.Flight E) (finish : U64) : Usize → U64 → Bool → Prop
  /-- Every octet was found. -/
  | covered {offset : Usize} {«at» : U64} (reached : ¬ «at» < finish) :
      WentOnceRun self finish offset «at» true
  /-- The table ends before `finish`. -/
  | short {offset : Usize} {«at» : U64} (before : «at» < finish) (past : self.len ≤ offset) :
      WentOnceRun self finish offset «at» false
  /-- The next group leaves a gap, or went more than once. -/
  | broken {offset : Usize} {«at» : U64} {group : flight.PacketRun} (before : «at» < finish)
      (within : offset < self.len) (group_ok : flight.Flight.group eR eM self offset = ok group)
      (bad : «at» < group.start ∨ group.sent_at = flight.RESENT) :
      WentOnceRun self finish offset «at» false
  /-- The next group holds the octet and went once: on from its end. -/
  | step {offset next : Usize} {«at» : U64} {group : flight.PacketRun} {out : Bool}
      (before : «at» < finish) (within : offset < self.len)
      (group_ok : flight.Flight.group eR eM self offset = ok group)
      (starts : group.start ≤ «at») (once : group.sent_at ≠ flight.RESENT)
      (next_ok : offset + 1#usize = ok next) (rest : WentOnceRun self finish next group.end out) :
      WentOnceRun self finish offset «at» out

/-- The effect lemma of `Flight::went_once`. -/
theorem flight_went_once_effect (self : flight.Flight E) (offset : Usize) («at» finish : U64)
    (out : Bool) :
    flight.Flight.went_once eR eM self offset «at» finish = ok out ↔
      WentOnceRun eR eM self finish offset «at» out := by
  unfold flight.Flight.went_once
  constructor
  · revert offset «at» out
    apply flight.Flight.went_once_loop.fixpoint_induct
      (motive := fun loop => ∀ offset «at» out, loop offset «at» = ok out →
        WentOnceRun eR eM self finish offset «at» out)
    · exact Loop.answers_admissible2 _
    · intro loop ih offset «at» out h
      dsimp only at h
      split at h
      · rename_i before
        split at h
        · rename_i past
          cases Library.ok_inj h
          exact .short before past
        · rename_i past
          have within : offset < self.len := Nat.lt_of_not_le past
          obtain ⟨group, group_ok, h⟩ := Library.bind_ok_inv h
          split at h
          · rename_i bad
            cases Library.ok_inj h
            exact .broken before within group_ok (by simpa using bad)
          · rename_i good
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at good
            obtain ⟨next, next_ok, h⟩ := Library.bind_ok_inv h
            exact .step before within group_ok (Nat.le_of_not_lt good.1) good.2 next_ok
              (ih next group.end out h)
      · rename_i reached
        cases Library.ok_inj h
        exact .covered reached
  · intro run
    induction run with
    | covered reached =>
      unfold flight.Flight.went_once_loop
      rw [ite_eq_right reached]
    | short before past =>
      unfold flight.Flight.went_once_loop
      rw [ite_eq_left before, ite_eq_left past]
    | @broken offset _ _ before within group_ok bad =>
      unfold flight.Flight.went_once_loop
      rw [ite_eq_left before, ite_eq_right (show ¬ offset ≥ self.len from Nat.not_le_of_lt within), group_ok, bind_ok,
        ite_eq_left (by simpa using bad)]
    | @step offset _ _ _ _ before within group_ok starts once next_ok rest ih =>
      unfold flight.Flight.went_once_loop
      rw [ite_eq_left before, ite_eq_right (show ¬ offset ≥ self.len from Nat.not_le_of_lt within), group_ok, bind_ok,
        ite_eq_right (by
          rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
          exact not_or.mpr ⟨Nat.not_lt.mpr starts, once⟩), next_ok, bind_ok]
      exact ih

end TcpEffect
