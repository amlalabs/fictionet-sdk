module

public import ByteStreamProofs.Lemmas.PipeKept
public import Machine
import all FictionetInterfaceByteStream.Groups.pipe_Pipe_give

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

theorem give_rank {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {pipe next : Pipe B N}
    {endpoint : Bool} {result : Option (Event B)}
    (storage : Kept view limits pipe)
    (call : Pipe.give inst clone pipe endpoint = ok (result, next)) :
    result.isSome.toNat + outputRank next.ends ≤ outputRank pipe.ends := by
  obtain ⟨actual, after, given, endsCall, _⟩ := pipe_give inst clone view pipe endpoint storage
  rw [call] at given
  simp only [ok.injEq, Prod.mk.injEq] at given
  obtain ⟨rfl, rfl⟩ := given
  have ranked : ∃ result next, Ends.give inst pipe.ends endpoint = ok (result, next) ∧
      Storage view limits next ∧ Ends.holds inst pipe.ends endpoint = ok result.isSome ∧
      result.isSome.toNat + outputRank next ≤ outputRank pipe.ends := by
    cases endpoint
    · exact give_first_storage inst view pipe.ends storage
    · exact give_second_storage inst view pipe.ends storage
  obtain ⟨actual, ends, endsGiven, _, _, rank⟩ := ranked
  rw [endsCall] at endsGiven
  simp only [ok.injEq, Prod.mk.injEq] at endsGiven
  obtain ⟨rfl, rfl⟩ := endsGiven
  exact rank

theorem output_rank_bound {B : Type} {N : Usize}
    {view : B → Slice U8} {limits : ByteStream.Ownership.Limits} {pipe : Pipe B N}
    (storage : Kept view limits pipe) : outputRank pipe.ends ≤ 2 * N.val + 10 := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ends.ways
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.ends.failures
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.ends.closed
  obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
  have firstCount := firstRep.queue.2.1
  have secondCount := secondRep.queue.2.1
  have bit_bound (bit : Bool) : bit.toNat ≤ 1 := by cases bit <;> decide
  have := bit_bound (!first.ended)
  have := bit_bound (!first.finished)
  have := bit_bound (!second.ended)
  have := bit_bound (!second.finished)
  have := bit_bound (!pipe.ends.failed)
  have := bit_bound firstNotice.isSome
  have := bit_bound secondNotice.isSome
  have := bit_bound (!firstClosed)
  have := bit_bound (!secondClosed)
  simp [outputRank, ways, notices, closed, pair, firstRep.queue.1, secondRep.queue.1]
  omega

/-- The readiness query agrees with the very next translated pull, for
data and every terminal state. -/
theorem pipe_holds_give {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (storage : Kept view limits pipe) :
    ∃ result next, Pipe.give inst clone pipe endpoint = ok (result, next) ∧
      Kept view limits next ∧ Pipe.holds inst clone pipe endpoint = ok result.isSome := by
  obtain ⟨result, next, call, endsCall, kept⟩ := pipe_give inst clone view pipe endpoint storage
  obtain ⟨actual, after, endsGiven, _, held⟩ := holds_give inst view pipe.ends endpoint storage
  rw [endsCall] at endsGiven
  simp only [ok.injEq, Prod.mk.injEq] at endsGiven
  obtain ⟨rfl, _⟩ := endsGiven
  exact ⟨result, next, call, kept, by rw [pipe_holds]; exact held⟩

/-- An empty pull leaves the pipe unchanged.
This is the idle law required by an Outlet. -/
theorem pipe_give_none_same {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe next : Pipe B N) (endpoint : Bool)
    (storage : Kept view limits pipe)
    (given : Pipe.give inst clone pipe endpoint = ok (none, next)) :
    Pipe.holds inst clone pipe endpoint = ok false ∧ next = pipe := by
  obtain ⟨result, after, call, endsCall, _⟩ := pipe_give inst clone view pipe endpoint storage
  rw [given] at call
  simp only [ok.injEq, Prod.mk.injEq] at call
  obtain ⟨rfl, rfl⟩ := call
  obtain ⟨quiet, same⟩ := give_none_same inst view pipe.ends next.ends endpoint storage endsCall
  refine ⟨by rw [pipe_holds]; exact quiet, ?_⟩
  have unchanged : Pipe.give inst clone pipe endpoint = ok (none, pipe) := by
    rcases pipe with ⟨ends⟩
    simp only at same endsCall
    rw [same] at endsCall
    simp [Pipe.give, endsCall]
  rw [given] at unchanged
  simp only [ok.injEq, Prod.mk.injEq, true_and] at unchanged
  exact unchanged

/-- The actual pull relation can select either endpoint at each call.
No input, timer or fairness assumption is hidden in this relation. -/
def Pull {B : Type} {N : Usize} (inst : core.convert.AsRef B (Slice U8))
    (clone : core.clone.Clone B)
    (pipe : Pipe B N) (result : Option (Event B)) (next : Pipe B N) : Prop :=
  ∃ endpoint, Pipe.give inst clone pipe endpoint = ok (result, next)

theorem pulls_bound {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {pipe next : Pipe B N} {events : List (Event B)}
    (storage : Kept view limits pipe)
    (run : Machines.Gives (Pull inst clone) pipe events next) :
    Kept view limits next ∧ events.length + outputRank next.ends ≤ outputRank pipe.ends := by
  induction run with
  | nil => exact ⟨storage, by simp⟩
  | @some before after final event rest given _ ih =>
    obtain ⟨endpoint, call⟩ := given
    obtain ⟨actual, actualNext, actualCall, _, bounded⟩ :=
      pipe_give inst clone view before endpoint storage
    rw [call] at actualCall
    simp only [ok.injEq, Prod.mk.injEq] at actualCall
    obtain ⟨rfl, rfl⟩ := actualCall
    obtain ⟨finalStorage, tailBound⟩ := ih bounded
    have rank := give_rank inst view storage call
    simp only [Option.isSome_some, Bool.toNat_true] at rank
    exact ⟨finalStorage, by simp only [List.length_cons]; omega⟩
  | @none before after final rest given _ ih =>
    obtain ⟨endpoint, call⟩ := given
    obtain ⟨_, rfl⟩ := pipe_give_none_same inst view before after endpoint storage call
    exact ih storage

/-- Both endpoints become quiet after a bounded sequence of actual pulls.
This is output quiescence, not a promise that a peer will finish writing. -/
theorem drain {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (storage : Kept view limits pipe) :
    ∃ events next, Machines.Gives (Pull inst clone) pipe events next ∧
      Kept view limits next ∧ events.length ≤ 2 * N.val + 10 ∧
      Pipe.holds inst clone next false = ok false ∧ Pipe.holds inst clone next true = ok false := by
  suffices quiet : ∃ events next, Machines.Gives (Pull inst clone) pipe events next ∧
      Kept view limits next ∧ Pipe.holds inst clone next false = ok false ∧
        Pipe.holds inst clone next true = ok false by
    obtain ⟨events, next, run, bounded, firstQuiet, secondQuiet⟩ := quiet
    have total := pulls_bound inst view storage run
    have bound := output_rank_bound storage
    exact ⟨events, next, run, bounded, by omega, firstQuiet, secondQuiet⟩
  induction rank : outputRank pipe.ends using Nat.strong_induction_on generalizing pipe with
  | h n ih =>
    obtain ⟨first, afterFirst, firstCall, firstStorage, firstHolds⟩ :=
      pipe_holds_give inst view pipe false storage
    cases first with
    | some event =>
      have less := give_rank inst view storage firstCall
      simp only [Option.isSome_some, Bool.toNat_true] at less
      obtain ⟨events, next, run, bounded, quietFirst, quietSecond⟩ :=
        ih (outputRank afterFirst.ends) (by omega) afterFirst firstStorage rfl
      exact ⟨event :: events, next, .some ⟨false, firstCall⟩ run, bounded, quietFirst, quietSecond⟩
    | none =>
      obtain ⟨second, afterSecond, secondCall, secondStorage, secondHolds⟩ :=
        pipe_holds_give inst view pipe true storage
      cases second with
      | some event =>
        have less := give_rank inst view storage secondCall
        simp only [Option.isSome_some, Bool.toNat_true] at less
        obtain ⟨events, next, run, bounded, quietFirst, quietSecond⟩ :=
          ih (outputRank afterSecond.ends) (by omega) afterSecond secondStorage rfl
        exact ⟨event :: events, next, .some ⟨true, secondCall⟩ run, bounded, quietFirst, quietSecond⟩
      | none => exact ⟨[], pipe, .nil _, storage, firstHolds, secondHolds⟩

/-- The native output port obeys the common outlet laws. Its relation
records actual translated pulls, rather than predicting an output list. -/
def outlet {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {clone : core.clone.Clone B}
    (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (endpoint : Bool) :
    Machines.Outlet (Pipe B N) (Event B) where
  K := Nat
  rank := ⟨Nat.lt, Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure pipe := outputRank pipe.ends
  give pipe result next := Kept view limits pipe ∧
    Pipe.give inst clone pipe endpoint = ok (result, next)
  holds pipe := Pipe.holds inst clone pipe endpoint = ok true
  some_lt := by
    intro pipe next event given
    have bound := give_rank inst view given.1 given.2
    simp only [Option.isSome_some, Bool.toNat_true] at bound
    change outputRank next.ends < outputRank pipe.ends
    omega
  some_holds := by
    intro pipe next event given
    obtain ⟨actual, after, call, _, held⟩ := pipe_holds_give inst view pipe endpoint given.1
    rw [given.2] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact held
  none_same := by
    intro pipe next given
    obtain ⟨quiet, same⟩ := pipe_give_none_same inst view pipe next endpoint given.1 given.2
    exact ⟨by rw [quiet]; simp, same⟩

#print axioms give_rank
#print axioms output_rank_bound
#print axioms pulls_bound
#print axioms drain
#print axioms outlet

end PipeProofs
