module

public import PipeStep

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open byte_stream.pipe byte_stream.buffers byte_stream.octets byte_stream.service

namespace PipeProofs

theorem give_rank {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {pipe next : Pipe B N}
    {endpoint : Bool} {result : Option (Event B)}
    (storage : Storage view limits pipe)
    (call : Pipe.give inst pipe endpoint = ok (result, next)) :
    result.isSome.toNat + outputRank next ≤ outputRank pipe := by
  have ranked : ∃ result next, Pipe.give inst pipe endpoint = ok (result, next) ∧
      Storage view limits next ∧ Pipe.holds inst pipe endpoint = ok result.isSome ∧
      result.isSome.toNat + outputRank next ≤ outputRank pipe := by
    cases endpoint
    · exact give_first_storage inst view pipe storage
    · exact give_second_storage inst view pipe storage
  obtain ⟨actual, after, given, _, _, rank⟩ := ranked
  rw [call] at given
  simp only [ok.injEq, Prod.mk.injEq] at given
  obtain ⟨rfl, rfl⟩ := given
  exact rank

theorem output_rank_bound {B : Type} {N : Usize} {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {pipe : Pipe B N}
    (storage : Storage view limits pipe) : outputRank pipe ≤ 2 * N.val + 10 := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
  have firstCount := firstRep.queue.2.1
  have secondCount := secondRep.queue.2.1
  have bit_bound (bit : Bool) : bit.toNat ≤ 1 := by cases bit <;> decide
  have := bit_bound (!first.ended)
  have := bit_bound (!first.finished)
  have := bit_bound (!second.ended)
  have := bit_bound (!second.finished)
  have := bit_bound (!pipe.failed)
  have := bit_bound firstNotice.isSome
  have := bit_bound secondNotice.isSome
  have := bit_bound (!firstClosed)
  have := bit_bound (!secondClosed)
  simp [outputRank, ways, notices, closed, pair, firstRep.queue.1, secondRep.queue.1]
  omega

/-- The actual pull relation can select either endpoint at each call.
No input, timer or fairness assumption is hidden in this relation. -/
def Pull {B : Type} {N : Usize} (inst : core.convert.AsRef B (Slice U8))
    (pipe : Pipe B N) (result : Option (Event B)) (next : Pipe B N) : Prop :=
  ∃ endpoint, Pipe.give inst pipe endpoint = ok (result, next)

theorem pulls_bound {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {pipe next : Pipe B N} {events : List (Event B)}
    (storage : Storage view limits pipe) (run : Machines.Gives (Pull inst) pipe events next) :
    Storage view limits next ∧ events.length + outputRank next ≤ outputRank pipe := by
  induction run with
  | nil => exact ⟨storage, by simp⟩
  | @some before after final event rest given _ ih =>
    obtain ⟨endpoint, call⟩ := given
    obtain ⟨actual, actualNext, actualCall, bounded⟩ := give_storage inst view before endpoint storage
    rw [call] at actualCall
    simp only [ok.injEq, Prod.mk.injEq] at actualCall
    obtain ⟨rfl, rfl⟩ := actualCall
    obtain ⟨finalStorage, tailBound⟩ := ih bounded
    have rank := give_rank inst view storage call
    simp only [Option.isSome_some, Bool.toNat_true] at rank
    exact ⟨finalStorage, by simp only [List.length_cons]; omega⟩
  | @none before after final rest given _ ih =>
    obtain ⟨endpoint, call⟩ := given
    obtain ⟨_, rfl⟩ := give_none_same inst view before after endpoint storage call
    exact ih storage

/-- Both endpoints become quiet after a bounded sequence of actual pulls.
This is output quiescence, not a promise that a peer will finish writing. -/
theorem drain {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (storage : Storage view limits pipe) :
    ∃ events next, Machines.Gives (Pull inst) pipe events next ∧
      Storage view limits next ∧ events.length ≤ 2 * N.val + 10 ∧
      Pipe.holds inst next false = ok false ∧ Pipe.holds inst next true = ok false := by
  suffices quiet : ∃ events next, Machines.Gives (Pull inst) pipe events next ∧
      Storage view limits next ∧ Pipe.holds inst next false = ok false ∧
        Pipe.holds inst next true = ok false by
    obtain ⟨events, next, run, bounded, firstQuiet, secondQuiet⟩ := quiet
    have total := pulls_bound inst view storage run
    have bound := output_rank_bound storage
    exact ⟨events, next, run, bounded, by omega, firstQuiet, secondQuiet⟩
  induction rank : outputRank pipe using Nat.strong_induction_on generalizing pipe with
  | h n ih =>
    obtain ⟨first, afterFirst, firstCall, firstStorage, firstHolds⟩ := holds_give inst view pipe false storage
    cases first with
    | some event =>
      have less := give_rank inst view storage firstCall
      simp only [Option.isSome_some, Bool.toNat_true] at less
      obtain ⟨events, next, run, bounded, quietFirst, quietSecond⟩ :=
        ih (outputRank afterFirst) (by omega) afterFirst firstStorage rfl
      exact ⟨event :: events, next, .some ⟨false, firstCall⟩ run, bounded, quietFirst, quietSecond⟩
    | none =>
      obtain ⟨second, afterSecond, secondCall, secondStorage, secondHolds⟩ := holds_give inst view pipe true storage
      cases second with
      | some event =>
        have less := give_rank inst view storage secondCall
        simp only [Option.isSome_some, Bool.toNat_true] at less
        obtain ⟨events, next, run, bounded, quietFirst, quietSecond⟩ :=
          ih (outputRank afterSecond) (by omega) afterSecond secondStorage rfl
        exact ⟨event :: events, next, .some ⟨true, secondCall⟩ run, bounded, quietFirst, quietSecond⟩
      | none => exact ⟨[], pipe, .nil _, storage, firstHolds, secondHolds⟩

/-- The native output port obeys the common outlet laws. Its relation
records actual translated pulls, rather than predicting an output list. -/
def outlet {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (endpoint : Bool) :
    Machines.Outlet (Pipe B N) (Event B) where
  K := Nat
  rank := ⟨Nat.lt, Nat.lt_wfRel.wf, Nat.lt_trans⟩
  measure := outputRank
  give pipe result next := Storage view limits pipe ∧ Pipe.give inst pipe endpoint = ok (result, next)
  holds pipe := Pipe.holds inst pipe endpoint = ok true
  some_lt := by
    intro pipe next event given
    have bound := give_rank inst view given.1 given.2
    simp only [Option.isSome_some, Bool.toNat_true] at bound
    change outputRank next < outputRank pipe
    omega
  some_holds := by
    intro pipe next event given
    obtain ⟨actual, after, call, _, held⟩ := holds_give inst view pipe endpoint given.1
    rw [given.2] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact held
  none_same := by
    intro pipe next given
    obtain ⟨quiet, same⟩ := give_none_same inst view pipe next endpoint given.1 given.2
    exact ⟨by rw [quiet]; simp, same⟩

def outputSource {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (endpoint : Bool) : Source (Pipe B N) (Event B) :=
  if endpoint then Pipe.Insts.Fictionet_coreSourceUpSecondEvent N inst
  else Pipe.Insts.Fictionet_coreSourceUpFirstEvent N inst

theorem output_next {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) {pipe next : Pipe B N}
    {endpoint : Bool} {result : Option (Event B)}
    (call : Pipe.give inst pipe endpoint = ok (result, next)) :
    (outputSource inst endpoint).next pipe = ok (result, next) := by
  cases endpoint <;> cases result
  all_goals
    simp [outputSource, Pipe.Insts.Fictionet_coreSourceUpFirstEvent.next,
      Pipe.Insts.Fictionet_coreSourceUpSecondEvent.next, call, core.option.Option.map,
      SourcePipeUpFirstEvent.next.closure.Insts.CoreOpsFunctionFnOnceTupleEventUpFirstEvent.call_once,
      SourcePipeUpSecondEvent.next.closure.Insts.CoreOpsFunctionFnOnceTupleEventUpSecondEvent.call_once]

/-- Both actual Source implementations satisfy the shared contract on
storage-valid states. The buffered ready path is the native empty default. -/
theorem output_source_refines {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (endpoint : Bool) :
    Machines.SourceRefines (outputSource (N := N) inst endpoint) (outlet inst view limits endpoint)
      (fun concrete abstract => concrete = abstract ∧ Storage view limits abstract) := by
  refine ⟨?_, ?_⟩
  · intro concrete abstract related
    obtain ⟨rfl, storage⟩ := related
    obtain ⟨result, next, call, bounded⟩ := give_storage inst view concrete endpoint storage
    exact ⟨result, next, next, output_next inst call, ⟨storage, call⟩, rfl, bounded⟩
  · apply Machines.ready_default
    · cases endpoint <;> rfl
    · cases endpoint <;> rfl

def outputHolds {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (endpoint : Bool) : Holds (Pipe B N) (Event B) :=
  if endpoint then Pipe.Insts.Fictionet_coreHoldsUpSecondEvent N inst
  else Pipe.Insts.Fictionet_coreHoldsUpFirstEvent N inst

theorem output_holds_refines {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (endpoint : Bool) :
    Machines.HoldsRefines (outputHolds (N := N) inst endpoint) (outlet inst view limits endpoint)
      (fun concrete abstract => concrete = abstract ∧ Storage view limits abstract) := by
  intro concrete abstract related
  obtain ⟨rfl, storage⟩ := related
  obtain ⟨result, next, _, _, held⟩ := holds_give inst view concrete endpoint storage
  refine ⟨result.isSome, ?_, ?_⟩
  · cases endpoint <;> exact held
  · change result.isSome = true ↔ Pipe.holds inst concrete endpoint = ok true
    rw [held, ok.injEq]

#print axioms give_rank
#print axioms output_rank_bound
#print axioms pulls_bound
#print axioms drain
#print axioms outlet
#print axioms output_source_refines
#print axioms output_holds_refines

end PipeProofs
