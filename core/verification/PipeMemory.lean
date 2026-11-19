module

public import PipeClosing

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open byte_stream.pipe byte_stream.buffers byte_stream.octets byte_stream.service

namespace PipeProofs

theorem array_pair {A : Type} (a : Std.Array A 2#usize) :
    ∃ first second, a = pair first second := by
  have length : a.val.length = 2 := a.property
  cases list : a.val with
  | nil => simp [list] at length
  | cons first rest =>
    cases rest with
    | nil => simp [list] at length
    | cons second rest =>
      have empty : rest = [] := by simpa [list] using length
      subst rest
      exact ⟨first, second, Std.Array.ext _ _ (by simp [pair, list])⟩

def Way.Storage {B : Type} {N : Usize} (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (way : Way B N) : Prop :=
  ∃ spans, BuffersProofs.Represents view way.writes spans ∧
    BuffersProofs.limits way.writes = limits

/-- The queue owners are the only variable storage in a native pipe.
The shared limit stays fixed across both directions and every operation. -/
def Storage {B : Type} {N : Usize} (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits) (pipe : Pipe B N) : Prop :=
  ∀ way ∈ pipe.ways.val, Way.Storage view limits way

theorem storage_pair {B : Type} {N : Usize} {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {pipe : Pipe B N} {first second : Way B N}
    (ways : pipe.ways = pair first second) :
    Storage view limits pipe ↔ Way.Storage view limits first ∧ Way.Storage view limits second := by
  simp [Storage, ways, pair]

theorem clear_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {way : Way B N}
    (storage : Way.Storage view limits way) :
    ∃ next, Way.clear inst way = ok next ∧ Way.Storage view limits next := by
  obtain ⟨spans, represents, same⟩ := storage
  obtain ⟨writes, cleared, bounded, kept⟩ := clear_owned inst view way spans represents
  exact ⟨{ way with writes }, cleared.call, [], bounded, kept.trans same⟩

theorem fail_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (cause : Failure)
    (storage : Storage view limits pipe) :
    ∃ next, Pipe.fail inst pipe cause = ok next ∧ Storage view limits next := by
  cases failed : pipe.failed with
  | true => exact ⟨pipe, fail_idempotent inst pipe cause failed, storage⟩
  | false =>
    obtain ⟨first, second, ways⟩ := array_pair pipe.ways
    obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
    obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
    obtain ⟨firstStorage, secondStorage⟩ := (storage_pair ways).mp storage
    obtain ⟨firstAfter, firstClear, firstBound⟩ := clear_storage inst view firstStorage
    obtain ⟨secondAfter, secondClear, secondBound⟩ := clear_storage inst view secondStorage
    refine ⟨_, fail_once inst pipe first second firstAfter secondAfter firstNotice secondNotice
      firstClosed secondClosed cause ways notices closed failed firstClear secondClear, ?_⟩
    exact (storage_pair rfl).mpr ⟨firstBound, secondBound⟩

theorem push_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {way : Way B N} (span : Octets B)
    (storage : Way.Storage view limits way) :
    ∃ result writes, Buffers.push inst way.writes span = ok (result, writes) ∧
      Way.Storage view limits { way with writes } := by
  obtain ⟨spans, represents, same⟩ := storage
  obtain ⟨result, writes, pushed, kept, facts⟩ := BuffersProofs.push_spec inst view law represents span
  refine ⟨result, writes, pushed, ?_⟩
  cases result with
  | Ok _ => exact ⟨spans ++ [span], facts.1, kept.trans same⟩
  | Err returned =>
    obtain ⟨rfl, rfl, _⟩ := facts
    exact ⟨spans, represents, same⟩

theorem pop_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {way : Way B N}
    (storage : Way.Storage view limits way) :
    ∃ result writes, Buffers.pop inst way.writes = ok (result, writes) ∧
      Way.Storage view limits { way with writes } := by
  obtain ⟨spans, represents, same⟩ := storage
  obtain ⟨writes, popped, bounded, kept⟩ := BuffersProofs.pop_spec inst represents
  exact ⟨_, writes, popped, spans.tail, bounded, kept.trans same⟩

#print axioms fail_storage

theorem take_first_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (command : Command B)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.take inst pipe false command = ok (result, next) ∧
      Storage view limits next := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstClosing, secondClosing, closing⟩ := array_pair pipe.closing
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨firstStorage, secondStorage⟩ := (storage_pair ways).mp storage
  cases command with
  | Write span =>
    cases secondClosed with
    | true =>
      obtain ⟨next, failed, bounded⟩ := fail_storage inst view pipe ⟨1#u64⟩ storage
      exact ⟨.Err (.Write span), next, by
        simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, closed, pair_index_second, failed], bounded⟩
    | false =>
      cases stopped : pipe.failed || first.sealed with
      | true =>
        have stop : pipe.failed = true ∨ first.sealed = true := by simpa using stopped
        refine ⟨.Err (.Write span), pipe, ?_, storage⟩
        simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, closed, ways,
          pair_index_second, pair_mut_first, stop]
        rw [← ways, ← closed]
      | false =>
        have openFlags : pipe.failed = false ∧ first.sealed = false := by simpa using stopped
        obtain ⟨result, writes, pushed, bounded⟩ := push_storage inst view law span firstStorage
        cases result with
        | Ok value =>
          refine ⟨.Ok (), { pipe with ways := pair { first with writes } second }, ?_,
            (storage_pair rfl).mpr ⟨bounded, secondStorage⟩⟩
          simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, closed, ways,
            pair_index_second, pair_mut_first, openFlags.1, openFlags.2, pushed]
        | Err returned =>
          refine ⟨.Err (.Write returned), { pipe with ways := pair { first with writes } second }, ?_,
            (storage_pair rfl).mpr ⟨bounded, secondStorage⟩⟩
          simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, closed, ways,
            pair_index_second, pair_mut_first, openFlags.1, openFlags.2, pushed]
  | FinishWrite =>
    refine ⟨.Ok (), { pipe with ways := pair { first with sealed := true } second }, ?_,
      (storage_pair (first := { first with sealed := true }) rfl).mpr ⟨firstStorage, secondStorage⟩⟩
    simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, ways, pair_mut_first]
  | Close =>
    exact ⟨.Ok (), _, close_first inst pipe first second firstClosing secondClosing ways closing,
      (storage_pair (first := { first with sealed := true }) rfl).mpr ⟨firstStorage, secondStorage⟩⟩
  | Abort =>
    cases firstClosed with
    | true =>
      exact ⟨.Ok (), pipe, by
        simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, closed, pair_index_first], storage⟩
    | false =>
      obtain ⟨next, failed, bounded⟩ :=
        fail_storage inst view { pipe with closing := pair true secondClosing } ⟨2#u64⟩ storage
      simp only [closed] at failed
      obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair next.failures
      refine ⟨.Ok (), { next with failures := pair none secondNotice }, ?_, bounded⟩
      simp [Pipe.take, from_bool, cast_false, lift, subtract_zero, closed, closing,
        pair_index_first, pair_update_first, failed, notices]

#print axioms take_first_storage

theorem take_second_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (command : Command B)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.take inst pipe true command = ok (result, next) ∧
      Storage view limits next := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstClosing, secondClosing, closing⟩ := array_pair pipe.closing
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨firstStorage, secondStorage⟩ := (storage_pair ways).mp storage
  cases command with
  | Write span =>
    cases firstClosed with
    | true =>
      obtain ⟨next, failed, bounded⟩ := fail_storage inst view pipe ⟨1#u64⟩ storage
      exact ⟨.Err (.Write span), next, by
        simp [Pipe.take, from_bool, cast_true, lift, subtract_one, closed, pair_index_first, failed], bounded⟩
    | false =>
      cases stopped : pipe.failed || second.sealed with
      | true =>
        have stop : pipe.failed = true ∨ second.sealed = true := by simpa using stopped
        refine ⟨.Err (.Write span), pipe, ?_, storage⟩
        simp [Pipe.take, from_bool, cast_true, lift, subtract_one, closed, ways,
          pair_index_first, pair_mut_second, stop]
        rw [← ways, ← closed]
      | false =>
        have openFlags : pipe.failed = false ∧ second.sealed = false := by simpa using stopped
        obtain ⟨result, writes, pushed, bounded⟩ := push_storage inst view law span secondStorage
        cases result with
        | Ok value =>
          refine ⟨.Ok (), { pipe with ways := pair first { second with writes } }, ?_,
            (storage_pair rfl).mpr ⟨firstStorage, bounded⟩⟩
          simp [Pipe.take, from_bool, cast_true, lift, subtract_one, closed, ways,
            pair_index_first, pair_mut_second, openFlags.1, openFlags.2, pushed]
        | Err returned =>
          refine ⟨.Err (.Write returned), { pipe with ways := pair first { second with writes } }, ?_,
            (storage_pair rfl).mpr ⟨firstStorage, bounded⟩⟩
          simp [Pipe.take, from_bool, cast_true, lift, subtract_one, closed, ways,
            pair_index_first, pair_mut_second, openFlags.1, openFlags.2, pushed]
  | FinishWrite =>
    refine ⟨.Ok (), { pipe with ways := pair first { second with sealed := true } }, ?_,
      (storage_pair (second := { second with sealed := true }) rfl).mpr ⟨firstStorage, secondStorage⟩⟩
    simp [Pipe.take, from_bool, cast_true, lift, subtract_one, ways, pair_mut_second]
  | Close =>
    exact ⟨.Ok (), _, close_second inst pipe first second firstClosing secondClosing ways closing,
      (storage_pair (second := { second with sealed := true }) rfl).mpr ⟨firstStorage, secondStorage⟩⟩
  | Abort =>
    cases secondClosed with
    | true =>
      exact ⟨.Ok (), pipe, by
        simp [Pipe.take, from_bool, cast_true, lift, subtract_one, closed, pair_index_second], storage⟩
    | false =>
      obtain ⟨next, failed, bounded⟩ :=
        fail_storage inst view { pipe with closing := pair firstClosing true } ⟨2#u64⟩ storage
      simp only [closed] at failed
      obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair next.failures
      refine ⟨.Ok (), { next with failures := pair firstNotice none }, ?_, bounded⟩
      simp [Pipe.take, from_bool, cast_true, lift, subtract_one, closed, closing,
        pair_index_second, pair_update_second, failed, notices]

theorem take_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool) (command : Command B)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.take inst pipe endpoint command = ok (result, next) ∧
      Storage view limits next := by
  cases endpoint
  · exact take_first_storage inst view law pipe command storage
  · exact take_second_storage inst view law pipe command storage

#print axioms take_storage

/-- Pending terminal flags are counted even before they are ready.
The live pipe reserves two units for the failure notices it can create. -/
def outputRank {B : Type} {N : Usize} (pipe : Pipe B N) : Nat :=
  (pipe.ways.val.map (fun way => way.writes.queue.len.val +
    (!way.ended).toNat + (!way.finished).toNat)).sum +
  2 * (!pipe.failed).toNat +
  (pipe.failures.val.map (fun notice => notice.isSome.toNat)).sum +
  (pipe.closed.val.map (fun closed => (!closed).toNat)).sum

theorem fail_rank {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} {pipe next : Pipe B N} {cause : Failure}
    (storage : Storage view limits pipe) (call : Pipe.fail inst pipe cause = ok next) :
    outputRank next ≤ outputRank pipe := by
  cases failed : pipe.failed with
  | true =>
    rw [fail_idempotent inst pipe cause failed] at call
    simp only [ok.injEq] at call
    cases call
    exact Nat.le_refl _
  | false =>
    obtain ⟨first, second, ways⟩ := array_pair pipe.ways
    obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
    obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
    obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
    obtain ⟨firstWrites, firstClear, firstBound, _⟩ := clear_owned inst view first xs firstRep
    obtain ⟨secondWrites, secondClear, secondBound, _⟩ := clear_owned inst view second ys secondRep
    have actual := fail_once inst pipe first second { first with writes := firstWrites }
      { second with writes := secondWrites } firstNotice secondNotice firstClosed secondClosed
      cause ways notices closed failed firstClear.call secondClear.call
    rw [call] at actual
    simp only [ok.injEq] at actual
    cases actual
    have firstEmpty : firstWrites.queue.len.val = 0 := firstBound.queue.1
    have secondEmpty : secondWrites.queue.len.val = 0 := secondBound.queue.1
    cases firstClosed <;> cases secondClosed
    all_goals
      simp [outputRank, ways, notices, closed, pair, failed, firstEmpty, secondEmpty]
      omega

theorem give_first_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.give inst pipe false = ok (result, next) ∧ Storage view limits next ∧
      Pipe.holds inst pipe false = ok result.isSome ∧
      result.isSome.toNat + outputRank next ≤ outputRank pipe := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstClosing, secondClosing, closing⟩ := array_pair pipe.closing
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
  obtain ⟨firstStorage, secondStorage⟩ := (storage_pair ways).mp storage
  obtain ⟨xs, firstRep, _⟩ := firstStorage
  obtain ⟨ys, secondRep, _⟩ := secondStorage
  have ownEmpty := BuffersProofs.is_empty_spec inst firstRep
  have peerEmpty := BuffersProofs.is_empty_spec inst secondRep
  have observes : Pipe.holds inst pipe false = ok (if firstClosed then false else
      (firstNotice.isSome || (!pipe.failed &&
        ((!decide (ys = []) || (second.sealed && !second.ended)) ||
          (first.sealed && !first.finished && decide (xs = []))))) ||
        (firstClosing && !firstClosed && decide (xs = []))) := by
    cases firstClosed <;> cases firstNotice <;> simp [Pipe.holds, from_bool, cast_false, lift, subtract_zero, ways, closed,
      closing, notices, pair_index_first, pair_index_second, ownEmpty, peerEmpty,
      core.option.Option.is_some]
  have firstStorage : Way.Storage view limits first := (storage_pair ways).mp storage |>.1
  have secondStorage : Way.Storage view limits second := (storage_pair ways).mp storage |>.2
  cases firstClosed with
  | true => exact ⟨none, pipe, disposed_idle_first inst pipe secondClosed closed, storage, by simpa using observes, by simp⟩
  | false =>
    cases firstNotice with
    | some cause =>
      exact ⟨some (.Failed cause), _,
        failure_notice_first inst pipe cause secondNotice secondClosed notices closed, storage,
        by simpa using observes, by
          simp [outputRank, notices, pair]; omega⟩
    | none =>
      by_cases ready : firstClosing = true ∧ xs = []
      · obtain ⟨rfl, rfl⟩ := ready
        simp only [decide_true] at ownEmpty
        by_cases completion : pipe.failed = false ∧ first.finished = false
        · refine ⟨some .WriteFinished, _, closing_finish_first inst pipe first second secondNotice
            secondClosed secondClosing ways notices closed closing completion.1 completion.2 ownEmpty,
            ?_, by simpa using observes, by
              simp [outputRank, ways, pair, completion.2]; omega⟩
          apply (storage_pair rfl).mpr
          exact ⟨firstStorage, secondStorage⟩
        · by_cases empty : ys = []
          · subst ys
            refine ⟨some .Closed, { pipe with closed := pair true secondClosed }, ?_, storage,
              by simpa using observes, by
                simp [outputRank, closed, pair]; omega⟩
            simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
              pair_index_first, pair_index_second, pair_mut_first, core.option.Option.take,
              ownEmpty, peerEmpty, completion]
          · obtain ⟨next, failed, bounded⟩ := fail_storage inst view
              { pipe with failures := pair none secondNotice, closed := pair true secondClosed }
              ⟨1#u64⟩ storage
            have rank := fail_rank inst view
              (pipe := { pipe with failures := pair none secondNotice, closed := pair true secondClosed })
              storage failed
            have before : outputRank
                { pipe with failures := pair none secondNotice,
                            closed := pair true secondClosed } + 1 ≤ outputRank pipe := by
              simp [outputRank, notices, closed, pair]
            simp only [ways, closing] at failed
            refine ⟨some .Closed, next, ?_, bounded, by simpa using observes, by simp only [Option.isSome_some, Bool.toNat_true]; omega⟩
            simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
              pair_index_first, pair_index_second, pair_mut_first, core.option.Option.take,
              ownEmpty, peerEmpty, empty, completion, failed]
      · have noClose : (firstClosing && decide (xs = [])) = false := by
          apply Bool.eq_false_iff.mpr
          simpa using ready
        cases failed : pipe.failed with
        | true =>
          refine ⟨none, pipe, ?_, storage, by simpa [failed, noClose] using observes, by simp⟩
          simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
            pair_index_first, pair_mut_first, core.option.Option.take, ownEmpty, ready, failed]
          rw [← ways, ← notices, ← closing, ← closed, ← failed]
        | false =>
          by_cases completion : first.sealed = true ∧ first.finished = false ∧ xs = []
          · refine ⟨some .WriteFinished, { pipe with ways := pair { first with finished := true } second },
              ?_, ?_, by simpa [failed, completion.1, completion.2.1, completion.2.2] using observes, by
                simp [outputRank, ways, pair, completion.2.1]; omega⟩
            · simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
                pair_index_first, pair_mut_first, core.option.Option.take, ownEmpty, failed,
                completion.1, completion.2.1, completion.2.2]
            · apply (storage_pair rfl).mpr
              exact ⟨firstStorage, secondStorage⟩
          · have noFinish : (first.sealed && !first.finished && decide (xs = [])) = false := by
              apply Bool.eq_false_iff.mpr
              simpa [and_assoc] using completion
            obtain ⟨received, writes, popped, bounded⟩ := pop_storage inst view secondStorage
            obtain ⟨observedWrites, observedPop, observedRep, _⟩ := BuffersProofs.pop_spec inst secondRep
            rw [popped] at observedPop
            simp only [ok.injEq, Prod.mk.injEq] at observedPop
            have receivedHead : received = ys.head? := observedPop.1
            have length : writes.queue.len.val = ys.tail.length := by
              rw [observedPop.2]
              exact observedRep.queue.1
            have oldLength := secondRep.queue.1
            cases received with
            | some span =>
              have nonempty : ys ≠ [] := by intro empty; simp [empty] at receivedHead
              refine ⟨some (.Data span), { pipe with ways := pair first { second with writes } },
                ?_, ?_, by simpa [failed, nonempty] using observes, by
                  simp [outputRank, ways, pair, length, oldLength]
                  have := List.length_pos_iff.mpr nonempty
                  simp only [List.length_tail] at *
                  omega⟩
              · simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
                  pair_index_first, pair_mut_first, pair_mut_second, core.option.Option.take,
                  ownEmpty, ready, failed, completion, popped]
              · apply (storage_pair rfl).mpr
                exact ⟨firstStorage, bounded⟩
            | none =>
              have empty : ys = [] := by
                cases ys with
                | nil => rfl
                | cons _ _ => simp only [List.head?_cons] at receivedHead; contradiction
              refine ⟨if second.sealed && !second.ended then some (.Ended .Normal) else none,
                { pipe with ways := pair first { second with writes, ended := second.ended || second.sealed } }, ?_, ?_, ?_, ?_⟩
              · cases sealed : second.sealed <;> cases ended : second.ended
                all_goals
                  simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
                    pair_index_first, pair_mut_first, pair_mut_second, core.option.Option.take,
                    ownEmpty, ready, failed, completion, popped, sealed, ended]
              · apply (storage_pair rfl).mpr
                exact ⟨firstStorage, bounded⟩
              · cases sealed : second.sealed <;> cases ended : second.ended
                all_goals simpa [failed, empty, sealed, ended, noFinish, noClose] using observes
              · cases sealed : second.sealed <;> cases ended : second.ended
                all_goals simp [outputRank, ways, pair, length, oldLength, empty, ended]
                all_goals omega

#print axioms give_first_storage

theorem give_second_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.give inst pipe true = ok (result, next) ∧ Storage view limits next ∧
      Pipe.holds inst pipe true = ok result.isSome ∧
      result.isSome.toNat + outputRank next ≤ outputRank pipe := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstClosing, secondClosing, closing⟩ := array_pair pipe.closing
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
  obtain ⟨firstStorage, secondStorage⟩ := (storage_pair ways).mp storage
  obtain ⟨xs, firstRep, _⟩ := firstStorage
  obtain ⟨ys, secondRep, _⟩ := secondStorage
  have ownEmpty := BuffersProofs.is_empty_spec inst secondRep
  have peerEmpty := BuffersProofs.is_empty_spec inst firstRep
  have observes : Pipe.holds inst pipe true = ok (if secondClosed then false else
      (secondNotice.isSome || (!pipe.failed &&
        ((!decide (xs = []) || (first.sealed && !first.ended)) ||
          (second.sealed && !second.finished && decide (ys = []))))) ||
        (secondClosing && !secondClosed && decide (ys = []))) := by
    cases secondClosed <;> cases secondNotice <;> simp [Pipe.holds, from_bool, cast_true, lift, subtract_one, ways, closed,
      closing, notices, pair_index_first, pair_index_second, ownEmpty, peerEmpty,
      core.option.Option.is_some]
  have firstStorage : Way.Storage view limits first := (storage_pair ways).mp storage |>.1
  have secondStorage : Way.Storage view limits second := (storage_pair ways).mp storage |>.2
  cases secondClosed with
  | true => exact ⟨none, pipe, disposed_idle_second inst pipe firstClosed closed, storage, by simpa using observes, by simp⟩
  | false =>
    cases secondNotice with
    | some cause =>
      exact ⟨some (.Failed cause), _,
        failure_notice_second inst pipe cause firstNotice firstClosed notices closed, storage,
        by simpa using observes, by
          simp [outputRank, notices, pair]; omega⟩
    | none =>
      by_cases ready : secondClosing = true ∧ ys = []
      · obtain ⟨rfl, rfl⟩ := ready
        simp only [decide_true] at ownEmpty
        by_cases completion : pipe.failed = false ∧ second.finished = false
        · refine ⟨some .WriteFinished, _, closing_finish_second inst pipe first second firstNotice
            firstClosed firstClosing ways notices closed closing completion.1 completion.2 ownEmpty,
            ?_, by simpa using observes, by
              simp [outputRank, ways, pair, completion.2]; omega⟩
          apply (storage_pair rfl).mpr
          exact ⟨firstStorage, secondStorage⟩
        · by_cases empty : xs = []
          · subst xs
            refine ⟨some .Closed, { pipe with closed := pair firstClosed true }, ?_, storage,
              by simpa using observes, by
                simp [outputRank, closed, pair]; omega⟩
            simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
              pair_index_first, pair_index_second, pair_mut_second, core.option.Option.take,
              ownEmpty, peerEmpty, completion]
          · obtain ⟨next, failed, bounded⟩ := fail_storage inst view
              { pipe with failures := pair firstNotice none, closed := pair firstClosed true }
              ⟨1#u64⟩ storage
            have rank := fail_rank inst view
              (pipe := { pipe with failures := pair firstNotice none, closed := pair firstClosed true })
              storage failed
            have before : outputRank
                { pipe with failures := pair firstNotice none,
                            closed := pair firstClosed true } + 1 ≤ outputRank pipe := by
              simp [outputRank, notices, closed, pair]
            simp only [ways, closing] at failed
            refine ⟨some .Closed, next, ?_, bounded, by simpa using observes, by simp only [Option.isSome_some, Bool.toNat_true]; omega⟩
            simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
              pair_index_first, pair_index_second, pair_mut_second, core.option.Option.take,
              ownEmpty, peerEmpty, empty, completion, failed]
      · have noClose : (secondClosing && decide (ys = [])) = false := by
          apply Bool.eq_false_iff.mpr
          simpa using ready
        cases failed : pipe.failed with
        | true =>
          refine ⟨none, pipe, ?_, storage, by simpa [failed, noClose] using observes, by simp⟩
          simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
            pair_index_second, pair_mut_second, core.option.Option.take, ownEmpty, ready, failed]
          rw [← ways, ← notices, ← closing, ← closed, ← failed]
        | false =>
          by_cases completion : second.sealed = true ∧ second.finished = false ∧ ys = []
          · refine ⟨some .WriteFinished, { pipe with ways := pair first { second with finished := true } },
              ?_, ?_, by simpa [failed, completion.1, completion.2.1, completion.2.2] using observes, by
                simp [outputRank, ways, pair, completion.2.1]; omega⟩
            · simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
                pair_index_second, pair_mut_second, core.option.Option.take, ownEmpty, failed,
                completion.1, completion.2.1, completion.2.2]
            · apply (storage_pair rfl).mpr
              exact ⟨firstStorage, secondStorage⟩
          · have noFinish : (second.sealed && !second.finished && decide (ys = [])) = false := by
              apply Bool.eq_false_iff.mpr
              simpa [and_assoc] using completion
            obtain ⟨received, writes, popped, bounded⟩ := pop_storage inst view firstStorage
            obtain ⟨observedWrites, observedPop, observedRep, _⟩ := BuffersProofs.pop_spec inst firstRep
            rw [popped] at observedPop
            simp only [ok.injEq, Prod.mk.injEq] at observedPop
            have receivedHead : received = xs.head? := observedPop.1
            have length : writes.queue.len.val = xs.tail.length := by
              rw [observedPop.2]
              exact observedRep.queue.1
            have oldLength := firstRep.queue.1
            cases received with
            | some span =>
              have nonempty : xs ≠ [] := by intro empty; simp [empty] at receivedHead
              refine ⟨some (.Data span), { pipe with ways := pair { first with writes } second },
                ?_, ?_, by simpa [failed, nonempty] using observes, by
                  simp [outputRank, ways, pair, length, oldLength]
                  have := List.length_pos_iff.mpr nonempty
                  simp only [List.length_tail] at *
                  omega⟩
              · simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
                  pair_index_second, pair_mut_first, pair_mut_second, core.option.Option.take,
                  ownEmpty, ready, failed, completion, popped]
              · apply (storage_pair rfl).mpr
                exact ⟨bounded, secondStorage⟩
            | none =>
              have empty : xs = [] := by
                cases xs with
                | nil => rfl
                | cons _ _ => simp only [List.head?_cons] at receivedHead; contradiction
              refine ⟨if first.sealed && !first.ended then some (.Ended .Normal) else none,
                { pipe with ways := pair { first with writes, ended := first.ended || first.sealed } second }, ?_, ?_, ?_, ?_⟩
              · cases sealed : first.sealed <;> cases ended : first.ended
                all_goals
                  simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
                    pair_index_second, pair_mut_first, pair_mut_second, core.option.Option.take,
                    ownEmpty, ready, failed, completion, popped, sealed, ended]
              · apply (storage_pair rfl).mpr
                exact ⟨bounded, secondStorage⟩
              · cases sealed : first.sealed <;> cases ended : first.ended
                all_goals simpa [failed, empty, sealed, ended, noFinish, noClose] using observes
              · cases sealed : first.sealed <;> cases ended : first.ended
                all_goals simp [outputRank, ways, pair, length, oldLength, empty, ended]
                all_goals omega

theorem give_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.give inst pipe endpoint = ok (result, next) ∧ Storage view limits next := by
  cases endpoint
  · obtain ⟨result, next, call, bounded, _⟩ := give_first_storage inst view pipe storage
    exact ⟨result, next, call, bounded⟩
  · obtain ⟨result, next, call, bounded, _⟩ := give_second_storage inst view pipe storage
    exact ⟨result, next, call, bounded⟩

/-- The readiness query agrees with the very next translated pull, for
data and every terminal state. Storage alone suffices; no assumption that
the peer drains or that an endpoint remains open is needed. -/
theorem holds_give {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool)
    (storage : Storage view limits pipe) :
    ∃ result next, Pipe.give inst pipe endpoint = ok (result, next) ∧
      Storage view limits next ∧ Pipe.holds inst pipe endpoint = ok result.isSome := by
  cases endpoint
  · obtain ⟨result, next, call, bounded, holds, _⟩ := give_first_storage inst view pipe storage
    exact ⟨result, next, call, bounded, holds⟩
  · obtain ⟨result, next, call, bounded, holds, _⟩ := give_second_storage inst view pipe storage
    exact ⟨result, next, call, bounded, holds⟩

#print axioms holds_give

theorem quiet_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (storage : Storage view limits pipe) (quiet : Pipe.holds inst pipe false = ok false) :
    Pipe.give inst pipe false = ok (none, pipe) := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstClosing, secondClosing, closing⟩ := array_pair pipe.closing
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
  obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
  have ownEmpty := BuffersProofs.is_empty_spec inst firstRep
  have peerEmpty := BuffersProofs.is_empty_spec inst secondRep
  cases firstClosed with
  | true => exact disposed_idle_first inst pipe secondClosed closed
  | false =>
    cases firstNotice with
    | some cause =>
      simp [Pipe.holds, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
        pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some] at quiet
    | none =>
      have noClose : ¬ (firstClosing = true ∧ xs = []) := by
        rintro ⟨rfl, rfl⟩
        simp [Pipe.holds, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
          pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some] at quiet
      cases failed : pipe.failed with
      | true =>
        simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
          pair_index_first, pair_mut_first, core.option.Option.take, ownEmpty, noClose, failed]
        rw [← ways, ← notices, ← closing, ← closed, ← failed]
      | false =>
        have empty : ys = [] := by
          by_contra nonempty
          simp [Pipe.holds, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
            pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some,
            failed, nonempty] at quiet
        subst ys
        have noFinish : ¬ (first.sealed = true ∧ first.finished = false ∧ xs = []) := by
          rintro ⟨sealed, finished, empty⟩
          simp [Pipe.holds, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
            pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some,
            failed, sealed, finished, empty] at quiet
        have noEnd : ¬ (second.sealed = true ∧ second.ended = false) := by
          rintro ⟨sealed, ended⟩
          simp [Pipe.holds, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
            pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some,
            failed, sealed, ended] at quiet
        have popped := BuffersProofs.pop_empty inst secondRep
        simp [Pipe.give, from_bool, cast_false, lift, subtract_zero, ways, closing, closed, notices,
          pair_index_first, pair_mut_first, pair_mut_second, core.option.Option.take,
          ownEmpty, noClose, failed, noFinish, popped, noEnd]
        rw [← ways, ← notices, ← closing, ← closed, ← failed]

#print axioms quiet_first

theorem quiet_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N)
    (storage : Storage view limits pipe) (quiet : Pipe.holds inst pipe true = ok false) :
    Pipe.give inst pipe true = ok (none, pipe) := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨firstClosing, secondClosing, closing⟩ := array_pair pipe.closing
  obtain ⟨firstClosed, secondClosed, closed⟩ := array_pair pipe.closed
  obtain ⟨firstNotice, secondNotice, notices⟩ := array_pair pipe.failures
  obtain ⟨⟨xs, firstRep, _⟩, ⟨ys, secondRep, _⟩⟩ := (storage_pair ways).mp storage
  have ownEmpty := BuffersProofs.is_empty_spec inst secondRep
  have peerEmpty := BuffersProofs.is_empty_spec inst firstRep
  cases secondClosed with
  | true => exact disposed_idle_second inst pipe firstClosed closed
  | false =>
    cases secondNotice with
    | some cause =>
      simp [Pipe.holds, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
        pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some] at quiet
    | none =>
      have noClose : ¬ (secondClosing = true ∧ ys = []) := by
        rintro ⟨rfl, rfl⟩
        simp [Pipe.holds, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
          pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some] at quiet
      cases failed : pipe.failed with
      | true =>
        simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
          pair_index_second, pair_mut_second, core.option.Option.take, ownEmpty, noClose, failed]
        rw [← ways, ← notices, ← closing, ← closed, ← failed]
      | false =>
        have empty : xs = [] := by
          by_contra nonempty
          simp [Pipe.holds, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
            pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some,
            failed, nonempty] at quiet
        subst xs
        have noFinish : ¬ (second.sealed = true ∧ second.finished = false ∧ ys = []) := by
          rintro ⟨sealed, finished, empty⟩
          simp [Pipe.holds, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
            pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some,
            failed, sealed, finished, empty] at quiet
        have noEnd : ¬ (first.sealed = true ∧ first.ended = false) := by
          rintro ⟨sealed, ended⟩
          simp [Pipe.holds, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
            pair_index_first, pair_index_second, ownEmpty, peerEmpty, core.option.Option.is_some,
            failed, sealed, ended] at quiet
        have popped := BuffersProofs.pop_empty inst firstRep
        simp [Pipe.give, from_bool, cast_true, lift, subtract_one, ways, closing, closed, notices,
          pair_index_second, pair_mut_first, pair_mut_second, core.option.Option.take,
          ownEmpty, noClose, failed, noFinish, popped, noEnd]
        rw [← ways, ← notices, ← closing, ← closed, ← failed]

/-- An empty pull leaves the concrete pipe unchanged, including its queue
positions and notices. This is the idle law required by an Outlet. -/
theorem give_none_same {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {limits : ByteStream.Ownership.Limits} (pipe next : Pipe B N) (endpoint : Bool)
    (storage : Storage view limits pipe)
    (given : Pipe.give inst pipe endpoint = ok (none, next)) :
    Pipe.holds inst pipe endpoint = ok false ∧ next = pipe := by
  obtain ⟨result, after, call, _, held⟩ := holds_give inst view pipe endpoint storage
  rw [given] at call
  simp only [ok.injEq, Prod.mk.injEq] at call
  obtain ⟨rfl, rfl⟩ := call
  have unchanged : Pipe.give inst pipe endpoint = ok (none, pipe) := by
    cases endpoint
    · exact quiet_first inst view pipe storage held
    · exact quiet_second inst view pipe storage held
  rw [given] at unchanged
  simp only [ok.injEq, Prod.mk.injEq, true_and] at unchanged
  exact ⟨held, unchanged⟩

#print axioms give_none_same

#print axioms give_storage

theorem new_storage {B : Type} (N : Usize)
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (capacity segment backing : Usize) :
    ∃ result, Pipe.new N inst capacity segment backing = ok result ∧
      match result with
      | none => ¬ (ByteStream.Ownership.Limits.mk N.val capacity.val segment.val backing.val).Valid
      | some pipe => Storage view ⟨N.val, capacity.val, segment.val, backing.val⟩ pipe := by
  unfold Pipe.new
  split
  · rename_i invalid
    refine ⟨none, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at invalid
    intro valid
    rcases invalid with (zero | zero) | zero
    · have positive := valid.2.1
      have fits := valid.2.2
      change 0 < segment.val at positive
      change segment.val ≤ capacity.val at fits
      rw [zero] at fits
      change segment.val ≤ 0 at fits
      omega
    · have positive := valid.2.1
      simp [zero] at positive
    · have positive := valid.1
      simp [zero] at positive
  · obtain ⟨result, created, bounded⟩ := BuffersProofs.new_spec inst view capacity segment backing
    cases result with
    | none =>
      exact ⟨none, by simp [Way.new, created], bounded⟩
    | some writes =>
      obtain ⟨rep, cap, seg, back⟩ := bounded
      simp only [Way.new, created, bind_ok]
      refine ⟨_, rfl, ?_⟩
      apply (storage_pair rfl).mpr
      constructor
      all_goals exact ⟨[], rep, by simp [BuffersProofs.limits, cap, seg, back]⟩

theorem control_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} (pipe : Pipe B N) (endpoint : Bool) (control : Control)
    (storage : Storage view limits pipe) :
    ∃ next, Pipe.control inst pipe endpoint control = ok next ∧ Storage view limits next := by
  let command : Command B := match control with
    | .FinishWrite => .FinishWrite
    | .Close => .Close
    | .Abort => .Abort
  obtain ⟨result, next, taken, bounded⟩ := take_storage inst view law pipe endpoint command storage
  refine ⟨next, ?_, bounded⟩
  cases control <;> dsimp only [command] at taken <;> simp [Pipe.control, taken]

/-- A call trace of the native pipe. There is no bound on trace length,
input range sizes or the order of failures and terminal commands. -/
inductive Reachable {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (capacity segment backing : Usize) :
    Pipe B N → Prop
  | initial {pipe} : Pipe.new N inst capacity segment backing = ok (some pipe) → Reachable inst capacity segment backing pipe
  | take {pipe next endpoint command result} : Reachable inst capacity segment backing pipe →
      Pipe.take inst pipe endpoint command = ok (result, next) → Reachable inst capacity segment backing next
  | give {pipe next endpoint result} : Reachable inst capacity segment backing pipe →
      Pipe.give inst pipe endpoint = ok (result, next) → Reachable inst capacity segment backing next
  | fail {pipe next cause} : Reachable inst capacity segment backing pipe →
      Pipe.fail inst pipe cause = ok next → Reachable inst capacity segment backing next
  | control {pipe next endpoint control} : Reachable inst capacity segment backing pipe →
      Pipe.control inst pipe endpoint control = ok next → Reachable inst capacity segment backing next

theorem reachable_storage {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {capacity segment backing : Usize} {pipe : Pipe B N}
    (run : Reachable inst capacity segment backing pipe) :
    Storage view ⟨N.val, capacity.val, segment.val, backing.val⟩ pipe := by
  induction run with
  | initial created =>
    obtain ⟨result, call, bounded⟩ := new_storage N inst view capacity segment backing
    rw [created] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | take _ taken ih =>
    obtain ⟨result, next, call, bounded⟩ := take_storage inst view law _ _ _ ih
    rw [taken] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact bounded
  | give _ given ih =>
    obtain ⟨result, next, call, bounded⟩ := give_storage inst view _ _ ih
    rw [given] at call
    simp only [ok.injEq, Prod.mk.injEq] at call
    obtain ⟨rfl, rfl⟩ := call
    exact bounded
  | fail _ failed ih =>
    obtain ⟨next, call, bounded⟩ := fail_storage inst view _ _ ih
    rw [failed] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded
  | control _ controlled ih =>
    obtain ⟨next, call, bounded⟩ := control_storage inst view law _ _ _ ih
    rw [controlled] at call
    simp only [ok.injEq] at call
    cases call
    exact bounded

/-- Both queues together retain at most twice the configured slots,
visible bytes and per-slot backing charge. Fixed inline queue storage and
the fixed pipe flags are additional. The buffer world's AsRef/storage
contract must justify that its exposed length accounts for its allocation. -/
theorem reachable_memory {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {capacity segment backing : Usize} {pipe : Pipe B N}
    (run : Reachable inst capacity segment backing pipe) :
    ∃ first second xs ys,
      pipe.ways = pair first second ∧
      BuffersProofs.Represents view first.writes xs ∧
      BuffersProofs.Represents view second.writes ys ∧
      xs.length + ys.length ≤ 2 * N.val ∧
      ByteStream.Ownership.visible (xs.map (BuffersProofs.footprint view)) +
        ByteStream.Ownership.visible (ys.map (BuffersProofs.footprint view)) ≤ 2 * capacity.val ∧
      ByteStream.Ownership.pinned (xs.map (BuffersProofs.footprint view)) +
        ByteStream.Ownership.pinned (ys.map (BuffersProofs.footprint view)) ≤ 2 * (N.val * backing.val) := by
  obtain ⟨first, second, ways⟩ := array_pair pipe.ways
  obtain ⟨⟨xs, firstRep, firstLimits⟩, ⟨ys, secondRep, secondLimits⟩⟩ :=
    (storage_pair ways).mp (reachable_storage inst view law run)
  have firstBound := ByteStream.Ownership.memory firstRep.fits
  have secondBound := ByteStream.Ownership.memory secondRep.fits
  rw [firstLimits] at firstBound
  rw [secondLimits] at secondBound
  simp only [List.length_map] at firstBound secondBound
  exact ⟨first, second, xs, ys, ways, firstRep, secondRep, by omega, by omega, by omega⟩

#print axioms new_storage
#print axioms reachable_storage
#print axioms reachable_memory

end PipeProofs
