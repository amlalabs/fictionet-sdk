module

public import ByteStreamProofs.Lemmas.PipeFailure
import all FictionetCore.Groups.queue_Queue_is_empty
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_is_empty
import all FictionetInterfaceByteStream.Groups.pipe_Ends_apply
import all FictionetInterfaceByteStream.Groups.pipe_Ends_choose
import all FictionetInterfaceByteStream.Groups.pipe_Ends_give
import all FictionetInterfaceByteStream.Groups.pipe_Ends_take

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

/-- A close command seals the send half without consuming any data slot.
The queued owners remain until the peer takes them or a failure disposes
them. Repeating close does not alter either queue. -/
theorem close_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (firstClosing secondClosing : Bool)
    (ways : pipe.ways = pair first second)
    (closing : pipe.closing = pair firstClosing secondClosing) :
    Ends.take inst pipe false .Close = ok (.Ok (),
      { pipe with ways := pair { first with sealed := true } second
                  closing := pair true secondClosing }) := by
  simp [Ends.take, from_bool, cast_false, lift, subtract_zero, ways, closing,
    pair_mut_first, pair_update_first]

/-- Completion precedes disposal and is impossible on this close path
until the outgoing queue has become empty. The peer queue is untouched. -/
theorem closing_finish_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (live : pipe.failed = false) (unreported : first.finished = false)
    (empty : Buffers.is_empty inst first.writes = ok true) :
    Ends.give inst pipe false = ok (some .WriteFinished,
      { pipe with ways := pair { first with finished := true } second }) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways, notices, closed,
    closing, live, unreported, empty, pair_index_first, pair_mut_first]

/-- Once completion has been reported, disposal with no abandoned data
changes only the endpoint's closed flag. It does not fail the peer. -/
theorem closing_empty_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (live : pipe.failed = false) (reported : first.finished = true)
    (ownEmpty : Buffers.is_empty inst first.writes = ok true)
    (peerEmpty : Buffers.is_empty inst second.writes = ok true) :
    Ends.give inst pipe false =
      ok (some .Closed, { pipe with closed := pair true otherClosed }) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways, notices, closed,
    closing, live, reported, ownEmpty, peerEmpty, pair_index_first,
    pair_index_second, pair_mut_first]

/-- Abandoning unread peer data goes through the actual failure-disposal
operation. The already closed endpoint gets no failure notice; the peer
does, unless it was already disposed. -/
theorem closing_unread_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second firstAfter secondAfter : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (live : pipe.failed = false) (reported : first.finished = true)
    (ownEmpty : Buffers.is_empty inst first.writes = ok true)
    (peerNonempty : Buffers.is_empty inst second.writes = ok false)
    (clearFirst : Way.clear inst first = ok firstAfter)
    (clearSecond : Way.clear inst second = ok secondAfter) :
    Ends.give inst pipe false = ok (some .Closed,
      { pipe with
        ways := pair firstAfter secondAfter
        failed := true
        failures := pair none (if otherClosed then none else some ⟨1#u64⟩)
        closed := pair true otherClosed }) := by
  have failed := fail_once inst { pipe with closed := pair true otherClosed }
    first second firstAfter secondAfter none other true otherClosed ⟨1#u64⟩
    ways notices rfl live clearFirst clearSecond
  simp only [ite_true, ways, notices, closing, live] at failed
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways, notices, closed,
    closing, live, reported, ownEmpty, peerNonempty, pair_index_first,
    pair_index_second, pair_mut_first, failed]

#print axioms close_first
#print axioms closing_finish_first
#print axioms closing_empty_first
#print axioms closing_unread_first

theorem close_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (firstClosing secondClosing : Bool)
    (ways : pipe.ways = pair first second)
    (closing : pipe.closing = pair firstClosing secondClosing) :
    Ends.take inst pipe true .Close = ok (.Ok (),
      { pipe with ways := pair first { second with sealed := true }
                  closing := pair firstClosing true }) := by
  simp [Ends.take, from_bool, cast_true, lift, subtract_one, ways, closing,
    pair_mut_second, pair_update_second]

theorem closing_finish_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair other none)
    (closed : pipe.closed = pair otherClosed false)
    (closing : pipe.closing = pair otherClosing true)
    (live : pipe.failed = false) (unreported : second.finished = false)
    (empty : Buffers.is_empty inst second.writes = ok true) :
    Ends.give inst pipe true = ok (some .WriteFinished,
      { pipe with ways := pair first { second with finished := true } }) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways, notices, closed,
    closing, live, unreported, empty, pair_index_second, pair_mut_second]

theorem closing_empty_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair other none)
    (closed : pipe.closed = pair otherClosed false)
    (closing : pipe.closing = pair otherClosing true)
    (live : pipe.failed = false) (reported : second.finished = true)
    (ownEmpty : Buffers.is_empty inst second.writes = ok true)
    (peerEmpty : Buffers.is_empty inst first.writes = ok true) :
    Ends.give inst pipe true =
      ok (some .Closed, { pipe with closed := pair otherClosed true }) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways, notices, closed,
    closing, live, reported, ownEmpty, peerEmpty, pair_index_first,
    pair_index_second, pair_mut_second]

theorem closing_unread_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second firstAfter secondAfter : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair other none)
    (closed : pipe.closed = pair otherClosed false)
    (closing : pipe.closing = pair otherClosing true)
    (live : pipe.failed = false) (reported : second.finished = true)
    (ownEmpty : Buffers.is_empty inst second.writes = ok true)
    (peerNonempty : Buffers.is_empty inst first.writes = ok false)
    (clearFirst : Way.clear inst first = ok firstAfter)
    (clearSecond : Way.clear inst second = ok secondAfter) :
    Ends.give inst pipe true = ok (some .Closed,
      { pipe with
        ways := pair firstAfter secondAfter
        failed := true
        failures := pair (if otherClosed then none else some ⟨1#u64⟩) none
        closed := pair otherClosed true }) := by
  have failed := fail_once inst { pipe with closed := pair otherClosed true }
    first second firstAfter secondAfter other none otherClosed true ⟨1#u64⟩
    ways notices rfl live clearFirst clearSecond
  simp only [ite_true, ways, notices, closing, live] at failed
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways, notices, closed,
    closing, live, reported, ownEmpty, peerNonempty, pair_index_first,
    pair_index_second, pair_mut_second, failed]

/-- With valid owned queues, unread disposal invokes one pop for the
already empty send queue and one per abandoned receive owner plus its final
empty check. No retained owner survives the call. -/
theorem closing_unread_bounded {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (pipe : Ends B N) (first second : Way B N) (xs : List (Octets B))
    (own : BuffersProofs.Represents view first.writes [])
    (peer : BuffersProofs.Represents view second.writes xs) (unread : xs ≠ [])
    (other : Option Failure) (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (live : pipe.failed = false) (reported : first.finished = true) :
    ∃ firstWrites secondWrites,
      Ends.give inst pipe false = ok (some .Closed,
        { pipe with
          ways := pair { first with writes := firstWrites } { second with writes := secondWrites }
          failed := true
          failures := pair none (if otherClosed then none else some ⟨1#u64⟩)
          closed := pair true otherClosed }) ∧
      Clears inst first 1 { first with writes := firstWrites } ∧
      Clears inst second (xs.length + 1) { second with writes := secondWrites } ∧
      xs.length + 2 ≤ N.val + 2 ∧
      BuffersProofs.Represents view firstWrites [] ∧
      BuffersProofs.Represents view secondWrites [] := by
  obtain ⟨firstWrites, firstClear, firstRep, _⟩ := clear_owned inst view first [] own
  obtain ⟨secondWrites, secondClear, secondRep, _⟩ := clear_owned inst view second xs peer
  have firstEmpty : Buffers.is_empty inst first.writes = ok true := by
    simpa only [decide_true] using BuffersProofs.is_empty_spec inst own
  have secondNonempty : Buffers.is_empty inst second.writes = ok false := by
    simpa only [unread, decide_false] using BuffersProofs.is_empty_spec inst peer
  refine ⟨firstWrites, secondWrites,
    closing_unread_first inst pipe first second _ _ other otherClosed otherClosing
      ways notices closed closing live reported firstEmpty secondNonempty
      firstClear.call secondClear.call,
    firstClear, secondClear, ?_, firstRep, secondRep⟩
  have bound := peer.queue.2.1
  omega

#print axioms close_second
#print axioms closing_finish_second
#print axioms closing_empty_second
#print axioms closing_unread_second
#print axioms closing_unread_bounded

/-- While outgoing data remains, close neither reports completion nor
disposes the endpoint. Its outgoing queue is unchanged. Incoming data or
normal EOF can still be returned independently. -/
theorem closing_waits_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool) (received : Option (Octets B)) (writes : Buffers B N)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (live : pipe.failed = false)
    (pending : Buffers.is_empty inst first.writes = ok false)
    (popped : Buffers.pop inst second.writes = ok (received, writes)) :
    ∃ output next, Ends.give inst pipe false = ok (output, next) ∧
      output ≠ some .WriteFinished ∧ output ≠ some .Closed ∧
      next.closed = pipe.closed ∧ Array.index_usize next.ways 0#usize = ok first := by
  cases received with
  | some span =>
    refine ⟨some (.Data span), { pipe with ways := pair first { second with writes } }, ?_,
      by simp, by simp, rfl, pair_index_first ..⟩
    simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways, notices, closed,
      closing, live, pending, popped, pair_index_first, pair_index_second, pair_mut_second,
      BuffersProofs.is_empty_of_pop inst popped]
  | none =>
    have peer : Buffers.is_empty inst second.writes =
        ok (decide (second.writes.queue.len = 0#usize)) := by
      simp [Buffers.is_empty, queue.Queue.is_empty]
    by_cases empty : second.writes.queue.len = 0#usize
    · cases sealed : second.sealed <;> cases ended : second.ended
      all_goals
        simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways,
          notices, closed, closing, live, pending, peer, empty, pair_index_first, pair_index_second,
          pair_mut_second, sealed, ended]
    · simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways,
        notices, closed, closing, live, pending, peer, empty, popped, pair_index_first,
        pair_index_second, pair_mut_second]

#print axioms closing_waits_first

theorem closing_waits_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing : Bool) (received : Option (Octets B)) (writes : Buffers B N)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair other none)
    (closed : pipe.closed = pair otherClosed false)
    (closing : pipe.closing = pair otherClosing true)
    (live : pipe.failed = false)
    (pending : Buffers.is_empty inst second.writes = ok false)
    (popped : Buffers.pop inst first.writes = ok (received, writes)) :
    ∃ output next, Ends.give inst pipe true = ok (output, next) ∧
      output ≠ some .WriteFinished ∧ output ≠ some .Closed ∧
      next.closed = pipe.closed ∧ Array.index_usize next.ways 1#usize = ok second := by
  cases received with
  | some span =>
    refine ⟨some (.Data span), { pipe with ways := pair { first with writes } second }, ?_,
      by simp, by simp, rfl, pair_index_second ..⟩
    simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways, notices, closed,
      closing, live, pending, popped, pair_index_first, pair_index_second, pair_mut_first,
      BuffersProofs.is_empty_of_pop inst popped]
  | none =>
    have peer : Buffers.is_empty inst first.writes =
        ok (decide (first.writes.queue.len = 0#usize)) := by
      simp [Buffers.is_empty, queue.Queue.is_empty]
    by_cases empty : first.writes.queue.len = 0#usize
    · cases sealed : first.sealed <;> cases ended : first.ended
      all_goals
        simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways,
          notices, closed, closing, live, pending, peer, empty, pair_index_first, pair_index_second,
          pair_mut_first, sealed, ended]
    · simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways,
        notices, closed, closing, live, pending, peer, empty, popped, pair_index_first,
        pair_index_second, pair_mut_first]

/-- Once the peer has taken the outgoing owners, an owed completion and
closure take exactly two pulls. Every remaining incoming owner is disposed
and both queues are empty. This theorem does not assume the peer queue is
empty and does not turn abandoned data into normal EOF. -/
theorem closing_two_pulls {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (pipe : Ends B N) (first second : Way B N) (xs : List (Octets B))
    (own : BuffersProofs.Represents view first.writes [])
    (peer : BuffersProofs.Represents view second.writes xs)
    (other : Option Failure) (otherClosed otherClosing : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (live : pipe.failed = false) (unreported : first.finished = false) :
    ∃ mid next firstWrites secondWrites,
      Ends.give inst pipe false = ok (some .WriteFinished, mid) ∧
      Ends.give inst mid false = ok (some .Closed, next) ∧
      next.closed = pair true otherClosed ∧
      next.ways = pair { first with writes := firstWrites, finished := true }
        { second with writes := secondWrites } ∧
      next.failed = !xs.isEmpty ∧
      BuffersProofs.Represents view firstWrites [] ∧
      BuffersProofs.Represents view secondWrites [] := by
  let mid := { pipe with ways := pair { first with finished := true } second }
  have ownEmpty : Buffers.is_empty inst first.writes = ok true := by
    simpa only [decide_true] using BuffersProofs.is_empty_spec inst own
  have completion : Ends.give inst pipe false = ok (some .WriteFinished, mid) :=
    closing_finish_first inst pipe first second other otherClosed otherClosing
      ways notices closed closing live unreported ownEmpty
  by_cases empty : xs = []
  · subst xs
    have peerEmpty : Buffers.is_empty inst second.writes = ok true := by
      simpa only [decide_true] using BuffersProofs.is_empty_spec inst peer
    have disposal := closing_empty_first inst mid { first with finished := true } second
      other otherClosed otherClosing rfl notices closed closing live rfl ownEmpty peerEmpty
    exact ⟨mid, _, first.writes, second.writes, completion, disposal, rfl, rfl, live, own, peer⟩
  · obtain ⟨firstWrites, secondWrites, disposal, _, _, _, firstRep, secondRep⟩ :=
      closing_unread_bounded inst view mid { first with finished := true } second xs
        own peer empty other otherClosed otherClosing rfl notices closed closing live rfl
    refine ⟨mid, _, firstWrites, secondWrites, completion, disposal, rfl, rfl, ?_,
      firstRep, secondRep⟩
    simp [empty]

#print axioms closing_waits_second
#print axioms closing_two_pulls

end PipeProofs
