module

public import ByteStreamProofs.Lemmas.Pipe
import all FictionetInterfaceByteStream.Groups.pipe_Ends_apply
import all FictionetInterfaceByteStream.Groups.pipe_Ends_choose
import all FictionetInterfaceByteStream.Groups.pipe_Ends_fail
import all FictionetInterfaceByteStream.Groups.pipe_Ends_give
import all FictionetInterfaceByteStream.Groups.pipe_Way_clear_loop_body

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

/-- Each constructor records one actual queue pop during disposal. -/
inductive Clears {B : Type} {N : Usize} (inst : core.convert.AsRef B (Slice U8)) :
    Way B N → Nat → Way B N → Prop
  | empty {way writes} :
      Buffers.pop inst way.writes = ok (none, writes) →
      Clears inst way 1 { way with writes }
  | item {way writes span calls final} :
      Buffers.pop inst way.writes = ok (some span, writes) →
      Clears inst { way with writes } calls final →
      Clears inst way (calls + 1) final

theorem Clears.loop {B : Type} {N : Usize}
    {inst : core.convert.AsRef B (Slice U8)} {way final : Way B N} {calls : Nat}
    (run : Clears inst way calls final) :
    Way.clear_loop inst way =
      ok (final.writes, final.sealed, final.ended, final.finished) := by
  induction run with
  | empty pop =>
    unfold Way.clear_loop
    rw [Std.loop]
    simp [Way.clear_loop.body, pop, core.option.Option.is_some]
  | item pop _ ih =>
    unfold Way.clear_loop
    rw [Std.loop]
    simp [Way.clear_loop.body, pop, core.option.Option.is_some]
    exact ih

theorem Clears.call {B : Type} {N : Usize}
    {inst : core.convert.AsRef B (Slice U8)} {way final : Way B N} {calls : Nat}
    (run : Clears inst way calls final) :
    Way.clear inst way = ok final := by
  simp only [Way.clear, run.loop, bind_ok]
  cases final
  rfl

/-- Disposal terminates after one pop per retained owner and the empty check.
It preserves configuration and the half's terminal flags. -/
theorem clear_owned {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (way : Way B N) (xs : List (Octets B))
    (bounded : BuffersProofs.Represents view way.writes xs) :
    ∃ writes,
      Clears inst way (xs.length + 1) { way with writes } ∧
      BuffersProofs.Represents view writes [] ∧
      BuffersProofs.limits writes = BuffersProofs.limits way.writes := by
  induction xs generalizing way with
  | nil =>
    obtain ⟨writes, pop, rep, limits⟩ := BuffersProofs.pop_spec inst bounded
    exact ⟨writes, .empty pop, rep, limits⟩
  | cons span rest ih =>
    obtain ⟨writes, pop, rep, limits⟩ := BuffersProofs.pop_spec inst bounded
    obtain ⟨final, run, bound, same⟩ := ih { way with writes } rep
    exact ⟨final, .item pop run, bound, same.trans limits⟩

theorem clear_bounded {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (way : Way B N) (xs : List (Octets B))
    (bounded : BuffersProofs.Represents view way.writes xs) :
    ∃ final calls, Way.clear inst way = ok final ∧
      Clears inst way calls final ∧ calls ≤ N.val + 1 ∧
      BuffersProofs.Represents view final.writes [] := by
  obtain ⟨writes, run, rep, _⟩ := clear_owned inst view way xs bounded
  refine ⟨{ way with writes }, xs.length + 1, run.call, run, ?_, rep⟩
  have count := bounded.queue.2.1
  omega

theorem pair_update_first {A : Type} (a b value : A) :
    Array.update (pair a b) 0#usize value = ok (pair value b) := by
  simp [Array.update, pair]
  apply Std.Array.ext
  rfl

theorem pair_update_second {A : Type} (a b value : A) :
    Array.update (pair a b) 1#usize value = ok (pair a value) := by
  simp [Array.update, pair]
  apply Std.Array.ext
  rfl

/-- The first failure clears both queues and notifies exactly the endpoints
which have not been disposed. All other flags keep their values. -/
theorem fail_once {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second firstAfter secondAfter : Way B N)
    (firstNotice secondNotice : Option Failure) (firstClosed secondClosed : Bool)
    (cause : Failure)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair firstNotice secondNotice)
    (closed : pipe.closed = pair firstClosed secondClosed)
    (live : pipe.failed = false)
    (clearFirst : Way.clear inst first = ok firstAfter)
    (clearSecond : Way.clear inst second = ok secondAfter) :
    Ends.fail inst pipe cause =
      ok { pipe with
        ways := pair firstAfter secondAfter
        failed := true
        failures := pair (if firstClosed then none else some cause)
          (if secondClosed then none else some cause) } := by
  simp [Ends.fail, live, ways, notices, closed, pair_mut_first,
    pair_mut_second, clearFirst, clearSecond, pair_index_first,
    pair_index_second, pair_update_first, pair_update_second]
  split <;> split <;> simp_all

theorem fail_idempotent {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (cause : Failure) (failed : pipe.failed = true) :
    Ends.fail inst pipe cause = ok pipe := by
  simp [Ends.fail, failed]

#print axioms clear_bounded
#print axioms fail_once
#print axioms fail_idempotent

/-- Reading the failure consumes only this endpoint's pending notice. -/
theorem failure_notice_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (cause : Failure) (other : Option Failure) (otherClosed : Bool)
    (notices : pipe.failures = pair (some cause) other)
    (closed : pipe.closed = pair false otherClosed) :
    Ends.give inst pipe false =
      ok (some (.Failed cause), { pipe with failures := pair none other }) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, notices, closed,
    pair_index_first, pair_update_first]

/-- After failure and notice consumption, an endpoint which has not asked
to close stays idle. Retrying the failure cannot recreate its notice. -/
theorem failed_idle_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing empty : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair false otherClosing)
    (failed : pipe.failed = true)
    (ownEmpty : Buffers.is_empty inst first.writes = ok empty) :
    Ends.give inst pipe false = ok (none, pipe) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, ways, notices, closed,
    closing, failed, pair_index_first, ownEmpty]


/-- Reading the failure consumes only this endpoint's pending notice. -/
theorem failure_notice_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (cause : Failure) (other : Option Failure) (otherClosed : Bool)
    (notices : pipe.failures = pair other (some cause))
    (closed : pipe.closed = pair otherClosed false) :
    Ends.give inst pipe true =
      ok (some (.Failed cause), { pipe with failures := pair other none }) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, notices, closed,
    pair_index_second, pair_update_second]

/-- After failure and notice consumption, an endpoint which has not asked
to close stays idle. Retrying the failure cannot recreate its notice. -/
theorem failed_idle_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing empty : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair other none)
    (closed : pipe.closed = pair otherClosed false)
    (closing : pipe.closing = pair otherClosing false)
    (failed : pipe.failed = true)
    (ownEmpty : Buffers.is_empty inst second.writes = ok empty) :
    Ends.give inst pipe true = ok (none, pipe) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, ways, notices, closed,
    closing, failed, pair_index_second, ownEmpty]


#print axioms failure_notice_first
#print axioms failure_notice_second
#print axioms failed_idle_first
#print axioms failed_idle_second

/-- Closing after failure yields closure rather than a clean receive end. -/
theorem failed_close_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing otherEmpty : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair none other)
    (closed : pipe.closed = pair false otherClosed)
    (closing : pipe.closing = pair true otherClosing)
    (failed : pipe.failed = true)
    (ownEmpty : Buffers.is_empty inst first.writes = ok true)
    (peerEmpty : Buffers.is_empty inst second.writes = ok otherEmpty) :
    Ends.give inst pipe false =
      ok (some .Closed, { pipe with closed := pair true otherClosed }) := by
  cases otherEmpty <;>
    simp [Ends.give, Ends.choose, Ends.apply, Ends.fail, from_bool, cast_false, lift, subtract_zero, ways, notices, closed,
      closing, failed, pair_index_first, pair_index_second, pair_mut_first,
      ownEmpty, peerEmpty]

theorem disposed_idle_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (otherClosed : Bool)
    (closed : pipe.closed = pair true otherClosed) :
    Ends.give inst pipe false = ok (none, pipe) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_false, lift, subtract_zero, closed, pair_index_first]


/-- Closing after failure yields closure rather than a clean receive end. -/
theorem failed_close_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (first second : Way B N) (other : Option Failure)
    (otherClosed otherClosing otherEmpty : Bool)
    (ways : pipe.ways = pair first second)
    (notices : pipe.failures = pair other none)
    (closed : pipe.closed = pair otherClosed false)
    (closing : pipe.closing = pair otherClosing true)
    (failed : pipe.failed = true)
    (ownEmpty : Buffers.is_empty inst second.writes = ok true)
    (peerEmpty : Buffers.is_empty inst first.writes = ok otherEmpty) :
    Ends.give inst pipe true =
      ok (some .Closed, { pipe with closed := pair otherClosed true }) := by
  cases otherEmpty <;>
    simp [Ends.give, Ends.choose, Ends.apply, Ends.fail, from_bool, cast_true, lift, subtract_one, ways, notices, closed,
      closing, failed, pair_index_first, pair_index_second, pair_mut_second,
      ownEmpty, peerEmpty]

theorem disposed_idle_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (pipe : Ends B N)
    (otherClosed : Bool)
    (closed : pipe.closed = pair otherClosed true) :
    Ends.give inst pipe true = ok (none, pipe) := by
  simp [Ends.give, Ends.choose, Ends.apply, from_bool, cast_true, lift, subtract_one, closed, pair_index_second]


#print axioms failed_close_first
#print axioms failed_close_second
#print axioms disposed_idle_first
#print axioms disposed_idle_second

end PipeProofs
