module

public import ByteStreamProofs.Lemmas.Buffers
public import FictionetCore
public import FictionetInterfaceByteStream

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_codec.machine
open fictionet_interface_byte_stream fictionet_interface_byte_stream.pipe
  fictionet_interface_byte_stream.buffers byte_stream.octets

namespace PipeProofs

def pair {A : Type} (first second : A) : Std.Array A 2#usize :=
  Array.make 2#usize [first, second]

/-- A live duplex pipe with its two concrete queues, in endpoint order. -/
def live {B : Type} {N : Usize} (first second : Way B N) : Ends B N :=
  ⟨pair first second, false, pair none none, pair false false, pair false false, false⟩

theorem pair_index_first {A : Type} (a b : A) :
    Array.index_usize (pair a b) 0#usize = ok a := by simp [pair, Array.index_usize]

theorem pair_index_second {A : Type} (a b : A) :
    Array.index_usize (pair a b) 1#usize = ok b := by simp [pair, Array.index_usize]

theorem pair_mut_first {A : Type} (a b : A) :
    Array.index_mut_usize (pair a b) 0#usize = ok (a, fun x => pair x b) := by
  simp only [Array.index_mut_usize, pair_index_first,
    bind_tc_ok, ok.injEq, Prod.mk.injEq, true_and]
  funext x
  apply Std.Array.ext
  simp [pair, Array.set_val_eq]

theorem pair_mut_second {A : Type} (a b : A) :
    Array.index_mut_usize (pair a b) 1#usize = ok (b, fun x => pair a x) := by
  simp only [Array.index_mut_usize, pair_index_second,
    bind_tc_ok, ok.injEq, Prod.mk.injEq, true_and]
  funext x
  apply Std.Array.ext
  simp [pair, Array.set_val_eq]

theorem cast_false : UScalar.cast_fromBool .Usize false = 0#usize := by rfl

theorem cast_true : UScalar.cast_fromBool .Usize true = 1#usize := by
  apply UScalar.eq_of_val_eq
  rw [show (1#usize).val = 1 by simp]
  change 1 % 2 ^ System.Platform.numBits = 1
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

/-- `usize::from` on a `bool` is the cast `as usize`. -/
theorem from_bool (b : Bool) :
    core.convert.num.FromUsizeBool.from b = UScalar.cast_fromBool .Usize b := by
  cases b with
  | false => rfl
  | true => rw [cast_true]; rfl

theorem subtract_zero : 1#usize - 0#usize = ok 1#usize := by
  obtain ⟨v, call, value, _⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := 1#usize) (y := 0#usize) (by simp))
  have equal : v = 1#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa [equal] using call

theorem subtract_one : 1#usize - 1#usize = ok 0#usize := by
  obtain ⟨v, call, value, _⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by simp))
  have equal : v = 0#usize := UScalar.eq_of_val_eq (by simpa using value)
  simpa [equal] using call

/-- An open write reaches exactly the owned buffer queue. No grant,
allocation, byte scan, or owner replacement occurs at the pipe seam. -/
theorem take_write {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N)
    (span : Octets B) (openFirst : first.sealed = false)
    (result : core.result.Result Unit (Octets B)) (next : Buffers B N)
    (pushed : Buffers.push inst first.writes span = ok (result, next)) :
    Ends.take inst (live first second) false (.Write span) =
      ok ((match result with | .Ok _ => .Ok () | .Err s => .Err (.Write s)),
        live { first with writes := next } second) := by
  cases result <;> simp [Ends.take, live, from_bool, cast_false, lift,
    subtract_zero, pair_index_second, pair_mut_first, openFirst, pushed]

/-- The symmetric endpoint uses the same queue operation. -/
theorem take_write_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N)
    (span : Octets B) (openSecond : second.sealed = false)
    (result : core.result.Result Unit (Octets B)) (next : Buffers B N)
    (pushed : Buffers.push inst second.writes span = ok (result, next)) :
    Ends.take inst (live first second) true (.Write span) =
      ok ((match result with | .Ok _ => .Ok () | .Err s => .Err (.Write s)),
        live first { second with writes := next }) := by
  cases result <;> simp [Ends.take, live, from_bool, cast_true, lift,
    subtract_one, pair_index_first, pair_mut_second, openSecond, pushed]

/-- The exact old owner is returned on refusal. Successful writes append
it once, preserving both visible-byte and backing-storage bounds. -/
theorem take_write_owned {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (first second : Way B N)
    (xs : List (Octets B)) (bounded : BuffersProofs.Represents view first.writes xs)
    (openFirst : first.sealed = false) (span : Octets B) :
    ∃ result next, Ends.take inst (live first second) false (.Write span) =
        ok (result, live { first with writes := next } second) ∧
      BuffersProofs.limits next = BuffersProofs.limits first.writes ∧
      ((result = .Ok () ∧ BuffersProofs.Represents view next (xs ++ [span])) ∨
       (result = .Err (.Write span) ∧ next = first.writes)) := by
  obtain ⟨result, next, pushed, limits, facts⟩ :=
    BuffersProofs.push_spec inst view law bounded span
  refine ⟨_, next, take_write inst first second span openFirst result next pushed, limits, ?_⟩
  cases result with
  | Ok value => cases value; exact Or.inl ⟨rfl, facts.1⟩
  | Err returned => obtain ⟨rfl, rfl, _⟩ := facts; exact Or.inr ⟨rfl, rfl⟩

/-- Reading at the other endpoint removes and returns the exact queue head.
The sender's finish flags cannot make a queued range disappear. -/
theorem give_data_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N)
    (span : Octets B) (next : Buffers B N) (empty : Bool)
    (ownEmpty : Buffers.is_empty inst second.writes = ok empty)
    (settled : (second.sealed && !second.finished && empty) = false)
    (popped : Buffers.pop inst first.writes = ok (some span, next)) :
    Ends.give inst (live first second) true =
      ok (some (.Data span), live { first with writes := next } second) := by
  have quiet : ¬ (second.sealed = true ∧ second.finished = false ∧ empty = true) := by
    rintro ⟨sealed, open_, full⟩
    simp [sealed, open_, full] at settled
  simp [Ends.give, Ends.choose, Ends.apply, live, from_bool, cast_true, lift, subtract_one,
    pair_index_first, pair_index_second, pair_mut_first,
    ownEmpty, popped, BuffersProofs.is_empty_of_pop inst popped, quiet]

theorem give_data_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N)
    (span : Octets B) (next : Buffers B N) (empty : Bool)
    (ownEmpty : Buffers.is_empty inst first.writes = ok empty)
    (settled : (first.sealed && !first.finished && empty) = false)
    (popped : Buffers.pop inst second.writes = ok (some span, next)) :
    Ends.give inst (live first second) false =
      ok (some (.Data span), live first { second with writes := next }) := by
  have quiet : ¬ (first.sealed = true ∧ first.finished = false ∧ empty = true) := by
    rintro ⟨sealed, open_, full⟩
    simp [sealed, open_, full] at settled
  simp [Ends.give, Ends.choose, Ends.apply, live, from_bool, cast_false, lift, subtract_zero,
    pair_index_first, pair_index_second, pair_mut_second,
    ownEmpty, popped, BuffersProofs.is_empty_of_pop inst popped, quiet]

theorem give_owned {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (first second : Way B N) (span : Octets B) (rest ys : List (Octets B))
    (firstBound : BuffersProofs.Represents view first.writes (span :: rest))
    (secondBound : BuffersProofs.Represents view second.writes ys)
    (settled : (second.sealed && !second.finished && decide (ys = [])) = false) :
    ∃ next, Ends.give inst (live first second) true =
        ok (some (.Data span), live { first with writes := next } second) ∧
      BuffersProofs.Represents view next rest ∧
      BuffersProofs.limits next = BuffersProofs.limits first.writes := by
  obtain ⟨next, popped, bound, limits⟩ := BuffersProofs.pop_spec inst firstBound
  exact ⟨next, give_data_second inst first second span next _
    (BuffersProofs.is_empty_spec inst secondBound) settled popped, bound, limits⟩

/-- The advertised room is sufficient for any range within the published
segment and backing limits. No second permission exchange is required. -/
theorem room_accepts {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) (first second : Way B N)
    (xs : List (Octets B)) (bounded : BuffersProofs.Represents view first.writes xs)
    (span : Octets B) (fits : (BuffersProofs.footprint view span).Fits
      (BuffersProofs.limits first.writes))
    (room : Ends.room inst (live first second) false = ok true) :
    ∃ next, Ends.take inst (live first second) false (.Write span) =
        ok (.Ok (), live { first with writes := next } second) ∧
      BuffersProofs.Represents view next (xs ++ [span]) := by
  obtain ⟨r, hr, _⟩ := BuffersProofs.room_spec inst bounded
  have flags : first.sealed = false ∧ r = true := by
    simpa [Ends.room, live, from_bool, cast_false, lift, pair_index_first, hr] using room
  obtain ⟨next, pushed, bound⟩ := BuffersProofs.room_accepts inst view law bounded span
    (flags.2 ▸ hr) fits
  exact ⟨next, take_write inst first second span flags.1 _ next pushed, bound⟩

/-- Finishing records a fixed-size flag even when the send queue is full. -/
theorem finish_without_room {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N) :
    Ends.take inst (live first second) false .FinishWrite =
      ok (.Ok (), live { first with sealed := true } second) := by
  simp [Ends.take, live, from_bool, cast_false, lift, subtract_zero, pair_mut_first]

theorem give_end {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (first second : Way B N) (ys : List (Octets B))
    (firstBound : BuffersProofs.Represents view first.writes [])
    (secondBound : BuffersProofs.Represents view second.writes ys)
    (settled : (second.sealed && !second.finished && decide (ys = [])) = false)
    (sealed : first.sealed = true) (notEnded : first.ended = false) :
    ∃ next, Ends.give inst (live first second) true =
        ok (some (.Ended .Normal), live { first with writes := next, ended := true } second) ∧
      BuffersProofs.Represents view next [] := by
  refine ⟨first.writes, ?_, firstBound⟩
  have quiet : ¬ (second.sealed = true ∧ second.finished = false ∧ ys = []) := by
    rintro ⟨sealed, open_, empty⟩
    simp [sealed, open_, empty] at settled
  simp [Ends.give, Ends.choose, Ends.apply, live, from_bool, cast_true, lift, subtract_one,
    pair_index_first, pair_index_second, pair_mut_first,
    BuffersProofs.is_empty_spec inst firstBound, BuffersProofs.is_empty_spec inst secondBound,
    sealed, notEnded, quiet]

/-- Local completion is returned before any independent receive traffic. -/
theorem give_finish_second {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N)
    (empty : Buffers.is_empty inst second.writes = ok true)
    (sealed : second.sealed = true) (unreported : second.finished = false) :
    Ends.give inst (live first second) true =
      ok (some .WriteFinished, live first { second with finished := true }) := by
  simp [Ends.give, Ends.choose, Ends.apply, live, from_bool, cast_true, lift, subtract_one, pair_index_second,
    pair_mut_second, empty, sealed, unreported]

theorem give_finish_first {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (first second : Way B N)
    (empty : Buffers.is_empty inst first.writes = ok true)
    (sealed : first.sealed = true) (unreported : first.finished = false) :
    Ends.give inst (live first second) false =
      ok (some .WriteFinished, live { first with finished := true } second) := by
  simp [Ends.give, Ends.choose, Ends.apply, live, from_bool, cast_false, lift, subtract_zero, pair_index_first,
    pair_mut_first, empty, sealed, unreported]

inductive Gives {B : Type} {N : Usize} (inst : core.convert.AsRef B (Slice U8)) :
    Ends B N → List (Event B) → Ends B N → Prop
  | nil {p} : Gives inst p [] p
  | cons {p next last event rest} : Ends.give inst p true = ok (some event, next) →
      Gives inst next rest last → Gives inst p (event :: rest) last

/-- A real finite execution returns each owned range once, in FIFO order.
The opposite direction is unchanged throughout the drain. -/
theorem drain_data {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (first second : Way B N) (xs ys : List (Octets B))
    (firstBound : BuffersProofs.Represents view first.writes xs)
    (secondBound : BuffersProofs.Represents view second.writes ys)
    (settled : (second.sealed && !second.finished && decide (ys = [])) = false) :
    ∃ next, Gives inst (live first second) (xs.map Event.Data)
        (live { first with writes := next } second) ∧
      BuffersProofs.Represents view next [] ∧
      Buffers.room inst next = ok true := by
  obtain ⟨next, pulls, bound, room⟩ := BuffersProofs.drain_room inst firstBound
  refine ⟨next, ?_, bound, room⟩
  clear firstBound bound room
  generalize firstEq : first.writes = writes at pulls
  induction pulls generalizing first with
  | nil => subst firstEq; exact .nil
  | @cons b b' last s rest popped pulls ih =>
    subst firstEq
    exact .cons (give_data_second inst first second s b' _
      (BuffersProofs.is_empty_spec inst secondBound) settled popped)
      (ih { first with writes := b' } rfl)

/-- A finite drain returns every owned range once, in order. At most one
pending completion precedes those bytes; the opposite queue is unchanged. -/
theorem drain_owned {B : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (first second : Way B N) (xs ys : List (Octets B))
    (firstBound : BuffersProofs.Represents view first.writes xs)
    (secondBound : BuffersProofs.Represents view second.writes ys) :
    ∃ next other notices,
      Gives inst (live first second) (notices ++ xs.map Event.Data)
        (live { first with writes := next } other) ∧
      ((notices = [] ∧ other = second) ∨
        (notices = [.WriteFinished] ∧ other = { second with finished := true })) ∧
      BuffersProofs.Represents view next [] ∧ Buffers.room inst next = ok true := by
  cases notice : second.sealed && !second.finished && decide (ys = []) with
  | false =>
    obtain ⟨next, run, bound, room⟩ :=
      drain_data inst view first second xs ys firstBound secondBound notice
    exact ⟨next, second, [], run, .inl ⟨rfl, rfl⟩, bound, room⟩
  | true =>
    have flags : second.sealed = true ∧ second.finished = false ∧ ys = [] := by
      simpa only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, and_assoc] using notice
    have empty : Buffers.is_empty inst second.writes = ok true := by
      simpa only [flags.2.2, decide_true] using BuffersProofs.is_empty_spec inst secondBound
    obtain ⟨next, run, bound, room⟩ :=
      drain_data inst view first { second with finished := true } xs ys
        firstBound secondBound (by simp)
    exact ⟨next, { second with finished := true }, [.WriteFinished],
      .cons (give_finish_second inst first second empty flags.1 flags.2.1) run,
      .inr ⟨rfl, rfl⟩, bound, room⟩

#print axioms give_finish_first
#print axioms give_finish_second
#print axioms take_write_owned
#print axioms take_write_second
#print axioms give_owned
#print axioms give_data_first
#print axioms room_accepts
#print axioms finish_without_room
#print axioms give_end
#print axioms drain_owned

/-- The source state after a fixed number of successful pulls. -/
def advanceSource {I : Type} (next : I → I) : Nat → I → I
  | 0, input => input
  | n + 1, input => advanceSource next n (next input)

/-- Even a source that always supplies another finish command returns after
the configured batch. The proof follows the translated Rust loop. -/
theorem finish_batch_first {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8))
    (source : Source I (fictionet_codec.machine.Down (First (Command B))))
    (next : I → I)
    (pull : ∀ input, source.next input = ok (some .FinishWrite, next input))
    (first second : Way B N) (sealed : first.sealed = true)
    (roomValue : Bool) (roomCall : Buffers.room inst first.writes = ok roomValue) :
    ∀ n (remaining : Usize), remaining.val = n → ∀ input did,
      Ends.command_first_loop
        inst source (live first second) input did remaining =
      ok (live first second, advanceSource next n input, if n = 0 then did else true) := by
  have same : { first with sealed := true } = first := by
    cases first; simp_all
  have takeCall : Ends.take inst (live first second) false .FinishWrite =
      ok (.Ok (), live first second) := by
    have h : Ends.take inst (live first second) false .FinishWrite =
        ok (.Ok (), live { first with sealed := true } second) := finish_without_room inst first second
    simpa only [same] using h
  have room : Ends.command_room inst (live first second) false = ok true := by
    simp [Ends.command_room, Ends.room, live, from_bool, cast_false, lift, pair_index_first,
      roomCall, sealed]
  intro n
  induction n with
  | zero =>
    intro remaining value input did
    have zero : remaining = 0#usize := by scalar_tac
    subst remaining
    unfold Ends.command_first_loop
    rw [loop]
    simp [Ends.command_first_loop.body, advanceSource]
  | succ n ih =>
    intro remaining value input did
    have positive : remaining > 0#usize := by scalar_tac
    obtain ⟨rest, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    have restValue : rest.val = n := by scalar_tac
    have bodyCall : Ends.command_first_loop.body
        inst source (live first second) input did remaining =
        ok (ControlFlow.cont (live first second, next input, true, rest)) := by
      simp [Ends.command_first_loop.body,
        positive, room, pull, takeCall, sub]
    unfold Ends.command_first_loop
    rw [loop]
    dsimp only
    rw [bodyCall, bind_ok]
    change Ends.command_first_loop
      inst source (live first second) (next input) true rest = _
    rw [ih rest restValue]
    simp [advanceSource]

/-- A control step invokes the source once and then returns. -/
theorem control_step_first {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (source : Source I (fictionet_codec.machine.Down (First Control)))
    (pipe nextPipe : Pipe B N) (now : Time) (input nextInput : I) (control : Control)
    (pulled : source.next input = ok (some control, nextInput))
    (taken : Pipe.control inst clone pipe false control = ok nextPipe) :
    Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step inst clone source pipe now input =
      ok (some now, nextPipe, nextInput) := by
  simp [Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step, pulled, taken]

theorem control_empty_first {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (source : Source I (fictionet_codec.machine.Down (First Control)))
    (pipe : Pipe B N) (now : Time) (input nextInput : I)
    (pulled : source.next input = ok (none, nextInput)) :
    Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step inst clone source pipe now input =
      ok (none, pipe, nextInput) := by
  simp [Pipe.Insts.Fictionet_codecMachineSMDownFirstControl.step, pulled]

/-- Even a source that always supplies another finish command returns after
the configured batch. The proof follows the translated Rust loop. -/
theorem finish_batch_second {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8))
    (source : Source I (fictionet_codec.machine.Down (Second (Command B))))
    (next : I → I)
    (pull : ∀ input, source.next input = ok (some .FinishWrite, next input))
    (first second : Way B N) (sealed : second.sealed = true)
    (roomValue : Bool) (roomCall : Buffers.room inst second.writes = ok roomValue) :
    ∀ n (remaining : Usize), remaining.val = n → ∀ input did,
      Ends.command_second_loop
        inst source (live first second) input did remaining =
      ok (live first second, advanceSource next n input, if n = 0 then did else true) := by
  have same : { second with sealed := true } = second := by
    cases second; simp_all
  have takeCall : Ends.take inst (live first second) true .FinishWrite =
      ok (.Ok (), live first second) := by
    have h : Ends.take inst (live first second) true .FinishWrite =
        ok (.Ok (), live first { second with sealed := true }) := by
      simp [Ends.take, live, from_bool, cast_true, lift, subtract_one, pair_mut_second]
    simpa only [same] using h
  have room : Ends.command_room inst (live first second) true = ok true := by
    simp [Ends.command_room, Ends.room, live, from_bool, cast_true, lift, pair_index_second,
      roomCall, sealed]
  intro n
  induction n with
  | zero =>
    intro remaining value input did
    have zero : remaining = 0#usize := by scalar_tac
    subst remaining
    unfold Ends.command_second_loop
    rw [loop]
    simp [Ends.command_second_loop.body, advanceSource]
  | succ n ih =>
    intro remaining value input did
    have positive : remaining > 0#usize := by scalar_tac
    obtain ⟨rest, sub, subValue⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
    have restValue : rest.val = n := by scalar_tac
    have bodyCall : Ends.command_second_loop.body
        inst source (live first second) input did remaining =
        ok (ControlFlow.cont (live first second, next input, true, rest)) := by
      simp [Ends.command_second_loop.body,
        positive, room, pull, takeCall, sub]
    unfold Ends.command_second_loop
    rw [loop]
    dsimp only
    rw [bodyCall, bind_ok]
    change Ends.command_second_loop
      inst source (live first second) (next input) true rest = _
    rw [ih rest restValue]
    simp [advanceSource]

/-- A control step invokes the source once and then returns. -/
theorem control_step_second {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (source : Source I (fictionet_codec.machine.Down (Second Control)))
    (pipe nextPipe : Pipe B N) (now : Time) (input nextInput : I) (control : Control)
    (pulled : source.next input = ok (some control, nextInput))
    (taken : Pipe.control inst clone pipe true control = ok nextPipe) :
    Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step inst clone source pipe now input =
      ok (some now, nextPipe, nextInput) := by
  simp [Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step, pulled, taken]

theorem control_empty_second {B I : Type} {N : Usize}
    (inst : core.convert.AsRef B (Slice U8)) (clone : core.clone.Clone B)
    (source : Source I (fictionet_codec.machine.Down (Second Control)))
    (pipe : Pipe B N) (now : Time) (input nextInput : I)
    (pulled : source.next input = ok (none, nextInput)) :
    Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step inst clone source pipe now input =
      ok (none, pipe, nextInput) := by
  simp [Pipe.Insts.Fictionet_codecMachineSMDownSecondControl.step, pulled]

#print axioms finish_batch_first
#print axioms finish_batch_second
#print axioms control_step_first
#print axioms control_step_second

end PipeProofs
