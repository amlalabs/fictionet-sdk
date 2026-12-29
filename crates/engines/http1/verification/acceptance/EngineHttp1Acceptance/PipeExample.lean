import StreamsProofs.Top.OverExample

/-! A one-octet pipe sends two bytes of the same public write on separate turns. -/
open Aeneas Aeneas.Std Result fictionet_interface_streams
open Streams.Over Streams.Over.Example

namespace EngineHttp1PipeExample

def initial : pipe.Pipe 1#usize := { rings := Array.make 2#usize [ring₁, ring₁], life := .Open }
private abbrev one := 1#usize

theorem initial_new : pipe.Pipe.new one = ok initial := by
  simp [pipe.Pipe.new, pipe.Ring.new, initial, ring₁, Array.repeat, one]
  rfl

private def staged : pipe.Pipe one := pipe₁

private theorem full :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.writable_front_mut pipe₀ .A =
      ok (none, fun _ => pipe₀) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.writable_front_mut,
    pipe.Pipe.aborted, pipe₀, pipe.outgoing, mut₀, pipe.Ring.writable_front_mut, ring₀]

private theorem writable (p : pipe.Pipe one) (hp : p = initial ∨ p = pipe₁) :
    ∃ room back,
      pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.writable_front_mut p .A =
        ok (some room, back) ∧ room.len = one ∧ back (some sG) = staged := by
  rcases hp with rfl | rfl <;>
    simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.writable_front_mut,
    pipe.Pipe.aborted, initial, pipe₁, pipe.outgoing, mut₀, pipe.Ring.writable_front_mut, ring₀',
    ring₀, ring₁, pipe.Ring.free_front, lit_add_0_0, lit_add_0_1, lit_sub_1_0,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, Array.to_slice, staged, sG, one] <;> constructor <;> rfl

private theorem send_one :
    pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call
      staged now₀ .A (Call.Send 1#u64 ()) = ok (Called.Taken, pipe₀) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call,
    pipe.Pipe.aborted, pipe₀, staged, pipe₁, pipe.Pipe.serve, pipe.outgoing, mut₀, pipe.Ring.send,
    ring₀', ring₀, pipe.Ring.free_front, lit_add_0_0, lit_add_0_1, lit_sub_1_0,
    cast_1_usize, lift]

private theorem piece_copy (room bytes : Slice U8) (cursor next : Usize)
    (whereAt : cursor = 0#usize ∨ cursor = 1#usize)
    (step : next.val = cursor.val + 1)
    (roomLen : room.len = 1#usize)
    (big : 3 ≤ bytes.length)
    (pref : bytes.val.take 2 = [71#u8, 71#u8]) :
    over.copy_part room bytes cursor = ok (1#usize, sG) := by
  have cursorVal : cursor.val ≤ 1 := by
    rcases whereAt with rfl | rfl
    · change 0 ≤ 1
      decide
    · change 1 ≤ 1
      decide
  have atLt : ¬ bytes.val.length ≤ cursor.val := by
    change 3 ≤ bytes.val.length at big
    omega
  have advance : cursor + 1#usize = ok next := uadd_eq (by simpa using step.symm)
  let left := core.num.Usize.saturating_sub bytes.len cursor
  have leftVal : left.val = bytes.val.length - cursor.val := by
    simp only [left, sat_sub_val, Slice.len]
    rfl
  have subtract : bytes.len - cursor = ok left := usub_eq (by
    change bytes.val.length = left.val + cursor.val
    omega)
  have strip : bytes.val.slice cursor.val next.val = [71#u8] := by
    rcases whereAt with rfl | rfl
    · have step1 : next.val = 1 := step
      change (bytes.val.drop 0).take (next.val - 0) = _
      simpa [step1, List.take_take] using congrArg (List.take 1) pref
    · have step2 : next.val = 2 := step
      change (bytes.val.drop 1).take (next.val - 1) = _
      rw [step2, ← List.drop_take]
      simpa using congrArg (List.drop 1) pref
  have bytesPart : core.slice.index.SliceIndexRangeUsizeSlice.index { start := cursor, «end» := next } bytes =
      ok sG := by
    have okRange : cursor.val ≤ next.val ∧ next.val ≤ bytes.length := by omega
    simp [core.slice.index.SliceIndexRangeUsizeSlice.index, okRange, strip, sG]
  have roomVal : room.val.length = 1 := by
    simpa using congrArg (·.val) roomLen
  have fit : 1 ≤ room.val.length := by omega
  have positive : left.val ≠ 0 := by
    change 3 ≤ bytes.val.length at big
    omega
  have roomWidth : (Slice.from (room.val.take 1) (by scalar_tac)).len = 1#usize :=
    UScalar.eq_of_val_eq (by simp [roomVal])
  have overwrite : room.val.setSlice! 0 [71#u8] = [71#u8] := by
    cases h : room.val with
    | nil => simp [h] at roomVal
    | cons byte rest =>
      have empty : rest = [] := by simpa [h] using roomVal
      simp [empty, List.setSlice!]
  simp [over.copy_part, atLt, subtract, roomLen, positive, advance, bytesPart,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    fit, core.slice.Slice.copy_from_slice, roomWidth, len_sG]
  change Slice.from (room.val.setSlice! 0 [71#u8]) _ = sG
  simp [overwrite, sG]

abbrev Octets := fictionet_core.byte_stream.octets.Octets (Slice U8)

def sender : over.Over pipe.End (Slice U8) := { over₀ with slot := .A }

def heldWrite (out : Octets) (cursor : Usize) : over.Over pipe.End (Slice U8) :=
  { sender with out := some out, done := cursor }

private theorem write_full (out : Octets) (bytes : Slice U8) (cursor : Usize)
    (read : fictionet_core.byte_stream.octets.Octets.bytes asRefS out = ok bytes)
    (remaining : cursor.val < bytes.length) :
    over.Over.write_some asRefS (BuiltinClone _) inPl cls (heldWrite out cursor) pipe₀ now₀ =
      ok (false, heldWrite out cursor, pipe₀) := by
  have hasLeft : core.num.Usize.saturating_sub bytes.len cursor ≠ 0#usize := by
    intro eq
    have h := congrArg (·.val) eq
    rw [sat_sub_val] at h
    change bytes.val.length - cursor.val = 0 at h
    change cursor.val < bytes.val.length at remaining
    omega
  simp [over.Over.write_some, heldWrite, sender, over₀, read, hasLeft, full, lift]

private theorem write_byte (out : Octets) (bytes : Slice U8) (cursor next : Usize)
    (read : fictionet_core.byte_stream.octets.Octets.bytes asRefS out = ok bytes)
    (whereAt : cursor = 0#usize ∨ cursor = 1#usize) (step : next.val = cursor.val + 1)
    (big : 3 ≤ bytes.length) (pref : bytes.val.take 2 = [71#u8, 71#u8])
    (p : pipe.Pipe one) (ready : p = initial ∨ p = pipe₁) :
    over.Over.write_some asRefS (BuiltinClone _) inPl cls (heldWrite out cursor) p now₀ =
      ok (true, heldWrite out next, pipe₀) := by
  obtain ⟨room, back, writableCall, roomLen, writeBack⟩ := writable p ready
  have cursorVal : cursor.val ≤ 1 := by
    rcases whereAt with rfl | rfl <;> decide
  have leftVal : (core.num.Usize.saturating_sub bytes.len cursor).val = bytes.val.length - cursor.val := by
    rw [sat_sub_val]
    rfl
  have leftTwo : 2 ≤ (core.num.Usize.saturating_sub bytes.len cursor).val := by
    change 3 ≤ bytes.val.length at big
    omega
  have hasLeft : core.num.Usize.saturating_sub bytes.len cursor ≠ 0#usize := by
    intro eq
    simp [eq] at leftTwo
  have more : ¬ (core.num.Usize.saturating_sub bytes.len cursor).val ≤ 1 := by omega
  have advance : cursor + 1#usize = ok next := uadd_eq (by simpa using step.symm)
  simp [over.Over.write_some, heldWrite, sender, over₀, read, hasLeft, writableCall,
    piece_copy room bytes cursor next whereAt step roomLen big pref, writeBack, cast_1_u64, lift,
    send_one, advance, more]

variable {Q : Type}
    (commands : core.ops.function.FnMut Q Unit (Option (fictionet_interface_byte_stream.Command (Slice U8))))

private theorem down_held (state : Q) (out : Octets) (cursor next : Usize) (source : pipe.Pipe one)
    (send : over.Over.write_some asRefS (BuiltinClone _) inPl cls
      (heldWrite out cursor) source now₀ = ok (true, heldWrite out next, pipe₀))
    (stop : over.Over.write_some asRefS (BuiltinClone _) inPl cls
      (heldWrite out next) pipe₀ now₀ = ok (false, heldWrite out next, pipe₀)) :
    over.Over.down asRefS (BuiltinClone _) inPl cls commands (heldWrite out cursor)
      source now₀ state = ok (heldWrite out next, pipe₀, state) := by
  unfold over.Over.down
  rw [over.Over.down_loop.eq_1, ite_eq_left (by rfl), send]
  simp only [bind_ok, uncurry_apply_pair]
  rw [over.Over.down_loop.eq_1, ite_eq_left (by rfl), stop]
  simp only [bind_ok, uncurry_apply_pair]
  rw [over.Over.down_loop.eq_1]
  rfl

theorem down_initial (before after : Q) (out : Octets) (bytes : Slice U8)
    (offered : commands.call_mut before () = ok (some (.Write out), after))
    (read : fictionet_core.byte_stream.octets.Octets.bytes asRefS out = ok bytes)
    (big : 3 ≤ bytes.length) (pref : bytes.val.take 2 = [71#u8, 71#u8]) :
    over.Over.down asRefS (BuiltinClone _) inPl cls commands sender initial now₀ before =
      ok (heldWrite out 1#usize, pipe₀, after) := by
  have take : over.Over.next_command asRefS (BuiltinClone _) commands sender before =
      ok (true, heldWrite out 0#usize, after) := by
    simp [over.Over.next_command, offered, heldWrite]
  have first := write_byte out bytes 0#usize 1#usize read (Or.inl rfl) (by decide) big pref initial
    (Or.inl rfl)
  have stopped := write_full out bytes 1#usize read (by change 1 < bytes.length; omega)
  unfold over.Over.down
  rw [over.Over.down_loop.eq_1]
  have emptyOut : core.option.Option.is_some sender.out = false := rfl
  have emptyControl : core.option.Option.is_some sender.control = false := rfl
  simp only [emptyOut, emptyControl, Bool.false_eq_true, ↓reduceIte, take, bind_ok, uncurry_apply_pair]
  exact down_held commands after out 0#usize 1#usize initial first stopped

theorem down_resume (state : Q) (out : Octets) (bytes : Slice U8)
    (read : fictionet_core.byte_stream.octets.Octets.bytes asRefS out = ok bytes)
    (big : 3 ≤ bytes.length) (pref : bytes.val.take 2 = [71#u8, 71#u8]) :
    over.Over.down asRefS (BuiltinClone _) inPl cls commands (heldWrite out 1#usize) pipe₁ now₀ state =
      ok (heldWrite out 2#usize, pipe₀, state) := by
  have send := write_byte out bytes 1#usize 2#usize read (Or.inr rfl) (by decide) big pref pipe₁
    (Or.inr rfl)
  have stopped := write_full out bytes 2#usize read (by change 2 < bytes.length; omega)
  exact down_held commands state out 1#usize 2#usize pipe₁ send stopped

end EngineHttp1PipeExample
