module
public import FictionetBlock.Groups.core_alloc_AllocError

/-! # What `room.rs` does

Written by hand: Aeneas does not take unsafe code, and all of the crate's is in `room.rs`. The generated files read
these definitions in its place (`MODELED` in `tools/xtask/src/main.rs`), so a proof assumes that the Rust does what
they say. The Kani proofs in `src/room/proofs.rs` check that it does, up to the lengths they name.

A room is the values written in it, in their order, and its number of places. A closed room is its values, and opens as
a room that is full. A value on its own is that value. How a room grows and is dropped is not here: that is between it and its allocator.

What an allocator answers is no part of a program. `refused` has no value a proof can see, so a theorem holds when the
allocator gives the memory and when it refuses it, and none says that memory is there. A translated function answers
equal requests alike, which an allocator does not: it may give one table and refuse the next of the same type and
length. -/

public section
open Aeneas Aeneas.Std Result

namespace fictionet_block.room
variable {T A : Type}

/-- `Values`: the values. -/
@[expose, reducible] def Values (T : Type) (_A : Type) : Type := alloc.vec.Vec T

/-- `Values::get`. -/
@[expose] def Values.get (values : Values T A) : Result (Slice T) := ok values.slice

/-- `Values::get_mut`: the values, and what changing them gives. -/
@[expose] def Values.get_mut (values : Values T A) : Result (Slice T × (Slice T → Values T A)) :=
  ok (values.slice, alloc.vec.Vec.mk)

/-- `Room`: the values written, and the number of places. -/
structure Room (T : Type) (A : Type) where
  written : Values T A
  size : Usize

/-- Whether `allocator` refuses `places` places for values of `T`, or no memory is that large. -/
opaque refused (T : Type) {A : Type} (allocator : A) (places : Usize) : Bool

/-- `Room::new`: a room with no value written, or a refusal. -/
@[expose] def Room.new (T : Type) {A : Type} (places : Usize) (allocator : A) :
    Result (core.result.Result (Room T A) core.alloc.AllocError) :=
  if refused T allocator places then ok (.Err ()) else ok (.Ok ⟨alloc.vec.Vec.new T, places⟩)

/-- `Room::places`. -/
@[expose] def Room.places (r : Room T A) : Result Usize := ok r.size

/-- `Room::len`. -/
@[expose] def Room.len (r : Room T A) : Result Usize := ok r.written.len

/-- `Room::push`: `value` after the values written, or back when there is no place for it. -/
@[expose] def Room.push (r : Room T A) (value : T) : Result (core.result.Result Unit T × Room T A) :=
  if r.written.len < r.size then do
    let written ← alloc.vec.Vec.push r.written value
    ok (.Ok (), { r with written })
  else ok (.Err value, r)

/-- `Room::get`: the values written. -/
@[expose] def Room.get (r : Room T A) : Result (Slice T) := Values.get r.written

/-- `Room::get_mut`: the values written, and what changing them gives. -/
@[expose] def Room.get_mut (r : Room T A) : Result (Slice T × (Slice T → Room T A)) := do
  let (values, back) ← Values.get_mut r.written
  ok (values, fun changed => { r with written := back changed })

/-- `Room::close`: the values of a room that is full. It panics when a place is still empty. -/
@[expose] def Room.close (r : Room T A) : Result (Values T A) :=
  if r.written.len = r.size then ok r.written else fail .panic

/-- `One`: the value. -/
@[expose, reducible] def One (T : Type) (_A : Type) : Type := T

/-- `One::get`. -/
@[expose] def One.get (one : One T A) : Result T := ok one

/-- `One::get_mut`: the value, and what changing it gives. -/
@[expose] def One.get_mut (one : One T A) : Result (T × (T → One T A)) := ok (one, id)

/-- `Room::one`: `value`, when there is a place and no value is written yet. -/
@[expose] def Room.one (r : Room T A) (value : T) : Result (Option (One T A)) :=
  if r.written.len = 0#usize ∧ 0#usize < r.size then ok (some value) else ok none

/-- `Values::open`: a room that is full. -/
@[expose] def Values.open (values : Values T A) : Result (Room T A) := ok ⟨values, values.len⟩

end fictionet_block.room
