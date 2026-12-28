module
public import Aeneas

/-! # What `room.rs` does

Written by hand: Aeneas does not take unsafe code, and all of the crate's is in `room.rs`. The generated files read
these definitions in its place (`MODELED` in `tools/xtask/src/main.rs`), so a proof assumes that the Rust does what
they say. The Kani proofs in `src/room/proofs.rs` check that it does, up to the lengths they name.

A room is the values written in it, in their order, and its number of places. A closed room is its values. How a
room is made and dropped is not here: that is between it and its allocator. -/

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

/-- `Room::close`. -/
@[expose] def Room.close (r : Room T A) : Result (Values T A) := ok r.written

end fictionet_block.room
