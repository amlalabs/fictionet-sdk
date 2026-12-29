module
public import Aeneas

/-! # How many octets a number of values takes

Written by hand: Aeneas does not know the size of a type. The generated files read `room.borrowed.Room.octets_for` in its place
(`MODELED` in `tools/xtask/src/main.rs`).

**Proofs know nothing of the number**, so what is proved holds whatever the sizes and alignments of the types are.
That there is one asks that a type of Lean and an allocator name one type of Rust. The type alone does not: a
`Block<T, A>` is one type of Lean for every `A`, while in Rust each block holds its allocator, so a row made of
blocks is larger on an allocator that has a size. Rows are on the allocator that the table of them is on, and `A` is
that one. No other two types that a network asks a block for are one in Lean.

The Kani proofs in `src/room/proofs.rs` check that so many octets are enough for `Room::cut`. -/

public section
open Aeneas Aeneas.Std Result

namespace fictionet_block.room

/-- How many octets are enough for a number of values of `T`, wherever they lie, in a block on `A`; none when no
memory is that large. -/
opaque octets (T A : Type) (places : Usize) : Option Usize

/-- `Room::octets_for`. -/
@[expose] def borrowed.Room.octets_for (T A : Type) (places : Usize) : Result (Option Usize) := ok (octets T A places)

end fictionet_block.room
