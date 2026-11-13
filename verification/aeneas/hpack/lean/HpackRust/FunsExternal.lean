-- The standard library functions that Aeneas leaves to its user, defined here
-- by what they return. Trusted, like Aeneas's own standard library models.
-- The proofs use only `first`; the array iterator is how `write` hands each
-- byte to its sink, and the proofs take the sink's behavior as a hypothesis.
module
public import Aeneas
public import HpackRust.Types
@[expose] public section
open Aeneas Aeneas.Std Result

open HpackRust

/-- `Iterator::next` for an array's owning iterator: the first element left. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type _} {N : Std.Usize} (it : core.array.iter.IntoIter T N) :
    Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  match (it : List T) with
  | [] => ok (none, ([] : List T))
  | x :: rest => ok (some x, rest)

/-- `IntoIterator::into_iter` for an array: all of its elements, in order. -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
    {T : Type _} {N : Std.Usize} (a : Array T N) :
    Result (core.array.iter.IntoIter T N) :=
  ok a.val

/-- `<[T]>::first`. -/
@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type _} (s : Slice T) : Result (Option T) :=
  ok s.val.head?
