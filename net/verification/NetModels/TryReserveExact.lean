module
public import Aeneas

/-! # The allocator's answer to `Vec::try_reserve_exact`

Written by hand: Aeneas has no model of this function, and what an allocator
answers is no part of a program. The generated files of `net` read it here
(`MODELED` in `tools/xtask/src/main.rs`). It is one of the things the proofs
assume (README.md).

`refused` has no value a proof can see, so a theorem holds when the allocator
gives the memory and when it refuses it. No theorem says that memory is there.

What it leaves out: a translated function answers equal inputs equally, so two
requests for as many values of one type, by vectors of one length, are both
granted or both refused. An allocator may grant the first and refuse the second.

A `Vec` is its values, so the room a request got is nowhere in it; growing the
vector is `Vec::resize` and `Vec::push`, which Aeneas models. -/

public section
open Aeneas Aeneas.Std Result

namespace Aeneas.Std

/-- Why room was refused. -/
inductive alloc.collections.TryReserveError where
  | CapacityOverflow
  | AllocError

/-- Why the allocator refuses a vector of `len` values of `T` room for `additional` more; `none` when it gives
the room. -/
opaque alloc.vec.Vec.refused (T : Type _) (len additional : Usize) : Option alloc.collections.TryReserveError

/-- `Vec::try_reserve_exact`: room for `additional` more values, or a refusal. The values stay as they are. -/
def alloc.vec.Vec.try_reserve_exact {T : Type _} (_A : Type _) (v : alloc.vec.Vec T) (additional : Usize) :
    Result (core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec T) :=
  match alloc.vec.Vec.refused T v.len additional with
  | none => ok (.Ok (), v)
  | some why => ok (.Err why, v)

end Aeneas.Std
