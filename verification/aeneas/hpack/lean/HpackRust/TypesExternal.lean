-- The standard library type that Aeneas leaves to its user, defined here as
-- what it holds. Trusted, like Aeneas's own standard library models.
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std

/-- `core::array::IntoIter<T, N>`: the elements the iterator has yet to give. -/
@[rust_type "core::array::iter::IntoIter"]
def core.array.iter.IntoIter.{u} (T : Type u) (_ : Std.Usize) : Type u := List T
